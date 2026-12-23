/-
A pair of neighbours joined in all regions at its edge.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Moves.LakeData

/-!
# A pair joined round its edge

A pair of neighbours joined by an arc in a lake can be joined in the glued regions at its edge
without changing the arcs in the lakes. Joined in all regions at the edge, the pair is a component
by itself, and without it the lakes keep the other points in their order.

## Main definitions

* `PatternedComplex.Pattern.IsPairPoint`: the points of a pair.

## Main results

* `PatternedComplex.Pattern.band_arc_of_lake`: a band in glued regions keeps the arcs in lakes.
* `PatternedComplex.Pattern.glued_settled_or_exists`: where to join the pair next.
* `PatternedComplex.Pattern.val_oldPoint_not_pair`: the numbers of the other points without it.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles FlagMove

variable {C : PatternedComplex}

/-- The two lake darts of an edge of a lake dart. -/
theorem eq_or_eq_mate_of_edge {x e : Fin C.size} (hx : C.kind x = .lake) (he : C.kind e = .lake)
    (h : circleSetoid C.flip C.glue x e) : e = x ∨ e = C.boundaryMate x :=
  eq_or_eq_boundaryMate (ne_glued_of_lake hx) (ne_glued_of_lake he) h

namespace Pattern

variable {P : C.Pattern}

/-- **A band in glued regions keeps the arcs in the lakes.** -/
theorem band_arc_of_lake {a b : Point P.count} (h : P.IsBandable a b)
    (ha : C.kind a.1 = .glued) {z : Point P.count} (hz : C.kind z.1 = .lake) :
    (band h).arc z = P.arc z := by
  have hne : ∀ w : Point P.count, C.kind w.1 = .glued → z ≠ w := fun w hw e => by
    rw [e, hw] at hz
    cases hz
  have hb : C.kind b.1 = .glued := h.kind_eq.trans ha
  have hga : ∀ w : Point P.count, C.kind w.1 = .glued → C.kind (P.gluePoint w).1 = .glued :=
    fun w hw => by rw [fst_gluePoint, C.kind_glue, hw]
  have hra : ∀ w : Point P.count, C.kind w.1 = .glued →
      C.kind (repair P.arc a b w).1 = .glued := fun w hw => by
    rw [C.kind_eq_of_sameRegion
      ((h.facing.isChordSystem_repair P.isChordSystem).sameRegion w), hw]
  show FlagMove.band P.arc P.gluePoint a b z = P.arc z
  rw [FlagMove.band, repair_of_ne (repair_repair P.arc_arc) (hne _ (hga a ha))
      (hne _ (hra _ (hga a ha))) (hne _ (hga b hb)) (hne _ (hra _ (hga b hb))),
    repair_of_ne P.arc_arc (hne a ha) (hne _ ((P.kind_arc a).trans ha)) (hne b hb)
      (hne _ ((P.kind_arc b).trans hb))]

variable {x : Fin C.size} {j : Fin C.size → ℕ}

/-- The numbers of a pair at the two lake darts of its edge. -/
theorem pairNumber_mate (hj : IsPairFamily P.count x j) (hx : C.kind x = .lake) :
    j (C.boundaryMate x) + j x + 2 = P.count x := by
  obtain ⟨y, ⟨hy, hjy⟩, hye⟩ := exists_apply_eq_chainEnd C.flip_flip C.flip_ne C.glue_glue
    (glue_eq_self_iff.2 (ne_glued_of_lake hx))
    (P := fun y => circleSetoid C.flip C.glue x y ∧ j y = j x)
    ⟨Setoid.refl' _ _, rfl⟩ fun y ⟨hy, hjy⟩ hne => by
      have hf := hj.flip y hy
      have hg := hj.glue _ (edge_flip hy) ((C.glue_ne_iff _).1 hne)
      rw [P.count_flip] at hg
      exact ⟨edge_glue (edge_flip hy), by omega⟩
  have h := hj.flip y hy
  rw [show C.boundaryMate x = C.flip y from hye.symm]
  rw [← P.count_eq_of_edge hy] at h
  omega

/-- **Where to join a pair next**: it is joined in all glued regions at its edge, or it is joined
on one side of a glued dart there and not on the other. -/
theorem glued_settled_or_exists (hset : IsSettled P x j x) (hx : C.kind x = .lake) :
    ((∀ e, circleSetoid C.flip C.glue x e → C.kind e = .glued → IsSettled P x j e) ∧
        IsSettled P x j (C.flip (C.boundaryMate x))) ∨
      ∃ f, circleSetoid C.flip C.glue x f ∧ C.kind f = .glued ∧ ¬ IsSettled P x j f ∧
        IsSettled P x j (C.flip f) := by
  by_contra hno
  obtain ⟨hall, hnone⟩ := not_or.1 hno
  obtain ⟨hj, -, -⟩ := id hset
  have hedge : ∀ {e}, IsSettled P x j e → circleSetoid C.flip C.glue x e :=
    fun ⟨_, he, _⟩ => he
  have hflip : ∀ z, IsSettled P x j z → C.kind (C.flip z) = .glued →
      IsSettled P x j (C.flip z) := fun z hz hk => by
    by_contra hnz
    exact hnone ⟨C.flip z, edge_flip (hedge hz), hk, hnz, by rwa [C.flip_flip]⟩
  obtain ⟨y, hy, hye⟩ := exists_apply_eq_chainEnd C.flip_flip C.flip_ne C.glue_glue
    (glue_eq_self_iff.2 (ne_glued_of_lake hx)) (P := fun y => IsSettled P x j y) hset
    fun y hy hne => isSettled_glue hj (hflip y hy ((C.glue_ne_iff _).1 hne))
  change C.flip y = C.boundaryMate x at hye
  refine hall ⟨fun e he hk => ?_, by rwa [← hye, C.flip_flip]⟩
  let K : Fin C.size → Prop := fun z => IsSettled P x j z ∨ z = C.boundaryMate x
  have hKf : ∀ z, K z → K (C.flip z) := fun z hz => by
    rcases hz with hz | rfl
    · by_cases hzk : C.kind (C.flip z) = .glued
      · exact Or.inl (hflip z hz hzk)
      · rcases eq_or_eq_boundaryMate (ne_glued_of_lake hx) hzk (edge_flip (hedge hz)) with e | e
        · exact Or.inl (e ▸ hset)
        · exact Or.inr e
    · exact Or.inl (by rwa [← hye, C.flip_flip])
  have hKg : ∀ z, K z → K (C.glue z) := fun z hz => by
    rcases hz with hz | rfl
    · exact Or.inl (isSettled_glue hj hz)
    · exact Or.inr (C.glue_eq_self (kind_boundaryMate_ne (ne_glued_of_lake hx)))
  have hle : circleSetoid C.flip C.glue ≤ Setoid.ker K :=
    circleSetoid_le (fun z => propext ⟨hKf z, fun h => C.flip_flip z ▸ hKf _ h⟩)
      fun z => propext ⟨hKg z, fun h => C.glue_glue z ▸ hKg _ h⟩
  rcases cast (hle he) (Or.inl hset : K x) with h | rfl
  · exact h
  · exact absurd hk (kind_boundaryMate_ne (ne_glued_of_lake hx))

/-- The points of a pair round its edge. -/
def IsPairPoint (P : C.Pattern) (x : Fin C.size) (j : Fin C.size → ℕ) (z : Point P.count) : Prop :=
  circleSetoid C.flip C.glue x z.1 ∧ (z.2.1 = j z.1 ∨ z.2.1 = j z.1 + 1)

/-- The pair seen from the other ends of the edge is the pair. -/
theorem isPairPoint_flip (hj : IsPairFamily P.count x j) {z : Point P.count}
    (hz : P.IsPairPoint x j z) : P.IsPairPoint x j (P.flipPoint z) := by
  obtain ⟨he, hor⟩ := hz
  have := hj.flip z.1 he
  refine ⟨by rw [fst_flipPoint]; exact edge_flip he, ?_⟩
  rw [val_flipPoint, fst_flipPoint]
  omega

/-- The pair seen from the glued regions is the pair. -/
theorem isPairPoint_glue (hj : IsPairFamily P.count x j) {z : Point P.count}
    (hz : P.IsPairPoint x j z) : P.IsPairPoint x j (P.gluePoint z) := by
  by_cases hk : C.kind z.1 = .glued
  · obtain ⟨he, hor⟩ := hz
    have := hj.glue z.1 he hk
    refine ⟨by rw [fst_gluePoint]; exact edge_glue he, ?_⟩
    rw [P.val_gluePoint hk, fst_gluePoint]
    omega
  · rwa [P.gluePoint_eq_self hk]

/-- A pair settled everywhere is a union of components, and so is the rest. -/
theorem isPartition_isPairPoint (hj : IsPairFamily P.count x j)
    (hall : ∀ e, circleSetoid C.flip C.glue x e → IsSettled P x j e) :
    P.IsPartition (P.IsPairPoint x j) := by
  have hMa : ∀ z, P.IsPairPoint x j z → P.IsPairPoint x j (P.arc z) := fun z ⟨he, hor⟩ => by
    obtain ⟨_, he', e⟩ := hall z.1 he
    rcases hor with hz | hz
    · rw [show z = pairLow hj he' from Point.ext_val rfl hz, e]
      exact ⟨he', Or.inr rfl⟩
    · rw [show z = pairHigh hj he' from Point.ext_val rfl hz, ← e, P.arc_arc]
      exact ⟨he', Or.inl rfl⟩
  exact ⟨fun z => ⟨fun h => P.arc_arc z ▸ hMa _ h, hMa z⟩,
    fun z => ⟨fun h => P.flipPoint_flipPoint z ▸ isPairPoint_flip hj h, isPairPoint_flip hj⟩,
    fun z => ⟨fun h => P.gluePoint_gluePoint z ▸ isPairPoint_glue hj h, isPairPoint_glue hj⟩⟩

/-- Two copies of a point in the boundary are both in the pair or neither. -/
theorem isPairPoint_matePoint_iff (hj : IsPairFamily P.count x j) {z : Point P.count}
    (hz : C.kind z.1 = .lake) :
    P.IsPairPoint x j (P.matePoint z) ↔ P.IsPairPoint x j z := by
  have hle : circleSetoid P.flipPoint P.gluePoint ≤ Setoid.ker (P.IsPairPoint x j) :=
    circleSetoid_le
      (fun w => propext
        ⟨isPairPoint_flip hj, fun h => P.flipPoint_flipPoint w ▸ isPairPoint_flip hj h⟩)
      fun w => propext
        ⟨isPairPoint_glue hj, fun h => P.gluePoint_gluePoint w ▸ isPairPoint_glue hj h⟩
  have h := (P.circleSetoid_iff_matePoint (ne_glued_of_lake hz) (q := P.matePoint z)
    (by rw [P.fst_matePoint]; exact kind_boundaryMate_ne (ne_glued_of_lake hz))).2 (Or.inr rfl)
  exact iff_of_eq (hle h).symm

/-- The numbers of the points without a pair. -/
theorem partCount_not_pair (hj : IsPairFamily P.count x j) (e : Fin C.size) :
    partCount (fun z => ¬ P.IsPairPoint x j z) e +
      (open Classical in if circleSetoid C.flip C.glue x e then 2 else 0) = P.count e := by
  classical
  have h := count_eq_add (P := P) (keep := P.IsPairPoint x j) e
  have hc : partCount (P.IsPairPoint x j) e =
      if circleSetoid C.flip C.glue x e then 2 else 0 := by
    split_ifs with he
    · have : keptNumbers (P.IsPairPoint x j) e =
          ({⟨j e, Nat.lt_of_succ_lt (hj.lt e he)⟩, ⟨j e + 1, hj.lt e he⟩} :
            Finset (Fin (P.count e))) := by
        ext k
        simp [keptNumbers, IsPairPoint, he, Fin.ext_iff]
      rw [partCount, this, Finset.card_pair (by simp)]
    · have : keptNumbers (P.IsPairPoint x j) e = ∅ := by
        ext k
        simp [keptNumbers, IsPairPoint, he]
      rw [partCount, this, Finset.card_empty]
  rw [hc] at h
  omega

open Classical in
/-- **The old number of a point left after deleting a pair.** -/
theorem val_oldPoint_not_pair (hj : IsPairFamily P.count x j)
    (q : Point (partCount fun z => ¬ P.IsPairPoint x j z)) :
    (oldPoint (fun z => ¬ P.IsPairPoint x j z) q).2.1 =
      if circleSetoid C.flip C.glue x q.1 ∧ j q.1 ≤ q.2.1 then q.2.1 + 2 else q.2.1 := by
  obtain ⟨e, i⟩ := q
  have hc := partCount_not_pair hj e
  let g : Fin (partCount (fun z => ¬ P.IsPairPoint x j z) e) → Fin (P.count e) := fun k =>
    ⟨if circleSetoid C.flip C.glue x e ∧ j e ≤ k.1 then k.1 + 2 else k.1, by
      have := k.2
      by_cases he : circleSetoid C.flip C.glue x e
      · rw [if_pos he] at hc
        split_ifs <;> omega
      · rw [if_neg he] at hc
        rw [if_neg fun h => he h.1]
        omega⟩
  have hg : g = (keptNumbers (fun z => ¬ P.IsPairPoint x j z) e).orderEmbOfFin rfl := by
    refine Finset.orderEmbOfFin_unique _ (fun k => ?_) fun a b hab => ?_
    · have hk : g k ∈ Finset.univ.filter fun v : Fin (P.count e) =>
          ¬ P.IsPairPoint x j ⟨e, v⟩ := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => ?_⟩
        obtain ⟨he, hor⟩ := h
        simp only [g] at hor
        by_cases hle : j e ≤ k.1
        · rw [if_pos ⟨he, hle⟩] at hor
          omega
        · rw [if_neg fun h => hle h.2] at hor
          omega
      simpa [keptNumbers] using hk
    · have hab' : a.1 < b.1 := hab
      show (g a).1 < (g b).1
      simp only [g]
      split_ifs with h₁ h₂ h₂
      · omega
      · exact absurd ⟨h₁.1, by omega⟩ h₂
      all_goals omega
  exact (congrArg Fin.val (congrFun hg i)).symm

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
