/-
Replacement of patches, reversed edges and the Euler characteristics of links.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Replacement

/-!
# Links under replacement of patches

A replacement of patches creates or removes no reversed edge.  The deficit of a vertex, its number
of corners less twice its number of edge ends, changes by amounts that are counted at the corners
of the patch alone.
-/

open Equiv

namespace TetrahedralGluing

variable {σ : Type}

/-- The tail of a class is the class itself exactly at vertices. -/
theorem tail_eq_self_iff (K : TetrahedralGluing σ) (x : σ × Fin 4 × Fin 4) :
    K.tail (K.endPair x) = K.endPair x ↔ IsVertexPair x := by
  refine ⟨fun h => (K.isVertexPair_iff_of_eq h).1 rfl, fun h => ?_⟩
  obtain ⟨t, i, j⟩ := x
  obtain rfl : i = j := h
  rfl

/-- The tail of a tail is the tail. -/
@[simp]
theorem tail_tail (K : TetrahedralGluing σ) (e : K.EndPair) : K.tail (K.tail e) = K.tail e := by
  obtain ⟨x, rfl⟩ := K.exists_endPair e
  rfl

open Classical in
/-- The number of corners at a vertex less twice the number of edge ends there. -/
noncomputable def deficit [Fintype σ] (K : TetrahedralGluing σ) (v : K.EndPair) : ℤ :=
  haveI := Fintype.ofFinite K.EndPair
  (∑ c : σ × Fin 4, if K.endPair (c.1, c.2, c.2) = v then (1 : ℤ) else 0) -
    2 * ∑ e : K.EndPair, if K.tail e = v ∧ K.tail e ≠ e then (1 : ℤ) else 0

/-- A vertex is spherical exactly when its deficit is minus four. -/
theorem isSphericalVertex_iff_deficit [Fintype σ] (K : TetrahedralGluing σ) (v : K.EndPair) :
    K.IsSphericalVertex v ↔ K.deficit v = -4 := by
  classical
  rw [IsSphericalVertex, deficit]
  let := Fintype.ofFinite K.EndPair
  have he : ∀ e : K.EndPair, K.tail e = v ∧ e ≠ v ↔ K.tail e = v ∧ K.tail e ≠ e := fun e =>
    and_congr_right fun h => by rw [h]; exact ne_comm
  rw [Nat.subtype_card (Finset.univ.filter fun c : σ × Fin 4 => K.endPair (c.1, c.2, c.2) = v)
      (fun c => by simp),
    Nat.subtype_card (Finset.univ.filter fun e : K.EndPair => K.tail e = v ∧ K.tail e ≠ e)
      (fun e => by simp [he]), Finset.sum_boole, Finset.sum_boole]
  omega

namespace Patch.Replacement

variable {α α' B τ ι : Type} [DecidableEq α] {P : Patch α B} {Q : Patch α' B}
  (R : Replacement P Q ι) (C : Context τ B)

/-- Transfer commutes with tails. -/
theorem tail_transfer_inl (u : (P.assemble C).EndPair) :
    (Q.assemble C).tail (R.transfer C (.inl u)) = R.transfer C (.inl ((P.assemble C).tail u)) := by
  obtain ⟨⟨t | s, p⟩, rfl⟩ := (P.assemble C).exists_endPair u
  · rfl
  · exact ((R.fwd_tail (s, p)).innerPair_eq C).symm

/-- Transfer commutes with reversal. -/
theorem reverse_transfer_inl (u : (P.assemble C).EndPair) :
    (Q.assemble C).reverse (R.transfer C (.inl u)) =
      R.transfer C (.inl ((P.assemble C).reverse u)) := by
  obtain ⟨⟨t | s, p⟩, rfl⟩ := (P.assemble C).exists_endPair u
  · rfl
  · exact ((R.fwd_reverse (s, p)).innerPair_eq C).symm

/-- Old classes become classes of the same kind. -/
theorem transfer_inl_isVertex (u : (P.assemble C).EndPair) :
    (Q.assemble C).tail (R.transfer C (.inl u)) = R.transfer C (.inl u) ↔
      (P.assemble C).tail u = u := by
  obtain ⟨⟨t | s, p⟩, rfl⟩ := (P.assemble C).exists_endPair u
  · exact ((Q.assemble C).tail_eq_self_iff (.inl t, p)).trans
      ((P.assemble C).tail_eq_self_iff (.inl t, p)).symm
  · exact ((Q.assemble C).tail_eq_self_iff (.inr _, _)).trans
      ((R.fwd_kind (s, p)).trans ((P.assemble C).tail_eq_self_iff (.inr s, p)).symm)

/-- New classes are vertices or edges as their representatives are. -/
theorem transfer_inr_isVertex (k : ι) :
    (Q.assemble C).tail (R.transfer C (.inr k)) = R.transfer C (.inr k) ↔
      IsVertexPair (R.extra k) :=
  (Q.assemble C).tail_eq_self_iff (.inr _, _)

/-- Edges with one image are one edge. -/
theorem eq_of_transfer_eq {u v : (P.assemble C).EndPair ⊕ ι}
    (h : R.transfer C u = R.transfer C v)
    (hu : (Q.assemble C).tail (R.transfer C u) ≠ R.transfer C u) : u = v := by
  suffices key : ∀ {u v}, Relation.EqvGen (R.Merged C) u v → u = v ∨
      (Q.assemble C).tail (R.transfer C u) = R.transfer C u ∧
        (Q.assemble C).tail (R.transfer C v) = R.transfer C v from
    (key (R.eqvGen_of_transfer_eq C h)).resolve_right fun h' => hu h'.1
  intro u v hg
  induction hg with
  | rel u v h =>
    obtain ⟨m, -, rfl, rfl⟩ := h
    exact .inr ⟨(R.transfer_inl_isVertex C _).2 rfl, (R.transfer_inl_isVertex C _).2 rfl⟩
  | refl u => exact .inl rfl
  | symm u v _ ih => exact ih.imp Eq.symm And.symm
  | trans u v w _ _ ih ih' =>
    rcases ih with rfl | ih
    · exact ih'
    rcases ih' with rfl | ih'
    · exact .inr ih
    · exact .inr ⟨ih.1, ih'.2⟩

include R in
/-- Reversed edges are neither created nor removed. -/
theorem hasNoReversedEdge_iff :
    (Q.assemble C).HasNoReversedEdge ↔ (P.assemble C).HasNoReversedEdge := by
  constructor
  · intro hQ t i j hij h
    have hu : (P.assemble C).tail ((P.assemble C).endPair (t, i, j)) ≠
        (P.assemble C).endPair (t, i, j) := fun he =>
      hij (((P.assemble C).tail_eq_self_iff _).1 he)
    obtain ⟨⟨s, a, b⟩, hs⟩ :=
      (Q.assemble C).exists_endPair (R.transfer C (.inl ((P.assemble C).endPair (t, i, j))))
    refine hQ s a b (fun hab => hu ((R.transfer_inl_isVertex C _).1 ?_)) ?_
    · rw [← hs, (Q.assemble C).tail_eq_self_iff]
      exact hab
    · rw [← (Q.assemble C).reverse_endPair (s, a, b), hs, R.reverse_transfer_inl,
        (P.assemble C).reverse_endPair, ← h]
  · intro hP s a b hab h
    obtain ⟨u, hu⟩ := R.transfer_surjective C ((Q.assemble C).endPair (s, a, b))
    have hedge : (Q.assemble C).tail (R.transfer C u) ≠ R.transfer C u := by
      rw [hu]
      exact fun he => hab (((Q.assemble C).tail_eq_self_iff _).1 he)
    have hrev : (Q.assemble C).reverse (R.transfer C u) = R.transfer C u := by
      rw [hu]
      exact h.symm
    rcases u with u | k
    · rw [R.reverse_transfer_inl] at hrev
      obtain ⟨⟨t, i, j⟩, rfl⟩ := (P.assemble C).exists_endPair u
      have := R.eq_of_transfer_eq C hrev.symm hedge
      exact hP t i j (fun hij => hedge ((R.transfer_inl_isVertex C _).2
        (((P.assemble C).tail_eq_self_iff _).2 hij))) (Sum.inl_injective this)
    · rcases R.extra_reverse k with hk | ⟨l, hl, hlk⟩
      · exact hedge ((R.transfer_inr_isVertex C k).2 hk)
      · have : R.transfer C (.inr l) = R.transfer C (.inr k) :=
          (hlk.innerPair_eq C).symm.trans hrev
        exact hl (Sum.inr_injective (R.eq_of_transfer_eq C this (this ▸ hedge)))

/-- New classes are not merged with old ones. -/
theorem transfer_inr_ne_inl (k : ι) (u : (P.assemble C).EndPair) :
    R.transfer C (.inr k) ≠ R.transfer C (.inl u) := by
  have key : ∀ {x y}, Relation.EqvGen (R.Merged C) x y → x.isLeft = y.isLeft := by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨m, -, rfl, rfl⟩ := h
      rfl
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  exact fun h => Bool.false_ne_true (key (R.eqvGen_of_transfer_eq C h))

/-- Labels of the corners and of the new edge ends by old corners, for counting at the old
vertices; `none` stands for a new vertex, or for a new class that is no edge. -/
structure Tally where
  /-- An old corner at the vertex of a new one. -/
  label : α' × Fin 4 → Option (α × Fin 4)
  /-- A chosen old corner at the vertex of an old one. -/
  rep : α × Fin 4 → α × Fin 4
  /-- An old corner at the tail of a new edge. -/
  tailLabel : ι → Option (α × Fin 4)
  /-- The label is at the vertex. -/
  label_near : ∀ d, ∀ r ∈ label d, Q.InnerNear R.depth (R.fwd (r.1, r.2, r.2)) (d.1, d.2, d.2)
  /-- A corner without label is at a new vertex. -/
  label_none : ∀ d, label d = none → ∃ l, Q.InnerNear R.depth (R.extra l) (d.1, d.2, d.2)
  /-- The chosen corner is at the vertex. -/
  rep_near : ∀ c, P.InnerNear R.depth (c.1, c.2, c.2) ((rep c).1, (rep c).2, (rep c).2)
  /-- The tail label is at the tail. -/
  tail_near : ∀ k, ∀ r ∈ tailLabel k, ¬IsVertexPair (R.extra k) ∧ Q.InnerNear R.depth
    (R.fwd (r.1, r.2, r.2)) ((R.extra k).1, (R.extra k).2.1, (R.extra k).2.1)
  /-- A new edge without label starts at a new vertex. -/
  tail_none : ∀ k, tailLabel k = none → IsVertexPair (R.extra k) ∨
    ∃ l, Q.InnerNear R.depth (R.extra l) ((R.extra k).1, (R.extra k).2.1, (R.extra k).2.1)

variable {R}

/-- The change of deficit counted at an old corner. -/
def Tally.surplus [Fintype α] [Fintype α'] [Fintype ι] (T : Tally R) (r : α × Fin 4) : ℤ :=
  (∑ d, if T.label d = some r then 1 else 0) - (∑ c, if T.rep c = r then 1 else 0) -
    2 * ∑ k, if T.tailLabel k = some r then 1 else 0

open Classical in
/-- The deficit after a replacement is the sum of those of the vertices that it makes one, and
of the surpluses at their corners in the patch. -/
theorem Tally.deficit_eq [Fintype α] [Fintype α'] [Fintype ι] [Fintype τ]
    [Fintype (P.assemble C).EndPair] (T : Tally R) (u : (P.assemble C).EndPair)
    (w : (Q.assemble C).EndPair) (hu : R.oldClass C u = w) :
    (Q.assemble C).deficit w =
      (∑ v, if (P.assemble C).tail v = v ∧ R.oldClass C v = w then
        (P.assemble C).deficit v else 0) +
      ∑ r, if R.oldClass C (P.innerPair C (r.1, r.2, r.2)) = w then T.surplus r else 0 := by
  let := Fintype.ofFinite (Q.assemble C).EndPair
  let g : α × Fin 4 → (Q.assemble C).EndPair := fun r =>
    R.oldClass C (P.innerPair C (r.1, r.2, r.2))
  have sumFibre : ∀ {β : Type} [Fintype β] (f : β → Option (α × Fin 4)),
      (∑ b, if ∃ r, f b = some r ∧ g r = w then (1 : ℤ) else 0) =
        ∑ r, if g r = w then ∑ b, if f b = some r then 1 else 0 else 0 := by
    intro β _ f
    simp only [Finset.ite_sum_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases hb : f b with _ | r₀
    · simp
    · rw [Finset.sum_eq_single r₀ (fun r _ hr => by simp [hr.symm]) (by simp)]
      simp
  have hnew : ∀ l, R.transfer C (.inr l) ≠ w := fun l h =>
    R.transfer_inr_ne_inl C l u (h.trans hu.symm)
  have hlabel : ∀ d : α' × Fin 4,
      (∃ r, T.label d = some r ∧ g r = w) ↔ Q.innerPair C (d.1, d.2, d.2) = w := fun d => by
    rcases hd : T.label d with _ | r
    · obtain ⟨l, hl⟩ := T.label_none d hd
      simp only [false_iff, reduceCtorEq, false_and, exists_false]
      exact fun h => hnew l ((hl.innerPair_eq C).trans h)
    · have := (T.label_near d r hd).innerPair_eq C
      simp only [Option.some.injEq, exists_eq_left']
      exact ⟨fun h => this.symm.trans h, fun h => this.trans h⟩
  have hrep : ∀ c : α × Fin 4, g (T.rep c) = R.oldClass C (P.innerPair C (c.1, c.2, c.2)) :=
    fun c => congrArg (R.oldClass C) ((T.rep_near c).innerPair_eq C).symm
  have htail : ∀ k, (∃ r, T.tailLabel k = some r ∧ g r = w) ↔
      (Q.assemble C).tail (R.transfer C (.inr k)) = w ∧
        (Q.assemble C).tail (R.transfer C (.inr k)) ≠ R.transfer C (.inr k) := fun k => by
    rw [ne_eq, R.transfer_inr_isVertex C k]
    rcases hk : T.tailLabel k with _ | r
    · simp only [false_iff, reduceCtorEq, false_and, exists_false, not_and, not_not]
      intro h
      rcases T.tail_none k hk with h' | ⟨l, hl⟩
      · exact h'
      · exact absurd ((hl.innerPair_eq C).trans h) (hnew l)
    · obtain ⟨h1, h2⟩ := T.tail_near k r hk
      have := h2.innerPair_eq C
      simp only [Option.some.injEq, exists_eq_left', h1, not_false_eq_true, and_true]
      exact ⟨fun h => this.symm.trans h, fun h => this.trans h⟩
  have repFibre : (∑ c : α × Fin 4, if g (T.rep c) = w then (1 : ℤ) else 0) =
      ∑ r, if g r = w then ∑ c, if T.rep c = r then 1 else 0 else 0 := by
    simpa using sumFibre fun c => some (T.rep c)
  have corners : ((∑ c : (τ ⊕ α') × Fin 4,
        if (Q.assemble C).endPair (c.1, c.2, c.2) = w then (1 : ℤ) else 0) =
      (∑ v, if (P.assemble C).tail v = v ∧ R.oldClass C v = w then
        ∑ c : (τ ⊕ α) × Fin 4,
          if (P.assemble C).endPair (c.1, c.2, c.2) = v then (1 : ℤ) else 0 else 0) +
        ((∑ r, if g r = w then (∑ d, if T.label d = some r then (1 : ℤ) else 0) else 0) -
          ∑ r, if g r = w then (∑ c, if T.rep c = r then (1 : ℤ) else 0) else 0)) := by
    rw [← sumFibre, ← repFibre]
    have hswap : (∑ v, if (P.assemble C).tail v = v ∧ R.oldClass C v = w then
        ∑ c : (τ ⊕ α) × Fin 4,
          if (P.assemble C).endPair (c.1, c.2, c.2) = v then (1 : ℤ) else 0 else 0) =
        ∑ c : (τ ⊕ α) × Fin 4,
          if R.oldClass C ((P.assemble C).endPair (c.1, c.2, c.2)) = w then (1 : ℤ) else 0 := by
      simp only [Finset.ite_sum_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single ((P.assemble C).endPair (c.1, c.2, c.2))
        (fun v _ hv => by simp [hv.symm]) (by simp)]
      simp
    rw [hswap]
    simp only [hlabel, hrep, Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp only [oldClass, fwdClass, endPair, innerPair]
    ring_nf
    rfl
  have edges : ((∑ e : (Q.assemble C).EndPair,
        if (Q.assemble C).tail e = w ∧ (Q.assemble C).tail e ≠ e then (1 : ℤ) else 0) =
      (∑ v, if (P.assemble C).tail v = v ∧ R.oldClass C v = w then
        ∑ e : (P.assemble C).EndPair,
          if (P.assemble C).tail e = v ∧ (P.assemble C).tail e ≠ e then (1 : ℤ) else 0 else 0) +
        ∑ r, if g r = w then (∑ k, if T.tailLabel k = some r then (1 : ℤ) else 0) else 0) := by
    rw [← sumFibre]
    have hswap : (∑ v, if (P.assemble C).tail v = v ∧ R.oldClass C v = w then
        ∑ e : (P.assemble C).EndPair,
          if (P.assemble C).tail e = v ∧ (P.assemble C).tail e ≠ e then (1 : ℤ) else 0 else 0) =
        ∑ e : (P.assemble C).EndPair,
          if R.oldClass C ((P.assemble C).tail e) = w ∧ (P.assemble C).tail e ≠ e
            then (1 : ℤ) else 0 := by
      simp only [Finset.ite_sum_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_eq_single ((P.assemble C).tail e) (fun v _ hv => by simp [hv.symm]) (by simp)]
      split_ifs <;> simp_all
    rw [hswap]
    simp only [htail]
    refine Eq.trans ?_ (Fintype.sum_sum_type (fun u : (P.assemble C).EndPair ⊕ ι =>
      Sum.elim (fun e => if R.oldClass C ((P.assemble C).tail e) = w ∧ (P.assemble C).tail e ≠ e
          then (1 : ℤ) else 0)
        (fun k => if (Q.assemble C).tail (R.transfer C (.inr k)) = w ∧
          (Q.assemble C).tail (R.transfer C (.inr k)) ≠ R.transfer C (.inr k) then (1 : ℤ) else 0)
        u))
    have hsum : ∀ u : (P.assemble C).EndPair ⊕ ι,
        Sum.elim (fun e => if R.oldClass C ((P.assemble C).tail e) = w ∧
              (P.assemble C).tail e ≠ e then (1 : ℤ) else 0)
          (fun k => if (Q.assemble C).tail (R.transfer C (.inr k)) = w ∧
            (Q.assemble C).tail (R.transfer C (.inr k)) ≠ R.transfer C (.inr k) then (1 : ℤ) else 0)
          u =
        if (Q.assemble C).tail (R.transfer C u) = w ∧
          (Q.assemble C).tail (R.transfer C u) ≠ R.transfer C u then 1 else 0 := by
      rintro (e | k)
      · simp only [Sum.elim_inl, R.tail_transfer_inl C e, ← R.transfer_inl_isVertex C e,
          ne_eq]
        rfl
      · rfl
    simp only [hsum, Finset.sum_boole, Nat.cast_inj]
    refine (Finset.card_bij (fun u _ => R.transfer C u) (fun u hu => by simpa using hu)
      (fun u hu v _ h => R.eq_of_transfer_eq C h (by simpa using (Finset.mem_filter.1 hu).2.2))
      fun e he => ?_).symm
    obtain ⟨u, rfl⟩ := R.transfer_surjective C e
    exact ⟨u, by simpa using he, rfl⟩
  have hd : ∀ v, (P.assemble C).deficit v =
      (∑ c : (τ ⊕ α) × Fin 4,
          if (P.assemble C).endPair (c.1, c.2, c.2) = v then (1 : ℤ) else 0) -
        2 * ∑ e : (P.assemble C).EndPair,
          if (P.assemble C).tail e = v ∧ (P.assemble C).tail e ≠ e then (1 : ℤ) else 0 := fun v => by
    simp only [deficit]
    congr!
  have hs : ∀ r, (if g r = w then T.surplus r else 0) =
      ((if g r = w then (∑ d, if T.label d = some r then (1 : ℤ) else 0) else 0) -
        (if g r = w then (∑ c, if T.rep c = r then (1 : ℤ) else 0) else 0)) -
        2 * (if g r = w then (∑ k, if T.tailLabel k = some r then (1 : ℤ) else 0) else 0) :=
    fun r => by
    split_ifs
    · simp [Tally.surplus]
    · simp
  have hv : ∀ v, (if (P.assemble C).tail v = v ∧ R.oldClass C v = w then
      (P.assemble C).deficit v else 0) =
      (if (P.assemble C).tail v = v ∧ R.oldClass C v = w then ∑ c : (τ ⊕ α) × Fin 4,
          (if (P.assemble C).endPair (c.1, c.2, c.2) = v then (1 : ℤ) else 0) else 0) -
      2 * (if (P.assemble C).tail v = v ∧ R.oldClass C v = w then ∑ e : (P.assemble C).EndPair,
          (if (P.assemble C).tail e = v ∧ (P.assemble C).tail e ≠ e then (1 : ℤ) else 0) else 0) :=
    fun v => by split_ifs <;> simp [hd]
  rw [Finset.sum_congr rfl fun v _ => hv v, Finset.sum_congr rfl fun r _ => hs r]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, deficit]
  rw [corners, edges]
  ring

section Unmerged

variable (R) (hR : R.merged = [])

include hR in
/-- Without merging, classes with one image are one class. -/
theorem transfer_injective : Function.Injective (R.transfer C) := by
  have key : ∀ {u v}, Relation.EqvGen (R.Merged C) u v → u = v := by
    intro u v h
    induction h with
    | rel u v h =>
      obtain ⟨m, hm, -⟩ := h
      simp [hR] at hm
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'
  exact fun u v h => key (R.eqvGen_of_transfer_eq C h)

include hR in
/-- Without merging, an old class keeps apart from the others. -/
theorem oldClass_injective : Function.Injective (R.oldClass C) := fun _ _ h =>
  Sum.inl_injective (R.transfer_injective C hR h)

/-- A vertex comes from an old one when it is not new. -/
theorem exists_oldClass_eq (hnew : ∀ k, ¬IsVertexPair (R.extra k)) (w : (Q.assemble C).EndPair)
    (hw : (Q.assemble C).tail w = w) :
    ∃ v, (P.assemble C).tail v = v ∧ R.oldClass C v = w := by
  obtain ⟨u | k, rfl⟩ := R.transfer_surjective C w
  · exact ⟨u, (R.transfer_inl_isVertex C u).1 hw, rfl⟩
  · exact absurd ((R.transfer_inr_isVertex C k).1 hw) (hnew k)

variable {R}

include hR in
/-- Without merging and surpluses the deficits stay. -/
theorem Tally.deficit_oldClass [Fintype α] [Fintype α'] [Fintype ι] [Fintype τ]
    (T : Tally R) (hT : ∀ r, T.surplus r = 0) (v : (P.assemble C).EndPair)
    (hv : (P.assemble C).tail v = v) :
    (Q.assemble C).deficit (R.oldClass C v) = (P.assemble C).deficit v := by
  classical
  let := Fintype.ofFinite (P.assemble C).EndPair
  rw [T.deficit_eq C v _ rfl, Finset.sum_eq_single v
    (fun u _ hu => if_neg fun h => hu (R.oldClass_injective C hR h.2)) (by simp)]
  simp [hv, hT]

end Unmerged

end Patch.Replacement

end TetrahedralGluing
