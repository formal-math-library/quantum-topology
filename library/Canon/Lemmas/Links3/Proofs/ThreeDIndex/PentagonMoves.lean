import Canon.Lemmas.Links3.Proofs.ThreeDIndex.ConeFlips
import Canon.Published3.PointConfiguration.PentagonMove
import Canon.ThreeDIndex.Invariance.Proofs.Classification.PentagonData

/-!
# Pentagon moves of layouts

The proofs on the 3D index compare the flips of two layouts around a pentagon: on a 2-cell the
layout `L` makes two flips where `L'` makes three, and the other flips have the same vertices.  The
official pentagon move relates the two sequences of triangulations, of a configuration of points in
a plane.  The points are those where the rays of the sites meet a plane off the origin, on which a
linear form `h` is one.

## Main results

* `Published3.Links.PentagonMoves.isConvexPolygon_of_isPentagonStep`: the five points are the
  corners of a convex pentagon.
* `Published3.Links.PentagonMoves.exists_isPentagonStep_iff`: two layouts are related by a pentagon
  exactly when their sequences of triangulations are related by the official pentagon move.
-/

namespace Published3.Links.PentagonMoves

section Cone

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] {w : ι → V} {h : V →ₗ[ℝ] ℝ}

variable (w) in
/-- The segments between the rays of `w a`, `w c` and of `w b`, `w d` cross. -/
def Crosses (a c b d : ι) : Prop :=
  ∃ α β γ δ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧ α • w a + γ • w c = β • w b + δ • w d

/-- The first segment has no direction. -/
theorem Crosses.swap {a c b d : ι} (hx : Crosses w a c b d) : Crosses w c a b d :=
  let ⟨α, β, γ, δ, hα, hβ, hγ, hδ, e⟩ := hx
  ⟨γ, β, α, δ, hγ, hβ, hα, hδ, (add_comm _ _).trans e⟩

/-- The two segments can be exchanged. -/
theorem Crosses.symm {a c b d : ι} (hx : Crosses w a c b d) : Crosses w b d a c :=
  let ⟨α, β, γ, δ, hα, hβ, hγ, hδ, e⟩ := hx
  ⟨β, α, δ, γ, hβ, hα, hδ, hγ, e.symm⟩

/-- A corner of a quadrilateral is in the plane of the other three. -/
theorem Crosses.mem_affineSpan {a b c d : ι} (hx : Crosses w a c b d) (ha : 0 < h (w a))
    (hb : 0 < h (w b)) (hc : 0 < h (w c)) (hd : 0 < h (w d)) {s : Set V}
    (hs : ∀ i ∈ ({a, b, c} : Set ι), (h (w i))⁻¹ • w i ∈ s) :
    (h (w d))⁻¹ • w d ∈ affineSpan ℝ s := by
  obtain ⟨α, β, γ, δ, hα, hβ, hγ, hδ, e⟩ := hx
  have hm : ∀ i ∈ ({a, b, c} : Set ι), (h (w i))⁻¹ • w i ∈ affineSpan ℝ s := fun i hi =>
    subset_affineSpan ℝ s (hs i hi)
  have e' : α * h (w a) + γ * h (w c) = β * h (w b) + δ * h (w d) := by simpa using congrArg h e
  have h1 := (affineSpan ℝ s).smul_vsub_vadd_mem (γ * h (w c) / (δ * h (w d))) (hm c (by simp))
    (hm a (by simp)) ((affineSpan ℝ s).smul_vsub_vadd_mem (-(β * h (w b) / (δ * h (w d))))
      (hm b (by simp)) (hm a (by simp)) (hm a (by simp)))
  have hwd : w d = δ⁻¹ • (α • w a + γ • w c - β • w b) := by
    rw [e, add_sub_cancel_left, inv_smul_smul₀ hδ.ne']
  convert h1 using 1
  simp only [vsub_eq_sub, vadd_eq_add]
  generalize h (w d) = D at *
  rw [hwd]
  match_scalars
  · field_simp
    linarith
  · field_simp
  · field_simp

/-- Five rays meet the plane in the corners of a **convex pentagon** if the diagonals of each
quadrilateral of four consecutive corners cross. -/
theorem isConvexPolygon {v : Fin 5 → ι} (hpos : ∀ i, 0 < h (w (v i)))
    (hind : LinearIndependent ℝ ![w (v 0), w (v 1), w (v 2)])
    (hside : ∀ i, ∃ φ : V →ₗ[ℝ] ℝ, φ (w (v i)) = 0 ∧ φ (w (v (i + 1))) = 0 ∧
      0 < φ (w (v (i + 2))))
    (hcross : ∀ i, Crosses w (v i) (v (i + 2)) (v (i + 1)) (v (i + 3))) :
    IsConvexPolygon fun i => (h (w (v i)))⁻¹ • w (v i) := by
  refine ⟨?_, fun i => ?_⟩
  · have h3 : AffineIndependent ℝ ![(h (w (v 0)))⁻¹ • w (v 0), (h (w (v 1)))⁻¹ • w (v 1),
        (h (w (v 2)))⁻¹ • w (v 2)] := by
      convert (ConeFlip.affineIndependent_iff (v := ![w (v 0), w (v 1), w (v 2)]) (h := h)
        fun i => by fin_cases i <;> simp [hpos]).2 hind using 1
      ext i
      fin_cases i <;> rfl
    have hr : Set.range (fun i => (h (w (v i)))⁻¹ • w (v i)) =
        insert ((h (w (v 3)))⁻¹ • w (v 3)) (insert ((h (w (v 4)))⁻¹ • w (v 4))
          (Set.range ![(h (w (v 0)))⁻¹ • w (v 0), (h (w (v 1)))⁻¹ • w (v 1),
            (h (w (v 2)))⁻¹ • w (v 2)])) := by
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Fin.exists_fin_succ]
      simp [eq_comm]
      tauto
    have c3 : Crosses w (v 0) (v 2) (v 1) (v 3) := hcross 0
    have c4 : Crosses w (v 4) (v 1) (v 0) (v 2) := hcross 4
    rw [hr, vectorSpan_insert_eq_vectorSpan (c3.mem_affineSpan (hpos 0) (hpos 1) (hpos 2)
      (hpos 3) fun i hi => ?_), vectorSpan_insert_eq_vectorSpan
        (c4.swap.symm.mem_affineSpan (hpos 0) (hpos 1) (hpos 2) (hpos 4) fun i hi => ?_)]
    · exact h3.finrank_vectorSpan (by simp)
    · rcases hi with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    · rcases hi with rfl | rfl | rfl
      exacts [.inr ⟨0, rfl⟩, .inr ⟨1, rfl⟩, .inr ⟨2, rfl⟩]
  · obtain ⟨φ, h0, h1, h2⟩ := hside i
    have e : ∀ i : Fin 5, i + 3 + 2 = i ∧ i + 3 + 1 = i + 4 ∧ i + 3 + 3 = i + 1 := by decide
    have h3 : 0 < φ (w (v (i + 3))) := by
      obtain ⟨α, β, γ, δ, hα, hβ, hγ, hδ, e⟩ := hcross i
      have := congrArg φ e
      simp only [map_add, map_smul, h0, h1, smul_eq_mul, mul_zero, zero_add] at this
      exact pos_of_mul_pos_right (this ▸ mul_pos hγ h2) hδ.le
    have h4 : 0 < φ (w (v (i + 4))) := by
      obtain ⟨α, β, γ, δ, hα, hβ, hγ, hδ, e'⟩ := hcross (i + 3)
      rw [(e i).1, (e i).2.1, (e i).2.2] at e'
      have := congrArg φ e'
      simp only [map_add, map_smul, h0, h1, smul_eq_mul, mul_zero, add_zero] at this
      exact pos_of_mul_pos_right (this ▸ mul_pos hα h3) hβ.le
    have hf : ∀ j, 0 < φ (w (v j)) → 0 < φ ((h (w (v j)))⁻¹ • w (v j)) := fun j hj => by
      rw [map_smul]
      exact mul_pos (inv_pos.2 (hpos j)) hj
    refine ⟨φ.toAffineMap, by simp [h0], by simp [finRotate_apply, h1], fun j hj hj' => hf j ?_⟩
    rw [finRotate_apply] at hj'
    have hj5 : ∀ i j : Fin 5, j ≠ i → j ≠ i + 1 → j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by decide
    rcases hj5 i j hj hj' with rfl | rfl | rfl <;> assumption

end Cone

open SpineCalculus.Filling SpineCalculus.PolygonFlips Hyperbolic.SiteCells
open scoped Classical

variable {ι : Type*}

/-- The triangles of a triangulation as sets of labels. -/
def triSets (T : Finset (Finset ι)) : Set (Set ι) :=
  (↑) '' (T : Set (Finset ι))

/-- The triangles are determined by their sets of labels. -/
theorem triSets_injective : Function.Injective (triSets (ι := ι)) :=
  (Set.image_injective.2 Finset.coe_injective).comp Finset.coe_injective

/-- The triangles of two parts together. -/
theorem triSets_union (A B : Finset (Finset ι)) : triSets (A ∪ B) = triSets A ∪ triSets B := by
  rw [triSets, Finset.coe_union, Set.image_union]
  rfl

/-- Parts without common triangles. -/
theorem disjoint_triSets {A B : Finset (Finset ι)} :
    Disjoint (triSets A) (triSets B) ↔ Disjoint A B :=
  (Set.disjoint_image_iff Finset.coe_injective).trans Finset.disjoint_coe

/-- The triangles at a corner of a pentagon. -/
theorem triSets_fan (a b c d e : ι) :
    triSets (fan a b c d e) = {{a, b, c}, {a, c, d}, {a, d, e}} := by
  simp [triSets, fan, Set.image_insert_eq]

/-- The triangles at a corner of a pentagon in the official list of corners. -/
theorem pentagonFan_eq (v : Fin 5 → ι) (i : Fin 5) : PointConfiguration.pentagonFan v i =
    triSets (fan (v i) (v (i + 1)) (v (i + 2)) (v (i + 3)) (v (i + 4))) :=
  (triSets_fan _ _ _ _ _).symm

section Layout

variable {S : Sites ι} {L L' : Layout ι} {F : Finset ι}

/-- The diagonals of the quadrilateral of a flip cross. -/
theorem crosses (hL : IsLayout S L) (hF : IsTwoCell S F) {i : ℕ} {a b c d : ι}
    (hac : a ≠ c) (hbd : b ≠ d) (h : L.IsFlipAs F i a b c d) : Crosses S.site a c b d := by
  have hf := hL.isFlip F hF i h.lt
  obtain ⟨α, β, γ, hα, hβ, hγ, e⟩ := hf.ratio
  have hx : Crosses S.site (L.flip F i 0) (L.flip F i 2) (L.flip F i 1) (L.flip F i 3) :=
    ⟨α, β, γ, 1, hα, hβ, hγ, one_pos, by rw [e]; module⟩
  have ho (x : ι) := iff_of_eq (congrArg (fun A => ∀ t ∈ A, x ∈ t) h.old)
  have hw (x : ι) := iff_of_eq (congrArg (fun A => ∀ t ∈ A, x ∈ t) h.new)
  simp only [oldPair, newPair, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq] at ho hw
  have h1 := hf.injective.ne (show (1 : Fin 4) ≠ 3 by decide)
  have h2 := hf.injective.ne (show (0 : Fin 4) ≠ 2 by decide)
  have e1 : (a = L.flip F i 0 ∧ c = L.flip F i 2) ∨ (a = L.flip F i 2 ∧ c = L.flip F i 0) := by
    clear hx e
    grind [ho a, ho c]
  have e2 : (b = L.flip F i 1 ∧ d = L.flip F i 3) ∨ (b = L.flip F i 3 ∧ d = L.flip F i 1) := by
    clear hx e
    grind [hw b, hw d]
  rcases e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hx, hx.symm.swap.symm, hx.swap, hx.swap.symm.swap.symm]

/-- The triangulation after a flip, for given triangles before it. -/
theorem stage_succ (hL : IsLayout S L) (hF : IsTwoCell S F) {i : ℕ} {a b c d : ι}
    (h : L.IsFlipAs F i a b c d) {P P' Z : Finset (Finset ι)} (hP : L.stage F i = P ∪ Z)
    (hZ : Disjoint Z P) (ho : P \ P' = {{a, b, c}, {a, c, d}})
    (hn : P' \ P = {{a, b, d}, {b, c, d}}) : L.stage F (i + 1) = P' ∪ Z := by
  rw [(hL.isFlip F hF i h.lt).eq_union, h.old, h.new, ← ho, ← hn, hP]
  ext t
  have : t ∈ Z → t ∉ P := fun h => Finset.disjoint_left.1 hZ h
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

/-- The five triangulations around a pentagon. -/
theorem stages (hL : IsLayout S L) (hL' : IsLayout S L') (hF : IsTwoCell S F) {j : ℕ}
    {a b c d e : ι} {X : Finset (Finset ι)} (h : L.IsPentagonStep L' F j a b c d e X) :
    L.stage F (j + 1) = fan d e a b c ∪ X ∧ L.stage F (j + 2) = fan b c d e a ∪ X ∧
      L'.stage F (j + 1) = fan c d e a b ∪ X ∧ L'.stage F (j + 2) = fan e a b c d ∪ X := by
  obtain ⟨⟨o₁, n₁⟩, ⟨o₂, n₂⟩, ⟨o₃, n₃⟩, ⟨o₄, n₄⟩, -, -⟩ := fan_sdiff h.nodup
  have hX := h.disjoint
  simp only [Finset.disjoint_union_right] at hX
  obtain ⟨⟨⟨⟨hA, hB⟩, hC⟩, hD⟩, hE⟩ := hX
  have e₁ := stage_succ hL hF h.fst h.stage_eq hA o₁ n₁
  have e₃ := stage_succ hL' hF h.fst' ((h.stage_below j le_rfl).trans h.stage_eq) hA o₃ n₃
  exact ⟨e₁, stage_succ hL hF h.snd e₁ hB o₂ n₂, e₃, stage_succ hL' hF h.snd' e₃ hD o₄ n₄⟩

/-- The five points of a pentagon of flips are the corners of a convex pentagon. -/
theorem isConvexPolygon_of_isPentagonStep (hL : IsLayout S L) (hL' : IsLayout S L')
    (hF : IsTwoCell S F) {h : Space →ₗ[ℝ] ℝ} (hh : ∀ i ∈ F, 0 < h (S.site i)) {j : ℕ}
    {a b c d e : ι} {X : Finset (Finset ι)} (H : L.IsPentagonStep L' F j a b c d e X) :
    IsConvexPolygon ((fun i => (h (S.site i))⁻¹ • S.site i) ∘ ![a, b, c, d, e]) := by
  have hn := H.nodup
  obtain ⟨s₁, s₂, s₁', s₂'⟩ := stages hL hL' hF H
  have hlt := H.snd.lt
  have hlen := H.len_eq
  have hT : ∀ i, ∃ T, IsConeTriangulation S.site F T ∧ {![a, b, c, d, e] i,
      ![a, b, c, d, e] (i + 1), ![a, b, c, d, e] (i + 2)} ∈ T := by
    intro i
    fin_cases i
    · exact ⟨_, hL.isTriangulation F hF j (by omega), by simp [H.stage_eq, fan]⟩
    · exact ⟨_, hL.isTriangulation F hF (j + 2) (by omega), by simp [s₂, fan]⟩
    · exact ⟨_, hL'.isTriangulation F hF (j + 1) (by omega), by simp [s₁', fan]⟩
    · exact ⟨_, hL.isTriangulation F hF (j + 1) (by omega), by simp [s₁, fan]⟩
    · exact ⟨_, hL'.isTriangulation F hF (j + 2) (by omega), by simp [s₂', fan]⟩
  have hinj := injective_fivePoints hn
  refine isConvexPolygon (w := S.site) (v := ![a, b, c, d, e]) (fun i => hh _ ?_) ?_ (fun i => ?_)
    fun i => ?_
  · obtain ⟨T, hT, hi⟩ := hT i
    exact hT.subset _ hi (by simp)
  · obtain ⟨T, hT, hi⟩ := hT 0
    have h3 : (3 : ℕ) ≤ 5 := by decide
    convert (hT.indep _ hi).comp (fun i : Fin 3 => ⟨![a, b, c, d, e] (i.castLE h3), by
      fin_cases i <;> simp⟩) fun i k hik =>
        Fin.castLE_injective h3 (hinj (congrArg Subtype.val hik))
    ext1 i
    fin_cases i <;> rfl
  · obtain ⟨T, hT, hi⟩ := hT i
    obtain ⟨φ, h1, h0⟩ := hT.exists_form hi (t := {![a, b, c, d, e] i, ![a, b, c, d, e] (i + 1)})
      (b := ![a, b, c, d, e] (i + 2)) (by simp [Finset.insert_subset_iff]) (by simp)
      (by simp [hinj.eq_iff])
    exact ⟨φ, h0 _ (by simp), h0 _ (by simp), h1 ▸ one_pos⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨⟨-, hac, had, -⟩, ⟨-, hbd, hbe⟩, ⟨-, hce⟩, -⟩ := hn
    fin_cases i
    · exact crosses hL hF hac hbd H.fst
    · exact (crosses hL' hF hce (Ne.symm hbd) H.trd').symm.swap
    · exact (crosses hL' hF had hce H.fst').swap.symm
    · exact (crosses hL hF had hbe H.snd).swap.symm.swap.symm
    · exact (crosses hL' hF hac hbe H.snd').symm.swap

/-- The triangulations of a 2-cell in the order of the flips, cut at one of them. -/
theorem stageList_eq (L : Layout ι) (F : Finset ι) {j n : ℕ} (h : L.len F + 1 = j + n) :
    L.stageList F = (List.range j).map (L.stage F) ++
      (List.range n).map fun i => L.stage F (j + i) := by
  rw [Layout.stageList, h, List.range_add, List.map_append, List.map_map]
  rfl

/-- **Pentagon moves**: the triangulations of a 2-cell in two layouts differ by the two ways around
a pentagon exactly when the official pentagon move takes the longer sequence to the shorter one.
The points are those where the rays of the sites meet a plane. -/
theorem exists_isPentagonStep_iff (hL : IsLayout S L) (hL' : IsLayout S L') (hF : IsTwoCell S F)
    {h : Space →ₗ[ℝ] ℝ} (hh : ∀ i ∈ F, 0 < h (S.site i)) :
    (∃ j a b c d e X, L.IsPentagonStep L' F j a b c d e X) ↔
      PointConfiguration.IsPentagonMove (fun i => (h (S.site i))⁻¹ • S.site i)
        ((L'.stageList F).map triSets) ((L.stageList F).map triSets) := by
  constructor
  · rintro ⟨j, a, b, c, d, e, X, H⟩
    obtain ⟨s₁, s₂, s₁', s₂'⟩ := stages hL hL' hF H
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le H.snd.lt
    have hX := H.disjoint
    simp only [Finset.disjoint_union_right] at hX
    obtain ⟨⟨⟨⟨hA, hB⟩, hC⟩, hD⟩, hE⟩ := hX
    have key {T P : Finset (Finset ι)} (e : T = P ∪ X) : triSets T = triSets X ∪ triSets P := by
      rw [e, triSets_union, Set.union_comm]
    refine ⟨![a, b, c, d, e], triSets X, (List.range j).map (triSets ∘ L.stage F),
      (List.range k).map fun i => triSets (L.stage F (j + (i + 3))),
      isConvexPolygon_of_isPentagonStep hL hL' hF hh H, fun i => ?_, ?_, ?_⟩
    · rw [pentagonFan_eq, disjoint_triSets]
      fin_cases i
      exacts [hA, hC, hD, hB, hE]
    · have hl := H.len_eq
      simp only [pentagonFan_eq]
      rw [stageList_eq L' F (j := j) (n := k + 4) (by omega)]
      simp only [List.range_succ_eq_map, List.map_append, List.map_cons, List.map_map,
        List.append_assoc, List.cons_append, List.nil_append]
      congr 1
      · exact List.map_congr_left fun i hi =>
          congrArg triSets (H.stage_below i (List.mem_range.1 hi).le)
      · exact congrArg₂ _ (key ((H.stage_below j le_rfl).trans H.stage_eq)) (congrArg₂ _ (key s₁')
          (congrArg₂ _ (key s₂') (congrArg₂ _ (key ((H.stage_above (j + 2) le_rfl (by omega)).trans
            s₂)) (List.map_congr_left fun i hi => congrArg triSets (H.stage_above (j + (i + 3))
              (by omega) (by have := List.mem_range.1 hi; omega))))))
    · simp only [pentagonFan_eq]
      rw [stageList_eq L F (j := j) (n := k + 3) (by omega)]
      simp only [List.range_succ_eq_map, List.map_append, List.map_cons, List.map_map,
        List.append_assoc, List.cons_append, List.nil_append]
      congr 1
      · exact congrArg₂ _ (key H.stage_eq) (congrArg₂ _ (key s₁) (congrArg₂ _ (key s₂) rfl))
  · rintro ⟨v, X, l, r, hv, hX, e, e'⟩
    have hinj : Function.Injective v := fun i k hik => by_contra fun hne => by
      obtain ⟨m, hm, h1, h2⟩ := (by decide : ∀ i k : Fin 5, i ≠ k →
        ∃ m, (i = m ∨ i = m + 1) ∧ k ≠ m ∧ k ≠ m + 1) i k hne
      obtain ⟨f, f0, f1, f2⟩ := hv.exists_side m
      rw [finRotate_apply] at f1 f2
      have := f2 k h1 h2
      rw [Function.comp_apply, ← hik] at this
      rcases hm with rfl | rfl
      exacts [this.ne' f0, this.ne' f1]
    simp only [List.append_assoc, List.map_eq_append_iff, List.cons_append, List.nil_append,
      List.map_eq_cons_iff] at e e'
    obtain ⟨l, _, e, rfl, A, _, rfl, hA, D, _, rfl, hD, E, _, rfl, hE, C, r, rfl, hC, rfl⟩ := e
    obtain ⟨l', _, e', hl, A', _, rfl, hA', B, _, rfl, hB, C', r', rfl, hC', hr⟩ := e'
    obtain rfl := List.map_injective_iff.2 triSets_injective hl
    obtain rfl := List.map_injective_iff.2 triSets_injective hr
    obtain rfl := triSets_injective (hA'.trans hA.symm)
    obtain rfl := triSets_injective (hC'.trans hC.symm)
    obtain ⟨X, rfl⟩ : ∃ Y, triSets Y = X := by
      have hs : X ⊆ triSets A' := hA ▸ Set.subset_union_left
      obtain ⟨Y, hY, rfl⟩ := Set.subset_image_iff.1 hs
      exact ⟨(A'.finite_toSet.subset hY).toFinset, by simp [triSets]⟩
    simp only [pentagonFan_eq, disjoint_triSets] at hX
    have key {T : Finset (Finset ι)} {i : Fin 5}
        (h : triSets T = triSets X ∪ PointConfiguration.pentagonFan v i) :
        T = fan (v i) (v (i + 1)) (v (i + 2)) (v (i + 3)) (v (i + 4)) ∪ X := by
      rw [pentagonFan_eq, ← triSets_union, Finset.union_comm] at h
      exact triSets_injective h
    refine ⟨l'.length, hL.exists_isPentagonStep hL' hF ⟨v 0, v 1, v 2, v 3, v 4, X,
      by simp [hinj.eq_iff], ?_, key hA, key hB, key hC, key hD, key hE⟩ e' e⟩
    simp only [Finset.disjoint_union_right]
    exact ⟨⟨⟨⟨hX 0, hX 3⟩, hX 1⟩, hX 2⟩, hX 4⟩

end Layout

end Published3.Links.PentagonMoves
