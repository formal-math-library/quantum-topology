import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CrossingMove
import Mathlib.Topology.Order.IntermediateValue

/-!
# Crossings at the edge of a side

A crossing is adapted to the edge of the side `0 ≤ h` when its common part is in the side, the
points of it on the edge are clopen in it and in the tube at such a point the edge is one of the
two diagonals, the side being one of the half planes it bounds. An isotopy that keeps the edge in
place keeps the side, so it restricts to an isotopy of the side relative to the edge.

## Main definitions

* `Canon.Crossing.IsEdgeAdapted`

## Main results

* `Canon.Crossing.IsEdgeAdapted.flipLeft`, `Canon.Crossing.IsEdgeAdapted.swap`
* `Canon.IsIsotopicToIdRel.exists_subtype`
* `Canon.HasPlaneCharts.of_isOpenEmbedding`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Canon

variable {X : Type*} [TopologicalSpace X] {S T O : Set X}

/-- An open piece of a space with plane charts has plane charts. -/
theorem HasPlaneCharts.of_isOpenEmbedding {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (hY : HasPlaneCharts Y) {i : Z → Y} (hi : IsOpenEmbedding i) : HasPlaneCharts Z := fun z => by
  have : Nonempty Z := ⟨z⟩
  obtain ⟨e, he⟩ := hY (i z)
  exact ⟨hi.toOpenPartialHomeomorph.trans e, trivial, he⟩

/-- The common part of the crossing is in the side `0 ≤ h`, its points on the edge are clopen in it,
and at these the tube sees the edge as a diagonal with the side on one side of it. -/
structure Crossing.IsEdgeAdapted (C : Crossing S T O) (h : X → ℝ) : Prop where
  /-- The common part is in the side. -/
  nonneg : ∀ p : (S ∩ T ∩ O : Set X), 0 ≤ h p
  /-- The points of the common part on the edge are clopen in it. -/
  isClopen_edge : IsClopen {p : (S ∩ T ∩ O : Set X) | h p = 0}
  /-- In the tube at an edge point the edge is a diagonal. -/
  exists_signs : ∀ p : (S ∩ T ∩ O : Set X), h p = 0 → ∃ sl sr : ℝ, (sl = 1 ∨ sl = -1) ∧
    (sr = 1 ∨ sr = -1) ∧ ∀ a b, (0 ≤ h (C.tube (p, a, b)) ↔ 0 ≤ sl * a + sr * b) ∧
      (h (C.tube (p, a, b)) = 0 ↔ sl * a + sr * b = 0)

/-- An adapted crossing with the band of the first set turned over is adapted. -/
theorem Crossing.IsEdgeAdapted.flipLeft {C : Crossing S T O} {h : X → ℝ}
    (hC : C.IsEdgeAdapted h) : C.flipLeft.IsEdgeAdapted h := by
  refine ⟨hC.nonneg, hC.isClopen_edge, fun p h0 => ?_⟩
  obtain ⟨sl, sr, hsl, hsr, hst⟩ := hC.exists_signs p h0
  refine ⟨-sl, sr, hsl.symm.imp (by rintro rfl; simp) (by rintro rfl; simp), hsr, fun a b => ?_⟩
  have h1 := hst (negIoo a) b
  rw [coe_negIoo, ← neg_mul_comm] at h1
  exact h1

/-- An adapted crossing read with the two sets exchanged is adapted. -/
theorem Crossing.IsEdgeAdapted.swap {C : Crossing S T O} {h : X → ℝ}
    (hC : C.IsEdgeAdapted h) : C.swap.IsEdgeAdapted h := by
  refine ⟨fun p => hC.nonneg ⟨p, p.2.1.symm, p.2.2⟩,
    hC.isClopen_edge.preimage (continuous_subtype_val.subtype_mk fun p =>
      (⟨p.2.1.symm, p.2.2⟩ : (p : X) ∈ S ∩ T ∩ O)), fun p h0 => ?_⟩
  obtain ⟨sl, sr, hsl, hsr, hst⟩ := hC.exists_signs ⟨p, p.2.1.symm, p.2.2⟩ h0
  refine ⟨sr, sl, hsr, hsl, fun a b => ?_⟩
  rw [add_comm]
  exact hst b a

/-- An adapted crossing shrunk is adapted. -/
theorem Crossing.IsShrunk.isEdgeAdapted {S' T' O' : Set X} {C : Crossing S T O}
    {C' : Crossing S' T' O'} (hs : C'.IsShrunk C) {h : X → ℝ} (hC : C.IsEdgeAdapted h) :
    C'.IsEdgeAdapted h := by
  obtain ⟨η, hη, hη1, hp⟩ := hs
  refine ⟨fun p => hC.nonneg ⟨p, (hp p).1⟩, ?_, fun p h0 => ?_⟩
  · exact hC.isClopen_edge.preimage (continuous_subtype_val.subtype_mk fun p => (hp p).1)
  · obtain ⟨hp', e⟩ := hp p
    obtain ⟨sl, sr, hsl, hsr, hst⟩ := hC.exists_signs ⟨p, hp'⟩ h0
    refine ⟨sl, sr, hsl, hsr, fun a b => ?_⟩
    obtain ⟨h1, h2⟩ := hst (shrinkIoo hη hη1 a) (shrinkIoo hη hη1 b)
    simp only [coe_shrinkIoo] at h1 h2
    have e1 : sl * (η * a) + sr * (η * b) = η * (sl * a + sr * b) := by ring
    rw [e, h1, h2, e1, mul_eq_zero, or_iff_right hη.ne']
    exact ⟨mul_nonneg_iff_of_pos_left hη, Iff.rfl⟩

/-- The stages of an isotopy that keeps the zeros of `h` in place keep its signs. -/
private theorem stage_nonneg_iff {F : I × X ≃ₜ I × X} (hF : ∀ p, (F p).1 = p.1)
    (hF0 : ∀ x, F (0, x) = (0, x)) {A : Set X} (hFA : ∀ s, ∀ x ∈ A, F (s, x) = (s, x))
    {h : X → ℝ} (hh : Continuous h) (hA : {x | h x = 0} ⊆ A) (s : I) (x : X) :
    0 ≤ h (F (s, x)).2 ↔ 0 ≤ h x := by
  set g : I → ℝ := fun u => h (F (u, x)).2
  have hg : Continuous g := by fun_prop
  have hg0 : g 0 = h x := by simp [g, hF0]
  by_cases h0 : h x = 0
  · rw [hFA s x (hA h0)]
  have hne : ∀ u : I, g u ≠ 0 := fun u hu => by
    have e : F (u, (F (u, x)).2) = F (u, x) :=
      (hFA u _ (hA hu)).trans (Prod.ext (hF (u, x)).symm rfl)
    have e' : (F (u, x)).2 = x := congrArg Prod.snd (F.injective e)
    exact h0 ((congrArg h e').symm.trans hu)
  show 0 ≤ g s ↔ 0 ≤ h x
  rw [← hg0]
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩ <;> by_contra hc <;> push Not at hc
  · obtain ⟨u, hu⟩ := intermediate_value_univ 0 s hg ⟨hc.le, h1⟩
    exact hne u hu
  · obtain ⟨u, hu⟩ := intermediate_value_univ s 0 hg ⟨hc.le, h1⟩
    exact hne u hu

/-- An isotopy relative to a set that contains all zeros of `h` keeps the signs of `h`. -/
theorem IsIsotopicToIdRel.nonneg_iff {A : Set X} {ψ : X ≃ₜ X} (hψ : IsIsotopicToIdRel A ψ)
    {h : X → ℝ} (hh : Continuous h) (hA : {x | h x = 0} ⊆ A) (x : X) : 0 ≤ h (ψ x) ↔ 0 ≤ h x := by
  obtain ⟨F, hF, hF0, hF1, hFA⟩ := hψ
  simpa [hF1] using stage_nonneg_iff hF hF0 hFA hh hA 1 x

/-- An isotopy relative to the edge restricts to an isotopy of the side relative to the edge. -/
theorem IsIsotopicToIdRel.exists_subtype {A : Set X} {ψ : X ≃ₜ X} (hψ : IsIsotopicToIdRel A ψ)
    {h : X → ℝ} (hh : Continuous h) (hA : {x | h x = 0} ⊆ A) :
    ∃ φ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}, IsIsotopicToIdRel (Subtype.val ⁻¹' A) φ ∧
      ∀ x, (φ x : X) = ψ x := by
  obtain ⟨F, hF, hF0, hF1, hFA⟩ := id hψ
  have key : ∀ p : I × X, 0 ≤ h (F p).2 ↔ 0 ≤ h p.2 := fun p =>
    stage_nonneg_iff hF hF0 hFA hh hA p.1 p.2
  let φ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x} := ψ.subtype fun x => by
    rw [← show (F (1, x)).2 = ψ x by rw [hF1]]
    exact (key (1, x)).symm
  let e : I × {x // 0 ≤ h x} ≃ₜ {p : I × X // 0 ≤ h p.2} :=
    { toFun := fun p => ⟨(p.1, p.2), p.2.2⟩
      invFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
      left_inv := fun p => rfl
      right_inv := fun p => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let G := (e.trans (F.subtype fun p => (key p).symm)).trans e.symm
  exact ⟨φ, ⟨G, fun p => hF _, fun x => Prod.ext (congrArg Prod.fst (hF0 x.1) :)
      (Subtype.ext (congrArg Prod.snd (hF0 x.1) :)),
    fun x => Prod.ext (congrArg Prod.fst (hF1 x.1) :) (Subtype.ext (congrArg Prod.snd (hF1 x.1) :)),
    fun s x hx => Prod.ext (congrArg Prod.fst (hFA s x.1 hx) :)
      (Subtype.ext (congrArg Prod.snd (hFA s x.1 hx) :))⟩, fun x => rfl⟩

end Canon

end
