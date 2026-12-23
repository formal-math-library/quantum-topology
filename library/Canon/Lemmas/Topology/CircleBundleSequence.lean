/-
The short exact sequence of fundamental groups of a fibre bundle over the circle with a model
fibre.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Topology.CircleBundleTransport

/-!
# The exact sequence of a fibre bundle over the circle

Let `p : E → Circle` be locally trivial with model fibre `F`: every point of the circle lies in
the base set of a local trivialisation of `p` with fibre `F` (`Bundle.Trivialization F p`).  If
`F` is path-connected, the homotopy exact sequence of the bundle ends with the short exact
sequence `1 → π₁(F) → π₁(E) → π₁(S¹) → 1`, and `π₁(S¹)` is infinite cyclic.

The exactness for the fibres `p ⁻¹' {z}` themselves is
`Bundle.injective_fundamentalGroup_map_val`, `Bundle.ker_fundamentalGroup_map_eq_range_map_val`
and `Bundle.surjective_fundamentalGroup_map`; this file transports it to the model fibre.

## Main results

* `Bundle.Trivialization.exists_preimage_singleton_of_forall`: local triviality with a model
  fibre gives local triviality with the actual fibres.
* `Bundle.exists_exact_sequence_of_trivialization`: the short exact sequence, with the integers
  for the fundamental group of the circle.

This file contains lemmas only, stated in Mathlib's terms.
-/

open Set Topology Bundle

namespace Bundle

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] {B : Type*} [TopologicalSpace B]

/-- A map that is locally trivial with a model fibre `F` is locally trivial with its actual
fibres: every point `b` of the base lies in the base set of a trivialisation whose fibre is the
fibre over `b`. -/
theorem Trivialization.exists_preimage_singleton_of_forall {proj : E → B}
    (hp : ∀ b : B, ∃ e : Trivialization F proj, b ∈ e.baseSet) (b : B) :
    ∃ e : Trivialization (proj ⁻¹' {b}) proj, b ∈ e.baseSet := by
  obtain ⟨e, he⟩ := hp b
  obtain ⟨e', he'⟩ := e.exists_preimage_singleton he
  exact ⟨e', he' ▸ he⟩

/-- **The short exact sequence of a fibre bundle over the circle.**  Let `p : E → Circle` be
locally trivial with a path-connected model fibre `F`.  For every point `x` of `F` there are a
point `y` of `E`, an injective homomorphism `i : π₁(F, x) → π₁(E, y)` and a surjective
homomorphism `φ : π₁(E, y) → ℤ` whose kernel is the image of `i`.  Here `i` is induced by the
inclusion of the fibre over `1`, identified with `F` by a trivialisation, and `φ` is induced by
`p`, followed by the isomorphism of the fundamental group of the circle with the integers. -/
theorem exists_exact_sequence_of_trivialization [PathConnectedSpace F] {p : E → Circle}
    (hp : ∀ z : Circle, ∃ e : Trivialization F p, z ∈ e.baseSet) (x : F) :
    ∃ (y : E) (i : FundamentalGroup F x →* FundamentalGroup E y)
      (φ : FundamentalGroup E y →* Multiplicative ℤ),
      Function.Injective i ∧ φ.ker = i.range ∧ Function.Surjective φ := by
  have hp' := Trivialization.exists_preimage_singleton_of_forall hp
  obtain ⟨e, he⟩ := hp 1
  let ψ : ↥(p ⁻¹' {(1 : Circle)}) ≃ₜ F := e.preimageSingletonHomeomorph he
  have hconn : IsPathConnected (p ⁻¹' {(1 : Circle)}) :=
    isPathConnected_iff_pathConnectedSpace.2
      (ψ.symm.surjective.pathConnectedSpace ψ.symm.continuous)
  set a : ↥(p ⁻¹' {(1 : Circle)}) := ψ.symm x with ha
  let j : FundamentalGroup F x →* FundamentalGroup ↥(p ⁻¹' {(1 : Circle)}) a :=
    FundamentalGroup.map (ψ.symm : C(F, ↥(p ⁻¹' {(1 : Circle)}))) x
  have hj : Function.Bijective j := FundamentalGroup.map_homeomorph_bijective ψ.symm x
  let v : FundamentalGroup ↥(p ⁻¹' {(1 : Circle)}) a →* FundamentalGroup E (a : E) :=
    FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' {(1 : Circle)}), E)) a
  have hv : Function.Injective v := injective_fundamentalGroup_map_val hp' a
  set P : C(E, Circle) := ⟨p, continuous_of_trivialization hp'⟩ with hP
  refine ⟨(a : E), v.comp j,
    (Circle.fundamentalGroupEquiv (P (a : E))).toMonoidHom.comp (FundamentalGroup.map P (a : E)),
    hv.comp hj.injective, ?_, ?_⟩
  · have hker : ((Circle.fundamentalGroupEquiv (P (a : E))).toMonoidHom.comp
        (FundamentalGroup.map P (a : E))).ker = (FundamentalGroup.map P (a : E)).ker := by
      ext α
      simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
        MonoidHom.coe_coe, map_eq_one_iff _ (Circle.fundamentalGroupEquiv _).injective]
    rw [hker, ker_fundamentalGroup_map_eq_range_map_val hp' 1 a]
    ext α
    simp only [MonoidHom.mem_range, MonoidHom.comp_apply]
    constructor
    · rintro ⟨β, rfl⟩
      obtain ⟨γ, rfl⟩ := hj.surjective β
      exact ⟨γ, rfl⟩
    · rintro ⟨γ, rfl⟩
      exact ⟨j γ, rfl⟩
  · exact (Circle.fundamentalGroupEquiv _).surjective.comp
      (surjective_fundamentalGroup_map hp' 1 hconn a)

end Bundle
