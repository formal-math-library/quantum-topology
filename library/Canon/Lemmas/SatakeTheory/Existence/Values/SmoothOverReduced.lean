import Canon.Lemmas.AlgebraicGeometry.SmoothGeometricallyReduced

/-!
# Smooth algebras over reduced rings are reduced

A nilpotent element of a smooth algebra lives in a smooth algebra over a Noetherian subring, by
flatness, and there the algebra is reduced because smooth morphisms are geometrically reduced.

## Main results

* `SatakeTheory.isReduced_of_smooth`.
-/

universe u

open AlgebraicGeometry TensorProduct

namespace SatakeTheory

/-- The case of a Noetherian ring. -/
theorem isReduced_of_smooth_of_isNoetherianRing (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.Smooth A B] [_root_.IsReduced A] [IsNoetherianRing A] :
    _root_.IsReduced B := by
  let f : Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have : Smooth f := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.2 ‹_›
  have := GeometricallyReduced.of_smooth f
  have : AlgebraicGeometry.IsReduced (Spec (.of B)) :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian f
  exact (affine_isReduced_iff (.of B)).1 this

/-- **Smooth algebras over reduced rings are reduced.** -/
theorem isReduced_of_smooth (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.Smooth A B] [_root_.IsReduced A] : _root_.IsReduced B := by
  obtain ⟨A₀, B₀, _, _, hA₀, _, ⟨e⟩⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ A B
  refine ⟨fun b ⟨n, hn⟩ => ?_⟩
  obtain ⟨J, ⟨s, hs⟩, y, hy⟩ := Submodule.exists_fg_le_eq_rTensor_subtype (e b)
  let A₁ : Subalgebra A₀ A := Algebra.adjoin A₀ s
  have hJ : J ≤ Subalgebra.toSubmodule A₁ := hs ▸ Submodule.span_le.2 Algebra.subset_adjoin
  have : IsNoetherianRing A₀ := by
    have := (Subalgebra.fg_iff_finiteType A₀).1 hA₀
    exact Algebra.FiniteType.isNoetherianRing ℤ _
  have : IsNoetherianRing A₁ := by
    have := (Subalgebra.fg_iff_finiteType A₁).1 ⟨s, rfl⟩
    exact Algebra.FiniteType.isNoetherianRing A₀ _
  have : _root_.IsReduced A₁ := isReduced_of_injective A₁.val Subtype.val_injective
  have := isReduced_of_smooth_of_isNoetherianRing A₁ (A₁ ⊗[A₀] B₀)
  let i : A₁ ⊗[A₀] B₀ →ₐ[A₀] A ⊗[A₀] B₀ := Algebra.TensorProduct.map A₁.val (.id A₀ B₀)
  have hi : Function.Injective i :=
    Module.Flat.rTensor_preserves_injective_linearMap A₁.val.toLinearMap Subtype.val_injective
  let z : A₁ ⊗[A₀] B₀ := (Submodule.inclusion hJ).rTensor B₀ y
  have hz : i z = e b := by
    rw [hy]
    exact (LinearMap.rTensor_comp_apply ..).symm
  have hz0 : z = 0 := IsNilpotent.eq_zero ⟨n, hi (by rw [map_pow, hz, ← map_pow, hn]; simp)⟩
  exact e.injective (by rw [← hz, hz0, map_zero, map_zero])

end SatakeTheory
