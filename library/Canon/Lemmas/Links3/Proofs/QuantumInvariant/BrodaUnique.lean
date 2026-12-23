import Canon.Lemmas.Links3.Proofs.QuantumInvariant.BrodaValue

/-!
# Broda's invariant depends only on the manifold

The value `ω_C(L) b ^ ((ν(L) - |L|) / 2) N ^ (-ν(L))` is read off a presentation of a 4-manifold by
a framed link with dots.  For a 3-conformed category every presentation of a closed connected
manifold gives the same value, a power of the Gauss sum `a₊ / x` by the signature.

## Main results

* `Broda.isInvariant_iff_eq_zpow_signature`
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold ContDiff

namespace Broda

/-- **The generalized Broda invariant depends only on the manifold.**  In a 3-conformed category
the value `b` of the Hopf link is the product `a₊ a₋` of the values of the unknots with framings
`1` and `-1`, and for a root `x` of it every closed connected oriented smooth 4-manifold of
signature `s` has exactly one generalized Broda invariant, `(a₊ / x) ^ s`. -/
theorem isInvariant_iff_eq_zpow_signature {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (h : IsThreeConformed k θ) :
    hopfValue k θ = gaussSum k θ 1 * gaussSum k θ (-1) ∧
      ∀ x : k, x ^ 2 = hopfValue k θ →
        ∀ (W : Type) [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
          [IsManifold (𝓡 4) ∞ W] [CompactSpace W] [ConnectedSpace W]
          (o : Manifold.Orientation (𝓡 4) W) (s : ℤ), Manifold.IsSignature 1 o s →
            ∀ z : k, IsInvariant k θ x W o z ↔ z = (gaussSum k θ 1 / x) ^ s := by
  have := h.1.1
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  obtain ⟨R'⟩ := IsMultitensor.rigid (k := k) (C := C)
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  let R : RightRigidCategory C := inferInstance
  let _ : RigidCategory C :=
    { toRightRigidCategory := R, toLeftRigidCategory := R'.toLeftRigidCategory }
  obtain ⟨r, hF, hS, hfin, rfl, h3⟩ :=
    (Published.Links.Conformed.isThreeConformed_iff_exists k θ).1 h
  have hb : Canon.kirbyHopfValue k C = hopfValue k (otherTwist C) :=
    otherKirbyHopfValue_eq k h.1.2 h.1
  have hp : Canon.gaussSum k C = gaussSum k (otherTwist C) 1 := otherGaussSum_eq k h.1.2 h.1
  have hq : Canon.gaussSumInv k C = gaussSum k (otherTwist C) (-1) :=
    otherGaussSumInv_eq k h.1.2 h.1
  have h4 := (Published3.Links.BrodaValue.kirbyHopfValue_eq_gaussSum_mul k C h3).1
  refine ⟨hb.symm.trans (h4.trans (by rw [hp, hq]; rfl)), fun x hx W _ _ _ _ _ _ o s hs z => ?_⟩
  exact hp ▸ Published3.Links.BrodaValue.isInvariant_iff_eq_zpow h3 (hx.trans hb.symm) hs z

end Broda
