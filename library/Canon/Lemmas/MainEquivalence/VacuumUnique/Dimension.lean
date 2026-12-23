import Canon.Lemmas.MainEquivalence.Atlas.CocycleAtlas
import Canon.Lemmas.MainEquivalence.Chart.FrameExists
import Canon.Lemmas.MainEquivalence.VacuumUnique.SmoothDimension
import Canon.Lemmas.MainEquivalence.VacuumUnique.TorusBundleMaps

/-!
# The dimension of `Bun_N`

The dimension of the stack of bundles with fixed torus bundle is a sum over the positive roots.  It
is the same for isogenous groups and matching torus bundles.

## Main results

* `LanglandsStatement.TorusFrame.dimension_eq`: the dimension in a frame of the torus bundle.
* `MainEquivalence.VacuumUnique.TorusBundleMap.dimension_eq`: isogenous groups.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Module Opposite ClassicalLanglands HopfAlgebra
  HopfAlgebra.BorelTorus LanglandsStatement BunUnipotent
open Multiplicative (ofAdd)

namespace LanglandsStatement.TorusFrame

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} (w : TorusFrame F)

/-- The dimension of the first cohomology of the line of a character minus that of its sections. -/
def lineDimension (χ : Λ) : ℤ :=
  let D := lineDifference (CommAlgCat.ofHom w.curve.i₀) (CommAlgCat.ofHom w.curve.i₁)
    (w.point (ofAdd χ))
  (finrank k (w.curve.A ⧸ LinearMap.range D) : ℤ) - finrank k (LinearMap.ker D)

/-- **The dimension of `Bun_N`** is a sum over the positive roots. -/
theorem dimension_eq [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hG : IsReductive k H) {d : ℤ}
    (hd : (BunFixedTorus.toBase (P := P) (C := X) (F := F)).IsSmoothOfDimension d) :
    d = ∑ᶠ α ∈ P.positiveRoots, w.lineDimension α := by
  classical
  have : IsIntegral X.left := CurveBridge.isIntegral X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let _ := HasDerivedCategory.standard X.left.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  have := w.cover.nonempty_inf
  obtain ⟨e, he⟩ := BunUnipotent.TwoCharts.exists_characterDegree w.cover.isAffineOpen₀
    w.cover.isAffineOpen₁ (w.cover.basicOpen_t ▸ w.cover.isAffineOpen₀.basicOpen w.cover.t)
    w.cover.sup_eq_top w.twoCharts rfl rfl
  obtain ⟨-, -, -, -, -, h⟩ := P.bunFixedTorus_geometry_of_twoCharts hG w.twoCharts
    (fun α _ ↦ (he α).2.2.1) (fun α _ ↦ (he α).2.2.2.1) w.lineDimension fun α _ ↦ rfl
  have := BunFixedTorus.isStackInGroupoids_etale (P := P) (C := X) (F := F)
  -- the stack is not empty
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hA
  obtain ⟨Y, hY, -⟩ := FramedPoint.exists_transition_eq r w.twoCharts hA hinj hr (.of k k) 1
  have : Nontrivial Y.point.borel.algebra := hY ▸ (inferInstance : Nontrivial k)
  let t : BunFixedTorus P X F := ⟨⟨(algSpec (CommRingCat.of k)).obj (op Y.point.borel.algebra),
    Y.point.borel.torsor⟩, Y.point.toFixed, Y.point.fixed⟩
  have : Nonempty (BunFixedTorus.toBase.obj t).left :=
    inferInstanceAs (Nonempty (PrimeSpectrum Y.point.borel.algebra))
  exact hd.unique h (t := t)

end LanglandsStatement.TorusFrame

namespace MainEquivalence.VacuumUnique

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {H₁ H₂ X₁ X₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [AddCommGroup X₁] [AddCommGroup X₂] [Module.Free ℤ X₁] [Module.Finite ℤ X₁] [Module.Free ℤ X₂]
  [Module.Finite ℤ X₂] {P₁ : Pinning k H₁ X₁} {P₂ : Pinning k H₂ X₂} {φ : H₂ →ₐc[k] H₁}
  {f : X₂ →+ X₁} {F₁ : SchemeTorsor P₁.toBorelTorus.torusGroup X}
  {F₂ : SchemeTorsor P₂.toBorelTorus.torusGroup X} [IsSmoothProjectiveCurve X.hom]
  [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)]

/-- **The dimension of `Bun_N` is the same for isogenous groups.** -/
theorem TorusBundleMap.dimension_eq (q : TorusBundleMap f F₁ F₂) (h₁ : IsReductive k H₁)
    (h₂ : IsReductive k H₂) (h : IsIsogeny P₁ P₂ φ f) {d₁ d₂ : ℤ}
    (hd₁ : (BunFixedTorus.toBase (P := P₁.toBorelTorus) (F := F₁)).IsSmoothOfDimension d₁)
    (hd₂ : (BunFixedTorus.toBase (P := P₂.toBorelTorus) (F := F₂)).IsSmoothOfDimension d₂) :
    d₁ = d₂ := by
  obtain ⟨w⟩ := nonempty_torusFrame F₁
  rw [w.dimension_eq h₁ hd₁, (q.frame w).dimension_eq h₂ hd₂, ← h.image_positiveRoots h₁ h₂,
    finsum_mem_image h.injective.injOn]
  rfl

end MainEquivalence.VacuumUnique

end
