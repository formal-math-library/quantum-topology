import Canon.Lemmas.MainEquivalence.Covectors.Proofs.CohomologyCovectors
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.CrystalValues
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.JetIntegral
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.LoopCovectors
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.OrbitCrystals
import Canon.Lemmas.MainEquivalence.ProjectiveLine.Proofs.LineFactor

/-!
# Covectors of the inner integrals

The inner integrals of a crystal on bundles are direct images from a proper scheme of lattices, so
their covectors come from local points there.  These are loops, with covectors of the crystal at the
bundles that they make.

## Main results

* `SatakeTheory.MainEquivalence.exists_covector_jetIntegral`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  TensorProduct LanglandsStatement LanglandsTheory ClassicalLanglands HopfAlgebra LanglandsSpectral
open DerivedGeometry.Prestack (isStableCategory_qcoh schemeDeRham)
open LaurentSeries (mapCoeffAlgHom)
open CategoryTheory.MonoidalCategory CartesianMonoidalCategory Opposite
open SatakeTheory.CoarseFunctor SatakeTheory.OneLabel
open SatakeTheory.CoarseFunctor.Joint (chartRestriction chartComplex isCovectorFactor_projectiveLine)

namespace SatakeTheory.MainEquivalence

/-- A derivation of a chart gives a tangent vector at each of its points. -/
theorem exists_tangentVector_of_derivation {k : Type u} [Field k] {S : CommAlgCat.{u} k}
    {A B Ω : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra S B]
    [IsScalarTower k S B] [CommRing Ω] [Algebra k Ω] {q : A ⊗[k] B →ₐ[k] Ω} {z : S ⟶ .of k Ω}
    (hz : ∀ s, z.hom s = q (1 ⊗ₜ algebraMap S B s)) (v : Derivation k B B) :
    ∃ D : tangentVectors z.hom, ∀ s, D.1 s = q (1 ⊗ₜ v (algebraMap S B s)) := by
  have hq (a b : B) : q (1 ⊗ₜ (a * b)) = q (1 ⊗ₜ a) * q (1 ⊗ₜ b) := by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  refine ⟨⟨q.toLinearMap ∘ₗ Algebra.TensorProduct.includeRight.toLinearMap ∘ₗ (v : B →ₗ[k] B) ∘ₗ
    (IsScalarTower.toAlgHom k S B).toLinearMap, fun a b => ?_⟩, fun _ => rfl⟩
  change q (1 ⊗ₜ v (algebraMap S B (a * b))) = z.hom a * q (1 ⊗ₜ v (algebraMap S B b)) +
    z.hom b * q (1 ⊗ₜ v (algebraMap S B a))
  rw [map_mul, v.leibniz, smul_eq_mul, smul_eq_mul, TensorProduct.tmul_add, map_add, hq, hq, hz, hz]

/-- **Covectors of the inner integrals** come from covectors of the crystal. -/
theorem exists_covector_jetIntegral {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
    [Algebra.Smooth k H] (hG : IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
    {ι Λ : Type u} [Fintype ι] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b : D.P.Base} {T : BorelTorus k H Λ}
    {F₀ : RootDecomposition T.torus D.P} (hF : D.root = F₀.rootCurve) (hD : D.torus = T.torus)
    (hev : ∀ x l, D.P.toLinearMap x l = l x) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
    {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
    {ht : IsUniformizerAt x t} {μ : Λ →+ ℤ} {m : ℕ} {P : OffPoint (hopfGroup k H) (pointCover ht)}
    (hP : ∀ E : Glueing P, HasInfinitesimalLifting (X := bunStack X (hopfGroup k H)) E.toBun)
    {Θ : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham) ⥤
      StableHomotopy (isStableCategory_qcoh (framedLoops H P.algebra).deRham)}
    (hΘ : IsBundleFamily P Θ) {N : StableHomotopy (isStableCategory_halfTwisted L)} {K : Type u}
    [Field K] [Algebra k K] {α : K →ₐ[k] End ((ofHalfTwisted L).obj N)}
    [Algebra.Smooth k (jetBase H P.algebra m)] {n : ℤ}
    {β : K →ₐ[k] End ((DerivedCategory.homologyFunctor (ModuleCat _) n).obj
      ((jetIntegral m (.ofCrystals Θ) D b μ).obj ((ofHalfTwisted L).obj N)))}
    (hβ : ∀ a, β a = (DerivedCategory.homologyFunctor (ModuleCat _) n).map
      ((jetIntegral m (.ofCrystals Θ) D b μ).map (α a)))
    {B : Type u} [CommRing B] [Algebra k B] [Algebra (jetBase H P.algebra m) B]
    [IsScalarTower k (jetBase H P.algebra m) B] [Algebra.Smooth (jetBase H P.algebra m) B] {d : ℕ}
    {c : CoordinateSystem k B (Fin d)}
    {β' : K →ₐ[k] End ((SmoothCrystals.inverseImage k (jetBase H P.algebra m) B).obj
      ((DerivedCategory.homologyFunctor (ModuleCat _) n).obj
        ((jetIntegral m (.ofCrystals Θ) D b μ).obj ((ofHalfTwisted L).obj N))))}
    (hβ' : ∀ a, β' a = (SmoothCrystals.inverseImage k (jetBase H P.algebra m) B).map (β a))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {q : K ⊗[k] B →ₐ[k] Ω} {η : Fin d → Ω}
    (hη : c.IsCharacteristic β' q.toRingHom η) {ρ : MatrixRealisation k H} {N₀ : ℕ}
    (hN : OneLabel.HasLevel ρ N₀ (D.orbitPoint b (fun _ => -1) μ k)) (hm : 2 * N₀ ≤ m)
    (hm0 : m ≠ 0) :
    ∃ (T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k Ω))))
      (ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k Ω, T⟩ : BunPoint X (hopfGroup k H)))
      (r : DiscFrame ht ⟨.of k Ω, T⟩) (h : LoopGroup k H Ω), IsCovectorOf α ξ ∧
        ∀ v s δ, IsJetField P.algebra m v s δ →
          loopForm r ξ (tangentAdjoint h (loopVector Ω v s)) =
            ∑ j, q (1 ⊗ₜ δ (c.coord j)) * η j := by
  let J := jetBase H P.algebra m
  let z : J ⟶ .of k Ω := CommAlgCat.ofHom
    ((q.comp Algebra.TensorProduct.includeRight).comp (IsScalarTower.toAlgHom k J B))
  let χ : K →ₐ[k] CommAlgCat.of k Ω := q.comp Algebra.TensorProduct.includeLeft
  have := hΘ.additive
  have := hΘ.linear
  obtain ⟨E, ε, V, δ, η', e, hη', hε, he, hE, hmul⟩ := exists_orbitCrystal
    (G := Θ.obj ((ofHalfTwisted L).obj N)) hG F₀ hF hev hD hlpos (fun _ _ _ _ => by norm_num)
    (ofBase H P.algebra m) (jetLoop (𝟙 _)) ((Θ.mapEndAlgHom _).comp α) hN
  obtain ⟨θ, hθ, hθ'⟩ := exists_functorCovector δ
    (fun a => (jetIntegral m (.ofCrystals Θ) D b μ).map (α a)) e he hβ hβ' hη (z := z)
    (fun _ => rfl) (χ := χ) fun _ => rfl
  have hJ : Smooth (testScheme J).hom :=
    HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 inferInstance)
  obtain ⟨s, hs⟩ := nonempty_localPoints (isCovectorFactor_projectiveLine k) hη' hε hθ'
  obtain ⟨T, ξ, r, h, hξ, hr⟩ :=
    exists_isCovectorOf_of_mem_localPoints hG T hP hΘ hm hm0 (fun B C _ => hmul B C) hE hs
  refine ⟨T, ξ, r, h, hξ, fun v i δ hδ => ?_⟩
  obtain ⟨D, hD⟩ := exists_tangentVector_of_derivation (q := q) (z := z) (fun _ => rfl) δ
  refine (hr v i D fun p a n hn => ?_).trans (hθ D δ hD)
  rw [hD, hδ p a n hn]
  split_ifs
  · rfl
  · rw [TensorProduct.tmul_zero, map_zero]

end SatakeTheory.MainEquivalence

end
