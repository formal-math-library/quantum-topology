import Canon.Lemmas.MainEquivalence.DeepBundles.AtlasPoints
import Canon.Lemmas.MainEquivalence.DeepBundles.CohomologySpan
import Canon.Lemmas.MainEquivalence.DeepBundles.FreeAtlases
import Canon.Lemmas.MainEquivalence.Parabolic.SmoothBundle
import Canon.Lemmas.MainEquivalence.Punctured.FreeVariables
import Canon.Lemmas.SatakeTheory.Parabolic.Inner

/-!
# Free atlases near a bundle for a Levi subgroup

Let `P → M` be the map of a parabolic subgroup onto its Levi subgroup. Near every point of a family
of bundles for `M` on a curve, the bundles for `P` over the family have a free atlas. The number of
its variables is the dimension, at this point, of the first cohomology of the vector bundles that
belong to the coordinates of the unipotent radical.

## Main results

* `MainEquivalence.exists_forall_isFreeAtlas`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsSpectral PositiveGradedBialgebra
open SatakeTheory.Parabolic BunUnipotent LanglandsTheory.BunPicard ClassicalLanglands
open scoped TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)

namespace MainEquivalence

attribute [local instance] AffineTorsor.rowsModule

section Bundles

variable {k H L : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {i : H →ₐc[k] L} {r : L →ₐc[k] H}
  [IsAffineHom ((Spec (.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of L)).asOver (Spec (CommRingCat.of k))).hom]
  {F : BunPoint X ((Spec (.of L)).asOver (Spec (.of k)))}

/-- Free atlases exist near every point, for a retraction of groups whose kernel has coordinates and
for which all torsors of given type have sections. -/
theorem exists_forall_isFreeAtlas_of_retraction (hir : ∀ x, i (r x) = x)
    (hsec : ∀ {S : Type u} [CommRing S] [Algebra k S] {E : AffineTorsor k H S}
      {V : AffineTorsor k L S} (h : HomAlong r (AlgHom.id k S) V E),
      ∃ σ : HomAlong i (AlgHom.id k S) E V, σ.toAlgHom.comp h.toAlgHom = AlgHom.id k V.A)
    (𝒞 : TwistedCoordinates i r) [Fintype 𝒞.Level]
    {V : BunPoint X ((Spec (.of L)).asOver (Spec (.of k)))} (A : Restriction C V)
    {κ : Type u} [Field κ] [Algebra k κ] {f₀ : V.algebra →ₐ[k] κ} {T₀ : TwoChartTorsor _ _ κ}
    (h₀ : TwoChartTorsor.Hom f₀ A.family T₀) :
    ∃ g, f₀ g ≠ 0 ∧ ∀ {V' : BunPoint X ((Spec (.of L)).asOver (Spec (.of k)))} (m : V ⟶ V'),
      IsUnit (m.map.hom g) →
        ∃ (b : BundlesOfType X (groupMap r) V') (x : Fin (∑ d, Module.finrank κ
            (T₀.P.rows (𝒞.matrix d) ⧸ LinearMap.range (T₀.cechBase (𝒞.matrix d) 0))) → _),
          IsFreeExtension b.hom.map x ∧
            IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) V') b := by
  choose b hb using fun d ↦ exists_range_sup_span_eq_top (𝒞.isComatrix d) h₀
  choose g hg m hm using fun d ↦ exists_isCohomologyPresentation (𝒞.isComatrix d) h₀ (hb d)
  refine ⟨∏ d, g d, ?_, fun {V'} p hp ↦ ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun d _ ↦ hg d
  let A' := SatakeTheory.CoarseFunctor.Presentation.restriction C V'
  choose κ' hκ using fun d ↦ hm d (A.hom A' p)
    (isUnit_of_dvd_unit (map_dvd p.map.hom (Finset.dvd_prod_of_mem g (Finset.mem_univ d))) hp)
  let n := ∑ d, Module.finrank κ
    (T₀.P.rows (𝒞.matrix d) ⧸ LinearMap.range (T₀.cechBase (𝒞.matrix d) 0))
  let J := Σ d, Fin (Module.finrank κ
    (T₀.P.rows (𝒞.matrix d) ⧸ LinearMap.range (T₀.cechBase (𝒞.matrix d) 0)))
  let ε : J ≃ Fin n := Fintype.equivFinOfCardEq (by simp [J, n])
  let R := MvPolynomial (Fin n) V'.algebra
  obtain ⟨W, ⟨w⟩⟩ := A'.family.exists_hom (IsScalarTower.toAlgHom k V'.algebra R)
  let U : ChartFamily L C.toTwoChartCurve := ⟨.of k R, W⟩
  let u : (⟨V'.algebra, A'.family⟩ : ChartFamily L _) ⟶ U := ⟨CommAlgCat.ofHom _, w⟩
  obtain ⟨s, K, hs, -⟩ := 𝒞.exists_isAtlasPoint (F := ⟨V'.algebra, A'.family⟩) hκ u
    ((MvPolynomial.renameEquiv V'.algebra ε).restrictScalars k) fun x ↦ MvPolynomial.rename_C ε x
  obtain ⟨E, e, he, hE⟩ := hs.exists_isFreeAtlas hir A' hsec
  exact ⟨E, _, (isFreeExtension_mvPolynomial V'.algebra n).of_iso (.refl _) e.symm
    ((Category.id_comp _).trans (e.eq_comp_inv.2 he)), hE⟩

end Bundles

/-- **Free atlases exist** near every point of a family of bundles for a Levi subgroup, with as many
variables as the first cohomology at this point needs. -/
theorem exists_forall_isFreeAtlas {k H Y : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [AddCommGroup Y]
    {φ : H →ₐc[k] AddMonoidAlgebra k Y} {l : Y →+ ℤ} (𝒞 : TwistedCoordinates (inclusionHom (k := k)
      (attractorIdeal_le_fixedIdeal (innerAction φ) l)) (leviHom (innerAction φ) l))
    [Fintype 𝒞.Level] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {V : BunPoint X (leviGroup (innerAction φ) l)} {C : TwoChartCover X.hom} (A : Restriction C V)
    {κ : Type u} [Field κ] [Algebra k κ] {f₀ : V.algebra →ₐ[k] κ} {T₀ : TwoChartTorsor _ _ κ}
    (h₀ : TwoChartTorsor.Hom f₀ A.family T₀) :
    ∃ g, f₀ g ≠ 0 ∧ ∀ {V' : BunPoint X (leviGroup (innerAction φ) l)} (m : V ⟶ V'),
      IsUnit (m.map.hom g) →
        ∃ (b : BundlesOfType X (parabolicToLevi (innerAction φ) l) V')
          (x : Fin (∑ d, Module.finrank κ
            (T₀.P.rows (𝒞.matrix d) ⧸ LinearMap.range (T₀.cechBase (𝒞.matrix d) 0))) → _),
          IsFreeExtension b.hom.map x ∧
            IsFreeAtlas (BundlesOfType.toAlgebra X (parabolicToLevi (innerAction φ) l) V') b :=
  exists_forall_isFreeAtlas_of_retraction (inclusionHom_leviHom _ l)
    (exists_homAlong_comp_eq_id _) 𝒞 A h₀

end MainEquivalence
