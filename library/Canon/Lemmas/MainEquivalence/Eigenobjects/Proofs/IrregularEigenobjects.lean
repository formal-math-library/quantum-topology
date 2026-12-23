import Canon.Lemmas.MainEquivalence.Covectors.Proofs.Irregular
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.ChangedBundles
import Canon.Lemmas.MainEquivalence.Torsors.Proofs.NegativeBundles
import Canon.Lemmas.MainEquivalence.Torsors.Proofs.VacuumCovectors
import Canon.Lemmas.MainEquivalence.Vacuum.Proofs.VacuumCoefficient

/-!
# Eigenobjects without vacuum coefficient

If one covector of an eigenobject is regular at a point, the object has all vacuum covectors, so
that its vacuum coefficient is not zero. Hence all covectors of an eigenobject without vacuum
coefficient are nilpotent and irregular.

## Main result

* `SatakeTheory.MainEquivalence.IsEigenobject.isIrregular`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsStatement SSet ClassicalLanglands LanglandsTheory LanglandsSpectral Limits
  SatakeTheory.CoarseFunctor HopfAlgebra
open DerivedGeometry.ClassicalPrestack (Covector)

namespace SatakeTheory.MainEquivalence

/-- **Eigenobjects without vacuum coefficient** are irregular. -/
theorem IsEigenobject.isIrregular {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
    {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
    {L : StackLine (bunStack X (hopfGroup k H))}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    {θ : X.left.Modules}
    (hθ : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
    (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
    (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
    {ι : Type u} [Fintype ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b b' : D.P.Base}
    {F : RootDecomposition P.torus D.P} (hF : D.root = F.rootCurve) (hD : D.torus = P.torus)
    (hev : ∀ x l, D.P.toLinearMap x l = l x) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
    (hb : P.HasBasedRootDatum D.P b) (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i)
    {N : StableHomotopy (isStableCategory_halfTwisted L)} {K : Type u} [Field K] [Algebra k K]
    {α : K →ₐ[k] End ((ofHalfTwisted L).obj N)} (hN : IsEigenobject η S α)
    (h0 : ∀ n : ℤ, IsZero ((StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh _) coeff).obj (N⟦n⟧))) : IsIrregular D b' α := by
  have hsurj : Function.Surjective D.torus := hD ▸ P.torus_surjective
  have hnil (E : BunPoint X (hopfGroup k H)) (hE : IsField E.algebra)
      (ξ : Covector (X := bunStack X (hopfGroup k H)) E) (hξ : IsCovectorOf α ξ)
      (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
      (t : X.left.presheaf.stalk (ratPointImage x)) (ht : IsUniformizerAt x t) :
      IsNilpotentAt ht ξ := hN.isNilpotentAt hG hGd hdual hη hS ht hE hξ
  refine fun E hE ξ hξ x t ht => ⟨hnil E hE ξ hξ x t ht, fun h => ?_⟩
  obtain ⟨F', hF'⟩ : ∃ F' : RootDecomposition D.torus D.P, D.root = F'.rootCurve := hD ▸ ⟨F, hF⟩
  have hne := hξ.nonempty_splitPairs hG hsurj hev hb' hF' hlpos hnil hE h
  obtain ⟨n, hn⟩ := exists_not_isZero_coeff hθ hG hcoeff hD hev hb (fun T ξ₀ h₀ =>
    isCovectorOf_of_isVacuumCovector hG hsurj hev hb' hne (fun p hp hmin =>
      exists_forall_mem_splitPairs hG hGd hdual hη hS hF hD hev hlpos hb hN hnil hp hmin)
      (fun r _ _ hl h h' => hN.isCovectorOf_of_modifyingLoops hG hGd hdual hη hS hD hev hb r hl h
        h') h₀) hnil
  exact hn (h0 n)

end SatakeTheory.MainEquivalence

end
