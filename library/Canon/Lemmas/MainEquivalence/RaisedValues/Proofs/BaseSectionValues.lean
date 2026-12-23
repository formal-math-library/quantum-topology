import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.InverseCoefficients
import Canon.Lemmas.MainEquivalence.Kernels.BasePoints
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.BundleCrystals
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FramedRoots
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LoopRoots
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.OrbitPairings
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.RootModules

/-!
# Values at the loop `1`

## Main results

* `SatakeTheory.MainEquivalence.isZero_baseSection_iff`: the values of a half-twisted crystal on loops
  are at the loop `1` those at the given bundle.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement Limits
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke MonoidalCategory
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.OneLabel SatakeTheory.OpenWindow
open SatakeTheory.CoarseFunctor.Joint (chartModule)
open SatakeTheory.PointFibre (ratPoint)

namespace SatakeTheory.MainEquivalence

/-- **At the loop `1` the values** of a half-twisted crystal are those at the given bundle. -/
theorem isZero_baseSection_iff {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {L : StackLine (bunStack X (hopfGroup k H))}
    {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
    {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨0⟩)))}
    {ht : IsUniformizerAt (ratPoint (x ⟨0⟩)) t}
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    {b : (squareRootGerbe L).obj} (σ : DiscSection (x ⟨0⟩) ((squareRootGerbeProj L).obj b))
    [Algebra.Smooth k ((squareRootGerbe L).p.obj b)]
    {Θ} (hΘ : IsLoopValue hH 𝒜 F hG ht σ hL Θ) (T) (n : ℤ) :
    IsZero ((chartModule (sliceOrigin b)).obj
        (((hoPull (deRhamMap (baseSection k H (sliceBase b)))).obj (Θ.obj T))⟦n⟧)) ↔
      IsZero ((chartModule b).obj (((ofHalfTwisted L).obj T)⟦n⟧)) := by
  obtain ⟨r, rfl⟩ : ∃ r : DiscFrame ht ((squareRootGerbeProj L).obj b), r.discSection = σ :=
    ⟨σ.discFrame ht, σ.discSection_discFrame ht⟩
  obtain ⟨i⟩ := hΘ
  let v := (baseSection k H (sliceBase b)).obj (sliceOrigin b)
  have hv : Algebra.Smooth k (((framedChains k H 1).prod (sliceBase b)).p.obj v) :=
    inferInstanceAs (Algebra.Smooth k ((squareRootGerbe L).p.obj b))
  obtain ⟨c, hc, ⟨j⟩⟩ := exists_regluedRoot_of_frame hH 𝒜 F hG hL r i v
  have h₀ : IsIso ((squareRootGerbe L).p.map v.snd.2) :=
    inferInstanceAs (IsIso ((squareRootGerbe L).p.map (𝟙 b)))
  have hl : IsIso (loopBase v) :=
    IsIso.comp_isIso' h₀ (inferInstanceAs (IsIso (eqToHom v.base_eq)))
  let q : r.offPoint ⟶ (r.offPoint.push (loopBase v)).move (loopSection k H _ (v.fst.loop 0)) :=
    r.offPoint.toPush (loopBase v) ≫ OffPoint.toMove _ (loopSection_one _)
  let m : (squareRootGerbeProj L).obj b ⟶ (squareRootGerbeProj L).obj c.point :=
    (Glueing.ofFrame (C := pointCover ht) ((squareRootGerbeProj L).obj b) r.hom r.hom_proj).hom
      c.glueing q ≫ c.hom
  have hm : IsIso ((bunStack X (hopfGroup k H)).p.map m) :=
    IsIso.comp_isIso' (IsIso.comp_isIso' hl (IsIso.id v.fst.base)) c.isIso
  refine Iff.trans ?_ (isZero_chartModule_iff_of_root m).symm
  obtain ⟨e₁⟩ := Joint.nonempty_chartModule_shift_iso c.point ((ofHalfTwisted L).obj T) n
  obtain ⟨e₂⟩ := Joint.nonempty_chartModule_shift_iso (sliceOrigin b)
    ((hoPull (deRhamMap (baseSection k H (sliceBase b)))).obj (Θ.obj T)) n
  let φ : ((framedChains k H 1).prod (sliceBase b)).p.obj v ⟶
    (sliceBase b).p.obj (sliceOrigin b) := 𝟙 _
  have : IsIso φ := inferInstanceAs (IsIso (𝟙 _))
  have hφ : ((framedChains k H 1).prod (sliceBase b)).p.IsHomLift φ (𝟙 v) := IsHomLift.id rfl
  obtain ⟨e₃⟩ := Joint.nonempty_hoPull_chartComplex_iso (baseSection k H (sliceBase b))
    (x := sliceOrigin b) (y := v) (φ := φ) (𝟙 v)
  let ψ : ((framedChains k H 1).prod (sliceBase b)).p.obj v ⟶ (squareRootGerbe L).p.obj c.point :=
    c.hom.map
  have : IsIso ψ := c.isIso
  let A := DerivedCategory.homologyFunctor
    (ModuleCat.{u} (differentialOperators k ((sliceBase b).p.obj (sliceOrigin b)))) n
  let B := DerivedCategory.homologyFunctor
    (ModuleCat.{u} (differentialOperators k ((squareRootGerbe L).p.obj c.point))) n
  have h₁ := (e₂ ≪≫ A.mapIso (e₃.app (Θ.obj T))).isZero_iff.trans
    (isZero_homology_derivedPullback_of_isIso φ _ n)
  have h₂ := (e₁ ≪≫ B.mapIso (j.app T).symm).isZero_iff.trans
    (isZero_homology_derivedPullback_of_isIso ψ _ n)
  exact h₁.trans h₂.symm

end SatakeTheory.MainEquivalence
