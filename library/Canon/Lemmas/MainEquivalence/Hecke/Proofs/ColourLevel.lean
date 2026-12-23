import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourCrystal
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ConstantKernel
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.KernelValues
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.GivenColours

/-!
# The level of a Hecke colour

The Hecke functor of an irreducible representation is given by a kernel on chains of two bundles.
At a chain that changes its last bundle by a loop the kernel is zero unless the loop and its inverse
have poles of bounded order.  The bound is the same for all points of the curve.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `SatakeTheory.MainEquivalence.isZero_chainSheaf`: the kernel vanishes off the levels of its weight.
* `SatakeTheory.MainEquivalence.exists_colourLevel`: the level of an irreducible representation.
-/

noncomputable section

universe w u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Simplicial
open ClassicalLanglands LanglandsStatement LanglandsStatement.ModuleOperation
open LanglandsSpectral InfinityCat DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.HeckeActionOperad DerivedGeometry.Prestack
open LanglandsStatement.FactorisationOperation (identity)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.Kashiwara (avoiding)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.CoarseFunctor
open SatakeTheory.OpenWindow SatakeTheory.OneLabel SatakeTheory.LocalHecke
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hH : HopfAlgebra.IsReductive k H) (𝒜 : HalfFormAtlas X)

section Kernels

variable {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X)))}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {v₀ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (Limits.pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k))
    (moduleFamilyProj k) (colourChain.{u} 0) v₀)
  {s : ℕ} {e : Fin 1 → Fin s}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (CrystalPoint.schemePrestack Y.obj)}
  {F : AdjointForm k H} {T : HopfAlgebra.BorelTorus k H Λ} {ρ : MatrixRealisation k H}
  {hρ : IsSelfDual ρ} {V : X.left.Opens} {t : Γ(X.left, V)} {hV : IsAffineOpen V}
  {ht : IsCoordinate X.hom t} {J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
  {l : Λ →+ ℤ} {N : ℕ} {hH}

/-- **The kernel of a colour vanishes** at the chains whose loops avoid a level of its weight. -/
theorem isZero_chainSheaf (hJ : HasWeightWindows hV ht hH 𝒜 F hL T hρ E J l)
    (hl : ρ.IsBounded N (T.loopPoint l)) {V₀ : FDComod.{u, u} k Hd}
    (hK : IsKernelUpToLine hL η S V₀ J) {c₀ : SheafClasses BG}
    (hc₀ : IsRepresentationClass η (degreeZero V₀) c₀)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) c₀)
    {hS : S ≫ automorphicFamily.proj k H X = representationFamily.proj X BG}
    (h₀ : ((fibreMap S hS _).app _ ((fromSpreadSheaves X BG 0).app _ O)).1.1 = ⟨_, v₀, hv₀⟩)
    {v : (rootedCurveFibre L (identityOperation (moduleObject.{u + 1} s))).obj}
    {c : (actionFibre L e).obj} {a : Fin (besideColour.{u + 1} s).points.index.card}
    (ha : actingInputs (mapOperation (colourAction.{u + 1} 0 e)) = {a})
    {x : testScheme (stepBundle ((forgetCurveRoots L _).obj v)).algebra ⟶ X}
    [Nonempty (StepLabel (endNode (colourAction.{u + 1} 0 e) a) ((forgetCurveRoots L _).obj v))]
    (hy : ∀ i, stepPoints (endNode (colourAction.{u + 1} 0 e) a) ((forgetCurveRoots L _).obj v) i
      = x)
    (σ : PointSection (stepBundle ((forgetCurveRoots L _).obj v)) x) (hx : ⊤ ≤ x.left ⁻¹ᵁ V)
    (n : v ⟶ (lastChain L (colourAction.{u + 1} 0 e)).obj
      ((toRootedTarget (toEnd (colourAction.{u + 1} 0 e))).obj c))
    {g : LoopGroup k H ((actionFibre L e).p.obj c)}
    (hg : (lastClass ha hy σ hV ht hx).cls (lastPoint c n) = loopTorsorClass k H _ g)
    (hn : lastPoint c n ∈ avoiding (lastSlice (colourAction.{u + 1} 0 e) v)
      {y | (lastClass ha hy σ hV ht hx).level ρ N y}) :
    IsZero ((chartRestriction c).obj (hoObj (chainSheaf hG hv₀ (e := e)))) := by
  obtain ⟨l', -, h⟩ := hK
  obtain ⟨M, hM⟩ := exists_sheafClass_eq (pullbackClass (deRhamMap (stepPoint hL)) (sheafClass l'))
  let G := (chainColour hG e).comp (discChain hL hG s)
  have h₁ : sheafClass (discSheaf hL hv₀) = sheafClass J.as.as * sheafClass M :=
    (h _ (isGivenByRepresentation_ofComodule hc₀ hO) v₀ hv₀ h₀).trans
      ((congrArg (· * _) hM.symm).trans (mul_comm _ _))
  have h₂ : sheafClass (chainSheaf hG hv₀ (e := e)) =
      pullbackClass (deRhamMap G) (sheafClass (discSheaf hL hv₀)) := by
    rw [sheafClass_chainSheaf, colourSheaf_eq_pullback hL]
    exact (congrArg _ (pullbackClass_sheafClass _ _).symm).trans
      (Tori.pullbackClass_deRhamMap_comp _ _ _).symm
  refine isZero_obj_of_sheafClass_eq_mul (A := (underlyingPullback (deRhamMap G)).app _ J.as.as)
    (B := (underlyingPullback (deRhamMap G)).app _ M) (h₂.trans ((congrArg _ h₁).trans
      ((map_mul _ _ _).trans (congrArg₂ (· * ·) (pullbackClass_sheafClass _ _)
        (pullbackClass_sheafClass _ _))))) _ ?_
  exact isZero_kernel_slicePoint hL hG hH hV ht J 𝒜 F ha n σ hy hx hg
    (hJ.mem_zeroCrystals hl) hn

end Kernels

variable [ConnectedSpace (PrimeSpectrum Hd)] {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)

include hH 𝒜 hGd hdual hη hS

/-- **The level of a colour**: the kernel of an irreducible representation vanishes at the chains
whose loops avoid a large level. -/
theorem exists_colourLevel : ∃ ρ : MatrixRealisation k H, ∀ {V₀ : FDComod.{u, u} k Hd}, Simple V₀ →
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {c₀ : SheafClasses BG},
      IsRepresentationClass η (degreeZero V₀) c₀ →
    ∀ {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌},
      sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) c₀ →
    ∀ {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
      {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
      {v₀ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
      (hv₀ : IsCorrespondenceSection
        (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X)
        (Limits.pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k))
        (moduleFamilyProj k) (colourChain.{u} 0) v₀),
      ((fibreMap S hS.1.choose _).app _ ((fromSpreadSheaves X BG 0).app _ O)).1.1 =
        ⟨_, v₀, hv₀⟩ →
    ∀ {v : (rootedCurveFibre L (identityOperation (moduleObject.{u + 1} 1))).obj}
      {a : Fin (besideColour.{u + 1} 1).points.index.card}
      (ha : actingInputs (mapOperation (colourAction.{u + 1} 0 id)) = {a})
      {x : testScheme (stepBundle ((forgetCurveRoots L _).obj v)).algebra ⟶ X}
      [Nonempty (StepLabel (endNode (colourAction.{u + 1} 0 id) a) ((forgetCurveRoots L _).obj v))]
      (hy : ∀ i, stepPoints (endNode (colourAction.{u + 1} 0 id) a) ((forgetCurveRoots L _).obj v)
        i = x)
      (σ : PointSection (stepBundle ((forgetCurveRoots L _).obj v)) x)
      {V : X.left.Opens} {t : Γ(X.left, V)} (hV : IsAffineOpen V) (ht : IsCoordinate X.hom t)
      (hx : ⊤ ≤ x.left ⁻¹ᵁ V) (c : (actionFibre L id).obj)
      (n : v ⟶ (lastChain L (colourAction.{u + 1} 0 id)).obj
        ((toRootedTarget (toEnd (colourAction.{u + 1} 0 id))).obj c))
      {g : LoopGroup k H ((actionFibre L id).p.obj c)},
      (lastClass ha hy σ hV ht hx).cls (lastPoint c n) = loopTorsorClass k H _ g →
        lastPoint c n ∈ avoiding (lastSlice (colourAction.{u + 1} 0 id) v)
            {y | (lastClass ha hy σ hV ht hx).level ρ N y} →
          IsZero ((chartRestriction c).obj (hoObj (chainSheaf hG hv₀ (e := id)))) := by
  have : Algebra.Smooth k H := hH.1
  have (Y : (smoothSeparatedFiniteType k).FullSubcategory) :
    HasDerivedCategory.{u + 1} (DModule Y.obj) := HasDerivedCategory.standard _
  obtain ⟨F⟩ := nonempty_adjointForm hH
  obtain ⟨E, hE, hloc, hpull, hEc, hE₀, hext, -⟩ := exists_monoidal_isCrystalComparison.{u + 1} k
  obtain ⟨ρ, hρ, J, hJ, hK⟩ := exists_constantKernel hH 𝒜 F (leftFibrations_chains (X := X) hH).1
    hGd hE hloc hpull hEc hE₀ hext hdual hη
  refine ⟨ρ, fun {V₀} hV₀ => ?_⟩
  obtain ⟨μ, hμ, -⟩ := ((representationsOfReductiveGroups_proved k Hd _ hGd Pd.toBorelTorus).2.1 V₀
    hV₀).2.1
  obtain ⟨N₀, hN₀⟩ := ρ.exists_isBounded (P.toBorelTorus.loopPoint μ.toAddMonoidHom)
  exact ⟨N₀, fun N hN _ hc₀ _ hO _ _ _ _ hv₀ h₀ _ _ ha _ _ hy σ _ _ hV ht hx _ n _ hg hn =>
    isZero_chainSheaf 𝒜 hv₀ (hJ hV₀ hμ hV ht) (hN₀.mono hN) (hK S hS V₀ hV₀) hc₀ hO h₀
      ha hy σ hx n hg hn⟩

end SatakeTheory.MainEquivalence

end
