import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.SatakeFactors
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.TwoCharts

/-!
# Satake functors are full and faithful on representations

Over two affine opens with coordinates, which cover the curve, the maps between the values of a
Satake functor at two representations are those between the representations.  Maps of such crystals
are equal if they are equal over both opens, so this holds over the curve too.

## Main result

* `SatakeTheory.OpenWindow.isFullyFaithful_satake`
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsSpectral
  DerivedGeometry LanglandsTheory SSet InfinityCat Simplicial MonoidalCategory Limits
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback restrictPointsLift)
open DerivedGeometry.Prestack (pullbackClass sheafClass)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (identity)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open SatakeTheory.OneLabel SatakeTheory.LocalHecke

namespace SatakeTheory.OpenWindow

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

/-- Two maps with one image under a functor have one image under its composites. -/
theorem map_eq_map_of_comp {C D E : Type*} [Category* C] [Category* D] [Category* E] {G : C ⥤ D}
    {K : D ⥤ E} {T : C ⥤ E} (h : G ⋙ K = T) {M N : C} {f g : M ⟶ N} (e : G.map f = G.map g) :
    T.map f = T.map g := by
  subst h
  exact congrArg K.map e

section Glue

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hH : IsReductive k H} {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Maps of crystals that are equal over an open are equal over a smaller one. -/
theorem map_chainsInι_eq_of_le {V V' : X.left.Opens} (h : V' ≤ V)
    {M N : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))} {f g : M ⟶ N}
    (e : (hoPullback (chainsInι hL V)).map f = (hoPullback (chainsInι hL V)).map g) :
    (hoPullback (chainsInι hL V')).map f = (hoPullback (chainsInι hL V')).map g :=
  let t : (chainsIn hL V').toBasedCategory ⥤ᵇ (chainsIn hL V).toBasedCategory :=
    restrictPointsLift (chainsInι hL V') fun a i => (a.property i).trans fun _ hx => h hx
  map_eq_map_of_comp (LanglandsTheory.hoPullback_comp t (chainsInι hL V)) e

/-- **Maps of crystals that are perverse over two opens** are seen there. -/
theorem eq_of_map_chainsIn {V₁ V₂ : X.left.Opens} (hV : V₁ ⊔ V₂ = ⊤) (hV₁ : IsAffineOpen V₁)
    (hV₂ : IsAffineOpen V₂) {s₁ : Γ(X.left, V₁)} {s₂ : Γ(X.left, V₂)} (hs₁ : IsCoordinate X.hom s₁)
    (hs₂ : IsCoordinate X.hom s₂)
    {M N : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    (hM₁ : IsPerverseIn V₁ hH 𝒜 F hL M) (hN₁ : IsPerverseIn V₁ hH 𝒜 F hL N)
    (hM₂ : IsPerverseIn V₂ hH 𝒜 F hL M) (hN₂ : IsPerverseIn V₂ hH 𝒜 F hL N) {f g : M ⟶ N}
    (h₁ : (hoPullback (chainsInι hL V₁)).map f = (hoPullback (chainsInι hL V₁)).map g)
    (h₂ : (hoPullback (chainsInι hL V₂)).map f = (hoPullback (chainsInι hL V₂)).map g) : f = g := by
  have hM {V : X.left.Opens} (h : IsPerverseIn V hH 𝒜 F hL M) :
      (dmodPullback (chartChains hL V hH 𝒜 F)).app _ M.as.as ∈
        leftOrthogonal _ {N | HasChartBound _ 1 N} := by
    rw [dmodPullback_comp_eq]
    exact fun N hN N' hN' => h.subsingleton_hom N' ((hasChartBound_iff_of_isSuspension hN').1
      ((sub_add_cancel (1 : ℤ) 1).symm ▸ hN))
  have hN {V : X.left.Opens} (h : IsPerverseIn V hH 𝒜 F hL N) :
      HasChartBound _ 1 ((dmodPullback (chartChains hL V hH 𝒜 F)).app _ N.as.as) := by
    rw [dmodPullback_comp_eq]
    exact h.hasChartBound
  exact eq_of_map_chartChains hL hH 𝒜 F hV hV₁ hV₂ hs₁ hs₂ (hM hM₁) (hN hN₁) (hM hM₂) (hN hN₂)
    (map_eq_map_of_comp (LanglandsTheory.hoPullback_comp _ _) h₁)
    (map_eq_map_of_comp (LanglandsTheory.hoPullback_comp _ _) h₂)

end Glue

section Full

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hH : IsReductive k H} {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {σ : MatrixRealisation k H}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (schemePrestack Y.obj)}
variable (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, Nonempty
    ((E Y).obj ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
      hoObj (Prestack.structureSheaf (schemePrestack Y.obj).deRham)))
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (Prestack.underlyingPullback
          ((Prestack.schemeDeRham k).map f.hom))).toFunctor))
  (hext : TakesExternalFunctors E) (hσ : IsSelfDual σ)
  (hdec : σ.IsSumOfIntersectionCohomologyAtLevels P)
  {L : LatticeCrystals σ (P := σ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (σ.ambientInclusion N k))
    fun _ _ => LanglandsSatake.isSatakeModule_pushforward σ hH}
  (hLE : L.crystal = levelCrystal σ P E)
  [InnerFibration (automorphicFamily.proj k H X)]
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {A : Type u} [CommRing A] [HopfAlgebra k A] {Pd : BorelTorus k A (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k A ⟶ BG.obj}
  {R : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (representationFamily.proj X BG))}
  (hR : ∀ V : FDComod.{u, u} k A, ∃ v : (representationFamily X BG) _⦋0⦌,
    R.toFunctor.obj V = HomotopyCategory.mk v ∧
      IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)
  {S S₀ : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : HasSatakeValues P Pd η S) (hS₀ : HasSatakeValues P Pd η S₀)
  {hT : mapHomotopyCategory ((truncation 2).map S) ⋙ twistedIndex k H X =
    indexFunctor (representationFamily.proj X BG)} {hk hP hQ}
  {hT₀ : mapHomotopyCategory ((truncation 2).map S₀) ⋙ twistedIndex k H X =
    indexFunctor (representationFamily.proj X BG)} {hk₀ hP₀ hQ₀}
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X)) (hHd : HopfAlgebra.IsReductive k A)
  [ConnectedSpace (PrimeSpectrum A)] (hη : IsClassifyingStack k A η)
  (hRs : ∀ V (c : k), R.toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c)
  (hval : ∀ l, P.IsDominant l → ∃ (W : FDComod.{u, u} k A) (N : σ.SatakeCategory P)
    (e : (mapHomotopyCategory ((truncation 2).map (automorphicFamily k H X).ι)).obj
      ((R.map hT₀ hk₀ hP₀ hQ₀).toFunctor.obj W) ≅ (stepSheaf hH 𝒜 F hL).obj
        ((L.toCrystals (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj N)),
    Simple W ∧ σ.IsIntersectionCohomologySystem P l N ∧
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps.{u + 1} 1)) e.hom)
  (hone : ∃ (N : σ.SatakeCategory P)
    (e : (mapHomotopyCategory ((truncation 2).map (automorphicFamily k H X).ι)).obj
      ((R.map hT₀ hk₀ hP₀ hQ₀).toFunctor.obj (𝟙_ _)) ≅ (stepSheaf hH 𝒜 F hL).obj
        ((L.toCrystals (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj N)),
    σ.IsIntersectionCohomologySystem P 0 N ∧
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps.{u + 1} 1)) e.hom)

include hE₀ hE hloc hpull hext hσ hdec hLE hR hS hS₀ hval hHd hη hRs hone in
/-- **A Satake functor is full and faithful on representations**, at one point of the curve. -/
theorem isFullyFaithful_satake
    (hcomp : ∀ s, SSet.IsCocomplete.{u} (fibre (representationFamily.proj X BG) s : SSet.{u + 1}))
    (hr : IsCoCartesianFibration (representationFamily.proj X BG))
    [PreservesFiniteCoproducts R.toFiber]
    (hG : (R.map hT₀ hk₀ hP₀ hQ₀).IsFullyFaithful)
    (hGu : (R.map hT₀ hk₀ hP₀ hQ₀).KeepsUnits (hasTuples_automorphicFamily hH hA)) :
    (R.map hT hk hP hQ).IsFullyFaithful := by
  have := hr.1
  have := quasicategory_of_innerFibration (representationFamily.proj X BG)
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  let T := R.map hT hk hP hQ
  let G := R.map hT₀ hk₀ hP₀ hQ₀
  have := OneLabelFunctor.preservesFiniteCoproducts_map hS.1 hcomp R hT hk hP hQ
  have := fun U => preservesFiniteCoproducts_crystalsIn hL U
  have hTU (U : X.left.Opens) : PreservesFiniteCoproducts (T.toFiber ⋙ crystalsIn hL U) :=
    ⟨fun _ => inferInstance⟩
  have uT : IsChainUnit hL hH ((stepCrystals hL).obj (T.toFiber.obj (𝟙_ _))).as.as :=
    isChainUnit_satake hL hH hS hη hR
  have uG : IsChainUnit hL hH ((stepCrystals hL).obj (G.toFiber.obj (𝟙_ _))).as.as :=
    isChainUnit_satake hL hH hS₀ hη hR
  obtain ⟨i⟩ := nonempty_iso_of_isChainUnit uT uG (negatedSteps_stepCrystals hL hH _)
    (negatedSteps_stepCrystals hL hH _)
  let e : T.toFiber.obj (𝟙_ _) ≅ G.toFiber.obj (𝟙_ _) := (stepCrystals hL).preimageIso i
  have hTu : T.KeepsUnits (hasTuples_automorphicFamily hH hA) :=
    OneLabelFunctor.KeepsUnits.of_iso hGu (Functor.Fiber.fiberInclusion.mapIso e) e.hom.2
  let _ : RightRigidCategory (FDComod.{u, u} k A) :=
    { rightDual := fun M => (FDComod.nonempty_hasRightDual M).some }
  let _ : RigidCategory (FDComod.{u, u} k A) := BraidedCategory.rigidCategoryOfRightRigidCategory
  obtain ⟨V₁, V₂, s₁, s₂, s, x, hV, h₁, h₂, h, hs₁, hs₂, hs, hx⟩ := exists_two_isCoordinate X
  have hf {U : X.left.Opens} (hU : IsAffineOpen U) {s : Γ(X.left, U)} (hs : IsCoordinate X.hom s)
      (hxU : Set.range x.left ⊆ U) : T.IsFullyFaithfulIn hL U :=
    isFullyFaithfulIn hL hH hA hHd hTu hU (bijective_crystalsIn_map_unit hL hRs hS.1.choose
      hS₀.1.choose hS.2.1 hS₀.2.1 uT hG e hU hxU)
      (subsingleton_satake hE₀ hE hloc hpull hext hσ hdec hLE hR hS hS₀ hHd hη hval hone hU hs)
  intro V W g hg
  let g' : T.toFiber.obj V ⟶ T.toFiber.obj W := ⟨g, hg⟩
  obtain ⟨f₁, e₁⟩ := (hf h₁ hs₁ (fun _ hy => (hx hy).1) V W).2 ((crystalsIn hL V₁).map g')
  obtain ⟨f₂, e₂⟩ := (hf h₂ hs₂ (fun _ hy => (hx hy).2) V W).2 ((crystalsIn hL V₂).map g')
  have e : f₁ = f₂ := (hf h hs hx V W).1 ((map_chainsInι_eq_of_le inf_le_left e₁).trans
    (map_chainsInι_eq_of_le inf_le_right e₂).symm)
  have hp {U : X.left.Opens} (hU : IsAffineOpen U) (V) :=
    isPerverseIn_satake (hT := hT) (hk := hk) (hP := hP) (hQ := hQ) (hH := hH) (𝒜 := 𝒜)
      (F := F) (hL := hL) hU hR hS V
  have key : T.toFiber.map f₁ = g' := (stepCrystals hL).map_injective
    (eq_of_map_chainsIn hV h₁ h₂ hs₁ hs₂ (hp h₁ V) (hp h₁ W) (hp h₂ V) (hp h₂ W) e₁ (e ▸ e₂))
  exact ⟨f₁, congrArg Subtype.val key, fun f hf' => (hf h₁ hs₁ (fun _ hy => (hx hy).1) V W).1
    (congrArg (crystalsIn hL V₁).map (Subtype.ext (hf'.trans (congrArg Subtype.val key).symm)))⟩

end Full

end SatakeTheory.OpenWindow

end
