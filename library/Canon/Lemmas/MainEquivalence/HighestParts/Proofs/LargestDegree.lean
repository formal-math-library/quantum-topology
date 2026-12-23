import Canon.Lemmas.LanglandsStatement.Satake.CellIntersectionCohomology
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.InducedLattices
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.InducedParts
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.TransversalShifts
import Canon.Lemmas.MainEquivalence.HighestParts.TransversalCells
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.Proofs.DetectedCrystals

/-!
# Crystals of intersection cohomology on induced bundles

Let `M` be a Levi subgroup of a reductive group `G` and `μ` a dominant coweight.  On bundles induced
from `M`, in the largest degree, the crystal of intersection cohomology of `μ` for `G` is that for
`M`, up to a shift by the difference of the dimensions of the two Schubert cells.

## Main results

* `MainEquivalence.exists_crystal_restrict_eq`: crystals of a closed subgroup on the lattices of the
  group.
* `MainEquivalence.isShift_inducedPart`: the part of the largest degree.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry SatakeTheory
open LanglandsStatement.MatrixRealisation SatakeTheory.Parabolic SatakeTheory.OneLabel InfinityCat
open ClassicalLanglands (IsIntermediateExtensionOfStructure pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι restrictPointsLift)
open DerivedGeometry.Prestack (QCoh underlyingPullback schemeDeRham)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open LanglandsTheory.Kashiwara (CutOut)

namespace MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

/-- Inverse images that are supported on a part of the points and agree there are isomorphic. -/
theorem nonempty_pullback_iso_of_restrictPoints {k : Type u} [Field k] [CharZero k]
    {P Q : ClassicalPrestack k} (F : P.toBasedCategory ⥤ᵇ Q.toBasedCategory)
    {L : ObjectProperty P.obj} (hL : ∀ {a b : P.obj}, (a ⟶ b) → L a → L b) {O : Set P.obj}
    (h : CutOut P {a | L a} O) {M N : Crystals Q} (hM : ZeroOver O ((crystalPullback F).obj M))
    (hN : ZeroOver O ((crystalPullback F).obj N))
    (e : Nonempty ((crystalPullback ((restrictPointsι P L hL).comp F)).obj M ≅
      (crystalPullback ((restrictPointsι P L hL).comp F)).obj N)) :
    Nonempty ((crystalPullback F).obj M ≅ (crystalPullback F).obj N) := by
  rw [crystalPullback_comp] at e
  exact nonempty_iso_of_restrictPoints hL h hM hN e

/-- Isomorphic inverse images stay isomorphic. -/
theorem nonempty_crystalPullback_comp_iso {k : Type u} [Field k] [CharZero k]
    {B C P Q : ClassicalPrestack k} (c : C.toBasedCategory ⥤ᵇ B.toBasedCategory)
    {F : B.toBasedCategory ⥤ᵇ P.toBasedCategory} {G : B.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    {M : Crystals P} {N : Crystals Q}
    (h : Nonempty ((crystalPullback F).obj M ≅ (crystalPullback G).obj N)) :
    Nonempty ((crystalPullback (c.comp F)).obj M ≅ (crystalPullback (c.comp G)).obj N) := by
  rw [crystalPullback_comp, crystalPullback_comp]
  exact h.map (crystalPullback c).mapIso

/-- The part of a crystal of one degree on chains of this degree. -/
theorem nonempty_pullback_iso_of_isInducedPart {k H L : Type u} [Field k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L] {x : L} {hx : IsGroupLikeElem k x} {d : ℤ}
    {φ : H →ₐc[k] L} {A : Crystals (loopPrestack k H (Fin 2))}
    {D : Crystals (loopPrestack k L (Fin 2))} (hD : IsInducedPart hx d φ A D)
    {B : ClassicalPrestack k}
    (F : B.toBasedCategory ⥤ᵇ (loopPrestack k L (Fin 2)).toBasedCategory)
    (hF : ∀ b, LoopChain.hasDegree x d (1 : Fin 2) 0 (F.obj b)) :
    Nonempty ((crystalPullback F).obj D ≅ (crystalPullback (F.comp
      (show (loopPrestack k L (Fin 2)).toBasedCategory ⥤ᵇ (loopPrestack k H (Fin 2)).toBasedCategory
        from LoopChain.induce φ (Fin 2)))).obj A) := by
  obtain ⟨e⟩ := hD.nonempty_iso
  let j : B.toBasedCategory ⥤ᵇ (degreeChains hx d (1 : Fin 2) 0).toBasedCategory :=
    restrictPointsLift F hF
  exact ⟨eqToIso (congrArg (fun G => G.obj D) (crystalPullback_comp j (restrictPointsι _ _
    (LoopChain.hasDegree.map hx)))) ≪≫ (crystalPullback j).mapIso e ≪≫
      eqToIso (congrArg (fun G => G.obj A) (crystalPullback_comp j
        (induceDegree hx d φ (1 : Fin 2) 0))).symm⟩

/-- Crystals of intermediate extensions on equal varieties. -/
theorem exists_heq_single_of_eq {k : Type u} [Field k] [CharZero k]
    [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
    {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
      SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
    {Y Y' : (smoothSeparatedFiniteType k).FullSubcategory} (h : Y' = Y)
    {C' : Set Y'.obj.left} {C : Set Y.obj.left} (hC : HEq C' C) {M : DModule Y'.obj}
    (hM : IsIntermediateExtensionOfStructure Y'.obj C' M.obj) (d : ℤ) :
    ∃ M' : DModule Y.obj, IsIntermediateExtensionOfStructure Y.obj C M'.obj ∧
      HEq ((E Y').obj ((DerivedCategory.singleFunctor _ d).obj M))
        ((E Y).obj ((DerivedCategory.singleFunctor _ d).obj M')) := by
  subst h
  obtain rfl := eq_of_heq hC
  exact ⟨M, hM, HEq.rfl⟩

/-- The crystals of intersection cohomology of a closed subgroup as crystals on the varieties of
lattices of the group. -/
theorem exists_crystal_restrict_eq {k H L : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] [CommRing L] [HopfAlgebra k L] {φ : H →ₐc[k] L}
    (hφ : Function.Surjective φ) {T' : BorelTorus k L Λ} (σ : MatrixRealisation k H) {μ : Λ →+ ℤ}
    [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
    {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
      SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
    {hP' : ∀ N M, (σ.restrict hφ).IsSatakeModule T' N M → (σ.restrict hφ).IsSatakeModule T' (N + 1)
      ((pushforwardDModule ((σ.restrict hφ).ambientInclusion N k)).obj M)}
    {S' : LatticeCrystals (σ.restrict hφ) (P := (σ.restrict hφ).IsSatakeModule T')
      (F := fun N => pushforwardDModule ((σ.restrict hφ).ambientInclusion N k)) hP'}
    (hS' : S'.crystal = levelCrystal (σ.restrict hφ) T' E) {n : ℕ}
    (M : ((σ.restrict hφ).IsSatakeModule T' n).FullSubcategory)
    (hM : (σ.restrict hφ).IsIntersectionCohomology T' n μ M.obj) :
    ∃ M' : DModule (ambientSmooth σ n).obj,
      IsIntermediateExtensionOfStructure (ambientSmooth σ n).obj
        ((σ.restrict hφ).schubertCell T' n μ) M'.obj ∧
      (S'.crystal n).obj M = (E (ambientSmooth σ n)).obj
        ((DerivedCategory.singleFunctor _ (levelDegree σ n)).obj M') := by
  obtain ⟨M', h, h'⟩ := exists_heq_single_of_eq (E := E)
    (show ambientSmooth (σ.restrict hφ) n = ambientSmooth σ n from rfl)
    (C := (σ.restrict hφ).schubertCell T' n μ) HEq.rfl (M := satakeModule M) hM.2
    (levelDegree (σ.restrict hφ) n)
  refine ⟨M', h, ?_⟩
  rw [crystal_obj_eq hS' M]
  exact eq_of_heq h'

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : BorelTorus k H Λ} {l : Λ →+ ℤ} (hl : T.IsDominant l) {L : Type u} [CommRing L]
  [HopfAlgebra k L] [ConnectedSpace (PrimeSpectrum L)] (hM : IsReductive k L) {φ : H →ₐc[k] L}
  (hφ : Function.Surjective φ) (hker : RingHom.ker φ = fixedIdeal (innerAction T.torus) l)
  {T' : BorelTorus k L Λ} (hT : T'.torus.comp φ = T.torus)
  (hpos : T'.positiveRoots = {α ∈ T.positiveRoots | l α = 0}) (σ : MatrixRealisation k H)
  {μ : Λ →+ ℤ} (hμ : T.IsDominant μ)

variable {χ : Λ} (hχ : ∀ α ∈ T.positiveRoots, ∀ c, T.IsCoroot α c → 0 ≤ c χ ∧ (c χ = 0 ↔ l α = 0))
  {x : L} (hx : IsGroupLikeElem k x) (hxχ : T'.torus x = .single χ 1)
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  {hP : ∀ N M, σ.IsSatakeModule T N M →
      σ.IsSatakeModule T (N + 1) ((pushforwardDModule (σ.ambientInclusion N k)).obj M)}
  {S : LatticeCrystals σ (P := σ.IsSatakeModule T)
    (F := fun N => pushforwardDModule (σ.ambientInclusion N k)) hP}
  (hS : S.crystal = levelCrystal σ T E)
  {hP' : ∀ N M, (σ.restrict hφ).IsSatakeModule T' N M → (σ.restrict hφ).IsSatakeModule T' (N + 1)
      ((pushforwardDModule ((σ.restrict hφ).ambientInclusion N k)).obj M)}
  {S' : LatticeCrystals (σ.restrict hφ) (P := (σ.restrict hφ).IsSatakeModule T')
    (F := fun N => pushforwardDModule ((σ.restrict hφ).ambientInclusion N k)) hP'}
  (hS' : S'.crystal = levelCrystal (σ.restrict hφ) T' E)
  {A : σ.SatakeCategory T} (hA : σ.IsIntersectionCohomologySystem T μ A)
  {A' : (σ.restrict hφ).SatakeCategory T'}
  (hA' : (σ.restrict hφ).IsIntersectionCohomologySystem T' μ A')

include hH hl hM hker hT hpos hμ hE hloc hpull hS hS' hA hA' hχ hxχ

/-- **The part of the largest degree** of a crystal of intersection cohomology of `G` is that of
`M`, up to a shift. -/
theorem isShift_inducedPart {a : ℕ} (ha : (a : ℤ) = μ T.twoRho - μ T'.twoRho)
    {D : Crystals (loopPrestack k L (Fin 2))}
    (hD : IsInducedPart hx (μ χ) φ ((satakeCrystal S).obj A) D) :
    IsShift (QCoh (loopPrestack k L (Fin 2)).deRham : SSet.{u + 1}) a D.as.as
      ((satakeCrystal S').obj A').as.as := by
  obtain ⟨m, hm⟩ := id hA
  obtain ⟨m', hm'⟩ := id hA'
  let n := max (max m m') (max (LevelFunctors.start A) (LevelFunctors.start A'))
  have hn : LevelFunctors.start A ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn' : LevelFunctors.start A' ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have hIC := hm n ((le_max_left _ _).trans (le_max_left _ _))
  have hIC' := hm' n ((le_max_right _ _).trans (le_max_left _ _))
  let G₀ := framedToLoops k L 1
  obtain ⟨K, hK⟩ := exists_crystal_isShift a D
  refine (hK _).2 (nonempty_iso_satakeCrystal hM hE hS' ?_)
  -- the degree
  let P₁ : ObjectProperty (framedChains k L 1).obj := fun c =>
    LoopChain.hasDegree x (μ χ) (1 : Fin 2) 0 (G₀.obj c)
  have h₁ {a b : (framedChains k L 1).obj} (f : a ⟶ b) : P₁ a → P₁ b :=
    LoopChain.hasDegree.map hx (G₀.map f)
  have c₁ : CutOut (framedChains k L 1) {c | P₁ c} _ :=
    (cutOut_hasDegree hx (μ χ) (1 : Fin 2) 0).preimage G₀
  refine nonempty_pullback_iso_of_restrictPoints G₀ h₁ c₁ (zeroOver_of_isShift
    (isShift_crystalPullback G₀ ((hK K).2 ⟨Iso.refl _⟩)) ?_) ?_ ?_
  · exact zeroOver_crystalPullback (fun _ h => h) hD.zeroOver
  · exact zeroOver_crystalPullback (fun _ h => h)
      (zeroOver_hasDegree_satakeCrystal hH hM hφ hT hpos σ hμ hχ hx hxχ hE hS' hA')
  -- the level
  let I : (loopPrestack k L (Fin 2)).toBasedCategory ⥤ᵇ
      (loopPrestack k H (Fin 2)).toBasedCategory := LoopChain.induce φ (Fin 2)
  let F₁ := (restrictPointsι (framedChains k L 1) P₁ h₁).comp G₀
  let P₂ : ObjectProperty (restrictPoints (framedChains k L 1) P₁ h₁).obj := fun c =>
    ofLevel (BasedFunctor.id (loopPrestack k L (Fin 2)).toBasedCategory) (σ.restrict hφ) n 0 1
      (F₁.obj c)
  have h₂ {a b : (restrictPoints (framedChains k L 1) P₁ h₁).obj} (f : a ⟶ b) : P₂ a → P₂ b :=
    ofLevel_of_hom (F₁.map f)
  have c₂ : CutOut (restrictPoints (framedChains k L 1) P₁ h₁) {c | P₂ c} _ :=
    (cutOut_ofLevel (BasedFunctor.id (loopPrestack k L (Fin 2)).toBasedCategory)
      (σ.restrict hφ) n 0 1).preimage F₁
  have c₂' := (cutOut_ofLevel (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory)
      σ n 0 1).preimage (F₁.comp I)
  refine nonempty_pullback_iso_of_restrictPoints F₁ h₂ c₂ (zeroOver_of_isShift
    (isShift_crystalPullback F₁ ((hK K).2 ⟨Iso.refl _⟩)) ?_) ?_ ?_
  · obtain ⟨e⟩ := nonempty_pullback_iso_of_isInducedPart hD F₁ fun c => c.property
    refine (mem_zeroCrystals_iff.1 (mem_zeroCrystals_of_cutOut c₂' c₂ (fun c _ hc => ?_)
      (mem_zeroCrystals_iff.2 (zeroOver_crystalPullback (fun _ h => h) (mem_zeroCrystals_iff.1
        (S.supportedAt_toCrystals_of_start_le _ 0 1 hn)))))).of_iso e.symm
    exact (hasLevel_between_mapLoops_iff hφ σ _ _ _).1 hc
  · exact zeroOver_crystalPullback (fun _ h => h) (mem_zeroCrystals_iff.1
      (S'.supportedAt_toCrystals_of_start_le _ 0 1 hn'))
  -- the Schubert variety
  let ρ := σ.restrict hφ
  let F₂ := (restrictPointsι (restrictPoints (framedChains k L 1) P₁ h₁) P₂ h₂).comp F₁
  let c : (restrictPoints (restrictPoints (framedChains k L 1) P₁ h₁) P₂ h₂).toBasedCategory ⥤ᵇ
      (framedLines ρ n).toBasedCategory :=
    restrictPointsLift (hP := lineLevel_of_hom) ((restrictPointsι (restrictPoints
      (framedChains k L 1) P₁ h₁) P₂ h₂).comp (restrictPointsι (framedChains k L 1) P₁ h₁))
        fun b => lineLevel_iff.2 b.property
  let q : (restrictPoints (restrictPoints (framedChains k L 1) P₁ h₁) P₂ h₂).toBasedCategory ⥤ᵇ
      (schemePrestack (ambientSmooth σ n).obj).toBasedCategory :=
    c.comp (framedLinePoint ρ n).functor
  obtain ⟨M', hM', eM'⟩ := exists_crystal_restrict_eq hφ σ hS' ⟨_, LevelFunctors.mem hn'⟩ hIC'
  have eM := nonempty_crystalPullback_comp_iso c (S'.nonempty_framedLines_iso (R := k) hn')
  obtain ⟨eG⟩ := nonempty_crystalPullback_comp_iso c (nonempty_inducedLines_iso hφ S hn)
  obtain ⟨eD⟩ := nonempty_pullback_iso_of_isInducedPart hD F₂ fun b => b.obj.property
  rw [eM'] at eM
  rw [crystal_obj_eq hS] at eG
  have hμ' : T'.IsDominant μ := fun α hα => hμ α (hpos.subset hα).1
  have hC := σ.isLocallyClosed_schubertCell T (N := n) μ
  have hC' := ρ.isLocallyClosed_schubertCell T' (N := n) μ
  have hCi := σ.isIrreducible_schubertCell hH T hμ hIC.1
  have hCi' := ρ.isIrreducible_schubertCell hM T' hμ' hIC'.1
  have hTr := isTransversalPair_schubertCell hH hl hM hφ hker hT hpos σ hμ hIC.1 ha
    (ambientSmooth σ n).property
  have h₄ : IsShift (QCoh (restrictPoints (restrictPoints (framedChains k L 1) P₁ h₁)
      P₂ h₂).deRham : SSet.{u + 1}) a ((crystalPullback F₂).obj D).as.as
      ((crystalPullback F₂).obj ((satakeCrystal S').obj A')).as.as := by
    refine isShift_of_isTransversalPair (Y := ambientSmooth σ n) hE hloc hpull hC hCi hC' hCi' hIC.2
      hM' hTr (levelDegree σ n) q (fun b h => ?_) ⟨eD ≪≫ eG⟩ eM
    rw [closure_schubertCell hH T σ hμ] at h
    exact (range_framedLinePoint_subset hH hM hφ hT hpos σ hμ hχ hx hxχ hIC.1 (b := c.obj b)
      b.obj.property h).trans_eq (closure_schubertCell hM T' ρ hμ').symm
  exact IsShift.nonempty_iso (Prestack.isStableCategory_qcoh _) (Iso.refl _)
    (isShift_crystalPullback F₂ ((hK K).2 ⟨Iso.refl _⟩)) h₄

end MainEquivalence

end
