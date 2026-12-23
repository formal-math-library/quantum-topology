import Canon.Lemmas.MainEquivalence.Commutators.RelabelledActions
import Canon.Lemmas.MainEquivalence.Reducible.CouniversalLabels
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.CouniversalActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.KeptLifts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.HomotopyColours

/-!
# Values of colours with dualisable labels keep couniversal arrows

A map `Φ` from the family over the sources of a Satake map to the spectral family, on the parts
without scalars, keeps colours and colimits.  Let a colour with dualisable labels act on a module
that comes from a module `N₀` without labels.  If `Φ N₀ ⟶ N₀'` is couniversal, then so is the arrow
between the values, among the modules with the labels of the colour.  So the right adjoint of `Φ`
commutes with these actions.

## Main results

* `SatakeTheory.CoarseFunctor.isCouniversalOver_value`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory
  DerivedGeometry.Prestack SatakeTheory.ModuleFibre LanglandsSpectral SegalAction
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor)
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.MainEquivalence (IsCouniversalOver ModuleAction)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **Values of colours with dualisable labels** keep couniversal arrows.  The labels of the modules
`N` and `N'` go to `l`, and these modules come from modules without labels. -/
theorem isCouniversalOver_value (hG : HopfAlgebra.IsReductive k H)
    (hS : IsSatakeMap P Pd η S) (hη : IsClassifyingStack k Hd η)
    (hLS : IsPerfectArtinStack (localSystems X BG)) {χ : RatioFamily.{u, u + 1} L}
    {hχ : IsDetRatio χ}
    {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
    (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
    (hcc : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
      IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e))
    (hcolim : ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s))
    (hcol : AreNaturallyEquivalentOver (representationFamily.proj X BG)
      (Φ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S)) {m s : ℕ} {l : Fin s → Fin (m + 1)}
    {x : Labels.{u} m → sheafColours BG} (hx : ∀ i, ∃ A, Nonempty (ExactPairing (x i) A))
    {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = (spreadClass X fun i => toSkeleton (x i)))
    {N M : ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory}
    {V' : ((truncation 2).obj (representationFamily X BG)).HomotopyCategory}
    {N' M' : ((truncation 2).obj (plainPart (spectralFamily.proj X BG))).HomotopyCategory}
    (E : ModuleAction (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (plainProj (satakeFamily.proj hχ S)))
        (mapHo (pullback.fst _ _ ≫ pullback.snd _ S)) (id : Fin (m + 1) → Fin (m + 1)) l
          ((mapHo (fromSpreadSheaves X BG m ≫ (fibre _ _).ι)).obj (hoObj O)) N M)
    (E' : ModuleAction (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (plainProj (spectralFamily.proj X BG)))
        (mapHo (pullback.fst _ _ ≫ spectralFamily.keepColours X BG))
          (id : Fin (m + 1) → Fin (m + 1)) l V' N' M')
    {u : (mapHo Φ).obj E.pair ⟶ E'.pair}
    (hu : (indexFunctor (plainProj (spectralFamily.proj X BG))).IsHomLift
      (𝟙 (⟨wholeObj.{u} m, s⟩ : PlainOperator)) u)
    (hu' : IsIso ((mapHo (pullback.fst _ _ ≫ spectralFamily.keepColours X BG)).map u))
    {ν : (mapHo Φ).obj N ⟶ N'} (hν : (indexFunctor (plainProj (spectralFamily.proj X BG))).IsHomLift
      (𝟙 (PlainOperator.moduleObject s)) ν)
    {θ : (mapHo Φ).obj M ⟶ M'} (hθ : (indexFunctor (plainProj (spectralFamily.proj X BG))).IsHomLift
      (𝟙 (PlainOperator.moduleObject (m + 1))) θ)
    (h : (mapHo Φ).map E.module ≫ ν = u ≫ E'.module) (h' : (mapHo Φ).map E.value ≫ θ = u ≫ E'.value)
    -- the modules without labels
    {f : PlainOperator.moduleObject.{u + 1} 0 ⟶ PlainOperator.moduleObject s}
    (hf : f = relabelModule ⟨FinPtd.of 0, Fin.elim0⟩ Fin.elim0)
    {N₀ : ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory}
    {N₀' : ((truncation 2).obj (plainPart (spectralFamily.proj X BG))).HomotopyCategory}
    {a : N₀ ⟶ N} {b : N₀' ⟶ N'}
    (ha : (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsStronglyCocartesian f a)
    (hb : (indexFunctor (plainProj (spectralFamily.proj X BG))).IsStronglyCocartesian f b)
    {ν₀ : (mapHo Φ).obj N₀ ⟶ N₀'}
    (hν₀ : (indexFunctor (plainProj (spectralFamily.proj X BG))).IsHomLift
      (𝟙 (PlainOperator.moduleObject 0)) ν₀) (hab : (mapHo Φ).map a ≫ ν = ν₀ ≫ b)
    (hc : IsCouniversalOver (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (indexFunctor (plainProj (spectralFamily.proj X BG))) (mapHo Φ)
        (PlainOperator.moduleObject 0) ν₀) :
    IsCouniversalOver (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (indexFunctor (plainProj (spectralFamily.proj X BG))) (mapHo Φ)
        (PlainOperator.moduleObject (m + 1)) θ := by
  -- the families
  obtain ⟨hL, hC⟩ := leftFibrations_chains (X := X) hG
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hR := isCoCartesianFibration_representationFamily X BG
  have hQ := isCoCartesianFibration_satakeFamily hχ hS.1 (hC L χ hχ) hL hA
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have hq₁ : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (.of_hasPullback _ _) hQ
  have hq₂ : IsCoCartesianFibration (plainProj (spectralFamily.proj X BG)) :=
    .of_isPullback (.of_hasPullback _ _) hB
  have := hR.1
  have := hq₁.1
  have := hq₂.1
  have : Quasicategory (representationFamily X BG) := quasicategory_of_innerFibration
    (representationFamily.proj X BG)
  have : Quasicategory (plainPart (satakeFamily.proj hχ S)) := quasicategory_of_innerFibration
    (plainProj (satakeFamily.proj hχ S))
  have : Quasicategory (plainPart (spectralFamily.proj X BG)) := quasicategory_of_innerFibration
    (plainProj (spectralFamily.proj X BG))
  have hc₁ := isColouring_mapHo hq₁ hR (plainPart_colours (satakeFamily_colours_proj hχ hS.1))
    (isCoCartesianEdge_plainPart_colours hQ
      (isCoCartesianEdge_satakeFamily_colours hχ hS.1 (hC L χ hχ) hL hA))
    fun X => exists_value_satakeFamily hχ hS.1 (hC L χ hχ) hL hA X.toModule (fun _ => rfl)
      Function.bijective_id _
  have hc₂ := isColouring_mapHo hq₂ hR (plainPart_colours (spectralFamily.keepColours_proj X BG))
    (isCoCartesianEdge_plainPart_colours hB (isCoCartesianEdge_spectralFamily_keepColours X BG))
    fun Y => exists_value_spectralFamily X BG Y.toModule (fun _ => rfl) Function.bijective_id _
  have hΦ' : KeepsLifts (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (indexFunctor (plainProj (spectralFamily.proj X BG))) (𝟭 _) (mapHo Φ) :=
    keepsLifts_mapHo hq₁ (hΦ.trans (Category.comp_id _).symm) fun {e} he => hcc e he
  -- the modules with new labels
  let g : PlainOperator.moduleObject.{u + 1} s ⟶ PlainOperator.moduleObject (m + 1) :=
    relabelModule ⟨FinPtd.of 0, Fin.elim0⟩ l
  obtain ⟨N₁, a₁, ha₁⟩ := hc₁.exists_lift g (have := E.isStronglyCocartesian_module
    IsHomLift.codomain_eq _ (PlainOperator.toModule ⟨wholeObj.{u} m, s⟩) E.module)
  obtain ⟨N₁', b₁, hb₁⟩ := hc₂.exists_lift g (IsHomLift.codomain_eq _
    (𝟙 (PlainOperator.moduleObject s)) ν)
  obtain ⟨ν₁, ⟨hν₁, hν₂⟩, -⟩ := (hΦ'.isStronglyCocartesian ha₁).existsUnique_comp
    (Category.comp_id _) (hb₁.toIsHomLift.comp_left_id hν)
  obtain ⟨E₁, E₁', u₁, hu₁, hi, h₁, h₂⟩ := E.exists_relabel_hom hc₁ hc₂ hΦ' E' rfl ha₁ hb₁ hu hu'
    hν₁ hθ (by rw [Functor.map_comp, Category.assoc, hν₂, reassoc_of% h]) h'
  have e : f ≫ g = relabelModule ⟨FinPtd.of 0, Fin.elim0⟩ Fin.elim0 :=
    (congrArg (· ≫ g) hf).trans ((relabelModule_comp Fin.elim0 l).trans
      (congrArg (relabelModule _) (funext fun i => i.elim0)))
  have ha₂ := @Functor.IsStronglyCocartesian.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha ha₁
  have hb₂ := @Functor.IsStronglyCocartesian.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb hb₁
  exact isCouniversalOver_of_moduleAction hG hS hΦ hcc hcol hx hO E₁ E₁' hu₁ hi hν₁ hθ h₁ h₂
    (.of_newLabels hq₁ hq₂ hΦ hcc (keepsCouniversalArrows_satakeFamily hG hS hη hLS hΦ hcc hcolim
      hcol) e ha₂ hb₂ hν₀ hν₁ (by
        rw [Functor.map_comp, Category.assoc, hν₂, reassoc_of% hab]) hc)

end SatakeTheory.CoarseFunctor
