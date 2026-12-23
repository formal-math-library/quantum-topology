import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.CouniversalTuples
import Canon.Lemmas.SatakeTheory.Existence.KeptClasses
import Canon.Lemmas.SatakeTheory.Tori.Orbit.FamilyValues
import Canon.Lemmas.SatakeTheory.Tori.Orbit.SplitEdges

/-!
# Direct images of coCartesian edges of sheaves with a datum

Let a space of points over operations be the product of another one with a prestack along whose
products pullback of sheaves is fully faithful.  The right adjoint of pullback over the operators
keeps the coCartesian edges out of a sheaf over an operator if at most one of the sheaves at the
inputs of each output is not pulled back.

## Main results

* `MainEquivalence.full_and_faithful_tuplePullback`
* `MainEquivalence.isCoCartesianEdge_rightAdjoint_pullback`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsSpectral LanglandsTheory SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence LanglandsStatement
open DerivedGeometry.Prestack (Hom.points dgPoints.algebra)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace MainEquivalence

/-- Families of fully faithful functors are fully faithful. -/
theorem full_and_faithful_pi {I : Type*} {C D : I → Type*} [∀ i, Category* (C i)]
    [∀ i, Category* (D i)] {F : ∀ i, C i ⥤ D i} (h : ∀ i, (F i).Full ∧ (F i).Faithful) :
    (Functor.pi F).Full ∧ (Functor.pi F).Faithful where
  left := ⟨fun f => ⟨fun i => ((h i).1.map_surjective (f i)).choose,
    funext fun i => ((h i).1.map_surjective (f i)).choose_spec⟩⟩
  right := ⟨fun e => funext fun i => (h i).2.map_injective (congrFun e i)⟩

section Tuples

variable {O B : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {B E W M : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{u + 1}}
  {ω' : M ⟶ nerve (Operation π)} {β' : M ⟶ B} (g : M ⟶ W) (hω : g ≫ ω = ω') (hβ : g ≫ β = β')

/-- Sections over a tuple go to the family naturally in the points. -/
theorem toFamily_pullback (σ₀ : ComposableArrows O 0) :
    toFamily ω β p σ₀ ≫ correspondenceFamily.pullback p g hω hβ =
      LanglandsTheory.Sections.pullbackSections p σ₀ g hω hβ ≫ toFamily ω' β' p σ₀ := by
  refine ((Subcomplex.lift_ι _ _).symm =≫ _).trans ((Category.assoc _ _ _).trans
    ((_ ≫= (Straightening.fibreMap_ι _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((LanglandsTheory.Sections.toFibre_fibreMap p σ₀ g hω hβ =≫ _).trans
        ((Category.assoc _ _ _).trans (_ ≫= Subcomplex.lift_ι _ _))))))

end Tuples

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)] {A C : Prestack k}
  {d : C ⟶ A} (hd : IsPerfectCover d)
  (hA : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k)) (dgPoints.algebra A))
  {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W M : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {ω' : M ⟶ nerve (Operation π)}
  {a' : M ⟶ animatedAlgebras k} {g : M ⟶ W} (hω : g ≫ ω = ω') (ha : g ≫ a = a')
  (hW : SSet.leftFibrations (lift ω a)) (hM : SSet.leftFibrations (lift ω' a')) {b : M ⟶ A.points}
  (sq : IsPullback b g A.proj a)
  (hfull : ∀ {D D' : Prestack k} {r : D' ⟶ A} {e : D' ⟶ D},
    IsPullback (Hom.points r) (Hom.points e) A.proj D.proj →
      (colourPullback e).Full ∧ (colourPullback e).Faithful) (hg : IsAlgebraDatum g a)
  {hE : Quasicategory (operationSheaves ω a)} {hE' : Quasicategory (operationSheaves ω' a')}
  {G : (⟨_, hE'⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hE⟩} (adj : InfinityCat.Adjunction
    (ObjectProperty.homMk (correspondenceFamily.pullback (moduleFamilyProj k) (dgPointsOverMap g ha)
      (dgPointsOverMap_operation hω ha) (Limits.pullback.lift_snd _ _ _))) G)
  (hadj : adj.IsOver (correspondenceFamily.proj _ _ _) (correspondenceFamily.proj _ _ _))
  (hq : IsCoCartesianFibration (correspondenceFamily.proj
    (Limits.pullback.fst a (toAnimated k) ≫ ω) (Limits.pullback.snd a (toAnimated k))
      (moduleFamilyProj k)))
  (hq' : IsCoCartesianFibration (correspondenceFamily.proj
    (Limits.pullback.fst a' (toAnimated k) ≫ ω') (Limits.pullback.snd a' (toAnimated k))
      (moduleFamilyProj k)))
  (hF : ∀ e, IsCoCartesianEdge (correspondenceFamily.proj _ _ _) e →
    IsCoCartesianEdge (correspondenceFamily.proj _ _ _)
      ((correspondenceFamily.pullback (moduleFamilyProj k) (dgPointsOverMap g ha)
        (dgPointsOverMap_operation hω ha) (Limits.pullback.lift_snd _ _ _)).app _ e))
  (hu : ∀ e, IsUniversalEdge (Limits.pullback.fst a' (toAnimated k) ≫ ω')
    (Limits.pullback.snd a' (toAnimated k)) (moduleFamilyProj k) e →
      IsCoCartesianEdge (correspondenceFamily.proj _ _ _) e)
  {Y Z : O} {f : Y ⟶ Z} (hU : ∀ c, HasAdjointablePush hW (toOutputPosition f c))

include hW hM sq hfull in
omit [Quasicategory (DGAlgebra k)] in
/-- Pullback of sheaves over a tuple is fully faithful. -/
theorem full_and_faithful_tuplePullback (Y : O) :
    (tuplePullback hω ha Y).Full ∧ (tuplePullback hω ha Y).Faithful := by
  have h₁ : (Functor.pi' fun i => valueAtPosition hW (Y := Y) i).IsEquivalence :=
    isEquivalence_pi'_sheavesOver hW Y
  have h₂ : (Functor.pi' fun i => valueAtPosition hM (Y := Y) i).IsEquivalence :=
    isEquivalence_pi'_sheavesOver hM Y
  let α : tuplePullback hω ha Y ⋙ (Functor.pi' fun i => valueAtPosition hM (Y := Y) i) ≅
      (Functor.pi' fun i => valueAtPosition hW (Y := Y) i) ⋙
        Functor.pi fun i => positionPullback hω ha hW hM i :=
    NatIso.pi' fun i => (nonempty_tuplePullback_comp hω ha hW hM Y i).some
  obtain ⟨h₃, h₄⟩ := full_and_faithful_pi (F := fun i => positionPullback hω ha hW hM (Y := Y) i)
    fun i => full_and_faithful_sheafPullback (hfull
      (SatakeTheory.MainEquivalence.exists_isPullback_operationPrestackMap hω ha hW hM sq
        (LanglandsTheory.Sections.positionOperation (.mk₀ Y) i)).choose_spec.2)
  have : (tuplePullback hω ha Y ⋙ (Functor.pi' fun i => valueAtPosition hM (Y := Y) i)).Full :=
    .of_iso α.symm
  have : (tuplePullback hω ha Y ⋙ (Functor.pi' fun i => valueAtPosition hM (Y := Y) i)).Faithful :=
    .of_iso α.symm
  exact ⟨.of_comp_faithful _ (Functor.pi' fun i => valueAtPosition hM (Y := Y) i),
    .of_comp _ (Functor.pi' fun i => valueAtPosition hM (Y := Y) i)⟩

include sq hd hA hfull hg hadj hq hq' hF hu hU in
/-- **Push-forward keeps the coCartesian edges** out of a sheaf over an operator if at most one of
the sheaves at the inputs of each output is not pulled back. -/
theorem isCoCartesianEdge_rightAdjoint_pullback
    {v : (sheavesOver ω' a' (.mk₀ Y) : SSet.{u + 1}) _⦋0⦌} {y : (operationSheaves ω' a') _⦋0⦌}
    {e : Edge ((toFamily _ _ _ _).app _ v) y} (he : IsCoCartesianEdge
      (correspondenceFamily.proj (Limits.pullback.fst a' (toAnimated k) ≫ ω')
        (Limits.pullback.snd a' (toAnimated k)) (moduleFamilyProj k)) e.edge)
    (hf : (correspondenceFamily.proj _ _ _).app _ e.edge = ComposableArrows.mk₁ f)
    (hv : ∀ ⦃i j c⦄, positionMap π f i = some c → positionMap π f j = some c →
      ¬ IsPulledBackAt hω ha hW hM (.mk v) i → ¬ IsPulledBackAt hω ha hW hM (.mk v) j → i = j) :
    IsCoCartesianEdge (correspondenceFamily.proj (Limits.pullback.fst a (toAnimated k) ≫ ω)
      (Limits.pullback.snd a (toAnimated k)) (moduleFamilyProj k)) (G.hom.app _ e.edge) := by
  have := hq.1
  have := hq'.1
  obtain ⟨T, E, hE, hE₀, hE₁, hEu, hT⟩ :=
    IsAlgebraDatum.exists_transport hd hA hω ha hW hM sq hfull hg hU
  obtain ⟨σ, hσ, -⟩ := exists_natTrans_of_coCartesianHomotopy
    (q := correspondenceFamily.proj (Limits.pullback.fst a' (toAnimated k) ≫ ω')
      (Limits.pullback.snd a' (toAnimated k)) (moduleFamilyProj k)) (f := f) (H := E)
    ⟨hE, fun l => hu _ (hEu l)⟩ (congrArg mapHo hE₀.symm)
      ((SegalFibration.mapHo_comp _ _).symm.trans (congrArg mapHo hE₁.symm))
  let Φ : ((truncation 2).obj (sheavesOver ω a (.mk₀ Z))).HomotopyCategory ⥤
    ((truncation 2).obj (sheavesOver ω' a' (.mk₀ Z))).HomotopyCategory := tuplePullback hω ha Z
  have : Φ.Full := (full_and_faithful_tuplePullback hω ha hW hM sq hfull Z).1
  have : Φ.Faithful := (full_and_faithful_tuplePullback hω ha hW hM sq hfull Z).2
  have hP := correspondenceFamily.pullback_proj (moduleFamilyProj k) (dgPointsOverMap g ha)
    (dgPointsOverMap_operation hω ha) (Limits.pullback.lift_snd _ _ _)
  refine SegalFibration.isCoCartesianEdge_of_isStronglyCocartesian hq (e.map G.hom) f (he := ?_)
  refine keepsAt_rightAdjoint (Φ := tuplePullback hω ha Y) (Φ' := Φ) adj.homotopyCategoryAdjunction
    ?_ ?_ ?_ ?_ (hasLifts_indexFunctor hq) (isFibreModel_toFamily Y) (isFibreModel_toFamily Z)
      (isFibreModel_toFamily Y) (isFibreModel_toFamily Z) ?_ ?_ hσ (fun m => σ.naturality m)
        (fun u c hc => hT c hc hv) _ (IsCoCartesianEdge.isStronglyCocartesian_homMk he f hf)
  · exact (SegalFibration.mapHo_comp_indexFunctor _ _).trans (congrArg indexFunctor hP)
  · intro y
    have h := isHomLift_counit (γ := 𝟙 _) hadj (Category.id_comp _) y
    rw [SegalFibration.mapHo_comp_indexFunctor, Category.id_comp] at h
    exact h
  · exact (SegalFibration.mapHo_comp_indexFunctor _ _).trans (congrArg indexFunctor hadj.2.1)
  · exact fun r s f x => KeepsTransports.keepsAt hq hP (fun e _ he => hF e he) x
  · exact (SegalFibration.mapHo_comp _ _).symm.trans ((congrArg mapHo
      (toFamily_pullback _ _ _ _)).trans (SegalFibration.mapHo_comp _ _))
  · exact (SegalFibration.mapHo_comp _ _).symm.trans ((congrArg mapHo
      (toFamily_pullback _ _ _ _)).trans (SegalFibration.mapHo_comp _ _))

end MainEquivalence

end
