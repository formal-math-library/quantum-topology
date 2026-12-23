import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.MainEquivalence.Families.Proofs.FibreReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.PositionFibres
import Canon.Lemmas.MainEquivalence.Families.Proofs.SeenImages

/-!
# Maps and their readings over a tuple with one position

Let a full part of the sections on correspondences be a family over tuples.  Over a tuple with one
position it is read at the objects over the identity of this position, with their images.  If these
see all points there, then the readings are fully faithful, so maps over the tuple are the same as
their readings.

## Main results

* `SatakeTheory.MainEquivalence.descends_underPoint`: sections descend to the objects with their
  images.
* `SatakeTheory.MainEquivalence.readsMaps_of_isFullInclusion`: maps are the same as their readings.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory.Hecke SatakeTheory.CoarseFunctor
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq deRhamMap)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The fibres of a full part of a family are full. -/
theorem isFullInclusion_fibreMap {A X B : SSet.{u}} {q : X ⟶ B} {α : A ⟶ B} {m : A ⟶ X}
    (hm : IsFullInclusion m) (h : m ≫ q = α) (s : B _⦋0⦌) :
    IsFullInclusion (InfinityCat.fibreMap (p := α) (q := q) m h s) := by
  have e : InfinityCat.fibreMap (p := α) (q := q) m h s ≫ (fibre q s).ι = (fibre α s).ι ≫ m :=
    Subcomplex.lift_ι _ _
  have := hm.mono
  refine ⟨mono_of_mono_fac e, fun f hf => ?_⟩
  obtain ⟨g, hg⟩ := hm.exists_lift (f ≫ (fibre q s).ι) fun t =>
    (hf t).elim fun x hx => ⟨x.1, congrArg Subtype.val hx⟩
  refine ⟨Subcomplex.lift g (range_le_fibre _ _ _ ?_), (cancel_mono (fibre q s).ι).1 ?_⟩
  · rw [← h, ← Category.assoc, hg, Category.assoc, fibre_ι_comp, SSet.comp_const]
  · rw [Category.assoc, e, ← Category.assoc, Subcomplex.lift_ι, hg]

section Family

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {k : Type u} [CommRing k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  {F : Q ⥤ C} (hF : F ⋙ p = q) {A : SSet.{u + 1}} {α : A ⟶ nerve O} (hα : IsCoCartesianFibration α)
  (m : A ⟶ correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _)
    (moduleFamilyProj k)) (hm : m ≫ correspondenceFamily.proj _ _ _ = α)

/-- The homotopy category of a fibre is a fibre of the homotopy category. -/
theorem isFibreModel_fibre_ι {S : Type (u + 1)} [Category.{0} S] {q : A ⟶ nerve S}
    (hq : InnerFibration q) (s : (nerve S) _⦋0⦌) {t : S} (h : nerveEquiv s = t) :
    (indexFunctor q).IsFibreModel t (mapHo (fibre q s).ι) := by
  subst h
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective s
  exact isFibreModel_fibreHo (p := q) a

include hm in
/-- The fibre over a tuple lies over it. -/
theorem fibre_condition {ρ : Operation π} (σ₀ : ComposableArrows (RootTuple ρ) 0) :
    (SSet.const (σ₀ : (nerve (RootTuple ρ)) _⦋0⦌) :
        (fibre α (σ₀ ⋙ RootTuple.operator ρ) : SSet.{u + 1}) ⟶ _) ≫
        nerveMap (RootTuple.operator ρ) =
      ((fibre α (σ₀ ⋙ RootTuple.operator ρ)).ι ≫ m) ≫ correspondenceFamily.proj _ _ _ :=
  (Eq.trans (by rfl) (fibre_ι_comp α _).symm).trans
    ((congrArg (_ ≫ ·) hm.symm).trans (Category.assoc _ _ _).symm)

/-- **Maps in a family are given by their readings** if the reading is fully faithful on the
fibre. -/
theorem readsMaps_ofFamily {t : O} {r : Fin (π.obj t).card}
    {σ₀ : ComposableArrows (RootTuple (Operation.identity t r)) 0}
    (hσ : σ₀ = ComposableArrows.mk₀ (RootTuple.output _))
    (hτ : InnerFibration (constantFamily.proj (Prestack.dgPoints.algebra
      (imagedPrestack q hlift hfac (Operation.identity t r)).deRham) (moduleFamilyProj k)))
    {g : (fibre α (σ₀ ⋙ RootTuple.operator _) : SSet.{u + 1}) ⟶
      (fibre (constantFamily.proj (Prestack.dgPoints.algebra
        (imagedPrestack q hlift hfac (Operation.identity t r)).deRham) (moduleFamilyProj k))
          (σ₀ ⋙ RootTuple.part _) : SSet.{u + 1})}
    (hg : g ≫ (fibre _ _).ι = pullback.lift (SSet.const _) ((fibre α _).ι ≫ m)
      (fibre_condition m hm σ₀) ≫ imagedReading hc hF _)
    (hg₀ : (mapHo g).Full) (hg₁ : (mapHo g).Faithful)
    (z y : ((truncation 2).obj A).HomotopyCategory) :
    (ImagedReadings.ofFamily (hlift := hlift) (hfac := hfac) hc hF hα m hm).ReadsMaps r z y := by
  subst hσ
  have hι : (imagedIndex hlift hfac (Operation.identity t r)).IsFibreModel
      ((RootTuple.part _).obj (RootTuple.output _)) (mapHo (fibre (constantFamily.proj
        (Prestack.dgPoints.algebra (imagedPrestack q hlift hfac (Operation.identity t r)).deRham)
          (moduleFamilyProj k)) (ComposableArrows.mk₀ (RootTuple.output (Operation.identity t r)) ⋙
            RootTuple.part _)).ι) :=
    isFibreModel_fibre_ι hτ _ rfl
  refine ImagedReadings.readsMaps_of_isFibreModel r _ (isFibreModel_fibre_ι hα.1
    (ComposableArrows.mk₀ (RootTuple.output (Operation.identity t r)) ⋙ RootTuple.operator _) rfl)
      hι (mapHo g) ?_ z y
  have h : (SSet.const (ComposableArrows.mk₀ (RootTuple.output (Operation.identity t r))) :
      (fibre α (ComposableArrows.mk₀ (RootTuple.output (Operation.identity t r)) ⋙
        RootTuple.operator _) : SSet.{u + 1}) ⟶ _) ≫ nerveMap (RootTuple.operator _) =
          (fibre α _).ι ≫ α := (fibre_condition m hm _).trans
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hm))
  refine (congrArg (· ⋙ mapHo _) (comp_baseChangeHo (F' := mapHo (pullback.lift _ _ h)) _ hα ?_
    ?_)).trans ?_
  · exact ((SegalFibration.mapHo_comp_indexFunctor _ _).trans ((congrArg indexFunctor
      (pullback.lift_fst _ _ h)).trans (indexFunctor_const _))).symm
  · exact ((mapHo_comp _ _).symm.trans (congrArg mapHo (pullback.lift_snd _ _ h))).symm
  · refine (mapHo_comp _ _).symm.trans ((congrArg mapHo ?_).trans (mapHo_comp _ _))
    refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_) hg.symm)
    refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((pullback.lift_fst _ _ h).trans (pullback.lift_fst _ _ _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((pullback.lift_snd_assoc _ _ h _).trans (pullback.lift_snd _ _ _).symm))

end Family

section Full

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {k : Type u} [Field k] [CharZero k] {C Q : Type (u + 1)} [Category.{u} C] [Category.{u} Q]
  {p : C ⥤ Operation π × CommAlgCat.{u} k} {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {hlift' : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac' : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ C} (hF : F ⋙ p = q) (hW : SSet.leftFibrations (lift ω a))

include hW in
/-- **Sections descend to the objects over an operation with their images** at the operation. -/
theorem descends_underPoint {ρ : Operation π} (hi : ∀ R : CommAlgCat.{u} k, IsReduced R →
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (fibreFunctor F (𝟭 _) hF hlift' hfac'
      hlift hfac ρ) R)).IsEquivalence) :
    MarkedPair.Descends (moduleFamilyProj k) (lift (operationPoints.base
        (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _) ρ) (SSet.const (NFin.pt 1)))
      (underPoint (imagedFamily (hlift := hlift') (hfac := hfac') hc hF ρ) (Under.mk (𝟙 ρ))) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp := (isCoCartesianFamily_moduleFamilyProj k).1
  rw [underPoint_imagedFamily hc hlift hfac hF hW]
  refine (MarkedPair.descends_of_isIso hp.1 _).comp ?_
  have hb : (fibreSpaceIso hlift hfac hc hW ρ).hom ≫ lift (operationPoints.base
      (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _) ρ) (SSet.const (NFin.pt 1)) =
        lift (Prestack.dgPoints.algebra (operationFibre p hlift hfac ρ).deRham)
          (SSet.const (NFin.pt 1)) :=
    (comp_lift _ _ _).trans (congrArg₂ lift (fibreSpaceIso_hom_base hlift hfac hc hW ρ)
      (SSet.comp_const _ _))
  refine hb ▸ ModuleFibre.descends_deRhamMap hp.1 _ fun R hR => ?_
  have := isEquivalence_fibre_imagedAlong_of_isIso (p := q) (hlift := hlift') (hfac := hfac')
    (𝟙 ρ) R
  have := hi R hR
  exact (inferInstance : (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
    ((imagedAlong (𝟙 ρ)).comp (forgetImages q hlift' hfac' ρ)) R) ⋙ Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (fibreFunctor F (𝟭 _) hF hlift' hfac' hlift hfac ρ) R)).IsEquivalence)

include hlift hfac hW in
/-- **Maps in a full part of the sections are given by their readings** over a tuple with one
position, if all objects over its identity are read there. -/
theorem readsMaps_of_isFullInclusion {A : SSet.{u + 1}} {α : A ⟶ nerve O}
    (hα : IsCoCartesianFibration α)
    (m : A ⟶ correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _)
      (moduleFamilyProj k)) (hm : m ≫ correspondenceFamily.proj _ _ _ = α)
    (hfull : IsFullInclusion m) {t : O} {r : Fin (π.obj t).card} (hr : ∀ s, s = r)
    (hi : ∀ R : CommAlgCat.{u} k, IsReduced R → (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (fibreFunctor F (𝟭 _) hF hlift' hfac' hlift hfac
        (Operation.identity t r)) R)).IsEquivalence)
    (z y : ((truncation 2).obj A).HomotopyCategory) :
    (ImagedReadings.ofFamily (hlift := hlift') (hfac := hfac') hc hF hα m hm).ReadsMaps r z y := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp := (isCoCartesianFamily_moduleFamilyProj k).1
  have hpart := hasPartitionExtensions_moduleFamilyProj k
  have h₁ : InnerFibration (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd _ _) (moduleFamilyProj k)) :=
    innerFibration_proj_of_leftFibration _ _ (LanglandsTheory.leftFibrations_dgLift hW) hp hpart
  have h₂ : InnerFibration (constantFamily.proj (Prestack.dgPoints.algebra (imagedPrestack q hlift'
      hfac' (Operation.identity t r)).deRham) (moduleFamilyProj k)) :=
    (isSymmetricMonoidal_constantFamily (Prestack.leftFibrations_dgPointsAlgebra _) hp hpart).1.1
  let P := imagedFamily (hlift := hlift') (hfac := hfac') hc hF (Operation.identity t r)
  let σ₀ : ComposableArrows (RootTuple (Operation.identity t r)) 0 :=
    ComposableArrows.mk₀ (RootTuple.output _)
  have := hα.1
  have := quasicategory_fibre α (σ₀ ⋙ RootTuple.operator _)
  obtain ⟨e, he, hE⟩ := exists_isEquivalence_span (RootTuple.positions _) (rootTuplePoints P)
    (rootTuplePoints_operation P) (rootTuplePoints_base P) σ₀ hp h₁ h₂
      (descends_rootTuplePoints hp.1 hr P (descends_underPoint hc hlift hfac hF hW hi))
        (Eq.trans (by rfl) (fibre_ι_comp _ _).symm)
  obtain ⟨hX, hY, -⟩ := id hE
  have hff := isFullyFaithful_fullInclusion_comp (isFullInclusion_fibreMap hfull hm
    (σ₀ ⋙ RootTuple.operator _))
    hE.isFullyFaithful_mapSpace.toQuasicategory
  have h₃ := full_mapHomotopyCategory_of_isFullyFaithful hff
  have h₄ := faithful_mapHomotopyCategory_of_isFullyFaithful hff
  refine readsMaps_ofFamily hc hF hα m hm (σ₀ := σ₀) rfl h₂ ?_ h₃ h₄ z y
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) he).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.hom_ext ?_ ?_))))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (pullback.lift_fst _ _ _).symm)
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (Eq.trans (Subcomplex.lift_ι _ _) (pullback.lift_snd _ _ _).symm))

end Full

end SatakeTheory.MainEquivalence

end
