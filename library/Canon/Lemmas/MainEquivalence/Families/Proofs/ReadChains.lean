import Canon.Lemmas.MainEquivalence.Families.FamilyStart
import Canon.Lemmas.MainEquivalence.Families.Proofs.ValueSquares
import Canon.Lemmas.MainEquivalence.Families.ReadObjects
import Canon.Lemmas.MainEquivalence.Families.SingleTuples
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PointArrows

/-!
# The readings of edges at points of chains

Let the points of a family be chains, and let a prestack have chains over the operations of an arrow
with one output.  The sections of an edge of the family with a universal value at this output are
read at these chains as a universal arrow of tuples, when the chains over the whole arrow are all
chains.

## Main results

* `SatakeTheory.MainEquivalence.readingPoint_chainPoints`: the points over one operation are the dg
  points of the map to the chains over it.
* `SatakeTheory.MainEquivalence.isUniversalOver_chainReading_of_start`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (deRhamMap isWeakEquivalence_fibre_deRhamMap)
open LanglandsTheory.Hecke (fibreSpaceIso fibreSpaceIso_hom_base
  isEquivalence_sectionsFunctor_of_iso isEquivalence_sectionsFunctor_dgPointsMap)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Sections

variable {B E K Z Z' : SSet.{u}} {p : E ⟶ B ⊗ NFin.{u}} {a : K ⟶ B} {b : Z ⟶ B} {b' : Z' ⟶ B}

/-- A section that is pulled back twice. -/
theorem sectionsPullback_app_of_comp {j : Z' ⟶ K} (hj : j ≫ a = b') {q : Z ⟶ Z'} (hq : q ≫ b' = b)
    {g : Z ⟶ K} (hg : g ≫ a = b) (h : q ≫ j = g) {f : sectionsOn p b' ⟶ sectionsOn p b}
    (hf : sectionsPullback p q hq = f) {v : (sectionsOn p a : SSet.{u}) _⦋0⦌}
    {n : (sectionsOn p b' : SSet.{u}) _⦋0⦌} (hn : n = (sectionsPullback p j hj).app (op ⦋0⦌) v) :
    f.app (op ⦋0⦌) n = (sectionsPullback p g hg).app (op ⦋0⦌) v := by
  have e : sectionsPullback p j hj ≫ f = sectionsPullback p g hg := by
    subst h hf
    exact sectionsPullback_comp p j hj q hq
  rw [hn, ← e]
  rfl

end Sections

section Points

variable {k : Type u} [CommRing k] {P : ClassicalPrestack k} {I O : Type (u + 1)}
  [Category.{0} I] [Category.{0} O] {C : Type (u + 1)} [Category.{u} C] {π : O ⥤ FinPtd.{u + 1}}
  {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a))

/-- **The points at one parameter** are the image of the dg points. -/
theorem chainPoints_at {Γ : I ⥤ Operation π} {Φ : I × P.obj ⥤ C} (hΦ : Φ ⋙ p = Γ.prod P.p) (i : I) :
    lift (SSet.const (nerveEquiv.symm i)) (𝟙 _) ≫ chainPoints hc hΦ =
      Prestack.dgPointsMap (deRhamMap (toOperationFibre hlift hfac hΦ i)) ≫
        (fibreSpaceIso hlift hfac hc hW (Γ.obj i)).hom ≫ pullback.snd _ _ := by
  refine MainEquivalence.PointArrows.eq_of_chains hc hlift hfac hW
    (toOperationFibre hlift hfac hΦ i) rfl ?_ ?_ ?_
  · rw [Category.assoc, chainPoints_chains]
    rfl
  · rw [Category.assoc, chainPoints_operation, lift_fst_assoc]
    exact (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  · rw [Category.assoc, chainPoints_algebra, lift_snd_assoc, Category.id_comp]

variable {D : Type (u + 1)} [Category.{0} D] {Ψ : D ⥤ O} {Φ : Operation (Ψ ⋙ π) × P.obj ⥤ C}
  (hΦ : Φ ⋙ p = (Operation.along Ψ π).prod P.p)

/-- The points of a reading over one operation are the image of the dg points. -/
theorem readingPoint_chainPoints (ρ : Operation (Ψ ⋙ π)) :
    readingPoint (chainPoints hc hΦ) (chainPoints_operation hc hΦ) ρ =
      Prestack.dgPointsMap (deRhamMap (toOperationFibre hlift hfac hΦ ρ)) ≫
        (fibreSpaceIso hlift hfac hc hW ((Operation.along Ψ π).obj ρ)).hom := by
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  exact (pullback.lift_snd _ _ _).trans ((chainPoints_at hlift hfac hc hW hΦ ρ).trans
    (Category.assoc _ _ _).symm)

end Points

open InfinityCat.SegalFibration (mapHo)
open InfinityCat.SymmetricMonoidalInfinityCategory
open SSet.Truncated (HomotopyCategory)

section Values

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k}

/-- Single sheaves as tuples of values. -/
theorem ι_comp_toValues (Y : Prestack k) : (underlying (sheafTensor Y).proj).ι ≫ toValues Y =
    constantFamily.ofSections (Prestack.dgPoints.algebra Y) (moduleFamilyProj k) :=
  haveI := quasicategory_dgAlgebra k
  (exists_constantTuples (isCoCartesianFamily_moduleFamilyProj k).1
    (hasPartitionExtensions_moduleFamilyProj k)).choose_spec.2.2.2 _

/-- The values of the inverse image of a single sheaf. -/
theorem pullValues_ofSections (f : X ⟶ Y)
    (n : (underlying (sheafTensor Y).proj : SSet.{u + 1}) _⦋0⦌) :
    (pullValues f).app _ ((constantFamily.ofSections _ _).app (op ⦋0⦌) n) =
      (constantFamily.ofSections _ _).app _
        ((underlyingFunctor (isSymmetricMonoidalFunctor_pullback f)).hom.app _ n) := by
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (ι_comp_toValues Y) (op ⦋0⦌)) n
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (toValues_pullValues f) (op ⦋0⦌)) n.1
  have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app (ι_comp_toValues X) (op ⦋0⦌))
    ((underlyingFunctor (isSymmetricMonoidalFunctor_pullback f)).hom.app _ n)
  exact (congrArg ((pullValues f).app _) h₁).symm.trans (h₂.trans h₃)

end Values

variable {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k} {O D : Type (u + 1)}
  [Category.{0} O] [Category.{0} D] {C : Type (u + 1)} [Category.{u} C] {Ψ : D ⥤ O}
  {π : O ⥤ FinPtd.{u + 1}} {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a)) {Φ : Operation (Ψ ⋙ π) × P.obj ⥤ C}
  (hΦ : Φ ⋙ p = (Operation.along Ψ π).prod P.p)

/-- **The sections of a family at the points of chains.** -/
@[reducible] def chainReading : pullback (nerveMap Ψ) (correspondenceFamily.proj
      (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) ⟶
    (valueTensor P.deRham).total :=
  familyReading (moduleFamilyProj k) (chainPoints hc hΦ) (chainPoints_operation hc hΦ)
    (chainPoints_algebra hc hΦ)

/-- The inverse image of a section over the chains of an operation, read at points. -/
theorem pullback_fibreValue (ρ : Operation (Ψ ⋙ π)) {n : (underlying (sheafTensor
      (operationFibre p hlift hfac ((Operation.along Ψ π).obj ρ)).deRham).proj : SSet.{u + 1}) _⦋0⦌}
    {v : (sectionsOn (moduleFamilyProj k) (operationPoints.base (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) ((Operation.along Ψ π).obj ρ)) : SSet.{u + 1}) _⦋0⦌}
    (hn : n.1 = (sectionsPullback (moduleFamilyProj k) (fibreSpaceIso hlift hfac hc hW _).hom
      (fibreSpaceIso_hom_base hlift hfac hc hW _)).app (op ⦋0⦌) v) :
    ((underlyingFunctor (isSymmetricMonoidalFunctor_pullback (deRhamMap
        (toOperationFibre hlift hfac hΦ ρ)))).hom.app (op ⦋0⦌) n).1 =
      (sectionsPullback (moduleFamilyProj k)
        (readingPoint (chainPoints hc hΦ) (chainPoints_operation hc hΦ) ρ)
        (readingPoint_base _ _ (chainPoints_algebra hc hΦ) _)).app (op ⦋0⦌) v :=
  sectionsPullback_app_of_comp (fibreSpaceIso_hom_base hlift hfac hc hW _)
    (Prestack.dgPointsMap_algebra _) _ (readingPoint_chainPoints hlift hfac hc hW hΦ ρ).symm
      (LanglandsTheory.sectionsPullback_dgPointsMap _) hn

variable {σ : ComposableArrows D 1}
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) (σ ⋙ Ψ) ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
    (moduleFamilyProj k) (σ ⋙ Ψ) s)

/-- The chains over the operation of an output. -/
@[reducible] def outputFibre (σ : ComposableArrows D 1) (i : Fin 2)
    (o : Fin (π.obj (Ψ.obj (σ.obj 1))).card) : ClassicalPrestack k :=
  operationFibre p hlift hfac ((Operation.along Ψ π).obj (outputOperation π σ i o))

/-- A section in one position over the chains of an operation is a single sheaf. -/
theorem exists_fibreValue {ρ : Operation π} {v : (sectionsOn (moduleFamilyProj k)
      (operationPoints.base (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) ρ) :
        SSet.{u + 1}) _⦋0⦌}
    (hv : pointedSetAt (moduleFamilyProj k) _ v = nerveEquiv.symm (FinPtd.of.{u + 1} 1)) :
    ∃ n : (underlying (sheafTensor (operationFibre p hlift hfac ρ).deRham).proj :
        SSet.{u + 1}) _⦋0⦌, n.1 = (sectionsPullback (moduleFamilyProj k)
      (fibreSpaceIso hlift hfac hc hW ρ).hom (fibreSpaceIso_hom_base hlift hfac hc hW ρ)).app
        (op ⦋0⦌) v :=
  ⟨⟨_, (vertex_mem_fibre_iff _ _ _).2 ((pointedSetAt_sectionsPullback _ _ _).trans hv)⟩, rfl⟩

/-- **The reading of an object in one position** is the inverse image of its value. -/
theorem pullValues_fibreValue {τ : ComposableArrows D 0}
    {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) (τ ⋙ Ψ) ⟶ moduleFamily k}
    (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) (moduleFamilyProj k) (τ ⋙ Ψ) s)
    {y : (pullback (nerveMap Ψ) (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) : SSet.{u + 1}) _⦋0⦌}
    (hy : (pullback.fst (nerveMap Ψ) (correspondenceFamily.proj _ _ _)).app _ y = τ)
    (hy' : (pullback.snd (nerveMap Ψ) (correspondenceFamily.proj _ _ _)).app _ y = ⟨τ ⋙ Ψ, s, hs⟩)
    (hτ : π.obj (Ψ.obj (τ.obj 0)) = FinPtd.of 1) (o : Fin (π.obj (Ψ.obj (τ.obj 0))).card)
    {n : (underlying (sheafTensor (operationFibre p hlift hfac ((Operation.along Ψ π).obj
      ⟨τ.obj 0, τ.obj 0, τ.map (𝟙 0), o⟩)).deRham).proj : SSet.{u + 1}) _⦋0⦌}
    (hn : n.1 = (sectionsPullback (moduleFamilyProj k) (fibreSpaceIso hlift hfac hc hW _).hom
      (fibreSpaceIso_hom_base hlift hfac hc hW _)).app _
        (SSet.yonedaEquiv (partValue (σ := τ ⋙ Ψ) ⟨0, 0, 0, le_rfl, le_rfl, o⟩ hs))) :
    (pullValues (deRhamMap (toOperationFibre hlift hfac hΦ ⟨τ.obj 0, τ.obj 0, τ.map (𝟙 0), o⟩))).app
        _ ((constantFamily.ofSections _ _).app (op ⦋0⦌) n) = (chainReading hc hΦ).app _ y :=
  (pullValues_ofSections _ n).trans (ofSections_eq_familyReading (chainPoints hc hΦ)
    (chainPoints_operation hc hΦ) (chainPoints_algebra hc hΦ) hy hs hy' hτ o
      (pullback_fibreValue hlift hfac hc hW hΦ _ hn))

section Ends

variable {x y : (pullback (nerveMap Ψ) (correspondenceFamily.proj
    (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) :
      SSet.{u + 1}) _⦋0⦌} (e : Edge x y)
  (he : (pullback.fst (nerveMap Ψ) (correspondenceFamily.proj _ _ _)).app _ e.edge = σ)
  (he' : (pullback.snd (nerveMap Ψ) (correspondenceFamily.proj _ _ _)).app _ e.edge =
    ⟨σ ⋙ Ψ, s, hs⟩) (o : Fin (π.obj (Ψ.obj (σ.obj 1))).card)
  {n : (underlying (sheafTensor (outputFibre hlift hfac σ 1 o).deRham).proj : SSet.{u + 1}) _⦋0⦌}
  (hn : n.1 = (sectionsPullback (moduleFamilyProj k) (fibreSpaceIso hlift hfac hc hW _).hom
    (fibreSpaceIso_hom_base hlift hfac hc hW _)).app _
      (SSet.yonedaEquiv (partValue (endPart (π := π) (σ := σ ⋙ Ψ) o) hs)))

include he he' hn in
/-- **The reading of the end of an arrow with one position** is the inverse image of its value. -/
theorem pullValues_fibreValue_end (hσ : π.obj (Ψ.obj (σ.obj 1)) = FinPtd.of 1) :
    (pullValues (deRhamMap (toOperationFibre hlift hfac hΦ (outputOperation π σ 1 o)))).app _
        ((constantFamily.ofSections _ _).app (op ⦋0⦌) n) = (chainReading hc hΦ).app _ y :=
  (pullValues_ofSections _ n).trans (ofSections_eq_familyReading_end (chainPoints hc hΦ)
    (chainPoints_operation hc hΦ) (chainPoints_algebra hc hΦ) e he hs he' hσ o
      (pullback_fibreValue hlift hfac hc hW hΦ _ hn))

include he he' hn in
/-- **Universal edges are read as universal arrows** when the chains over the whole arrow are all
chains. -/
theorem isUniversalOver_chainReading_of_start
    (hu : IsUniversalValue hs (pushHom (π := π) (σ := σ ⋙ Ψ) o) (𝟙 _))
    (hE : ∀ R : CommAlgCat.{u} k, IsReduced R → (Functor.Fiber.inducedFunctor
      (ClassicalPrestack.fiberInclusion_comp_eq (toOperationFibre hlift hfac hΦ
        (outputOperation π σ 0 o)) R)).IsEquivalence)
    {b : FinPtd.{u + 1}} {φ : b ⟶ FinPtd.of.{u + 1} 1} (hφ : σ ⋙ Ψ ⋙ π = ComposableArrows.mk₁ φ)
    {x' : ((truncation 2).obj (valueTensor P.deRham).total).HomotopyCategory}
    {y' : ((truncation 2).obj
      (valueTensor (outputFibre hlift hfac σ 1 o).deRham).total).HomotopyCategory}
    (hx' : x' = HomotopyCategory.mk ((chainReading hc hΦ).app _ x))
    (hy' : y' = HomotopyCategory.mk ((constantFamily.ofSections _ _).app _ n))
    {t : x' ⟶ (mapHo (pullValues (deRhamMap (toOperationFibre hlift hfac hΦ
      (outputOperation π σ 1 o))))).obj y'}
    (ht : t ≍ HomotopyCategory.homMk (e.map (chainReading hc hΦ)).toTruncated) :
    LanglandsSpectral.IsUniversalOver (valuePositions P.deRham)
      (valuePositions (outputFibre hlift hfac σ 1 o).deRham) (mapHo (pullValues (deRhamMap
        (toOperationFibre hlift hfac hΦ (outputOperation π σ 1 o))))) φ (𝟙 _) t := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  let i₁ := fibreSpaceIso hlift hfac hc hW
    ((Operation.along Ψ π).obj (outputOperation π σ 1 o))
  let f₁ := deRhamMap (toOperationFibre hlift hfac hΦ (outputOperation π σ 1 o))
  have hf := isSymmetricMonoidalFunctor_pullback f₁
  have hσ : π.obj (Ψ.obj (σ.obj 1)) = FinPtd.of 1 := congrArg (·.obj 1) hφ
  have hqj := (readingPoint_chainPoints hlift hfac hc hW hΦ (outputOperation π σ 1 o)).symm
  have hy : (constantFamily.ofSections _ _).app _ ((underlyingFunctor hf).hom.app _ n) =
      (chainReading hc hΦ).app _ y := (pullValues_ofSections f₁ n).symm.trans
    (pullValues_fibreValue_end hlift hfac hc hW hΦ hs e he he' o hn hσ)
  let r : Edge ((chainReading hc hΦ).app _ x)
      ((constantFamily.ofSections _ _).app _ ((underlyingFunctor hf).hom.app _ n)) :=
    Edge.mk (e.map (chainReading hc hΦ)).edge (e.map (chainReading hc hΦ)).src_eq
      ((e.map (chainReading hc hΦ)).tgt_eq.trans hy.symm)
  have h₀ : (sectionsFunctor (moduleFamilyProj k)
      (readingPoint (chainPoints hc hΦ) (chainPoints_operation hc hΦ) (outputOperation π σ 0 o))
        (readingPoint_base _ _ (chainPoints_algebra hc hΦ) _)).IsEquivalence := by
    have := quasicategory_tensor_NFin (DGAlgebra k)
    have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
    have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
    have h₁ := isEquivalence_sectionsFunctor_dgPointsMap _ (isWeakEquivalence_fibre_deRhamMap _ hE)
    have h₂ := isEquivalence_sectionsFunctor_of_iso (moduleFamilyProj k)
      (fibreSpaceIso hlift hfac hc hW ((Operation.along Ψ π).obj (outputOperation π σ 0 o)))
      (fibreSpaceIso_hom_base hlift hfac hc hW _)
    refine (congrArg CategoryTheory.Functor.IsEquivalence ((sectionsFunctor_comp _ _ _ _ _).trans
      (sectionsFunctor_congr _ (readingPoint_chainPoints hlift hfac hc hW hΦ _).symm _ _))).mp
        (@CategoryTheory.Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₂ h₁)
  obtain ⟨m, θ, d, hθ, hθc, ⟨T⟩, hd⟩ := exists_universalFactor_reading (chainPoints hc hΦ)
    (chainPoints_operation hc hΦ) (chainPoints_algebra hc hΦ) hs hq (leftFibrations_dgLift hW)
    (Prestack.leftFibrations_dgPointsAlgebra _) he he' o hu h₀ i₁.hom
    (fibreSpaceIso_hom_base hlift hfac hc hW _) (isEquivalence_sectionsFunctor_of_iso _ _ _)
    (Prestack.dgPointsMap f₁) (Prestack.dgPointsMap_algebra _) hqj
    (LanglandsTheory.sectionsPullback_dgPointsMap f₁) hf hn r rfl
  refine isUniversalOver_of_sections (Prestack.leftFibrations_dgPointsAlgebra _)
    (Prestack.leftFibrations_dgPointsAlgebra _) hq (LanglandsTheory.sectionsPullback_dgPointsMap f₁)
    hf hθc hd T ?_ hx' hy' ?_
  · refine hθ.trans ?_
    refine (congrArg (fun τ => τ ⋙ Ψ ⋙ π) he).trans hφ
  · exact ht.trans (homMk_heq rfl hy.symm _ r rfl)

end Ends

end SatakeTheory.MainEquivalence

end
