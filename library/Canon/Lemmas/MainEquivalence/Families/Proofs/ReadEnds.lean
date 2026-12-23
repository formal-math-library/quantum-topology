import Canon.Lemmas.MainEquivalence.Families.Proofs.UniversalOverBase
import Canon.Lemmas.SatakeTheory.GivenTransport.Proofs.OutputPositions
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.OperationTransport

/-!
# Universal edges whose ends are read on another prestack

Let the points of a family be chains, and let a prestack have chains over the operations of some
operators.  Suppose that the chains over the operations between some of these operators come from
another prestack.  Then so do the readings of objects over these operators, and an edge to such an
object with a universal value is read as an arrow of tuples that is universal for inverse images
from this prestack.

## Main definitions and results

* `SatakeTheory.MainEquivalence.alongOperators`: objects over some of the operators.
* `SatakeTheory.MainEquivalence.alongOperators_chainReading`: their readings.
* `SatakeTheory.MainEquivalence.isUniversalOver_chainReading_along`
-/

universe u w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators DerivedGeometry LanglandsSpectral LanglandsTheory
  SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open LanglandsTheory.Hecke (fibreSpaceIso fibreSpaceIso_hom_base card_leaves_eq_one)
open InfinityCat.SegalFibration (mapHo)
open InfinityCat.SymmetricMonoidalInfinityCategory
open SatakeTheory.HeckeKernel (pairLift)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Values

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W Z : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {b : Z ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- Sections over the points of equal operations. -/
theorem sectionsPullback_app_eq {ρ ρ' : Operation π} (hρ : ρ = ρ')
    {v : (sectionsOn p (operationPoints.base ω β ρ) : SSet.{w}) _⦋0⦌}
    {v' : (sectionsOn p (operationPoints.base ω β ρ') : SSet.{w}) _⦋0⦌} (hv : v ≍ v')
    {g : Z ⟶ operationPoints ω ρ} {g' : Z ⟶ operationPoints ω ρ'}
    (hg : g ≫ pullback.snd _ _ = g' ≫ pullback.snd _ _)
    (hb : g ≫ operationPoints.base ω β ρ = b) (hb' : g' ≫ operationPoints.base ω β ρ' = b) :
    (sectionsPullback p g hb).app (op ⦋0⦌) v = (sectionsPullback p g' hb').app (op ⦋0⦌) v' := by
  subst hρ
  obtain rfl := eq_of_heq hv
  obtain rfl : g = g' := pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) hg
  rfl

/-- The values of equal objects. -/
theorem partValue_heq {τ τ' : ComposableArrows O 0} {s : partPoints ω τ ⟶ E}
    {s' : partPoints ω τ' ⟶ E} {hs : IsCorrespondenceSection ω β p τ s}
    {hs' : IsCorrespondenceSection ω β p τ' s'}
    (h : (⟨τ, s, hs⟩ : (correspondenceFamily ω β p) _⦋0⦌) = ⟨τ', s', hs'⟩)
    {c : Fin (π.obj (τ.obj 0)).card} {c' : Fin (π.obj (τ'.obj 0)).card} (hc : c.val = c'.val) :
    SSet.yonedaEquiv (partValue ⟨0, 0, 0, le_rfl, le_rfl, c⟩ hs) ≍
      SSet.yonedaEquiv (partValue ⟨0, 0, 0, le_rfl, le_rfl, c'⟩ hs') := by
  cases h
  obtain rfl := Fin.ext hc
  rfl

/-- The operations of equal objects. -/
theorem operation_eq {τ τ' : ComposableArrows O 0} (h : τ = τ')
    {c : Fin (π.obj (τ.obj 0)).card} {c' : Fin (π.obj (τ'.obj 0)).card} (hc : c.val = c'.val) :
    (⟨τ.obj 0, τ.obj 0, τ.map (𝟙 0), c⟩ : Operation π) =
      ⟨τ'.obj 0, τ'.obj 0, τ'.map (𝟙 0), c'⟩ := by
  subst h
  obtain rfl := Fin.ext hc
  rfl

end Values

variable {k : Type u} [Field k] {P Q : ClassicalPrestack k} {O D D' : Type (u + 1)}
  [Category.{0} O] [Category.{0} D] [Category.{0} D'] {C : Type (u + 1)} [Category.{u} C]
  {Ψ : D ⥤ O} {π : O ⥤ FinPtd.{u + 1}} {p : C ⥤ Operation π × CommAlgCat.{u} k}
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
  (hΦ : Φ ⋙ p = (Operation.along Ψ π).prod P.p) {T : D' ⥤ D}
  {Φ' : Operation ((T ⋙ Ψ) ⋙ π) × Q.obj ⥤ C} (hΦ' : Φ' ⋙ p = (Operation.along (T ⋙ Ψ) π).prod Q.p)
  {q : P.toBasedCategory ⥤ᵇ Q.toBasedCategory}
  (hT : (Operation.along T (Ψ ⋙ π)).prod (𝟭 P.obj) ⋙ Φ = (𝟭 _).prod q.toFunctor ⋙ Φ')

include hT in
/-- The chains over an operation between these operators come from the other prestack. -/
theorem exists_toOperationFibre_eq {i : Operation (Ψ ⋙ π)} {i' : Operation ((T ⋙ Ψ) ⋙ π)}
    (hi : (Operation.along T (Ψ ⋙ π)).obj i' = i) :
    ∃ h : Q.toBasedCategory ⥤ᵇ
        (operationFibre p hlift hfac ((Operation.along Ψ π).obj i)).toBasedCategory,
      toOperationFibre hlift hfac hΦ i = q.comp h ∧
        Prestack.dgPointsMap (deRhamMap h) ≫
            (fibreSpaceIso hlift hfac hc hW ((Operation.along Ψ π).obj i)).hom ≫ pullback.snd _ _ =
          lift (SSet.const (nerveEquiv.symm i')) (𝟙 _) ≫ chainPoints hc hΦ' := by
  subst hi
  refine ⟨toOperationFibre hlift hfac hΦ' i', ?_, (chainPoints_at hlift hfac hc hW hΦ' i').symm⟩
  have h₁ : ((𝟭 _).prod q.toFunctor ⋙ Φ') ⋙ p = (Operation.along (T ⋙ Ψ) π).prod P.p :=
    (congrArg (· ⋙ p) hT).symm.trans (congrArg ((Operation.along T (Ψ ⋙ π)).prod (𝟭 _) ⋙ ·) hΦ)
  refine Eq.trans ?_ (comp_toOperationFibre hlift hfac hΦ' q h₁ rfl i').symm
  have key : ∀ {Φ₁ : Operation ((T ⋙ Ψ) ⋙ π) × P.obj ⥤ C}
      (h₁ : Φ₁ ⋙ p = (Operation.along (T ⋙ Ψ) π).prod P.p)
      (_ : (Operation.along T (Ψ ⋙ π)).prod (𝟭 P.obj) ⋙ Φ = Φ₁),
      toOperationFibre hlift hfac hΦ ((Operation.along T (Ψ ⋙ π)).obj i') =
        toOperationFibre hlift hfac h₁ i' := by
    rintro _ h₁ rfl
    refine ModuleFibre.eq_of_toFunctor_eq (CategoryTheory.Functor.hext (fun _ => rfl)
      fun x y f => heq_of_eq (Functor.Fiber.hom_ext ?_))
    have e : (Operation.along T (Ψ ⋙ π)).map (𝟙 i') = 𝟙 _ := CategoryTheory.Functor.map_id _ _
    exact congrArg (fun m => Φ.map (Prod.mkHom m f)) e.symm
  exact key h₁ hT

variable (T ω a) in
/-- **Objects over some of the operators.** -/
@[reducible] def alongOperators : pullback (nerveMap (T ⋙ Ψ)) (correspondenceFamily.proj
      (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) ⟶
    pullback (nerveMap Ψ) (correspondenceFamily.proj
      (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap T) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)

variable [CharZero k]

include hT in
/-- **The readings at chains are natural** in the operators and in the prestack. -/
theorem alongOperators_chainReading : alongOperators ω a T ≫ chainReading hc hΦ =
    chainReading hc hΦ' ≫ pullValues (deRhamMap q) := by
  have h₁ : ((Operation.along T (Ψ ⋙ π)).prod (𝟭 P.obj) ⋙ Φ) ⋙ p =
      (Operation.along (T ⋙ Ψ) π).prod P.p :=
    congrArg ((Operation.along T (Ψ ⋙ π)).prod (𝟭 _) ⋙ ·) hΦ
  refine familyReading_square (p := moduleFamilyProj k) (chainPoints_operation hc hΦ)
    (chainPoints_algebra hc hΦ) T (chainPoints_operation hc hΦ') (chainPoints_algebra hc hΦ')
    (Prestack.dgPointsMap (deRhamMap q)) (Prestack.dgPointsMap_algebra _) ?_
  exact (map_chainPoints hc hΦ (Operation.along T (Ψ ⋙ π)) (BasedFunctor.id _) h₁ rfl rfl).trans
    (map_chainPoints hc hΦ' (𝟭 _) q h₁ rfl hT.symm).symm

/-- The inverse image of a section over the chains of an operation. -/
theorem pullback_value {ρ : Operation π}
    (h : Q.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac ρ).toBasedCategory)
    {n : (underlying (sheafTensor (operationFibre p hlift hfac ρ).deRham).proj :
      SSet.{u + 1}) _⦋0⦌}
    {v : (sectionsOn (moduleFamilyProj k) (operationPoints.base (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) ρ) : SSet.{u + 1}) _⦋0⦌}
    (hn : n.1 = (sectionsPullback (moduleFamilyProj k) (fibreSpaceIso hlift hfac hc hW ρ).hom
      (fibreSpaceIso_hom_base hlift hfac hc hW ρ)).app (op ⦋0⦌) v)
    (hg : (Prestack.dgPointsMap (deRhamMap h) ≫ (fibreSpaceIso hlift hfac hc hW ρ).hom) ≫
      operationPoints.base _ _ ρ = Prestack.dgPoints.algebra Q.deRham) :
    ((underlyingFunctor (isSymmetricMonoidalFunctor_pullback (deRhamMap h))).hom.app
        (op ⦋0⦌) n).1 = (sectionsPullback (moduleFamilyProj k) _ hg).app (op ⦋0⦌) v :=
  sectionsPullback_app_of_comp (fibreSpaceIso_hom_base hlift hfac hc hW ρ)
    (Prestack.dgPointsMap_algebra _) hg rfl (LanglandsTheory.sectionsPullback_dgPointsMap _) hn

variable {σ : ComposableArrows D 1}
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) (σ ⋙ Ψ) ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
    (moduleFamilyProj k) (σ ⋙ Ψ) s)
  {x y : (pullback (nerveMap Ψ) (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) : SSet.{u + 1}) _⦋0⦌} (e : Edge x y)
  (he : (pullback.fst (nerveMap Ψ) (correspondenceFamily.proj _ _ _)).app _ e.edge = σ)
  (he' : (pullback.snd (nerveMap Ψ) (correspondenceFamily.proj _ _ _)).app _ e.edge =
    ⟨σ ⋙ Ψ, s, hs⟩) (o : Fin (π.obj (Ψ.obj (σ.obj 1))).card)
  {z : (pullback (nerveMap (T ⋙ Ψ)) (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) : SSet.{u + 1}) _⦋0⦌}
  (hz : (alongOperators ω a T).app _ z = y)

include hT he he' hz in
/-- The reading of the end on the other prestack is the inverse image of its value. -/
theorem exists_pullValues_fibreValue_eq
    {n : (underlying (sheafTensor (outputFibre hlift hfac σ 1 o).deRham).proj : SSet.{u + 1}) _⦋0⦌}
    (hn : n.1 = (sectionsPullback (moduleFamilyProj k) (fibreSpaceIso hlift hfac hc hW _).hom
      (fibreSpaceIso_hom_base hlift hfac hc hW _)).app _
        (SSet.yonedaEquiv (partValue (endPart (π := π) (σ := σ ⋙ Ψ) o) hs)))
    (hσ : π.obj (Ψ.obj (σ.obj 1)) = FinPtd.of 1) :
    ∃ h : Q.toBasedCategory ⥤ᵇ (outputFibre hlift hfac σ 1 o).toBasedCategory,
      toOperationFibre hlift hfac hΦ (outputOperation π σ 1 o) = q.comp h ∧
        (pullValues (deRhamMap h)).app _ ((constantFamily.ofSections _ _).app (op ⦋0⦌) n) =
          (chainReading hc hΦ').app _ z := by
  let δ : Fin 1 →o Fin 2 := (SimplexCategory.δ (n := 0) 0).toOrderHom
  have h₁ : (pullback.fst (nerveMap Ψ) (correspondenceFamily.proj _ _ _)).app _ y =
      (σ.whiskerLeft δ.monotone.functor : ComposableArrows D 0) := by
    rw [← e.tgt_eq, SSet.δ_naturality_apply, he]
    rfl
  have h₂ : (pullback.snd (nerveMap Ψ) (correspondenceFamily.proj _ _ _)).app _ y =
      ⟨ComposableArrows.whiskerLeft (σ ⋙ Ψ) δ.monotone.functor, _, hs.restrict _ _ _ δ⟩ := by
    rw [← e.tgt_eq, SSet.δ_naturality_apply, he']
    rfl
  subst hz
  let τ : ComposableArrows D' 0 := (pullback.fst (nerveMap (T ⋙ Ψ)) _).app _ z
  have hτ := CorrespondenceSimplex.fst_comp (moduleFamilyProj k) z
  obtain ⟨⟨τ₁, s₁, hs₁⟩, hx⟩ : ∃ x, (pullback.snd (nerveMap (T ⋙ Ψ))
    (correspondenceFamily.proj _ _ _)).app _ z = x := ⟨_, rfl⟩
  rw [hx] at hτ
  change τ ⋙ T ⋙ Ψ = τ₁ at hτ
  subst hτ
  have L₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
    alongOperators ω a T ≫ pullback.fst _ _ = _) (op ⦋0⦌)) z
  have L₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
    alongOperators ω a T ≫ pullback.snd _ _ = _) (op ⦋0⦌)) z
  have h₃ : (τ ⋙ T : ComposableArrows D 0) = σ.whiskerLeft δ.monotone.functor := L₁.symm.trans h₁
  have h₄ := hx.symm.trans (L₂.symm.trans h₂)
  have h₅ : π.obj (Ψ.obj (T.obj (τ.obj 0))) = π.obj (Ψ.obj (σ.obj 1)) :=
    congrArg (fun τ : ComposableArrows D 0 => π.obj (Ψ.obj (τ.obj 0))) h₃
  let c' : Fin (π.obj (Ψ.obj (T.obj (τ.obj 0)))).card := Fin.cast (congrArg FinPtd.card h₅.symm) o
  let i' : Operation ((T ⋙ Ψ) ⋙ π) := ⟨τ.obj 0, τ.obj 0, τ.map (𝟙 0), c'⟩
  have hi : (Operation.along T (Ψ ⋙ π)).obj i' = outputOperation π σ 1 o :=
    operation_eq (π := Ψ ⋙ π) h₃ (c := c') (c' := o) rfl
  obtain ⟨h, w, hh⟩ := exists_toOperationFibre_eq hlift hfac hc hW hΦ hΦ' hT hi
  refine ⟨h, w, (pullValues_ofSections _ n).trans (ofSections_eq_familyReading (chainPoints hc hΦ')
    (chainPoints_operation hc hΦ') (chainPoints_algebra hc hΦ') (τ := τ) rfl hs₁ hx (h₅.trans hσ) c'
      ((pullback_value hlift hfac hc hW h hn ?_).trans ?_))⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (fibreSpaceIso_hom_base hlift hfac hc hW _)).trans (Prestack.dgPointsMap_algebra _))
  · have hv : SSet.yonedaEquiv (partValue (endPart (π := π) (σ := σ ⋙ Ψ) o) hs) ≍
        SSet.yonedaEquiv (partValue (σ := τ ⋙ T ⋙ Ψ) ⟨0, 0, 0, le_rfl, le_rfl, c'⟩ hs₁) :=
      (heq_of_eq (congrArg SSet.yonedaEquiv
        (partValue_restrict δ hs ⟨0, 0, 0, le_rfl, le_rfl, o⟩).symm)).trans
          (partValue_heq h₄.symm rfl)
    exact sectionsPullback_app_eq (congrArg (Operation.along Ψ π).obj hi.symm) hv
      ((Category.assoc _ _ _).trans (hh.trans (pullback.lift_snd _ _ _).symm)) _ _

include hW hT he he' hz in
/-- **Universal edges are read as universal arrows** over the reading of their end on the other
prestack. -/
theorem isUniversalOver_chainReading_along
    (hu : IsUniversalValue hs (pushHom (π := π) (σ := σ ⋙ Ψ) o) (𝟙 _))
    (hρ : IsInitial (outputOperation π σ 0 o))
    (hE : ∀ (h : Q.toBasedCategory ⥤ᵇ (outputFibre hlift hfac σ 1 o).toBasedCategory)
      (w : toOperationFibre hlift hfac hΦ (outputOperation π σ 1 o) = q.comp h),
      IsPointEquivalence (pairLift (toOperationFibre hlift hfac hΦ (outputOperation π σ 0 o)) q
        (p := operationTransport p hlift hfac ((Operation.along Ψ π).map (hρ.to _))) (q := h)
          (toOperationFibreMap hlift hfac hΦ (hρ.to _) ≫ eqToHom w)))
    (hb : IsUniversallyLeftAdjointable (deRhamMap (operationTransport p hlift hfac
      ((Operation.along Ψ π).map (hρ.to (outputOperation π σ 1 o))))))
    {b : FinPtd.{u + 1}} {φ : b ⟶ FinPtd.of.{u + 1} 1} (hφ : σ ⋙ Ψ ⋙ π = ComposableArrows.mk₁ φ)
    {x' : ((truncation 2).obj (valueTensor P.deRham).total).HomotopyCategory}
    {y' : ((truncation 2).obj (valueTensor Q.deRham).total).HomotopyCategory}
    (hx' : x' = HomotopyCategory.mk ((chainReading hc hΦ).app _ x))
    (hy' : y' = HomotopyCategory.mk ((chainReading hc hΦ').app _ z))
    {t : x' ⟶ (mapHo (pullValues (deRhamMap q))).obj y'}
    (ht : t ≍ HomotopyCategory.homMk (e.map (chainReading hc hΦ)).toTruncated) :
    LanglandsSpectral.IsUniversalOver (valuePositions P.deRham) (valuePositions Q.deRham)
      (mapHo (pullValues (deRhamMap q))) φ (𝟙 _) t := by
  obtain ⟨n, hn⟩ := exists_fibreValue hlift hfac hc hW
    (v := SSet.yonedaEquiv (partValue (endPart (π := π) (σ := σ ⋙ Ψ) o) hs))
    ((pointedSetAt_partValue _ _).trans (positionsVertex_of_card _ (card_leaves_eq_one _ rfl)))
  obtain ⟨h, w, hh⟩ := exists_pullValues_fibreValue_eq hlift hfac hc hW hΦ hΦ' hT hs e he he' o hz
    hn (congrArg (·.obj 1) hφ)
  exact isUniversalOver_chainReading hlift hfac hc hW hΦ hs e he he' o hn hu hρ w (hE h w) hb hφ hx'
    (hy'.trans (congrArg HomotopyCategory.mk hh.symm)) ht

end SatakeTheory.MainEquivalence

end
