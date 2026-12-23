import Canon.Lemmas.MainEquivalence.Families.FamilyTransport
import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadChains
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.LastTuple

/-!
# Universal edges over the chains at the end

Let the points of a family be chains, and let a prestack have chains over the operations of an arrow
all of whose positions go to one output.  If the prestack is the fibre product of the chains over
the whole arrow and of another prestack over the chains at the end, then an edge of the family with
a universal value is read at these chains as an arrow of tuples that is universal for inverse images
from this other prestack.

## Main results

* `SatakeTheory.MainEquivalence.chainReading_comp`: the readings at chains are natural.
* `SatakeTheory.MainEquivalence.isUniversalOver_chainReading`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators DerivedGeometry LanglandsSpectral LanglandsTheory
  SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (deRhamMap isWeakEquivalence_fibre_deRhamMap)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open LanglandsTheory.Hecke (fibreSpaceIso fibreSpaceIso_hom_base)
open InfinityCat.SegalFibration (mapHo)
open InfinityCat.SymmetricMonoidalInfinityCategory
open SatakeTheory.HeckeKernel (pairLift)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {P Q : ClassicalPrestack k} {O D : Type (u + 1)}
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

/-- The readings at chains are natural. -/
theorem chainReading_comp {P' : ClassicalPrestack k} (s : P'.toBasedCategory ⥤ᵇ P.toBasedCategory)
    {Φ' : Operation (Ψ ⋙ π) × P'.obj ⥤ C} (hΦ' : Φ' ⋙ p = (Operation.along Ψ π).prod P'.p)
    (h : (𝟭 _).prod s.toFunctor ⋙ Φ = Φ') :
    chainReading hc hΦ ≫ pullValues (deRhamMap s) = chainReading hc hΦ' := by
  have h₁ := map_chainPoints hc hΦ (𝟭 _) s hΦ' rfl h
  have h₂ := familyReading_square (p := moduleFamilyProj k) (chainPoints_operation hc hΦ')
    (chainPoints_algebra hc hΦ') (𝟭 D) (chainPoints_operation hc hΦ)
    (chainPoints_algebra hc hΦ) (Prestack.dgPointsMap (deRhamMap s))
    (Prestack.dgPointsMap_algebra _) ?_
  · refine h₂.symm.trans (Eq.trans (congrArg (· ≫ _) ?_) (Category.id_comp _))
    exact pullback.hom_ext ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
      ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm)
  · refine Eq.trans ?_ ((congrArg (· ≫ _) (MonoidalCategory.id_tensorHom _ _)).symm.trans h₁).symm
    exact (congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _)).trans (Category.id_comp _)

/-- Chains with images move in an adjointable way if all chains do. -/
theorem isUniversallyLeftAdjointable_toOperationFibre {i j : Operation (Ψ ⋙ π)} (f : i ⟶ j)
    (hU : IsPointEquivalence (toOperationFibre hlift hfac hΦ i))
    (hb : IsUniversallyLeftAdjointable (deRhamMap (operationTransport p hlift hfac
      ((Operation.along Ψ π).map f)))) :
    IsUniversallyLeftAdjointable (deRhamMap (toOperationFibre hlift hfac hΦ j)) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  refine isUniversallyLeftAdjointable_of_natTrans
    (invTransformation (toOperationFibreMap hlift hfac hΦ f)) ?_
  have h := SatakeTheory.Hecke.IsUniversallyLeftAdjointable.of_pointwiseEquivalence_comp
    (isWeakEquivalence_fibre_deRhamMap _ fun R _ => hU.isEquivalence_fibre R) hb
  rwa [← deRhamMap_comp'] at h

variable {σ : ComposableArrows D 1}
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) (σ ⋙ Ψ) ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
    (moduleFamilyProj k) (σ ⋙ Ψ) s)

/-- **Universal edges are read as universal arrows** at chains that are a fibre product over the
chains at the end. -/
theorem isUniversalOver_chainReading
    {x y : (pullback (nerveMap Ψ) (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) : SSet.{u + 1}) _⦋0⦌} (e : Edge x y)
    (he : (pullback.fst (nerveMap Ψ) (correspondenceFamily.proj _ _ _)).app _ e.edge = σ)
    (he' : (pullback.snd (nerveMap Ψ) (correspondenceFamily.proj _ _ _)).app _ e.edge =
      ⟨σ ⋙ Ψ, s, hs⟩) (o : Fin (π.obj (Ψ.obj (σ.obj 1))).card)
    {n : (underlying (sheafTensor (outputFibre hlift hfac σ 1 o).deRham).proj : SSet.{u + 1}) _⦋0⦌}
    (hn : n.1 = (sectionsPullback (moduleFamilyProj k) (fibreSpaceIso hlift hfac hc hW _).hom
      (fibreSpaceIso_hom_base hlift hfac hc hW _)).app _
        (SSet.yonedaEquiv (partValue (endPart (π := π) (σ := σ ⋙ Ψ) o) hs)))
    (hu : IsUniversalValue hs (pushHom (π := π) (σ := σ ⋙ Ψ) o) (𝟙 _))
    (hρ : IsInitial (outputOperation π σ 0 o))
    {q : P.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    {h : Q.toBasedCategory ⥤ᵇ (outputFibre hlift hfac σ 1 o).toBasedCategory}
    (w : toOperationFibre hlift hfac hΦ (outputOperation π σ 1 o) = q.comp h)
    (hE : IsPointEquivalence (pairLift
      (toOperationFibre hlift hfac hΦ (outputOperation π σ 0 o)) q
        (p := operationTransport p hlift hfac ((Operation.along Ψ π).map (hρ.to _))) (q := h)
          (toOperationFibreMap hlift hfac hΦ (hρ.to _) ≫ eqToHom w)))
    (hb : IsUniversallyLeftAdjointable (deRhamMap (operationTransport p hlift hfac
      ((Operation.along Ψ π).map (hρ.to (outputOperation π σ 1 o))))))
    {b : FinPtd.{u + 1}} {φ : b ⟶ FinPtd.of.{u + 1} 1} (hφ : σ ⋙ Ψ ⋙ π = ComposableArrows.mk₁ φ)
    {x' : ((truncation 2).obj (valueTensor P.deRham).total).HomotopyCategory}
    {y' : ((truncation 2).obj (valueTensor Q.deRham).total).HomotopyCategory}
    (hx' : x' = HomotopyCategory.mk ((chainReading hc hΦ).app _ x))
    (hy' : y' = (mapHo (pullValues (deRhamMap h))).obj
      (HomotopyCategory.mk ((constantFamily.ofSections _ _).app _ n)))
    {t : x' ⟶ (mapHo (pullValues (deRhamMap q))).obj y'}
    (ht : t ≍ HomotopyCategory.homMk (e.map (chainReading hc hΦ)).toTruncated) :
    LanglandsSpectral.IsUniversalOver (valuePositions P.deRham) (valuePositions Q.deRham)
      (mapHo (pullValues (deRhamMap q))) φ (𝟙 _) t := by
  let Γ := Operation.along Ψ π
  have hΞ := familyChains_comp hlift hfac Γ hρ
  let c' := toFamily hlift hfac Γ hΦ (outputOperation π σ 0 o)
  have hc' := toFamily_familyChains hlift hfac Γ hρ hΦ
  have hU := isPointEquivalence_familyStart hlift hfac Γ hρ
  have hσ : π.obj (Ψ.obj (σ.obj 1)) = FinPtd.of 1 := congrArg (·.obj 1) hφ
  have w' : c'.comp (toOperationFibre hlift hfac hΞ (outputOperation π σ 1 o)) = q.comp h :=
    (comp_toOperationFibre hlift hfac hΞ c' hΦ hc' _).trans w
  have hE' := isPointEquivalence_pairLift_of_start hlift hfac hΦ (hρ.to _) hΞ hU c' hc' w hE w'
  have hb' := isUniversallyLeftAdjointable_toOperationFibre hlift hfac hΞ (hρ.to _) hU hb
  have hy := pullValues_fibreValue_end hlift hfac hc hW hΞ hs e he he' o hn hσ
  let r : Edge ((chainReading hc hΞ).app _ x) ((pullValues (deRhamMap (toOperationFibre hlift hfac
      hΞ (outputOperation π σ 1 o)))).app _ ((constantFamily.ofSections _ _).app _ n)) :=
    Edge.mk (e.map (chainReading hc hΞ)).edge (e.map (chainReading hc hΞ)).src_eq
      ((e.map (chainReading hc hΞ)).tgt_eq.trans hy.symm)
  have h₁ := isUniversalOver_chainReading_of_start hlift hfac hc hW hΞ hs e he he' o hn hu
    (fun R _ => hU.isEquivalence_fibre R) hφ rfl rfl (t := HomotopyCategory.homMk r.toTruncated)
      (homMk_heq rfl hy r _ rfl)
  have h₂ := chainReading_comp hc hΞ c' hΦ hc'
  have hr : (valuePositions _).IsHomLift φ (HomotopyCategory.homMk r.toTruncated) :=
    isHomLift_homMk (projNerve (valueTensor _)) r φ
      ((congrArg (fun τ => τ ⋙ Ψ ⋙ π) he).trans hφ)
  have h₃ {d : SimplexCategoryᵒᵖ} (z : (pullback (nerveMap Ψ) (correspondenceFamily.proj
      (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) :
        SSet.{u + 1}).obj d) : (chainReading hc hΦ).app d z =
      (pullValues (deRhamMap c')).app d ((chainReading hc hΞ).app d z) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ d) z).symm
  refine isUniversalOver_of_strictEquivalence w' (fun R _ => hE'.isEquivalence_fibre R) hb' hr h₁
    (hx'.trans (congrArg HomotopyCategory.mk (h₃ x))) hy' (ht.trans ?_)
  exact homMk_heq (h₃ x) ((h₃ y).trans (congrArg _ hy.symm)) _ (r.map (pullValues (deRhamMap c')))
    (h₃ e.edge)

end SatakeTheory.MainEquivalence

end
