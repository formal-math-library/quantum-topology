import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CurvePulledMaps
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.LeafVanishing

/-!
# Values that vanish off an embedding pull back

Let a functor between categories cofibred in groupoids over operations and algebras map the objects
over an operation to the objects of the other category whose image under a map of operations has an
object over it.  Suppose that this map is universally left adjointable and fully faithful over
reduced algebras.  If a member of the tuple of values of a section vanishes at the points over
fields that do not lift, the pullback of the section has a universal value when the section has.

## Main results

* `MainEquivalence.PointArrows.isUniversalValue_comp_map_of_vanishesAt`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.HeckeKernel LanglandsStatement
open DerivedGeometry.ClassicalPrestack (fiberProductFst fiberProductSnd deRhamMap)

noncomputable section

namespace MainEquivalence.PointArrows

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a))
  {C' : Type (u + 1)} [Category.{u} C'] {p' : C' ⥤ Operation π × CommAlgCat.{u} k}
  (hlift' : ∀ (a : C') {d : Operation π × CommAlgCat.{u} k} (f : p'.obj a ⟶ d),
    ∃ (b : C') (φ : a ⟶ b), p'.IsHomLift f φ)
  (hfac' : ∀ {a b c : C'} (φ : a ⟶ b) (g : a ⟶ c) (w : p'.obj b ⟶ p'.obj c),
    p'.map φ ≫ w = p'.map g → ∃! χ : b ⟶ c, p'.map χ = w ∧ φ ≫ χ = g)
  {W' : SSet.{u + 1}} {ω' : W' ⟶ nerve (Operation π)} {a' : W' ⟶ animatedAlgebras k}
  {c' : W' ⟶ nerve C'}
  (hc' : IsPullback c' (lift ω' a')
    (lift (smallNerveMap (p' ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p' ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW' : SSet.leftFibrations (lift ω' a'))
  (R : C ⥤ C') (hR : R ⋙ p' = p) {g : W ⟶ W'} (hgc : g ≫ c' = c ≫ nerveMap R)
  {G : pullback a (toAnimated k) ⟶ pullback a' (toAnimated k)}
  (hG : G ≫ pullback.fst a' (toAnimated k) = pullback.fst a (toAnimated k) ≫ g)
  (hGω : G ≫ pullback.fst a' (toAnimated k) ≫ ω' = pullback.fst a (toAnimated k) ≫ ω)
  (hGa : G ≫ pullback.snd a' (toAnimated k) = pullback.snd a (toAnimated k))
  {τ : ComposableArrows O 1} {r : Fin (π.obj (τ.obj 1)).card}
  (hU : Prestack.IsUniversallyLeftAdjointable (deRhamMap (operationTransport p' hlift' hfac'
    ((SubOperation.toOperation τ).map (pushHom r)))))
  {s : partPoints (pullback.fst a' (toAnimated k) ≫ ω') τ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a' (toAnimated k) ≫ ω')
    (pullback.snd a' (toAnimated k)) (moduleFamilyProj k) τ s)
  {E P : ClassicalPrestack k} {S : E.toBasedCategory ⥤ᵇ P.toBasedCategory}
  {I : E.toBasedCategory ⥤ᵇ (partFibre hlift hfac (startPart (π := π) r)).toBasedCategory}
  {K : P.toBasedCategory ⥤ᵇ (imageLifts hlift hfac hlift' hfac' R hR
    ((SubOperation.toOperation τ).map (pushHom r))).toBasedCategory}

include hc hgc hG hU hW in
/-- **Values that vanish off an embedding pull back**: universal values of a section of which a
member vanishes at the points over fields that do not lift. -/
theorem isUniversalValue_comp_map_of_vanishesAt (hI : IsPointEquivalence I)
    (hK : IsPointEquivalence K)
    (α : I.comp (toImageLifts hlift hfac hlift' hfac' R hR
      ((SubOperation.toOperation τ).map (pushHom r))) ⟶ S.comp K)
    (hff : ∀ a b : E.obj, IsReduced (E.p.obj b) →
      Function.Bijective (S.map : (a ⟶ b) → (S.obj a ⟶ S.obj b)))
    (hS : Prestack.IsUniversallyLeftAdjointable (deRhamMap S)) (hP : IsSeenAtFields P)
    (hl : ∀ b ∈ pointsOff S, IsField (P.p.obj b) →
      ∃ i : Fin (startPart (π := π) r).leaves.card,
        VanishesAt (Prestack.sheafClass (leafCrystal hlift' hfac' hc' hW' hs r i))
          ((operationTransport p' hlift' hfac' ((SubOperation.toOperation τ).map (leafHom r i))).obj
            (K.obj b).fst))
    (hu : IsUniversalValue hs (pushHom r) (𝟙 _)) :
    IsUniversalValue (hs.comp_map (moduleFamilyProj k) G hGω hGa) (pushHom r) (𝟙 _) := by
  refine isUniversalValue_comp_map_of_comp hlift hfac hc hW hlift' hfac' hc' hW' R hR hgc hG hGω
    hGa hU (toFinPtd_endPart r) hs (J := toImageLifts hlift hfac hlift' hfac' R hR _)
    (precomp_pairLift _ _ _ _ _ _ _ (transportHom_comp_transportAlong hlift hfac hlift' hfac' R hR
      _)) rfl hu fun M N v hv hv' => ?_
  refine bijective_sheafPullback_of_square hI hK α (bijective_hoPullback_map_of_pointsOff hff hS hP
    (mem_zeroCrystals_pointsOff_of_fields hff hS hP (isZeroAtFields_iff_vanishesAt.2
      fun b hb hb' => ?_)))
  obtain ⟨i, hi⟩ := hl b hb hb'
  have h := vanishesAt_of_leafCrystal hlift' hfac' hc' hW' hs r i (fiberProductFst _ _)
    (M := M.as.as) hv hv' hi
  exact (congrArg (VanishesAt · b) (Prestack.pullbackClass_sheafClass (deRhamMap K) M.as.as)).mp
    ((vanishesAt_pullbackClass_iff K).2 h)

end MainEquivalence.PointArrows

end
