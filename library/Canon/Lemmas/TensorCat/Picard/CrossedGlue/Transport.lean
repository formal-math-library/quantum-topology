/-
Realisations of lifts and transports for the reversed braiding.
-/
import Canon.Lemmas.CategoricalGroup.Lifts
import Canon.Lemmas.TensorCat.GCentre.Modular
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.Data
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.RevTransport
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.TransportProduct
import Canon.Lemmas.TensorCat.Picard.PicardComparison

/-!
# Realisations of lifts through transports

Over a non-degenerate braided fusion category a realisation of a lift `L` is the same as module
categories with transport data for the reversed braiding whose autoequivalences are identified
with the `L_g`, and presentations of products matching the tensorators.

* `TensorCat.LiftRealisation.nonempty_revData`: the data of a realisation.
* `TensorCat.LiftRealisation.nonempty`: every lift has a realisation.
* `TensorCat.LiftRealisation.nonempty_assocIso`: its products associate.
* `TensorCat.LiftRealisation.Comparison`: module equivalences between two realisations;
  `nonempty_comparison` and `Comparison.nonempty_iso`: they exist and are unique up to isomorphism.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedEquivalenceGroupoid IsCategoricalGroup

open scoped MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

open SemisimpleModuleCat (TransportData underlying IsModuleFunctor)

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [inst : BraidedCategory C.carrier]
  {G : Type t} [Group G]
  {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}

/-- Three morphisms into the objects of an associative family associate. -/
theorem assoc_of_matching {D : Type*} [Category D] [MonoidalCategory D]
    {a b c ab bc x A B K AB BC X : D} {νP : a ⊗ b ⟶ ab} {νX : ab ⊗ c ⟶ x} {νQ : b ⊗ c ⟶ bc}
    {νY : a ⊗ bc ⟶ x} {TP : A ⊗ B ⟶ AB} {TX : AB ⊗ K ⟶ X} {TQ : B ⊗ K ⟶ BC}
    {TY : A ⊗ BC ⟶ X} {fa : a ⟶ A} {fb : b ⟶ B} {fc : c ⟶ K} {fab : ab ⟶ AB} {fbc : bc ⟶ BC}
    {fx : x ⟶ X} [Mono fx] (hP : νP ≫ fab = (fa ⊗ₘ fb) ≫ TP) (hX : νX ≫ fx = (fab ⊗ₘ fc) ≫ TX)
    (hQ : νQ ≫ fbc = (fb ⊗ₘ fc) ≫ TQ) (hY : νY ≫ fx = (fa ⊗ₘ fbc) ≫ TY)
    (hT : (α_ A B K).hom ≫ A ◁ TQ ≫ TY = TP ▷ K ≫ TX) :
    νP ▷ c ≫ νX = (α_ a b c).hom ≫ a ◁ νQ ≫ νY := by
  rw [← cancel_mono fx]
  simp only [Category.assoc]
  rw [hX, hY, ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.id_comp, hP, hQ]
  have e₁ : ((fa ⊗ₘ fb) ≫ TP) ⊗ₘ fc = ((fa ⊗ₘ fb) ⊗ₘ fc) ≫ TP ▷ K := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have e₂ : fa ⊗ₘ ((fb ⊗ₘ fc) ≫ TQ) = (fa ⊗ₘ (fb ⊗ₘ fc)) ≫ A ◁ TQ := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [e₁, e₂, Category.assoc, Category.assoc, ← associator_naturality_assoc, hT]

/-- The component of the tensorator with its target named by an equal element. -/
theorem autTensorator_eq {g h m : G} (e : g * h = m) (b : C.carrier) :
    autTensorator L e b = (natTrans (compTo (functorFamily L) e)).app b := by
  subst e
  rw [compTo_rfl]
  exact Category.comp_id _

/-- The tensorators associate. -/
theorem compTo_functorFamily_assoc {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl)
    (p' : gh * l = m) (q' : g * hl = m) :
    (α_ (L.obj ⟨g⟩) (L.obj ⟨h⟩) (L.obj ⟨l⟩)).hom ≫
        L.obj ⟨g⟩ ◁ compTo (functorFamily L) q ≫ compTo (functorFamily L) q' =
      compTo (functorFamily L) p ▷ L.obj ⟨l⟩ ≫ compTo (functorFamily L) p' :=
  compTo_assoc _ (discrepancy_functorFamily L) p q p' q'

variable (L) in
/-- The tensorator with its target named by an equal element, for the reversed braiding. -/
def revTensor {g h m : G} (e : g * h = m) :
    revAut (L.obj ⟨g⟩) ⊗ revAut (L.obj ⟨h⟩) ⟶ revAut (L.obj ⟨m⟩) :=
  revAutMap (compTo (functorFamily L) e)

/-- The tensorators associate for the reversed braiding. -/
theorem revTensor_assoc {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
    (q' : g * hl = m) :
    (α_ (revAut (L.obj ⟨g⟩)) (revAut (L.obj ⟨h⟩)) (revAut (L.obj ⟨l⟩))).hom ≫
        revAut (L.obj ⟨g⟩) ◁ revTensor L q ≫ revTensor L q' =
      revTensor L p ▷ revAut (L.obj ⟨l⟩) ≫ revTensor L p' := by
  have h := congrArg revAutMap (compTo_functorFamily_assoc (L := L) p q p' q')
  rw [revAutMap_comp, revAutMap_comp, revAutMap_comp, revAutMap_associator,
    revAutMap_whiskerLeft, revAutMap_whiskerRight] at h
  exact h

namespace LiftRealisation

variable [IsFusion k C.carrier]

/-- The data of a realisation: transport data for the reversed braiding whose components are
the isomorphisms of the realisation and whose products match the tensorators. -/
structure RevData (R : LiftRealisation L) where
  /-- The transport data. -/
  data (g : G) : @TransportData k _ C (reverseBraiding C.carrier) (R.module g)
  /-- Their autoequivalences are those of `L`. -/
  hom (g : G) : @TransportData.aut k _ C (reverseBraiding C.carrier) _ (data g) ⟶ revAut (L.obj ⟨g⟩)
  /-- The components are the isomorphisms of the realisation. -/
  component_eq (g : G) (b : C.carrier) (m : (R.module g).carrier) :
    (@TransportData.component k _ C (reverseBraiding C.carrier) _ (data g) _ (hom g) b m).hom =
      (R.twist g b m).hom
  /-- The presentations of products match the tensorators. -/
  exists_tensors {g h m : G} (e : g * h = m) :
    ∃ ν, @TransportData.Tensors k _ C (reverseBraiding C.carrier) _ _ _ (data g) (data h) (data m)
        (R.product e) ν ∧
      ν ≫ hom m = (hom g ⊗ₘ hom h) ≫ revTensor L e

variable [IsAlgClosed k] [CharZero k]

/-- **A realisation is given by transport data.** -/
theorem nonempty_revData (hC : HasTrivialMugerCenter C.carrier) (R : LiftRealisation L) :
    Nonempty (RevData R) := by
  have hC' := hasTrivialMugerCenter_reverseBraiding hC
  have hR := R.isInvertible
  have h₁ := @R.twist_naturality
  have h₂ := R.twist_action
  have h₃ := R.twist_tensor
  choose d f hf using fun g => @TransportData.exists_component_eq k _ C
    (reverseBraiding C.carrier) (R.module g) (revAut (L.obj ⟨g⟩)) _ _ _ hC' (hR g) (R.twist g)
    (fun u v => h₁ g u v) (fun x a m => h₂ g x a m) (fun x y m => h₃ g x y m)
  refine ⟨⟨d, f, hf, fun {g h m} e => ?_⟩⟩
  have h₄ := R.twist_product e
  obtain ⟨ν, hν⟩ := @TransportData.exists_tensors k _ C (reverseBraiding C.carrier) _ _ _
    (d g) (d h) (d m) (R.product e)
  refine ⟨ν, hν, (@TransportData.component_product_iff k _ C (reverseBraiding C.carrier) _ _ _ _ _
    _ _ _ _ _ (f g) (f h) (f m) _ hν _).1 fun x a b => ?_⟩
  simp only [hf]
  refine (h₄ x a b).trans ?_
  rw [autTensorator_eq]
  rfl

variable (L) in
/-- **Every lift has a realisation.** -/
theorem nonempty (hC : HasTrivialMugerCenter C.carrier) : Nonempty (LiftRealisation L) := by
  have hN : IsFusion k C.carrier ∧ HasTrivialMugerCenter C.carrier := ⟨inferInstance, hC⟩
  have hC' := hasTrivialMugerCenter_reverseBraiding hC
  let A (g : G) := revAut (L.obj ⟨g⟩)
  let T {g h m : G} (e : g * h = m) : A g ⊗ A h ⟶ A m := revTensor L e
  have hT {g h m : G} (e : g * h = m) (b : C.carrier) :
      autTensorator L e b = (natTrans (compTo (functorFamily L) e)).app b := autTensorator_eq e b
  let := reverseBraiding C.carrier
  choose M i using fun g => exists_picardAut_iso hC' (A g)
  let d (g : G) := picardData hC' (M g)
  let f (g : G) : (d g).aut ⟶ A g := (i g).some.hom
  let ν {g h m : G} (e : g * h = m) : (d g).aut ⊗ (d h).aut ⟶ (d m).aut :=
    (f g ⊗ₘ f h) ≫ T e ≫ inv (f m)
  choose c hc using fun (g h : G) (m : G) (e : g * h = m) =>
    TransportData.exists_product_tensors hC' (M g).2 (M h).2 (M m).2 (ν e)
  let tw (g : G) (b : C.carrier) (m : (M g).1.carrier) := TransportData.component (f g) b m
  have h₁ (g : G) {b b' : C.carrier} {m m' : (M g).1.carrier} (u : b ⟶ b') (v : m ⟶ m') :=
    TransportData.component_naturality (f g) u v
  have h₂ (g : G) := TransportData.component_action (f g)
  have h₃ (g : G) := TransportData.component_tensor (f g)
  have hi (g : G) := (M g).2
  have h₄ {g h m : G} (e : g * h = m) :=
    (TransportData.component_product_iff (fM := f g) (fN := f h) (fQ := f m) (hc g h m e) (T e)).2
      (by simp [ν])
  let prod {g h m : G} (e : g * h = m) := (c g h m e).1
  have h₅ {g h m : G} (e : g * h = m) := (c g h m e).2
  let := inst
  exact ⟨{
    isNondegenerate := hN
    module := fun g => (M g).1
    isInvertible := fun g => hi g
    twist := tw
    twist_naturality := fun g {_ _ _ _} u v => h₁ g u v
    twist_action := fun g b a m => h₂ g b a m
    twist_tensor := fun g b b' m => h₃ g b b' m
    product := fun {g h m} e => prod e
    product_isModuleComposite := fun {g h m} e => h₅ e
    twist_product := fun {g h m} e b x y => by
      refine (h₄ e b x y).trans ?_
      rw [hT]
      rfl }⟩

/-- **The products of a realisation associate.** -/
theorem nonempty_assocIso (hC : HasTrivialMugerCenter C.carrier) (R : LiftRealisation L)
    {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m) (q' : g * hl = m) :
    Nonempty (BimodClass.AssocIso (R.product p) (R.product p') (R.product q) (R.product q')) := by
  obtain ⟨D⟩ := R.nonempty_revData hC
  obtain ⟨νP, hνP, eP⟩ := D.exists_tensors p
  obtain ⟨νX, hνX, eX⟩ := D.exists_tensors p'
  obtain ⟨νQ, hνQ, eQ⟩ := D.exists_tensors q
  obtain ⟨νY, hνY, eY⟩ := D.exists_tensors q'
  have hP := R.product_isModuleComposite p
  have hX := R.product_isModuleComposite p'
  have hQ := R.product_isModuleComposite q
  have hY := R.product_isModuleComposite q'
  have hC' := hasTrivialMugerCenter_reverseBraiding hC
  have hT := revTensor_assoc (L := L) p q p' q'
  let := reverseBraiding C.carrier
  refine TransportData.nonempty_assocIso_of_eq hC' hP hX hQ hY hνP hνX hνQ hνY
    (assoc_of_matching eP eX eQ eY ?_)
  exact hT

variable {L' : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}

/-- The functor of a bimodule functor between module categories taken through the reversed
braiding. -/
abbrev revUnderlying {M N : SemisimpleModuleCat k C} (F : M.revBimod ⟶ N.revBimod) :
    M.carrier ⥤ N.carrier :=
  @SemisimpleModuleCat.underlying k _ C (reverseBraiding C.carrier) M N F

omit [IsAlgClosed k] [CharZero k] in
/-- A **comparison** of two realisations of a lift: module equivalences that carry the one family
of isomorphisms to the other and are induced on each product. -/
structure Comparison (R R' : LiftRealisation L) where
  /-- The equivalences. -/
  functor (g : G) : (R.module g).revBimod ⟶ (R'.module g).revBimod
  /-- They are module functors. -/
  isModuleFunctor (g : G) :
    @SemisimpleModuleCat.IsModuleFunctor k _ C (reverseBraiding C.carrier) _ _ (functor g)
  /-- They are equivalences. -/
  isEquivalence (g : G) : (functor g).toFunctor.IsEquivalence
  /-- They carry the isomorphisms of `R` to those of `R'`. -/
  map_twist (g : G) (b : C.carrier) (m : (R.module g).carrier) :
    letI := (functor g).leftLinear
    δₗ (revUnderlying (functor g)) b m ≫
        (R'.twist g b ((revUnderlying (functor g)).obj m)).hom =
      (revUnderlying (functor g)).map (R.twist g b m).hom ≫
        δₗ (revUnderlying (functor g)) ((autFunctor L g).obj b) m
  /-- They induce one another on the products. -/
  isInduced {g h f : G} (e : g * h = f) :
    (R.product e).IsInduced (R'.product e) (functor g) (functor h) (functor f)

/-- **Any two realisations of a lift compare.** -/
theorem nonempty_comparison (hC : HasTrivialMugerCenter C.carrier) (R R' : LiftRealisation L) :
    Nonempty (Comparison R R') := by
  obtain ⟨D⟩ := R.nonempty_revData hC
  obtain ⟨D'⟩ := R'.nonempty_revData hC
  have hC' := hasTrivialMugerCenter_reverseBraiding hC
  have hR := R.isInvertible
  have hR' := R'.isInvertible
  have hc {g h m : G} (e : g * h = m) := R.product_isModuleComposite e
  have hc' {g h m : G} (e : g * h = m) := R'.product_isModuleComposite e
  choose ν hν hνT using @RevData.exists_tensors _ _ _ _ _ _ _ _ _ D
  choose ν' hν' hνT' using @RevData.exists_tensors _ _ _ _ _ _ _ _ _ D'
  let χ (g : G) := D.hom g ≫ inv (D'.hom g)
  choose Φ hΦ hΦ' hΦn using fun g => @TransportData.exists_equivalence_names k _ C
    (reverseBraiding C.carrier) _ _ (D.data g) (D'.data g) _ _ _ hC'
    (@TransportData.isEquivalent_of_hom k _ _ _ C (reverseBraiding C.carrier) _ hC' _ _ (hR g)
      (hR' g) (D.data g) (D'.data g) (χ g)) (χ g)
  refine ⟨⟨Φ, hΦ, hΦ', fun g b m => ?_, fun {g h m} e => ?_⟩⟩
  · have H := (@TransportData.component_carries k _ C (reverseBraiding C.carrier) _ _ (D.data g)
      (D'.data g) _ (D.hom g) (D'.hom g) (Φ g)).2 (hΦn g) b m
    rw [D.component_eq, D'.component_eq] at H
    exact H
  · obtain ⟨H, hH, hH'⟩ := FinBimodCat.Composite.exists_isInduced_isEquivalence
      (R.product e) (R'.product e) (Φ g) (Φ h) (hΦ' g) (hΦ' h)
    obtain ⟨u, hu⟩ := @TransportData.exists_names k _ C (reverseBraiding C.carrier) _ _
      (D.data m) (D'.data m) H hH'
    have hn := @TransportData.tensors_naturality k _ C (reverseBraiding C.carrier) _ _ _ _ _ _
      (D.data g) (D.data h) (D.data m) (D'.data g) (D'.data h) (D'.data m) _ _ _ _ _ (hΦ g) hH' hH
      _ _ _ (hΦn g) (hΦn h) hu _ _ (hν e) (hν' e)
    obtain rfl : u = χ m := by
      rw [← cancel_epi (ν e), hn]
      simp only [χ, ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
      rw [← Category.assoc (ν e), hνT e, Category.assoc]
      refine congrArg (_ ≫ ·) ?_
      rw [← cancel_mono (D'.hom m), Category.assoc, hνT' e, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id, tensorHom_comp_tensorHom_assoc]
      simp
    obtain ⟨i⟩ := @TransportData.nonempty_iso_of_names k _ C (reverseBraiding C.carrier) _ _
      (D.data m) (D'.data m) _ _ _ _ _ hC'
      (@SemisimpleModuleCat.isModuleFunctor_of_isInduced k _ C (reverseBraiding C.carrier) _ _ _ _ _ _
        _ _ _ _ _ (hc e) (hc' e) (hΦ g) (hΦ h) hH)
      (hΦ m) hH' (hΦ' m) hu (hΦn m)
    exact IsInducedFunctor.of_iso i hH

/-- **A comparison is unique up to isomorphism.** -/
theorem Comparison.nonempty_iso (hC : HasTrivialMugerCenter C.carrier) {R R' : LiftRealisation L}
    (Φ Φ' : Comparison R R') (g : G) : Nonempty (Φ.functor g ≅ Φ'.functor g) := by
  obtain ⟨D⟩ := R.nonempty_revData hC
  obtain ⟨D'⟩ := R'.nonempty_revData hC
  have hn (Ψ : Comparison R R') := (@TransportData.component_carries k _ C
      (reverseBraiding C.carrier) _ _ (D.data g) (D'.data g) _ (D.hom g) (D'.hom g)
      (Ψ.functor g)).1 fun b m => by
    rw [D.component_eq, D'.component_eq]
    exact Ψ.map_twist g b m
  exact @TransportData.nonempty_iso_of_names k _ C (reverseBraiding C.carrier) _ _
    (D.data g) (D'.data g) _ _ _ _ _ (hasTrivialMugerCenter_reverseBraiding hC)
    (Φ.isModuleFunctor g) (Φ'.isModuleFunctor g) (Φ.isEquivalence g) (Φ'.isEquivalence g)
    (hn Φ) (hn Φ')

end LiftRealisation

end TensorCat

end
