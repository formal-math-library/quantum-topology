import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.Category.Unitary
import Canon.Other.Proofs.Lemmas.Category.Modular.Integrality
import Canon.Other.Proofs.Lemmas.Category.Modular.MuegerCriterion
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre.Image
import Canon.Other.Proofs.Lemmas.Category.Ribbon.Pullback
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Unitary models on enlarged objects

Let `D` be a modular category and `π : O → D` a family of objects that meets every isomorphism
class, with a product and a unit that `π` takes to tensor product and unit up to given
isomorphisms. Then the category induced along `π` is modular and equivalent to `D` as a ribbon
category. An antilinear positive involution on the morphisms between the `π p` that respects these
isomorphisms makes it unitary: this is how forms on objects give a dagger. The involution may be
given upstairs, along a full monoidal functor to `D` that it respects.

## Main statements

* `Canon.exists_inducedModel_isUnitary`
* `Canon.exists_inducedModel_isUnitary_of_adjoint`
-/

open CategoryTheory MonoidalCategory Limits ComplexConjugate Functor.Monoidal

noncomputable section

namespace Canon

universe w v u v' u'

variable {D : Type u} [Category.{v} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D] [BraidedCategory D]
  [RibbonCategory D]

/-- The category induced along a surjection on isomorphism classes is a modular model, unitary
for an involution on its morphisms that respects the comparisons. -/
theorem exists_inducedModel_isUnitary (hD : IsModularCategory ℂ D) {O : Type w} (π : O → D)
    (hπ : ∀ X : D, ∃ p, Nonempty (π p ≅ X)) (one : O) (ε : 𝟙_ D ≅ π one) (mul : O → O → O)
    (μ : ∀ p q, π p ⊗ π q ≅ π (mul p q))
    (dag : ∀ p q, (π p ⟶ π q) → (π q ⟶ π p))
    (hcomp : ∀ p q r (f : π p ⟶ π q) (g : π q ⟶ π r),
      dag p r (f ≫ g) = dag q r g ≫ dag p q f)
    (hinv : ∀ p q (f : π p ⟶ π q), dag q p (dag p q f) = f)
    (hadd : ∀ p q (f g : π p ⟶ π q), dag p q (f + g) = dag p q f + dag p q g)
    (hsmul : ∀ p q (z : ℂ) (f : π p ⟶ π q), dag p q (z • f) = conj z • dag p q f)
    (hpos : ∀ p q (f : π p ⟶ π q), dag p q f ≫ f = 0 → f = 0)
    (htensor : ∀ p q p' q' (f : π p ⟶ π q) (g : π p' ⟶ π q'),
      dag (mul p p') (mul q q') ((μ p p').inv ≫ (f ⊗ₘ g) ≫ (μ q q').hom) =
        (μ q q').inv ≫ (dag p q f ⊗ₘ dag p' q' g) ≫ (μ p p').hom)
    (hassoc : ∀ p q r,
      dag _ _ ((μ (mul p q) r).inv ≫ (μ p q).inv ▷ π r ≫ (α_ (π p) (π q) (π r)).hom ≫
          π p ◁ (μ q r).hom ≫ (μ p (mul q r)).hom) =
        (μ p (mul q r)).inv ≫ π p ◁ (μ q r).inv ≫ (α_ (π p) (π q) (π r)).inv ≫
          (μ p q).hom ▷ π r ≫ (μ (mul p q) r).hom)
    (hleft : ∀ p, dag _ p ((μ one p).inv ≫ ε.inv ▷ π p ≫ (λ_ (π p)).hom) =
      (λ_ (π p)).inv ≫ ε.hom ▷ π p ≫ (μ one p).hom)
    (hright : ∀ p, dag _ p ((μ p one).inv ≫ π p ◁ ε.inv ≫ (ρ_ (π p)).hom) =
      (ρ_ (π p)).inv ≫ π p ◁ ε.hom ≫ (μ p one).hom)
    (hbraid : ∀ p q, dag _ _ ((μ p q).inv ≫ (β_ (π p) (π q)).hom ≫ (μ q p).hom) =
      (μ q p).inv ≫ (β_ (π p) (π q)).inv ≫ (μ p q).hom) :
    ∃ (C : Type w) (_ : Category.{v} C) (_ : Abelian C) (_ : Linear ℂ C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (_ : RigidCategory C)
      (_ : BraidedCategory C) (_ : RibbonCategory C) (_ : IsModularCategory ℂ C)
      (_ : Finite (SimpleClass C)) (F : C ⥤ D) (_ : F.Monoidal) (_ : F.Additive)
      (_ : F.Linear ℂ),
      F.IsEquivalence ∧ IsRibbonFunctor F ∧ IsUnitary C := by
  classical
  let C := InducedCategory D π
  let F : C ⥤ D := inducedFunctor π
  have : F.EssSurj := ⟨hπ⟩
  have : F.IsEquivalence := { }
  have : F.Additive := { }
  have : F.Linear ℂ := { }
  -- the products
  let _ : MonoidalCategoryStruct C :=
    { tensorObj := mul
      whiskerLeft := fun p {q r} f =>
        InducedCategory.homMk ((μ p q).inv ≫ π p ◁ f.hom ≫ (μ p r).hom)
      whiskerRight := fun {q r} f p =>
        InducedCategory.homMk ((μ q p).inv ≫ f.hom ▷ π p ≫ (μ r p).hom)
      tensorHom := fun {p q p' q'} f g =>
        InducedCategory.homMk ((μ p p').inv ≫ (f.hom ⊗ₘ g.hom) ≫ (μ q q').hom)
      tensorUnit := one
      associator := fun p q r => InducedCategory.isoMk ((μ (mul p q) r).symm ≪≫
        whiskerRightIso (μ p q).symm (π r) ≪≫ α_ (π p) (π q) (π r) ≪≫
        whiskerLeftIso (π p) (μ q r) ≪≫ μ p (mul q r))
      leftUnitor := fun p => InducedCategory.isoMk
        ((μ one p).symm ≪≫ whiskerRightIso ε.symm (π p) ≪≫ λ_ (π p))
      rightUnitor := fun p => InducedCategory.isoMk
        ((μ p one).symm ≪≫ whiskerLeftIso (π p) ε.symm ≪≫ ρ_ (π p)) }
  let data : Monoidal.InducingFunctorData F :=
    { μIso := μ
      εIso := ε
      whiskerLeft_eq := fun _ _ _ _ => rfl
      whiskerRight_eq := fun _ _ => rfl
      tensorHom_eq := fun _ _ => rfl
      associator_eq := fun X Y Z => by
        show (μ (mul X Y) Z).inv ≫ _ = _
        simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id,
          id_tensorHom, Category.assoc, whiskerRightIso_hom, whiskerLeftIso_hom]
        rfl
      leftUnitor_eq := fun X => by
        show (μ one X).inv ≫ _ = _
        simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id,
          Category.assoc, whiskerRightIso_hom]
        rfl
      rightUnitor_eq := fun X => by
        show (μ X one).inv ≫ _ = _
        simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, id_tensorHom,
          Category.assoc, whiskerLeftIso_hom]
        rfl }
  let _ : MonoidalCategory C := Monoidal.induced F data
  let _ : F.Monoidal := Monoidal.fromInducedMonoidal F data
  let _ : MonoidalPreadditive C := monoidalPreadditive_of_faithful F
  have : MonoidalLinear ℂ C := MonoidalLinear.ofFaithful ℂ F
  have : HasFiniteProducts C := ⟨fun n =>
    Adjunction.hasLimitsOfShape_of_equivalence (J := Discrete (Fin n)) F⟩
  let _ : Abelian C := abelianOfEquivalence F
  let _ : F.asEquivalence.functor.Monoidal := (inferInstance : F.Monoidal)
  let _ : RigidCategory C := rigidCategoryOfEquivalence F.asEquivalence.toAdjunction
  let hB : BraidedCategory C := BraidedCategory.ofFullyFaithful F
  let _ : F.Braided :=
    { braided := fun X Y => by
        simp +instances [hB, BraidedCategory.ofFullyFaithful, BraidedCategory.ofFaithful] }
  let _ : RibbonCategory C := RibbonCategory.pullback F
  have hF := RibbonCategory.isRibbonFunctor_pullback F
  -- modularity
  have : IsFusionCategory ℂ D := hD.toIsFusionCategory
  have hs : Finite (SimpleClass D) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have := simple_unit ℂ (C := D)
  have hsimp : ∀ X : C, Simple (F.obj X) → Simple X := fun X _ =>
    @Simple.of_iso _ _ _ _ _ (simple_obj F.inv (F.obj X)) (F.asEquivalence.unitIso.app X)
  have : IsFusionCategory ℂ C :=
    { isSemisimpleObject := fun X => by
        obtain ⟨n, f, hf, b, ⟨hb⟩, ⟨i⟩⟩ := IsSemisimpleCategory.isSemisimpleObject (F.obj X)
        choose g hg using fun a => hπ (f a)
        let g' : Fin n → C := g
        have hg' : ∀ a, Simple (g' a) := fun a => hsimp _ <| by
          have := hf a
          exact Simple.of_iso (hg a).some
        have := Abelian.hasFiniteBiproducts (C := C)
        have := Abelian.hasFiniteBiproducts (C := D)
        refine ⟨n, g', hg', biproduct.bicone _,
          ⟨biproduct.isBilimit _⟩, ⟨F.preimageIso (i ≪≫ ?_)⟩⟩
        exact hb.isColimit.coconePointUniqueUpToIso (biproduct.isColimit f) ≪≫
          biproduct.mapIso (fun a => (hg a).some.symm) ≪≫ (F.mapBiproduct g').symm
      finiteDimensional_hom := fun X Y =>
        Module.Finite.equiv (M := (F.obj X ⟶ F.obj Y))
          (InducedCategory.homLinearEquiv (R := ℂ)).symm
      finite_simpleClass := by
        choose g hg using fun c : SimpleClass D => hπ c.rep
        let g' : SimpleClass D → C := g
        have hsi : ∀ c, Simple (g' c) := fun c => hsimp _ (Simple.of_iso (hg c).some)
        refine Finite.of_surjective (fun c => SimpleClass.mk (g' c)) fun c => ?_
        obtain ⟨X, hX, rfl⟩ := SimpleClass.mk_surjective c
        have : Simple (F.obj X) := simple_obj F X
        refine ⟨SimpleClass.mk (F.obj X), SimpleClass.mk_eq_mk_iff.2 ⟨F.preimageIso ?_⟩⟩
        exact (hg _).some ≪≫ (SimpleClass.mk_eq_mk_iff.1 (SimpleClass.mk_rep _)).some
      finrank_end_unit := by
        refine (LinearEquiv.finrank_eq (InducedCategory.homLinearEquiv (R := ℂ))).trans ?_
        show Module.finrank ℂ (π one ⟶ π one) = 1
        rw [HomFinrank.finrank_hom_congr ε.symm ε.symm]
        exact IsFusionCategory.finrank_end_unit (k := ℂ) }
  have : Finite (SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have hM : IsModularCategory ℂ C := by
    refine { isUnit_sMatrix := fun {_} => (isUnit_sMatrix_iff ℂ).2 ⟨sphericalDim_ne_zero, ?_⟩ }
    have ht := hasTrivialMuegerCentre_of_isUnit_sMatrix ℂ hD.isUnit_sMatrix
    refine hasTrivialMuegerCentre_of_simple fun X _ hc => ?_
    have : Simple (F.obj X) := simple_obj F X
    have hFX : muegerCentre D (F.obj X) := muegerCentre_iff.2 fun Y =>
      (((muegerCentre_iff.1 hc) (F.objPreimage Y)).map F).of_iso_right (F.objObjPreimageIso Y)
    obtain ⟨i⟩ := hasTrivialMuegerCentre_iff_simple.1 ht (F.obj X) inferInstance hFX
    exact ⟨F.preimageIso (i ≪≫ Functor.Monoidal.εIso F)⟩
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hM, inferInstance, F,
    inferInstance, inferInstance, inferInstance, inferInstance, hF, ⟨?_⟩⟩
  exact
    { dagger := fun {X Y} f => InducedCategory.homMk (dag X Y f.hom)
      dagger_comp := fun f g => InducedCategory.hom_ext (hcomp _ _ _ f.hom g.hom)
      dagger_dagger := fun f => InducedCategory.hom_ext (hinv _ _ f.hom)
      dagger_add := fun f g => InducedCategory.hom_ext (hadd _ _ f.hom g.hom)
      dagger_smul := fun z f => InducedCategory.hom_ext (hsmul _ _ z f.hom)
      eq_zero_of_dagger_comp_self := fun f h =>
        InducedCategory.hom_ext (hpos _ _ f.hom (congrArg InducedCategory.Hom.hom h))
      dagger_tensorHom := fun f g => InducedCategory.hom_ext (htensor _ _ _ _ f.hom g.hom)
      dagger_associator := fun p q r => InducedCategory.hom_ext <| by
        refine (hassoc p q r).trans ?_
        show _ = ((μ (mul p q) r).symm ≪≫ whiskerRightIso (μ p q).symm (π r) ≪≫
          α_ (π p) (π q) (π r) ≪≫ whiskerLeftIso (π p) (μ q r) ≪≫ μ p (mul q r)).inv
        simp only [Iso.trans_inv, Category.assoc, whiskerRightIso_inv, whiskerLeftIso_inv,
          Iso.symm_inv]
      dagger_leftUnitor := fun p => InducedCategory.hom_ext <| by
        refine (hleft p).trans ?_
        show _ = ((μ one p).symm ≪≫ whiskerRightIso ε.symm (π p) ≪≫ λ_ (π p)).inv
        simp only [Iso.trans_inv, Category.assoc, whiskerRightIso_inv, Iso.symm_inv]
      dagger_rightUnitor := fun p => InducedCategory.hom_ext <| by
        refine (hright p).trans ?_
        show _ = ((μ p one).symm ≪≫ whiskerLeftIso (π p) ε.symm ≪≫ ρ_ (π p)).inv
        simp only [Iso.trans_inv, Category.assoc, whiskerLeftIso_inv, Iso.symm_inv]
      dagger_braiding := fun p q => InducedCategory.hom_ext <| by
        refine Eq.trans (congrArg (dag _ _) (F.map_preimage _))
          (Eq.trans ?_ (F.map_preimage _).symm)
        refine (hbraid p q).trans ?_
        show _ = ((μIso F p q).symm ≪≫ β_ (π p) (π q) ≪≫ μIso F q p).inv
        simp only [Iso.trans_inv, Category.assoc, Iso.symm_inv]
        rfl }

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- An adjoint on a category over `D`, for a family of its objects closed under products, gives a
unitary model of `D` on that family. -/
theorem exists_inducedModel_isUnitary_of_adjoint (hD : IsModularCategory ℂ D)
    {T : Type u'} [Category.{v'} T] [Preadditive T] [Linear ℂ T] [MonoidalCategory T]
    [BraidedCategory T] (Q : T ⥤ D) [Q.Braided] [Q.Full] [Q.Additive] [Q.Linear ℂ]
    {O : Type w} (ob : O → T) (hob : ∀ X : D, ∃ p, Nonempty (Q.obj (ob p) ≅ X))
    (one : O) (ι : 𝟙_ T ≅ ob one) (mul : O → O → O) (κ : ∀ p q, ob p ⊗ ob q ≅ ob (mul p q))
    (adj : ∀ p q, (ob p ⟶ ob q) → (ob q ⟶ ob p))
    (hcomp : ∀ p q r (f : ob p ⟶ ob q) (g : ob q ⟶ ob r),
      adj p r (f ≫ g) = adj q r g ≫ adj p q f)
    (hinv : ∀ p q (f : ob p ⟶ ob q), adj q p (adj p q f) = f)
    (hadd : ∀ p q (f g : ob p ⟶ ob q), adj p q (f + g) = adj p q f + adj p q g)
    (hsmul : ∀ p q (z : ℂ) (f : ob p ⟶ ob q), adj p q (z • f) = conj z • adj p q f)
    (hker : ∀ p q (f : ob p ⟶ ob q), Q.map f = 0 → Q.map (adj p q f) = 0)
    (hpos : ∀ p q (f : ob p ⟶ ob q), Q.map (adj p q f ≫ f) = 0 → Q.map f = 0)
    (htensor : ∀ p q p' q' (f : ob p ⟶ ob q) (g : ob p' ⟶ ob q'),
      adj (mul p p') (mul q q') ((κ p p').inv ≫ (f ⊗ₘ g) ≫ (κ q q').hom) =
        (κ q q').inv ≫ (adj p q f ⊗ₘ adj p' q' g) ≫ (κ p p').hom)
    (hassoc : ∀ p q r,
      adj _ _ ((κ (mul p q) r).inv ≫ (κ p q).inv ▷ ob r ≫ (α_ (ob p) (ob q) (ob r)).hom ≫
          ob p ◁ (κ q r).hom ≫ (κ p (mul q r)).hom) =
        (κ p (mul q r)).inv ≫ ob p ◁ (κ q r).inv ≫ (α_ (ob p) (ob q) (ob r)).inv ≫
          (κ p q).hom ▷ ob r ≫ (κ (mul p q) r).hom)
    (hleft : ∀ p, adj _ p ((κ one p).inv ≫ ι.inv ▷ ob p ≫ (λ_ (ob p)).hom) =
      (λ_ (ob p)).inv ≫ ι.hom ▷ ob p ≫ (κ one p).hom)
    (hright : ∀ p, adj _ p ((κ p one).inv ≫ ob p ◁ ι.inv ≫ (ρ_ (ob p)).hom) =
      (ρ_ (ob p)).inv ≫ ob p ◁ ι.hom ≫ (κ p one).hom)
    (hbraid : ∀ p q, adj _ _ ((κ p q).inv ≫ (β_ (ob p) (ob q)).hom ≫ (κ q p).hom) =
      (κ q p).inv ≫ (β_ (ob p) (ob q)).inv ≫ (κ p q).hom) :
    ∃ (C : Type w) (_ : Category.{v} C) (_ : Abelian C) (_ : Linear ℂ C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (_ : RigidCategory C)
      (_ : BraidedCategory C) (_ : RibbonCategory C) (_ : IsModularCategory ℂ C)
      (_ : Finite (SimpleClass C)) (F : C ⥤ D) (_ : F.Monoidal) (_ : F.Additive)
      (_ : F.Linear ℂ),
      F.IsEquivalence ∧ IsRibbonFunctor F ∧ IsUnitary C := by
  let dag : ∀ p q, (Q.obj (ob p) ⟶ Q.obj (ob q)) → (Q.obj (ob q) ⟶ Q.obj (ob p)) :=
    fun p q f => Q.map (adj p q (Q.preimage f))
  have hneg : ∀ p q (f : ob p ⟶ ob q), adj p q (-f) = -adj p q f := fun p q f => by
    simpa using hsmul p q (-1) f
  have hdag : ∀ p q (f : ob p ⟶ ob q), dag p q (Q.map f) = Q.map (adj p q f) := fun p q f => by
    rw [← sub_eq_zero]
    show Q.map (adj p q (Q.preimage (Q.map f))) - Q.map (adj p q f) = 0
    rw [← Q.map_sub, sub_eq_add_neg, ← hneg, ← hadd]
    exact hker p q _ (by simp)
  clear_value dag
  refine exists_inducedModel_isUnitary hD (fun p => Q.obj (ob p)) hob one (εIso Q ≪≫ Q.mapIso ι) mul
    (fun p q => μIso Q _ _ ≪≫ Q.mapIso (κ p q)) dag (fun p q r f g => ?_) (fun p q f => ?_)
    (fun p q f g => ?_) (fun p q z f => ?_) (fun p q f h => ?_) (fun p q p' q' f g => ?_)
    (fun p q r => ?_) (fun p => ?_) (fun p => ?_) fun p q => ?_
  · obtain ⟨f, rfl⟩ := Q.map_surjective f
    obtain ⟨g, rfl⟩ := Q.map_surjective g
    rw [← Q.map_comp, hdag, hdag, hdag, hcomp, Q.map_comp]
  · obtain ⟨f, rfl⟩ := Q.map_surjective f
    rw [hdag, hdag, hinv]
  · obtain ⟨f, rfl⟩ := Q.map_surjective f
    obtain ⟨g, rfl⟩ := Q.map_surjective g
    rw [← Q.map_add, hdag, hdag, hdag, hadd, Q.map_add]
  · obtain ⟨f, rfl⟩ := Q.map_surjective f
    rw [← Q.map_smul, hdag, hdag, hsmul, Q.map_smul]
  · obtain ⟨f, rfl⟩ := Q.map_surjective f
    rw [hdag, ← Q.map_comp] at h
    exact hpos p q f h
  · obtain ⟨f, rfl⟩ := Q.map_surjective f
    obtain ⟨g, rfl⟩ := Q.map_surjective g
    rw [hdag, hdag]
    refine (congrArg (dag _ _) ?_).trans ((hdag _ _ _).trans
      ((congrArg Q.map (htensor p q p' q' f g)).trans ?_))
    all_goals simp only [Functor.map_comp, Functor.Monoidal.map_tensor, Category.assoc,
      Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv, μIso_hom, μIso_inv]
  · refine (congrArg (dag _ _) ?_).trans ((hdag _ _ _).trans
      ((congrArg Q.map (hassoc p q r)).trans ?_))
    all_goals simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_associator_inv, Category.assoc, Iso.trans_hom, Iso.trans_inv,
      Functor.mapIso_hom, Functor.mapIso_inv, μIso_hom, μIso_inv, μ_δ_assoc,
      comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  · refine (congrArg (dag _ _) ?_).trans ((hdag _ _ _).trans
      ((congrArg Q.map (hleft p)).trans ?_))
    all_goals simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight,
      Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_leftUnitor_inv, Category.assoc,
      Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv, μIso_hom, μIso_inv,
      εIso_hom, εIso_inv, μ_δ_assoc, comp_whiskerRight]
  · refine (congrArg (dag _ _) ?_).trans ((hdag _ _ _).trans
      ((congrArg Q.map (hright p)).trans ?_))
    all_goals simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_rightUnitor_inv, Category.assoc,
      Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv, μIso_hom, μIso_inv,
      εIso_hom, εIso_inv, μ_δ_assoc, MonoidalCategory.whiskerLeft_comp]
  · have hβ := Functor.map_braiding Q (ob p) (ob q)
    have hβ' : Q.map (β_ (ob p) (ob q)).inv =
        δ Q (ob q) (ob p) ≫ (β_ (Q.obj (ob p)) (Q.obj (ob q))).inv ≫ μ Q (ob p) (ob q) := by
      rw [← cancel_epi (Q.map (β_ (ob p) (ob q)).hom), ← Q.map_comp, Iso.hom_inv_id, Q.map_id, hβ]
      simp
    refine (congrArg (dag _ _) ?_).trans ((hdag _ _ _).trans
      ((congrArg Q.map (hbraid p q)).trans ?_))
    all_goals simp [hβ, hβ']

end Canon

end
