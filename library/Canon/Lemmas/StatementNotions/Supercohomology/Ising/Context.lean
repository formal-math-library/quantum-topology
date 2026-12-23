import Canon.Lemmas.HigherFusion.FusionTwo.DeloopingInvertible
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SubcategorySemisimple
import Canon.Lemmas.StatementNotions.Supercohomology.Ising.Central
import Canon.Lemmas.TensorCat.NilpotentSubcategory

/-!
# Charged words are a context of invertible bimodules

Let super vector spaces embed in a braided fusion category with the objects of charge `1` as image,
and let there be a nonzero object of charge `-1`.  Then the linear Gray category of charged words is
a context of invertible bimodules.

## Main results

* `StatementNotions.invertibleContext_chargeCat`: this statement.
-/

open CategoryTheory MonoidalCategory DouglasReutter HigherFusion TensorCat FurtherProofs Limits
open EmergentFermions StepDelooping MultifusionClassification

namespace FurtherProofs.EmergentFermions.StepDelooping

universe w u

section Adjunction

variable {M : Type u} [Category.{w} M] [MonoidalCategory M] {K : Type*} [Monoid K]
  {R : StepRelation M K}

/-- Steps whose objects are dual are adjoint. -/
def adjunction {x y : StepDelooping R} (f : x ⟶ y) (g : y ⟶ x)
    [ExactPairing (Hom.obj f) (Hom.obj g)] : Bicategory.Adjunction f g where
  unit := η_ (Hom.obj f) (Hom.obj g)
  counit := ε_ (Hom.obj f) (Hom.obj g)
  left_triangle := by
    have h := ExactPairing.evaluation_coevaluation (Hom.obj f) (Hom.obj g)
    simp only [Bicategory.leftZigzag, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom, Iso.refl_hom, Bicategory.whiskerRightIso_hom, Category.comp_id,
      Bicategory.id_whiskerRight]
    exact h
  right_triangle := by
    have h := ExactPairing.coevaluation_evaluation (Hom.obj f) (Hom.obj g)
    simp only [Bicategory.rightZigzag, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Category.id_comp, Bicategory.id_whiskerRight]
    exact h

end Adjunction

section Duals

variable {k : Type w} [Field k] {C : Type u} [Category.{u} C] [MonoidalCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C] [IsFusion k C] [BraidedCategory C]
  {K : Type u} [Group K] (R : StepRelation (SignedWord C) K) (ι : Type)

theorem obj_eqToHom {M : Type u} [Category.{w} M] [MonoidalCategory M] {K : Type*} [Monoid K]
    {R : StepRelation M K} {x y : StepDelooping R} (h : x = y) :
    Hom.obj (eqToHom h : x ⟶ y) = 𝟙_ M := by
  subst h; rfl

/-- The steps between the elements of a group have duals: the inverses. -/
theorem hasDuals_gray : (gray k R ι).HasDuals := by
  have h : ∀ {i j : ι} (x : (gray k R ι).hom i j) (y : (gray k R ι).hom j i),
      x.elt * y.elt = 1 → (gray k R ι).IsDualPair x y := fun {i j} x y e => by
    have e' : y.elt * x.elt = 1 := mul_eq_one_comm.1 e
    have five {U V W X Y : SignedWord C} (hU : U = 𝟙_ _) (hV : V = 𝟙_ _) (hW : W = 𝟙_ _)
        (hX : X = 𝟙_ _) (hY : Y = 𝟙_ _) : U ⊗ V ⊗ W ⊗ X ⊗ Y = 𝟙_ _ := by
      subst hU hV hW hX hY; rfl
    have h₁ := obj_eqToHom (R := R) (ext e')
    have h₂ := obj_eqToHom (R := R) (ext e.symm)
    exact ⟨eqToHom (ext e'), eqToHom (ext e.symm),
      ⟨eqToIso (Hom.ext (five (obj_eqToHom _) h₂ (obj_eqToHom _) h₁ (obj_eqToHom _)))⟩,
      ⟨eqToIso (Hom.ext (five (obj_eqToHom _) h₂ (obj_eqToHom _) h₁ (obj_eqToHom _)))⟩⟩
  intro i j x
  exact ⟨⟨⟨x.elt⁻¹⟩, h _ _ (mul_inv_cancel x.elt)⟩, ⟨x.elt⁻¹⟩, h _ _ (inv_mul_cancel x.elt)⟩

end Duals

end FurtherProofs.EmergentFermions.StepDelooping

namespace StatementNotions

variable {k : Type} [Field k] {C : Type} [Category.{0} C] [MonoidalCategory C]
  [RightRigidCategory C] [BraidedCategory C] [Preadditive C] [Linear k C] [IsFusion k C]
  (j : (SuperVec k).1 ⥤ SignedWord C)

/-- The word of a step. -/
def wordFunctor (x y : twoCat k (chargeSteps j)) : (x ⟶ y) ⥤ SignedWord C where
  obj f := word f
  map η := η

instance (x y : twoCat k (chargeSteps j)) : (wordFunctor j x y).Additive := ⟨rfl⟩

instance (x y : twoCat k (chargeSteps j)) : (wordFunctor j x y).Linear k := ⟨fun _ _ => rfl⟩

instance (x y : twoCat k (chargeSteps j)) : (wordFunctor j x y).Faithful := ⟨fun h => h⟩

instance (x y : twoCat k (chargeSteps j)) : (wordFunctor j x y).Full := ⟨fun f => ⟨f, rfl⟩⟩

theorem exists_iso_of_retract {x y : twoCat k (chargeSteps j)} (f : x ⟶ y) (V : SignedWord C)
    (r : Retract V ((wordFunctor j x y).obj f)) :
    ∃ g : x ⟶ y, Nonempty ((wordFunctor j x y).obj g ≅ V) := by
  have := SignedWord.monoidalPreadditive k (C := C)
  have hf : HasCharge j (y.elt / x.elt) (word f) := Hom.isStep f
  exact ⟨⟨V, HasCharge.of_sum (I := Finset.univ) (ι := Unit) (fun _ _ => hf) (fun _ => r.i)
    (fun _ => r.r) ((Fintype.sum_unique _).trans r.retract)⟩, ⟨Iso.refl _⟩⟩

/-- The words between two signs form a finite semisimple category. -/
theorem isFiniteSemisimple_chargeSteps (x y : twoCat k (chargeSteps j)) :
    Linear.IsFiniteSemisimple k (x ⟶ y) := by
  have := SignedWord.monoidalPreadditive k (C := C)
  have hss := Delooping.isFiniteSemisimple_signedWord k C
  have := hss.1.toHasFiniteBiproducts
  refine Reduction.isFiniteSemisimple_of_closed (wordFunctor j x y) (exists_iso_of_retract j)
    (fun {n} f => ?_) hss
  have hf (i) : HasCharge j (y.elt / x.elt) (word (f i)) := Hom.isStep (f i)
  exact ⟨⟨⨁ fun i => word (f i), HasCharge.of_sum (I := Finset.univ) (fun i _ => hf i)
    (biproduct.π _) (biproduct.ι _) biproduct.total⟩, biproduct.bicone _,
    ⟨biproduct.isBilimit _⟩, ⟨Iso.refl _⟩⟩

variable {j} (k) in
theorem exists_hasCharge {σ : SignedWord C} (hσ : HasCharge j (Multiplicative.ofAdd 1) σ)
    (h0 : ¬ IsZero σ) (s : Multiplicative (ZMod 2)) : ∃ V, HasCharge j s V ∧ ¬ IsZero V := by
  obtain rfl | rfl := SVec.eq_one_or_eq_ofAdd_one s
  · have := SignedWord.simple_unit k (C := C)
    exact ⟨𝟙_ _, HasCharge.unit, Simple.not_isZero _⟩
  · exact ⟨σ, hσ, h0⟩

variable {j} in
theorem isZero_iff {x y : twoCat k (chargeSteps j)} (f : x ⟶ y) : IsZero f ↔ IsZero (word f) :=
  (IsZero.iff_id_eq_zero f).trans (IsZero.iff_id_eq_zero (word f)).symm

variable (ι : Type) [j.Braided]

/-- Super vector spaces are the endomorphisms of a unit if they are the words of charge `1`. -/
theorem isEquivalence_toChargeUnit [j.Full] [j.Faithful] (hj : ∀ V, HasCharge j 1 V → j.essImage V)
    (i : ι) : (toChargeUnit j ι i).IsEquivalence where
  faithful := ⟨fun h => j.map_injective h⟩
  full := ⟨fun {e e'} f => j.map_surjective (X := e) (Y := e') f⟩
  essSurj := ⟨fun f => by
    have hf : HasCharge j (1 / 1) (word f) := Hom.isStep f
    obtain ⟨e, ⟨u⟩⟩ := hj _ (div_self' (1 : Multiplicative (ZMod 2)) ▸ hf)
    exact ⟨e, ⟨homIso u⟩⟩⟩

/-- The words of a braided fusion category with objects of both charges, those of charge `1` being
the image of super vector spaces, are a context of invertible bimodules. -/
theorem invertibleContext_chargeCat [j.Additive] [j.Linear k] [j.Full] [j.Faithful]
    (hj : ∀ V, HasCharge j 1 V → j.essImage V) {σ : SignedWord C}
    (hσ : HasCharge j (Multiplicative.ofAdd 1) σ) (h0 : ¬ IsZero σ) :
    ShortProofs.HigherFusion.InvertibleContext k (chargeCat j ι) where
  isFiniteSemisimple _ _ x y := isFiniteSemisimple_chargeSteps j x y
  hasAdjoints {i l x y} f := by
    let V : SignedWord C := word f
    have hV : HasCharge j (y.elt / x.elt) V := Hom.isStep f
    let _ := SignedWord.pairing (Iso.refl _) V
    let _ : ExactPairing (SignedWord.dual V) V := by
      have h := SignedWord.pairing (Iso.refl _) (SignedWord.dual V)
      rwa [SignedWord.dual_dual] at h
    have hs : ∀ a b : Multiplicative (ZMod 2), a / b = b / a := by unfold Multiplicative; decide
    have hV' : HasCharge j (x.elt / y.elt) (SignedWord.dual V) := hs y.elt x.elt ▸ hV.dual
    let g : y ⟶ x := (⟨SignedWord.dual V, hV'⟩ : StepDelooping.Hom _ _)
    exact ⟨⟨g, ⟨adjunction f g⟩⟩, ⟨g, ⟨adjunction g f⟩⟩⟩
  hasDuals := hasDuals_gray _ ι
  isFusion i := by
    change IsFusion k ((gray k (chargeSteps j) ι).EndUnit i)
    have := isEquivalence_toChargeUnit j ι hj i
    have : (toChargeUnit j ι i).Additive := ((chargeCat j ι).central.linear i).1
    have : (toChargeUnit j ι i).Linear k := ((chargeCat j ι).central.linear i).2
    have := SuperVec.isFusion k
    let _ : (toChargeUnit j ι i).asEquivalence.functor.Monoidal :=
      (inferInstance : (toChargeUnit j ι i).Monoidal)
    have : (toChargeUnit j ι i).asEquivalence.functor.Additive :=
      inferInstanceAs (toChargeUnit j ι i).Additive
    have : (toChargeUnit j ι i).asEquivalence.functor.Linear k :=
      inferInstanceAs ((toChargeUnit j ι i).Linear k)
    exact IsFusion.of_equivalence k (toChargeUnit j ι i).asEquivalence
  mugerCenter_eq i := by
    have := isEquivalence_toChargeUnit j ι hj i
    refine ⟨inferInstanceAs (toChargeUnit j ι i).Full,
      inferInstanceAs (toChargeUnit j ι i).Faithful, ?_⟩
    ext z
    refine ⟨fun _ => ?_, fun _ => Functor.EssSurj.mem_essImage (F := toChargeUnit j ι i) z⟩
    obtain ⟨e, ⟨u⟩⟩ := Functor.EssSurj.mem_essImage (F := toChargeUnit j ι i) z
    refine (mugerCenter _).prop_of_iso u (mugerCenter_map_of_essSurj (toChargeUnit j ι i) ?_)
    intro f _
    exact SymmetricCategory.symmetry _ _
  detectedByUnit i := by
    intro y' y h H
    obtain ⟨V, hV, hV0⟩ := exists_hasCharge k hσ h0 (1 / y.elt)
    have := Delooping.isFusion_signedWord k C
    by_contra hh
    exact not_isZero_tensor_of_isFusion k (mt (isZero_iff (k := k) h).2 hh) hV0
      ((isZero_iff (k := k) _).1
        (H PUnit.unit (⟨V, hV⟩ : StepDelooping.Hom (R := chargeSteps j) _ _)))
  exists_not_isZero i l := by
    have := SignedWord.simple_unit k (C := C)
    exact ⟨⟨1⟩, fun h => Simple.not_isZero (𝟙_ (SignedWord C)) ((isZero_iff (k := k) _).1 h)⟩

end StatementNotions
