/-
The trace of a braid with one more strand that is clasped once with the last one.
-/
import Canon.Lemmas.Braid.MeridianStrand.Loop
import Canon.Lemmas.ModifiedTrace.Encircle
import Canon.Lemmas.ReshetikhinTuraev.SlotTrace
import Canon.Lemmas.TensorCat.EndScalar

/-!
# One more strand around the last strand

A last strand that goes once around the strand before it, a summand `V a` with scalar
endomorphisms, closes to a scalar: the value `s_{ab}` of the Hopf link of the two colours divided by
the dimension of `V a`.  So it multiplies the trace of the braid of the other strands by this
scalar.

## Main results

* `ReshetikhinTuraev.slotTrace_twisted`: the trace of the braid with the new strand.
-/

universe w v u

noncomputable section

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits TensorCat BraidRep Braid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Two crossings of the last factor of a tensor power with one more factor. -/
theorem lastTwo_comp_lastTwo_comp_shift (Z : C) (m : ℕ) :
    ((lastTwo m (β_ Z Z)).hom ≫ (lastTwo m (β_ Z Z)).hom) ≫ (strandShift Z (m + 1)).hom =
      (strandShift Z (m + 1)).hom ≫ (gen Z (m + 1) (Fin.last m)).hom ≫
        (gen Z (m + 1) (Fin.last m)).hom := by
  rw [Category.assoc, lastTwo_comp_shift, ← Category.assoc, lastTwo_comp_shift, Category.assoc]

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Two crossings of the last factor with one more factor close to a circle around the last
factor. -/
theorem rightPartialTrace_lastTwo_lastTwo (Z : C) (m : ℕ) (e : Z ⟶ Z) :
    ModifiedTrace.rightPartialTrace θ Z (tensorPow Z (m + 1) ◁ e ≫
        (lastTwo m (β_ Z Z)).hom ≫ (lastTwo m (β_ Z Z)).hom) =
      (strandShift Z m).inv ≫ tensorPow Z m ◁
        ModifiedTrace.rightPartialTrace θ Z (Z ◁ e ≫ (β_ Z Z).hom ≫ (β_ Z Z).hom) ≫
          (strandShift Z m).hom := by
  have h : tensorPow Z (m + 1) ◁ e ≫ (lastTwo m (β_ Z Z)).hom ≫ (lastTwo m (β_ Z Z)).hom =
      (strandShift Z m).inv ▷ Z ≫ ((α_ (tensorPow Z m) Z Z).hom ≫
        tensorPow Z m ◁ (Z ◁ e ≫ (β_ Z Z).hom ≫ (β_ Z Z).hom) ≫
          (α_ (tensorPow Z m) Z Z).inv) ≫ (strandShift Z m).hom ▷ Z := by
    simp only [lastTwo, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
      Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc,
      MonoidalCategory.whiskerLeft_comp]
    rw [whisker_exchange_assoc, associator_naturality_right_assoc]
  rw [h, ModifiedTrace.rightPartialTrace_whiskerRight_comp,
    ModifiedTrace.rightPartialTrace_comp_whiskerRight,
    ModifiedTrace.rightPartialTrace_associator_conj]

/-- **A last strand around the one before it** closes to a circle around this one. -/
theorem slotTrace_twisted_eq (hθ : IsTwist θ) {Z : C} {n : ℕ} (w : List (Fin (n + 1 - 1) × Bool))
    {i : Fin (n + 1 + 1 - 1)} (hi : i.val = n) (f : Fin (n + 1) → (Z ⟶ Z)) (e : Z ⟶ Z) :
    slotTrace θ (MeridianStrand.twisted w i true) (Fin.snoc (α := fun _ => Z ⟶ Z) f e) =
      ribbonTrace θ ((braidClosureValue.tensorPowMap (n + 1) f ≫ (strandShift Z n).inv ≫
        tensorPow Z n ◁ ModifiedTrace.rightPartialTrace θ Z
          (Z ◁ e ≫ (β_ Z Z).hom ≫ (β_ Z Z).hom) ≫ (strandShift Z n).hom) ≫
            (wordIso Z (n + 1) w).hom) := by
  obtain rfl : i = Fin.last n := Fin.ext hi
  have ht : (wordIso Z (n + 2) [(Fin.last n, true), (Fin.last n, true)]).hom =
        (gen Z (n + 1) (Fin.last n)).hom ≫ (gen Z (n + 1) (Fin.last n)).hom := by
    refine (wordIso_cons (n + 1) (Fin.last n) true _).trans ?_
    refine congrArg (· ≫ _) ((wordIso_cons (n + 1) (Fin.last n) true _).trans ?_)
    refine (congrArg (· ≫ _) (wordIso_nil (Z := Z) (n + 2))).trans (Category.id_comp _)
  have h : ((braidClosureValue.tensorPowMap (n + 1) f) ▷ Z ≫ (tensorPow Z (n + 1) ◁ e ≫
        (lastTwo n (β_ Z Z)).hom ≫ (lastTwo n (β_ Z Z)).hom) ≫ (wordIso Z (n + 1) w).hom ▷ Z) ≫
          (strandShift Z (n + 1)).hom =
      (strandShift Z (n + 1)).hom ≫ braidClosureValue.tensorPowMap (n + 2)
        (Fin.snoc (α := fun _ => Z ⟶ Z) f e) ≫
          (wordIso Z (n + 2) (MeridianStrand.twisted w (Fin.last n) true)).hom := by
    calc
      _ = (braidClosureValue.tensorPowMap (n + 1) f ⊗ₘ e) ≫
          ((lastTwo n (β_ Z Z)).hom ≫ (lastTwo n (β_ Z Z)).hom) ≫
            (wordIso Z (n + 1) w).hom ▷ Z ≫ (strandShift Z (n + 1)).hom := by
        rw [MonoidalCategory.tensorHom_def]
        simp only [Category.assoc]
      _ = (braidClosureValue.tensorPowMap (n + 1) f ⊗ₘ e) ≫
          (((lastTwo n (β_ Z Z)).hom ≫ (lastTwo n (β_ Z Z)).hom) ≫ (strandShift Z (n + 1)).hom) ≫
            (wordIso Z (n + 2) (w.map liftLetter)).hom := by
        rw [wordIso_whiskerRight_comp_shift]
        simp only [Category.assoc]
        rfl
      _ = ((braidClosureValue.tensorPowMap (n + 1) f ⊗ₘ e) ≫ (strandShift Z (n + 1)).hom) ≫
          ((gen Z (n + 1) (Fin.last n)).hom ≫ (gen Z (n + 1) (Fin.last n)).hom) ≫
            (wordIso Z (n + 2) (w.map liftLetter)).hom := by
        rw [lastTwo_comp_lastTwo_comp_shift]
        simp only [Category.assoc]
      _ = _ := by
        rw [tensorPowMap_snoc, Category.assoc, ← ht]
        exact congrArg _ (congrArg _ (wordIso_append (n + 2) _ _).symm)
  refine (congrArg (ribbonTrace θ) ((Iso.inv_comp_eq _).2 h).symm).trans ?_
  rw [ribbonTrace_conj, ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ]
  refine congrArg (ribbonTrace θ)
    ((ModifiedTrace.rightPartialTrace_whiskerRight_comp θ Z _ _).trans ?_)
  rw [ModifiedTrace.rightPartialTrace_comp_whiskerRight, rightPartialTrace_lastTwo_lastTwo]
  simp only [Category.assoc]

section Linear

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {J : Type*} (V : J → C) [HasBiproduct V]

/-- A circle coloured by one summand around another one with scalar endomorphisms is the value of
the Hopf link of the two colours divided by the dimension of the strand. -/
theorem proj_comp_circle (hθ : IsTwist θ) (h1 : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {a : J} (ha : Function.Bijective (algebraMap k (End (V a))))
    (hd : ribbonScalarDim k θ (V a) ≠ 0) (b : J) :
    (biproduct.π V a ≫ biproduct.ι V a) ≫ ModifiedTrace.rightPartialTrace θ (⨁ V)
        ((⨁ V) ◁ (biproduct.π V b ≫ biproduct.ι V b) ≫
          (β_ (⨁ V) (⨁ V)).hom ≫ (β_ (⨁ V) (⨁ V)).hom) =
      (endScalar k (sPairing θ (V a) (V b)) / ribbonScalarDim k θ (V a)) •
        biproduct.π V a ≫ biproduct.ι V a := by
  obtain ⟨c, hc⟩ := ha.2 (ModifiedTrace.rightPartialTrace θ (V b)
    ((β_ (V a) (V b)).hom ≫ (β_ (V b) (V a)).hom))
  have hc' : ModifiedTrace.rightPartialTrace θ (V b)
      ((β_ (V a) (V b)).hom ≫ (β_ (V b) (V a)).hom) = c • 𝟙 (V a) :=
    hc.symm.trans (Algebra.algebraMap_eq_smul_one c)
  have hs : endScalar k (sPairing θ (V a) (V b)) = c * ribbonScalarDim k θ (V a) := by
    rw [sPairing, ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ,
      ← ModifiedTrace.rightPartialTrace_eq, hc', ribbonTrace_smul, endScalar_smul h1]
    rfl
  have hr : ModifiedTrace.rightPartialTrace θ (⨁ V) ((β_ (V a) (⨁ V)).hom ≫ (β_ (⨁ V) (V a)).hom ≫
      V a ◁ (biproduct.π V b ≫ biproduct.ι V b)) = c • 𝟙 (V a) := by
    rw [← hc', MonoidalCategory.whiskerLeft_comp, ← Category.assoc, ← Category.assoc,
      ← ModifiedTrace.rightPartialTrace_whiskerLeft_comp, Category.assoc,
      BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_left_assoc, ← MonoidalCategory.whiskerLeft_comp,
      biproduct.ι_π_self, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [hs, mul_div_cancel_right₀ _ hd, Category.assoc,
    ModifiedTrace.rightPartialTrace_whiskerLeft_comp, Category.assoc,
    ModifiedTrace.comp_rightPartialTrace_braiding_hom, hr, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul]

/-- **One more strand around the last strand.**  If the last strand is cut down to a summand `V a`
with scalar endomorphisms, a new strand coloured `V b` that goes once around it multiplies the trace
by the value of the Hopf link of the two colours, divided by the dimension of `V a`. -/
theorem slotTrace_twisted (hθ : IsTwist θ) (h1 : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {a : J} (ha : Function.Bijective (algebraMap k (End (V a))))
    (hd : ribbonScalarDim k θ (V a) ≠ 0) (b : J) {n : ℕ} (w : List (Fin (n + 1 - 1) × Bool))
    {i : Fin (n + 1 + 1 - 1)} (hi : i.val = n) {f : Fin (n + 1) → ((⨁ V) ⟶ (⨁ V))}
    (hf : f (Fin.last n) = biproduct.π V a ≫ biproduct.ι V a) :
    slotTrace θ (MeridianStrand.twisted w i true)
        (Fin.snoc (α := fun _ => (⨁ V) ⟶ (⨁ V)) f (biproduct.π V b ≫ biproduct.ι V b)) =
      (endScalar k (sPairing θ (V a) (V b)) / ribbonScalarDim k θ (V a)) • slotTrace θ w f := by
  have hs := tensorPowMap_snoc n (Fin.init (α := fun _ => (⨁ V) ⟶ (⨁ V)) f) (f (Fin.last n))
  rw [Fin.snoc_init_self] at hs
  have hF : ∀ g : (⨁ V) ⟶ (⨁ V), braidClosureValue.tensorPowMap (n + 1) f ≫
      (strandShift (⨁ V) n).inv ≫ tensorPow (⨁ V) n ◁ g ≫ (strandShift (⨁ V) n).hom =
        (strandShift (⨁ V) n).inv ≫ (braidClosureValue.tensorPowMap n
          (Fin.init (α := fun _ => (⨁ V) ⟶ (⨁ V)) f) ⊗ₘ (f (Fin.last n) ≫ g)) ≫
            (strandShift (⨁ V) n).hom := fun g => by
    rw [← (Iso.inv_comp_eq _).2 hs]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  have ht : ∀ (A : tensorPow (⨁ V) n ⟶ tensorPow (⨁ V) n) (c : k) (g : (⨁ V) ⟶ (⨁ V)),
      A ⊗ₘ c • g = c • (A ⊗ₘ g) := fun A c g => by
    rw [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
      ← MonoidalCategory.tensorHom_def]
  rw [slotTrace_twisted_eq hθ w hi, hF, hf, proj_comp_circle V hθ h1 ha hd b, ← hf, ht,
    Linear.smul_comp, Linear.comp_smul, hs, Iso.inv_hom_id_assoc, Linear.smul_comp,
    ribbonTrace_smul]
  rfl

end Linear

end ReshetikhinTuraev

end
