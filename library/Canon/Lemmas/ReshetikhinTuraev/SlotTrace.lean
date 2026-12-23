/-
The trace of a labelled braid, divided by the twists of its kinks.
-/
import Canon.FrobeniusSchur.Indicator
import Canon.Lemmas.Braid.LabelledExponent
import Canon.Lemmas.Braid.LabelledMarkov
import Canon.Lemmas.Dichromatic.CutTrace
import Canon.Lemmas.ModifiedTrace.BraidClosure

/-!
# Traces of labelled braids

Let the slots of a braid be labelled, and give to every label an idempotent endomorphism of an
object `Z` of a linear ribbon category on which the twist is a scalar.  The trace of the braid on
the tensor power of `Z`, preceded in every slot by the endomorphism of its label, does not change
under conjugation, and a stabilisation multiplies it by the scalar of the label of the last slot
or by its inverse.  So labelled braids that are related by Markov's moves have the same trace up
to the scalars of the twist, to the powers by which the writhes of the labels differ.

## Main definitions

* `ReshetikhinTuraev.slotTrace θ w f`: the trace of the word `w` preceded by `f a` in the slot `a`.
* `ReshetikhinTuraev.labelledTrace θ e t`: the trace of a labelled word, divided by the scalars `t`
  of the twist to the power of the writhes of the labels.

## Main results

* `ReshetikhinTuraev.slotTrace_append_comm`: conjugation.
* `ReshetikhinTuraev.slotTrace_stab`: stabilisation.
* `ReshetikhinTuraev.labelledTrace_eq_of_lMarkovEquiv`: labelled braids related by Markov's moves.
-/

universe w v u

noncomputable section

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory TensorCat BraidRep Braid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Shift

variable {Z : C}

/-- One more factor on the right of a tensor power is one more factor of the tensor power. -/
abbrev strandShift (Z : C) (n : ℕ) : tensorPow Z n ⊗ Z ≅ tensorPow Z (n + 1) :=
  FrobeniusSchur.tensorPowShift Z n

/-- A rebracketing that carries one tensor product to another beside one more factor. -/
theorem tensorHom_comp_shift {P Q : C} (a : Z ⟶ Z) (A : P ⟶ P) (e : Z ⟶ Z) (s : P ⊗ Z ⟶ Q)
    (B : Q ⟶ Q) (h : (A ⊗ₘ e) ≫ s = s ≫ B) :
    ((a ⊗ₘ A) ⊗ₘ e) ≫ (α_ Z P Z).hom ≫ Z ◁ s = ((α_ Z P Z).hom ≫ Z ◁ s) ≫ (a ⊗ₘ B) := by
  rw [associator_naturality_assoc, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, h, Category.comp_id, Category.id_comp]

/-- One more factor on the right of a tensor product of endomorphisms. -/
theorem tensorPowMap_snoc : ∀ (n : ℕ) (f : Fin n → (Z ⟶ Z)) (e : Z ⟶ Z),
    (braidClosureValue.tensorPowMap n f ⊗ₘ e) ≫ (strandShift Z n).hom =
      (strandShift Z n).hom ≫
        braidClosureValue.tensorPowMap (n + 1) (Fin.snoc (α := fun _ => Z ⟶ Z) f e)
  | 0, f, e => by
    change (𝟙 (𝟙_ C) ⊗ₘ e) ≫ ((λ_ Z).hom ≫ (ρ_ Z).inv) =
      ((λ_ Z).hom ≫ (ρ_ Z).inv) ≫ (e ⊗ₘ 𝟙 (𝟙_ C))
    simp
  | n + 1, f, e => by
    have h0 : Fin.snoc (α := fun _ => Z ⟶ Z) f e 0 = f 0 :=
      Fin.snoc_castSucc (α := fun _ => Z ⟶ Z) e f 0
    have hs : (fun j : Fin (n + 1) => Fin.snoc (α := fun _ => Z ⟶ Z) f e j.succ) =
        Fin.snoc (α := fun _ => Z ⟶ Z) (fun j : Fin n => f j.succ) e := by
      funext j
      induction j using Fin.lastCases with
      | last => rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
      | cast j => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    have h : braidClosureValue.tensorPowMap (n + 2) (Fin.snoc (α := fun _ => Z ⟶ Z) f e) =
        (f 0 ⊗ₘ braidClosureValue.tensorPowMap (n + 1)
          (Fin.snoc (α := fun _ => Z ⟶ Z) (fun j : Fin n => f j.succ) e)) := by
      rw [← hs, ← h0]
      rfl
    rw [h]
    exact tensorHom_comp_shift (f 0) _ e _ _ (tensorPowMap_snoc n (fun j => f j.succ) e)

/-- A morphism of the first two factors is not moved by one more factor on the right. -/
theorem firstTwo_whiskerRight_comp_shift {P Q : C} (f : Z ⊗ Z ⟶ Z ⊗ Z) (s : P ⊗ Z ⟶ Q) :
    ((α_ Z Z P).inv ≫ f ▷ P ≫ (α_ Z Z P).hom) ▷ Z ≫ (α_ Z (Z ⊗ P) Z).hom ≫
        Z ◁ ((α_ Z P Z).hom ≫ Z ◁ s) =
      ((α_ Z (Z ⊗ P) Z).hom ≫ Z ◁ ((α_ Z P Z).hom ≫ Z ◁ s)) ≫
        (α_ Z Z Q).inv ≫ f ▷ Q ≫ (α_ Z Z Q).hom := by
  have h : f ▷ (P ⊗ Z) ≫ (Z ⊗ Z) ◁ s = (Z ⊗ Z) ◁ s ≫ f ▷ Q := (whisker_exchange _ _).symm
  calc
    _ = 𝟙 _ ⊗≫ (f ▷ (P ⊗ Z) ≫ (Z ⊗ Z) ◁ s) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((Z ⊗ Z) ◁ s ≫ f ▷ Q) ⊗≫ 𝟙 _ := by rw [h]
    _ = _ := by monoidal

variable [BraidedCategory C]

/-- A generator is not moved by one more strand on the right. -/
theorem gen_whiskerRight_comp_shift : ∀ (n : ℕ) (i : Fin n),
    (gen Z n i).hom ▷ Z ≫ (strandShift Z (n + 1)).hom =
      (strandShift Z (n + 1)).hom ≫ (gen Z (n + 1) i.castSucc).hom
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => exact firstTwo_whiskerRight_comp_shift (β_ Z Z).hom (strandShift Z n).hom
    | succ i =>
      change (Z ◁ (gen Z n i).hom) ▷ Z ≫ (α_ Z (tensorPow Z (n + 1)) Z).hom ≫
          Z ◁ (strandShift Z (n + 1)).hom =
        ((α_ Z (tensorPow Z (n + 1)) Z).hom ≫ Z ◁ (strandShift Z (n + 1)).hom) ≫
          Z ◁ (gen Z (n + 1) i.castSucc).hom
      rw [associator_naturality_middle_assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        gen_whiskerRight_comp_shift n i]
      exact congrArg _ (MonoidalCategory.whiskerLeft_comp _ _ _)

omit [MonoidalCategory C] [BraidedCategory C] in
/-- A morphism that carries one automorphism to another carries the inverse to the inverse. -/
theorem inv_comp_eq_comp_inv {A B : C} (a : A ≅ A) (b : B ≅ B) (s : A ⟶ B)
    (h : a.hom ≫ s = s ≫ b.hom) : a.inv ≫ s = s ≫ b.inv := by
  rw [Iso.eq_comp_inv, Category.assoc, ← h, Iso.inv_hom_id_assoc]

/-- A letter of a braid word, as an automorphism of the tensor power. -/
def letterIso (Z : C) (n : ℕ) (i : Fin n) (b : Bool) : tensorPow Z (n + 1) ≅ tensorPow Z (n + 1) :=
  if b then gen Z n i else Iso.symm (gen Z n i)

/-- A letter is not moved by one more strand on the right. -/
theorem letterIso_whiskerRight_comp_shift (n : ℕ) (i : Fin n) (b : Bool) :
    (letterIso Z n i b).hom ▷ Z ≫ (strandShift Z (n + 1)).hom =
      (strandShift Z (n + 1)).hom ≫ (letterIso Z (n + 1) i.castSucc b).hom := by
  cases b
  · exact inv_comp_eq_comp_inv (whiskerRightIso (gen Z n i) Z) (gen Z (n + 1) i.castSucc) _
      (gen_whiskerRight_comp_shift n i)
  · exact gen_whiskerRight_comp_shift n i

/-- The automorphism of the tensor power given by a braid word. -/
def wordIso (Z : C) (n : ℕ) (w : List (Fin (n - 1) × Bool)) : tensorPow Z n ≅ tensorPow Z n :=
  rep Z n (BraidGroup.mk n (FreeGroup.mk w))

/-- The empty word acts as the identity. -/
theorem wordIso_nil (n : ℕ) : (wordIso Z n []).hom = 𝟙 (tensorPow Z n) := by
  have h : FreeGroup.mk ([] : List (Fin (n - 1) × Bool)) = 1 := rfl
  rw [wordIso, h, map_one, map_one]
  rfl

/-- The first of two words acts last. -/
theorem wordIso_append (n : ℕ) (w₁ w₂ : List (Fin (n - 1) × Bool)) :
    (wordIso Z n (w₁ ++ w₂)).hom = (wordIso Z n w₂).hom ≫ (wordIso Z n w₁).hom := by
  rw [wordIso, ← FreeGroup.mul_mk, map_mul, map_mul]
  rfl

/-- A word with one more letter in front acts by the rest of the word, then by the letter. -/
theorem wordIso_cons (n : ℕ) (i : Fin n) (b : Bool) (w : List (Fin (n + 1 - 1) × Bool)) :
    (wordIso Z (n + 1) ((i, b) :: w)).hom =
      (wordIso Z (n + 1) w).hom ≫ (letterIso Z n i b).hom := by
  refine (wordIso_append (n + 1) [(i, b)] w).trans (congrArg _ ?_)
  cases b
  · have h1 : FreeGroup.mk [((i : Fin (n + 1 - 1)), false)] = (FreeGroup.of i)⁻¹ := rfl
    rw [wordIso, h1, map_inv, map_inv, BraidGroup.mk_of, rep_σ]
    rfl
  · have h1 : FreeGroup.mk [((i : Fin (n + 1 - 1)), true)] = FreeGroup.of i := rfl
    rw [wordIso, h1, BraidGroup.mk_of, rep_σ]
    rfl

/-- A braid word is not moved by one more strand on the right. -/
theorem wordIso_whiskerRight_comp_shift (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)) :
    (wordIso Z (n + 1) w).hom ▷ Z ≫ (strandShift Z (n + 1)).hom =
      (strandShift Z (n + 1)).hom ≫ (wordIso Z (n + 2)
        (w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 + 1 - 1)), x.2))).hom := by
  induction w with
  | nil =>
    rw [List.map_nil, wordIso_nil, wordIso_nil, id_whiskerRight]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | cons g w ih =>
    obtain ⟨i, b⟩ := g
    refine (congrArg (fun f => f ▷ Z ≫ (strandShift Z (n + 1)).hom) (wordIso_cons n i b w)).trans
      (Eq.trans ?_ (congrArg _ (wordIso_cons (n + 1) (i.castSucc : Fin (n + 1)) b _)).symm)
    rw [comp_whiskerRight, Category.assoc, letterIso_whiskerRight_comp_shift, ← Category.assoc, ih,
      Category.assoc]

/-- An automorphism of the last factor of a tensor power and one more factor. -/
def lastTwo (m : ℕ) (c : Z ⊗ Z ≅ Z ⊗ Z) : tensorPow Z (m + 1) ⊗ Z ≅ tensorPow Z (m + 1) ⊗ Z :=
  whiskerRightIso (strandShift Z m).symm Z ≪≫
    (α_ (tensorPow Z m) Z Z ≪≫ whiskerLeftIso (tensorPow Z m) c ≪≫
      (α_ (tensorPow Z m) Z Z).symm) ≪≫ whiskerRightIso (strandShift Z m) Z

omit [BraidedCategory C] in
/-- One more factor on the left of the last two factors. -/
theorem lastTwo_succ_aux {P Q : C} (c : Z ⊗ Z ⟶ Z ⊗ Z) (s' : Z ⊗ P ⟶ P ⊗ Z) (s : P ⊗ Z ⟶ Z ⊗ P)
    (t : (Z ⊗ P) ⊗ Z ⟶ Q) :
    ((Z ◁ s' ≫ (α_ Z P Z).inv) ▷ Z ≫
        ((α_ (Z ⊗ P) Z Z).hom ≫ (Z ⊗ P) ◁ c ≫ (α_ (Z ⊗ P) Z Z).inv) ≫
          ((α_ Z P Z).hom ≫ Z ◁ s) ▷ Z) ≫ (α_ Z (Z ⊗ P) Z).hom ≫ Z ◁ t =
      (α_ Z (Z ⊗ P) Z).hom ≫
        Z ◁ ((s' ▷ Z ≫ ((α_ P Z Z).hom ≫ P ◁ c ≫ (α_ P Z Z).inv) ≫ s ▷ Z) ≫ t) := by
  monoidal

/-- The braiding of the last two factors is the last generator. -/
theorem lastTwo_comp_shift : ∀ m : ℕ,
    (lastTwo m (β_ Z Z)).hom ≫ (strandShift Z (m + 1)).hom =
      (strandShift Z (m + 1)).hom ≫ (gen Z (m + 1) (Fin.last m)).hom
  | 0 => by
    change (((ρ_ Z).hom ≫ (λ_ Z).inv) ▷ Z ≫
        ((α_ (𝟙_ C) Z Z).hom ≫ 𝟙_ C ◁ (β_ Z Z).hom ≫ (α_ (𝟙_ C) Z Z).inv) ≫
          ((λ_ Z).hom ≫ (ρ_ Z).inv) ▷ Z) ≫
        (α_ Z (𝟙_ C) Z).hom ≫ Z ◁ ((λ_ Z).hom ≫ (ρ_ Z).inv) =
      ((α_ Z (𝟙_ C) Z).hom ≫ Z ◁ ((λ_ Z).hom ≫ (ρ_ Z).inv)) ≫
        (α_ Z Z (𝟙_ C)).inv ≫ (β_ Z Z).hom ▷ 𝟙_ C ≫ (α_ Z Z (𝟙_ C)).hom
    monoidal
  | m + 1 =>
    (lastTwo_succ_aux (β_ Z Z).hom (strandShift Z m).inv (strandShift Z m).hom
      (strandShift Z (m + 1)).hom).trans
      ((congrArg (fun g => (α_ Z (tensorPow Z (m + 1)) Z).hom ≫ Z ◁ g) (lastTwo_comp_shift m)).trans
        ((congrArg ((α_ Z (tensorPow Z (m + 1)) Z).hom ≫ ·)
          (MonoidalCategory.whiskerLeft_comp Z _ _)).trans (Category.assoc _ _ _).symm))

/-- The inverse of the braiding of the last two factors is the inverse of the last generator. -/
theorem lastTwo_symm_comp_shift (m : ℕ) :
    (lastTwo m (β_ Z Z).symm).hom ≫ (strandShift Z (m + 1)).hom =
      (strandShift Z (m + 1)).hom ≫ (gen Z (m + 1) (Fin.last m)).inv := by
  have h : (lastTwo m (β_ Z Z).symm).hom = (lastTwo m (β_ Z Z)).inv := by
    simp [lastTwo]
  rw [h]
  exact inv_comp_eq_comp_inv _ (gen Z (m + 1) (Fin.last m)) _ (lastTwo_comp_shift m)

end Shift

variable [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {Z : C} {n : ℕ}

/-- The trace of the braid of the word `w` on the tensor power of `Z`, preceded by the
endomorphism `f a` in the slot `a`. -/
def slotTrace (θ : 𝟭 C ≅ 𝟭 C) (w : List (Fin (n - 1) × Bool)) (f : Fin n → (Z ⟶ Z)) :
    End (𝟙_ C) :=
  ribbonTrace θ (braidClosureValue.tensorPowMap n f ≫ (wordIso Z n w).hom)

/-- **Conjugation**: the first of two words is carried to the end, and the endomorphisms along
its strands. -/
theorem slotTrace_append_comm (w₁ w₂ : List (Fin (n - 1) × Bool)) (f f' : Fin n → (Z ⟶ Z))
    (h : ∀ a, f' (strandPerm w₁ a) = f a) :
    slotTrace θ (w₁ ++ w₂) f = slotTrace θ (w₂ ++ w₁) f' := by
  have h1 : braidClosureValue.tensorPowMap n f' ≫ (wordIso Z n w₁).hom =
      (wordIso Z n w₁).hom ≫ braidClosureValue.tensorPowMap n f := by
    refine (tensorPowMap_comp_rep_strandPerm w₁ f').trans ?_
    simp only [h]
    rfl
  rw [slotTrace, slotTrace, wordIso_append, wordIso_append, ← Category.assoc, ribbonTrace_comm,
    ← Category.assoc, ← h1, Category.assoc]

/-- The twist for a positive crossing, its inverse for a negative one. -/
def kink (θ : 𝟭 C ≅ 𝟭 C) (Z : C) (b : Bool) : Z ⟶ Z :=
  if b then θ.hom.app Z else θ.inv.app Z

/-- The crossing of the last factor with one more factor closes to a kink. -/
theorem rightPartialTrace_lastTwo (hθ : IsRibbon θ) (m : ℕ) (b : Bool) (e : Z ⟶ Z) :
    ModifiedTrace.rightPartialTrace θ Z (tensorPow Z (m + 1) ◁ e ≫
        (lastTwo m (if b then β_ Z Z else (β_ Z Z).symm)).hom) =
      (strandShift Z m).inv ≫ tensorPow Z m ◁ (kink θ Z b ≫ e) ≫ (strandShift Z m).hom := by
  have h1 : ModifiedTrace.rightPartialTrace θ Z
      (Z ◁ e ≫ (if b then β_ Z Z else (β_ Z Z).symm).hom) = kink θ Z b ≫ e := by
    cases b
    · change ModifiedTrace.rightPartialTrace θ Z (Z ◁ e ≫ (β_ Z Z).inv) = θ.inv.app Z ≫ e
      rw [BraidedCategory.braiding_inv_naturality_right,
        ModifiedTrace.rightPartialTrace_comp_whiskerRight,
        ModifiedTrace.rightPartialTrace_braiding_inv hθ]
    · exact ModifiedTrace.rightPartialTrace_whiskerLeft_comp_braiding θ Z e
  have h2 : tensorPow Z (m + 1) ◁ e ≫
        (lastTwo m (if b then β_ Z Z else (β_ Z Z).symm)).hom =
      (strandShift Z m).inv ▷ Z ≫ ((α_ (tensorPow Z m) Z Z).hom ≫
        tensorPow Z m ◁ (Z ◁ e ≫ (if b then β_ Z Z else (β_ Z Z).symm).hom) ≫
          (α_ (tensorPow Z m) Z Z).inv) ≫ (strandShift Z m).hom ▷ Z := by
    change tensorPow Z (m + 1) ◁ e ≫ (strandShift Z m).inv ▷ Z ≫
      ((α_ (tensorPow Z m) Z Z).hom ≫ tensorPow Z m ◁ _ ≫ (α_ (tensorPow Z m) Z Z).inv) ≫
        (strandShift Z m).hom ▷ Z = _
    rw [whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc, associator_naturality_right_assoc]
  rw [h2, ModifiedTrace.rightPartialTrace_whiskerRight_comp,
    ModifiedTrace.rightPartialTrace_comp_whiskerRight,
    ModifiedTrace.rightPartialTrace_associator_conj, h1]

/-- **Stabilisation**: a crossing of the last strand with one more strand closes to a kink. -/
theorem slotTrace_cons_last (hθ : IsRibbon θ) (w : List (Fin (n + 1 - 1) × Bool)) (b : Bool)
    (f : Fin (n + 1) → (Z ⟶ Z)) (e : Z ⟶ Z) :
    slotTrace θ (((Fin.last n : Fin (n + 1 + 1 - 1)), b) ::
        w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 + 1 - 1)), x.2))
          (Fin.snoc (α := fun _ => Z ⟶ Z) f e) =
      ribbonTrace θ ((braidClosureValue.tensorPowMap (n + 1) f ≫ (wordIso Z (n + 1) w).hom) ≫
        (strandShift Z n).inv ≫ tensorPow Z n ◁ (kink θ Z b ≫ e) ≫ (strandShift Z n).hom) := by
  have hc : (lastTwo n (if b then β_ Z Z else (β_ Z Z).symm)).hom ≫ (strandShift Z (n + 1)).hom =
      (strandShift Z (n + 1)).hom ≫ (letterIso Z (n + 1) (Fin.last n) b).hom := by
    cases b
    · exact lastTwo_symm_comp_shift n
    · exact lastTwo_comp_shift n
  have h : ((braidClosureValue.tensorPowMap (n + 1) f ≫ (wordIso Z (n + 1) w).hom) ▷ Z ≫
        tensorPow Z (n + 1) ◁ e ≫ (lastTwo n (if b then β_ Z Z else (β_ Z Z).symm)).hom) ≫
          (strandShift Z (n + 1)).hom =
      (strandShift Z (n + 1)).hom ≫ braidClosureValue.tensorPowMap (n + 2)
        (Fin.snoc (α := fun _ => Z ⟶ Z) f e) ≫ (wordIso Z (n + 2) (((Fin.last n :
          Fin (n + 1 + 1 - 1)), b) :: w.map fun x =>
            ((⟨x.1.val, by omega⟩ : Fin (n + 1 + 1 - 1)), x.2))).hom := by
    calc
      _ = ((braidClosureValue.tensorPowMap (n + 1) f ⊗ₘ e) ≫ (wordIso Z (n + 1) w).hom ▷ Z) ≫
          (lastTwo n (if b then β_ Z Z else (β_ Z Z).symm)).hom ≫ (strandShift Z (n + 1)).hom := by
        rw [comp_whiskerRight, MonoidalCategory.tensorHom_def]
        simp only [Category.assoc, whisker_exchange_assoc]
      _ = (braidClosureValue.tensorPowMap (n + 1) f ⊗ₘ e) ≫
          ((wordIso Z (n + 1) w).hom ▷ Z ≫ (strandShift Z (n + 1)).hom) ≫
            (letterIso Z (n + 1) (Fin.last n) b).hom := by
        rw [hc]
        simp only [Category.assoc]
      _ = ((braidClosureValue.tensorPowMap (n + 1) f ⊗ₘ e) ≫ (strandShift Z (n + 1)).hom) ≫
          (wordIso Z (n + 2) (w.map fun x =>
            ((⟨x.1.val, by omega⟩ : Fin (n + 1 + 1 - 1)), x.2))).hom ≫
              (letterIso Z (n + 1) (Fin.last n) b).hom := by
        rw [wordIso_whiskerRight_comp_shift]
        simp only [Category.assoc]
      _ = _ := by
        rw [tensorPowMap_snoc, Category.assoc]
        exact congrArg _ (congrArg _ (wordIso_cons (n + 1) (Fin.last n) b _).symm)
  refine (congrArg (ribbonTrace θ) ((Iso.inv_comp_eq _).2 h).symm).trans ?_
  rw [ribbonTrace_conj, ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ.1]
  refine congrArg (ribbonTrace θ) ((ModifiedTrace.rightPartialTrace_whiskerRight_comp θ Z _ _).trans
    (congrArg _ (rightPartialTrace_lastTwo hθ n b e)))

section Linear

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] in
/-- A kink on an idempotent on which the twist is the scalar `t`. -/
theorem kink_comp {t : k} (ht : t ≠ 0) {e : Z ⟶ Z} (h : θ.hom.app Z ≫ e = t • e) (b : Bool) :
    kink θ Z b ≫ e = t ^ (if b then 1 else -1 : ℤ) • e := by
  cases b
  · have h1 : e = t • θ.inv.app Z ≫ e := by
      rw [← Linear.comp_smul, ← h, Iso.inv_hom_id_app_assoc]
    change θ.inv.app Z ≫ e = t ^ (-1 : ℤ) • e
    nth_rewrite 2 [h1]
    rw [smul_smul, zpow_neg_one, inv_mul_cancel₀ ht, one_smul]
  · change θ.hom.app Z ≫ e = t ^ (1 : ℤ) • e
    rw [zpow_one, h]

/-- **Stabilisation** on an idempotent on which the twist is a scalar. -/
theorem slotTrace_stab (hθ : IsRibbon θ) (w : List (Fin (n + 1 - 1) × Bool)) (b : Bool)
    (f : Fin (n + 1) → (Z ⟶ Z)) {t : k} (ht : t ≠ 0)
    (hf : f (Fin.last n) ≫ f (Fin.last n) = f (Fin.last n))
    (h : θ.hom.app Z ≫ f (Fin.last n) = t • f (Fin.last n)) :
    slotTrace θ (((Fin.last n : Fin (n + 1 + 1 - 1)), b) ::
        w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 + 1 - 1)), x.2))
          (Fin.snoc (α := fun _ => Z ⟶ Z) f (f (Fin.last n))) =
      t ^ (if b then 1 else -1 : ℤ) • slotTrace θ w f := by
  have hs := tensorPowMap_snoc n (Fin.init (α := fun _ => Z ⟶ Z) f) (f (Fin.last n))
  rw [Fin.snoc_init_self] at hs
  have hF : ((strandShift Z n).inv ≫ tensorPow Z n ◁ f (Fin.last n) ≫ (strandShift Z n).hom) ≫
      braidClosureValue.tensorPowMap (n + 1) f = braidClosureValue.tensorPowMap (n + 1) f := by
    rw [Category.assoc, Category.assoc, ← hs, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, hf,
      Category.id_comp, hs, Iso.inv_hom_id_assoc]
  rw [slotTrace_cons_last hθ, kink_comp ht h, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, Linear.comp_smul, ribbonTrace_smul, ribbonTrace_comm, ← Category.assoc, hF]
  rfl

/-- The trace of a labelled braid word, divided by the scalars of the twist of its labels to the
power of their writhes. -/
def labelledTrace {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : 𝟭 C ≅ 𝟭 C) (e : ι → (Z ⟶ Z))
    (t : ι → k) (x : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)) : End (𝟙_ C) :=
  (∏ c, t c ^ (-weightedExponent (fun i j => if i = c ∧ j = c then 1 else 0) x.2.1 x.2.2)) •
    slotTrace θ x.2.1 (e ∘ x.2.2)

/-- **Labelled braids that are related by Markov's moves** have the same trace, divided by the
scalars of the twist. -/
theorem labelledTrace_eq_of_lMarkovEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hθ : IsRibbon θ) {e : ι → (Z ⟶ Z)} {t : ι → k} (ht : ∀ c, t c ≠ 0)
    (he : ∀ c, e c ≫ e c = e c) (hte : ∀ c, θ.hom.app Z ≫ e c = t c • e c) {n' : ℕ}
    (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool)) (lab : Fin n → ι)
    (lab' : Fin n' → ι) (hlab : ∀ a, lab (strandPerm w a) = lab a)
    (h : LMarkovEquiv (⟨n, BraidGroup.mk n (FreeGroup.mk w), lab⟩ :
        (n : ℕ) × BraidGroup n × (Fin n → ι))
      ⟨n', BraidGroup.mk n' (FreeGroup.mk w'), lab'⟩) :
    labelledTrace θ e t ⟨n, w, lab⟩ = labelledTrace θ e t ⟨n', w', lab'⟩ := by
  refine rel_of_lMarkovEquiv (fun x y => labelledTrace θ e t x = labelledTrace θ e t y)
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ ?_ ?_ ?_ w w' lab lab' hlab h
  · intro n w w' lab _ hw
    simp only [labelledTrace, weightedExponent_congr _ hw, slotTrace, wordIso, hw]
  · intro n w₁ w₂ lab lab' h₁ h₂
    simp only [labelledTrace, weightedExponent_append_comm _ w₁ w₂ lab lab' h₁ h₂]
    rw [slotTrace_append_comm w₁ w₂ (e ∘ lab) (e ∘ lab') fun a => congrArg e (h₂ a)]
  · intro n hn w b lab lab' _ h₁ h₂
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hf : e ∘ lab' = Fin.snoc (α := fun _ => Z ⟶ Z) (e ∘ lab) ((e ∘ lab) (Fin.last n)) := by
      funext a
      induction a using Fin.lastCases with
      | last => rw [Fin.snoc_last, Function.comp_apply, h₂]; rfl
      | cast a => rw [Fin.snoc_castSucc, Function.comp_apply, h₁]; rfl
    have hT : slotTrace θ (((⟨n + 1 - 1, by omega⟩ : Fin (n + 1 + 1 - 1)), b) ::
        w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 + 1 - 1)), x.2)) (e ∘ lab') =
        t (lab (Fin.last n)) ^ (if b then 1 else -1 : ℤ) • slotTrace θ w (e ∘ lab) := by
      rw [hf]
      exact slotTrace_stab hθ w b (e ∘ lab) (ht _) (he _) (hte _)
    simp only [labelledTrace, weightedExponent_stab _ hn w b lab lab' h₁ h₂]
    rw [hT, smul_smul]
    refine congrArg (· • slotTrace θ w (e ∘ lab)) ?_
    set s : ℤ := if b then 1 else -1
    have hl : lab ⟨n + 1 - 1, by omega⟩ = lab (Fin.last n) := rfl
    have h1 : ∏ c, t c ^ (-(s * if lab (Fin.last n) = c ∧ lab (Fin.last n) = c then 1 else 0)) =
        t (lab (Fin.last n)) ^ (-s) := by
      rw [Finset.prod_eq_single (lab (Fin.last n)) (fun c _ hc => ?_)
        fun hc => absurd (Finset.mem_univ _) hc, if_pos ⟨rfl, rfl⟩, mul_one]
      rw [if_neg fun hc' => hc hc'.1.symm, mul_zero, neg_zero, zpow_zero]
    simp only [hl, neg_add, zpow_add₀ (ht _)]
    rw [Finset.prod_mul_distrib, h1, mul_right_comm, ← zpow_add₀ (ht _), neg_add_cancel, zpow_zero,
      one_mul]

end Linear

end ReshetikhinTuraev

end
