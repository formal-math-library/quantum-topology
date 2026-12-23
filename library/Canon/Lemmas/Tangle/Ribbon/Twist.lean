import Canon.Lemmas.Tangle.Ribbon.Braiding
import Canon.Lemmas.Pivotal.Curl
import Canon.Lemmas.Pivotal.FullTwist
import Canon.TensorCat.Ribbon

/-!
# The twist of the presented ribbon category

The twist of a one-letter word is the positive curl to the right of the strand; the twist of a
word is defined by the balancing formula. Modulo the relations of `TangleB.RibbonCat.Rel` it is a
natural automorphism of the identity functor, balanced with the braiding and compatible with
duals: `TangleB.RibbonCat` is a ribbon category.
-/

open CategoryTheory MonoidalCategory Autonomous.WordCat

namespace TangleB

namespace RibbonCat

/-! ### The two pairings of a strand -/

/-- The pairing of the strands of signs `s` and `!s` by the cup and the cap of sign `s`. -/
@[instance_reducible]
def pairing (s : Bool) : ExactPairing (pt s) (pt (!s)) :=
  @MonoidalQuotient.exactPairing _ _ _ Rel (Diag.pt s) (Diag.pt (!s))
    (exactPairingOfEq (S := sig) s (!s) rfl)

/-- The pairing of the strands of signs `!s` and `s` by the cup and the cap of sign `!s`. -/
@[instance_reducible]
def pairing' (s : Bool) : ExactPairing (pt (!s)) (pt s) :=
  @MonoidalQuotient.exactPairing _ _ _ Rel (Diag.pt (!s)) (Diag.pt s)
    (exactPairingOfEq (S := sig) (!s) s (Bool.not_not s))

/-- The curl of a strand of sign `s` to its right, with a crossing of sign `p`. -/
def curlR (p s : Bool) : pt s ⟶ pt s := proj.map (Diag.curlR p s)

/-- The curl of a strand of sign `s` to its left, with a crossing of sign `p`. -/
def curlL (p s : Bool) : pt s ⟶ pt s := proj.map (Diag.curlL p s)

theorem curlR_true (s : Bool) :
    curlR true s = @Pivotal.rightPartialTrace _ _ _ (pt s) (pt (!s)) (pairing s) (pairing' s) _ _
      (β_ (pt s) (pt s)).hom := by
  rw [braiding_pt_pt]
  rfl

theorem curlR_false (s : Bool) :
    curlR false s = @Pivotal.rightPartialTrace _ _ _ (pt s) (pt (!s)) (pairing s) (pairing' s) _ _
      (β_ (pt s) (pt s)).inv := by
  rw [braiding_pt_pt]
  rfl

theorem curlL_true (s : Bool) :
    curlL true s = @Pivotal.leftPartialTrace _ _ _ (pt s) (pt (!s)) (pairing s) (pairing' s) _ _
      (β_ (pt s) (pt s)).hom := by
  rw [braiding_pt_pt]
  rfl

theorem curlL_pos (s : Bool) : curlL true s = curlR true s :=
  MonoidalQuotient.functor_map_eq (Rel.curlL_pos s)

theorem curlL_neg (s : Bool) : curlL false s = curlR false s :=
  MonoidalQuotient.functor_map_eq (Rel.curlL_neg s)

/-- The twist of a strand: the positive curl to its right; its inverse is the negative curl. -/
def twistPt (s : Bool) : pt s ≅ pt s where
  hom := curlR true s
  inv := curlR false s
  hom_inv_id := MonoidalQuotient.functor_map_eq (Rel.curlR_pos_neg s)
  inv_hom_id := MonoidalQuotient.functor_map_eq (Rel.curlR_neg_pos s)

/-- The cap of sign `!s` is the twist, the crossing and the cap of sign `s`. -/
theorem cap'_eq (s : Bool) :
    cap' s = (twistPt s).hom ▷ pt (!s) ≫ (β_ (pt s) (pt (!s))).hom ≫ cap s := by
  let _ := pairing s
  let _ := pairing' s
  have h := Pivotal.rightPartialTrace_braiding_hom_comp_evaluation (pt s) (pt (!s))
  rw [← curlR_true] at h
  exact h.symm

/-- The cap of sign `!s` is the inverse twist, the inverse crossing and the cap of sign `s`. -/
theorem cap'_eq_inv (s : Bool) :
    cap' s = (twistPt s).inv ▷ pt (!s) ≫ (β_ (pt (!s)) (pt s)).inv ≫ cap s := by
  let _ := pairing s
  let _ := pairing' s
  have h := Pivotal.rightPartialTrace_braiding_inv_comp_evaluation (pt s) (pt (!s))
  rw [← curlR_false] at h
  exact h.symm

/-- The cup of sign `!s` is the cup of sign `s`, the twist and the crossing. -/
theorem cup'_eq (s : Bool) :
    cup' s = cup s ≫ (twistPt s).hom ▷ pt (!s) ≫ (β_ (pt s) (pt (!s))).hom := by
  let _ := pairing s
  let _ := pairing' s
  have h := Pivotal.coevaluation_comp_leftPartialTrace_braiding_hom (pt s) (pt (!s))
  rw [← curlL_true, curlL_pos] at h
  exact h.symm

/-- The cap of sign `s` is the twist of the strand of sign `!s`, the crossing and the cap of
sign `!s`. -/
theorem cap_eq (s : Bool) :
    cap s = (twistPt (!s)).hom ▷ pt s ≫ (β_ (pt (!s)) (pt s)).hom ≫ cap' s := by
  cases s
  · exact cap'_eq true
  · exact cap'_eq false

/-- The cup of sign `s` is the cup of sign `!s`, the twist of the strand of sign `!s` and the
crossing. -/
theorem cup_eq (s : Bool) :
    cup s = cup' s ≫ (twistPt (!s)).hom ▷ pt s ≫ (β_ (pt (!s)) (pt s)).hom := by
  cases s
  · exact cup'_eq true
  · exact cup'_eq false

/-! ### The tensor product is strict -/

/-- Conjugation by the left unitor does nothing: `𝟙_ ⊗ v` is `v`. -/
theorem leftUnitor_conj {v : RibbonCat} (f : v ⟶ v) :
    (λ_ v).hom ≫ f ≫ (λ_ v).inv = (show 𝟙_ RibbonCat ⊗ v ⟶ 𝟙_ RibbonCat ⊗ v from f) := by
  induction f using MonoidalQuotient.hom_induction with | _ g =>
  induction g using Autonomous.WordCat.hom_induction with | _ a =>
  exact congrArg proj.map (homMk_congr (by simp [Word.comp, Word.ofEq]))

/-- Conjugation by the right unitor of a one-letter word does nothing: `pt s ⊗ 𝟙_` is `pt s`. -/
theorem rightUnitor_conj_pt (s : Bool) (f : pt s ⟶ pt s) :
    (ρ_ (pt s)).hom ≫ f ≫ (ρ_ (pt s)).inv =
      (show pt s ⊗ 𝟙_ RibbonCat ⟶ pt s ⊗ 𝟙_ RibbonCat from f) := by
  induction f using MonoidalQuotient.hom_induction with | _ g =>
  induction g using Autonomous.WordCat.hom_induction with | _ a =>
  exact congrArg proj.map (homMk_congr (by simp [Word.comp, Word.ofEq]))

/-- Conjugation by the associator of a one-letter word and two words does nothing:
`(pt s ⊗ u) ⊗ v` is `pt s ⊗ (u ⊗ v)`. -/
theorem associator_conj_pt (s : Bool) (u v : RibbonCat)
    (f : (pt s ⊗ u) ⊗ v ⟶ (pt s ⊗ u) ⊗ v) :
    (α_ (pt s) u v).inv ≫ f ≫ (α_ (pt s) u v).hom =
      (show pt s ⊗ (u ⊗ v) ⟶ pt s ⊗ (u ⊗ v) from f) := by
  induction f using MonoidalQuotient.hom_induction with | _ g =>
  induction g using Autonomous.WordCat.hom_induction with | _ a =>
  exact congrArg proj.map (homMk_congr (by simp [Word.comp, Word.ofEq]))

/-! ### The twist of a word -/

/-- The twist of a word: the identity of the empty word, and the double braiding of the first
strand with the rest followed by the twists of the first strand and of the rest. -/
noncomputable def twistHom : (w : List Bool) → (ofList w ⟶ ofList w)
  | [] => 𝟙 _
  | s :: w => (show pt s ⊗ ofList w ⟶ pt s ⊗ ofList w from
      Pivotal.monodromy (pt s) (ofList w) ≫ ((twistPt s).hom ⊗ₘ twistHom w))

theorem twistHom_cons (s : Bool) (w : List Bool) :
    twistHom (s :: w) = (show pt s ⊗ ofList w ⟶ pt s ⊗ ofList w from
      Pivotal.monodromy (pt s) (ofList w) ≫ ((twistPt s).hom ⊗ₘ twistHom w)) := rfl

/-- The twist of a one-letter word is the twist of the strand. -/
theorem twistHom_singleton (s : Bool) : twistHom [s] = (twistPt s).hom := by
  refine Eq.trans ?_ (rightUnitor_conj_pt s (twistPt s).hom)
  change Pivotal.monodromy (pt s) (𝟙_ RibbonCat) ≫ ((twistPt s).hom ⊗ₘ 𝟙 (𝟙_ RibbonCat)) = _
  simp [Pivotal.monodromy]

/-- The balancing formula for the twist of a concatenation of two words. -/
theorem twistHom_append (u v : List Bool) :
    twistHom (u ++ v) = (show ofList u ⊗ ofList v ⟶ ofList u ⊗ ofList v from
      Pivotal.monodromy (ofList u) (ofList v) ≫ (twistHom u ⊗ₘ twistHom v)) := by
  induction u with
  | nil =>
    refine (leftUnitor_conj (twistHom v)).symm.trans ?_
    change _ = Pivotal.monodromy (𝟙_ RibbonCat) (ofList v) ≫ (𝟙 (𝟙_ RibbonCat) ⊗ₘ twistHom v)
    simp [Pivotal.monodromy]
  | cons s u ih =>
    have key := Pivotal.monodromy_comp_tensorHom_assoc (X := pt s) (Y := ofList u)
      (Z := ofList v) (twistPt s).hom (twistHom u) (twistHom v)
    have h1 : twistHom (s :: (u ++ v)) = (show pt s ⊗ (ofList u ⊗ ofList v) ⟶
        pt s ⊗ (ofList u ⊗ ofList v) from
        Pivotal.monodromy (pt s) (ofList u ⊗ ofList v) ≫ ((twistPt s).hom ⊗ₘ
          (Pivotal.monodromy (ofList u) (ofList v) ≫ (twistHom u ⊗ₘ twistHom v)))) := by
      rw [twistHom_cons, ih]
      rfl
    refine h1.trans ?_
    refine Eq.trans ?_ (associator_conj_pt s (ofList u) (ofList v) _)
    change _ = (α_ (pt s) (ofList u) (ofList v)).inv ≫
      (Pivotal.monodromy (pt s ⊗ ofList u) (ofList v) ≫
        ((Pivotal.monodromy (pt s) (ofList u) ≫ ((twistPt s).hom ⊗ₘ twistHom u)) ⊗ₘ
          twistHom v)) ≫ (α_ (pt s) (ofList u) (ofList v)).hom
    rw [← key]
    simp

/-- The twist of a word, as an endomorphism of the object. -/
noncomputable def twistApp (w : RibbonCat) : w ⟶ w := twistHom w

theorem twistApp_unit : twistApp (𝟙_ RibbonCat) = 𝟙 _ := rfl

theorem twistApp_pt (s : Bool) : twistApp (pt s) = (twistPt s).hom := twistHom_singleton s

theorem twistApp_tensor (u v : RibbonCat) :
    twistApp (u ⊗ v) = Pivotal.monodromy u v ≫ (twistApp u ⊗ₘ twistApp v) :=
  twistHom_append u v

private theorem whisker_braiding_whisker_braiding {u v : RibbonCat} (a : u ⟶ u) (b : v ⟶ v) :
    a ▷ v ≫ (β_ u v).hom ≫ b ▷ u ≫ (β_ v u).hom = Pivotal.monodromy u v ≫ (a ⊗ₘ b) := by
  simp [Pivotal.monodromy, tensorHom_def]

/-- The cup is fixed by the double crossing followed by the twists of its two ends. -/
theorem cup_comp_twist (s : Bool) :
    cup s ≫ Pivotal.monodromy (pt s) (pt (!s)) ≫ ((twistPt s).hom ⊗ₘ (twistPt (!s)).hom) =
      cup s := by
  rw [← whisker_braiding_whisker_braiding]
  conv_rhs => rw [cup_eq s, cup'_eq s]
  simp only [Category.assoc]

/-- The cap is fixed by the double crossing followed by the twists of its two ends. -/
theorem twist_comp_cap (s : Bool) :
    Pivotal.monodromy (pt (!s)) (pt s) ≫ ((twistPt (!s)).hom ⊗ₘ (twistPt s).hom) ≫ cap s =
      cap s := by
  rw [← Category.assoc, ← whisker_braiding_whisker_braiding]
  conv_rhs => rw [cap_eq s, cap'_eq s]
  simp only [Category.assoc]

/-- The twist is natural. -/
theorem twistApp_naturality {v w : RibbonCat} (f : v ⟶ w) :
    f ≫ twistApp w = twistApp v ≫ f := by
  induction f using hom_induction_gen with
  | id w => simp
  | cross s t =>
    rw [twistApp_tensor, twistApp_tensor, twistApp_pt, twistApp_pt, ← braiding_pt_pt]
    simp [Pivotal.monodromy]
  | crossInv s t =>
    have h : (X s t).hom ≫ twistApp (pt t ⊗ pt s) = twistApp (pt s ⊗ pt t) ≫ (X s t).hom := by
      rw [twistApp_tensor, twistApp_tensor, twistApp_pt, twistApp_pt, ← braiding_pt_pt]
      simp [Pivotal.monodromy]
    rw [← cancel_epi (X s t).hom, Iso.hom_inv_id_assoc, reassoc_of% h, Iso.hom_inv_id,
      Category.comp_id]
  | cup s =>
    rw [twistApp_tensor, twistApp_pt, twistApp_pt, twistApp_unit, Category.id_comp]
    exact cup_comp_twist s
  | cap s =>
    rw [twistApp_tensor, twistApp_pt, twistApp_pt, twistApp_unit, Category.comp_id,
      Category.assoc]
    exact (twist_comp_cap s).symm
  | whiskerLeft u f h =>
    rw [twistApp_tensor, twistApp_tensor, ← Category.assoc, Pivotal.monodromy_naturality_right,
      Category.assoc, Category.assoc]
    congr 1
    rw [tensorHom_def, tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← h,
      MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]
  | whiskerRight f u h =>
    rw [twistApp_tensor, twistApp_tensor, ← Category.assoc, Pivotal.monodromy_naturality_left,
      Category.assoc, Category.assoc]
    congr 1
    rw [tensorHom_def, tensorHom_def, ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc,
      Category.assoc, whisker_exchange]
  | comp f g hf hg => rw [Category.assoc, hg, reassoc_of% hf]

instance twistApp_isIso (w : RibbonCat) : IsIso (twistApp w) := by
  induction w using obj_induction with
  | unit => rw [twistApp_unit]; infer_instance
  | tensor s w ih =>
    rw [twistApp_tensor, twistApp_pt]
    unfold Pivotal.monodromy
    infer_instance

/-- The twist of the presented ribbon category. -/
noncomputable def twist : 𝟭 RibbonCat ≅ 𝟭 RibbonCat :=
  NatIso.ofComponents (fun w => (asIso (twistApp w) : w ≅ w)) (fun f => twistApp_naturality f)

theorem twist_hom_app (w : RibbonCat) : twist.hom.app w = twistApp w := by rfl

/-- The twist is balanced with the braiding. -/
theorem isTwist_twist : TensorCat.IsTwist twist := fun u v => by
  change twistApp (u ⊗ v) = (β_ u v).hom ≫ (β_ v u).hom ≫ (twistApp u ⊗ₘ twistApp v)
  rw [twistApp_tensor]
  simp [Pivotal.monodromy]

/-! ### The twist and the duals -/

/-- The twist of a strand slides over the cap: the twist of the strand of sign `!s` on the left
leg is the twist of the strand of sign `s` on the right leg. -/
theorem twist_whiskerRight_comp_cap (s : Bool) :
    (twistPt (!s)).hom ▷ pt s ≫ cap s = pt (!s) ◁ (twistPt s).hom ≫ cap s := by
  have e1 : ∀ {Z : RibbonCat} (g : pt (!s) ⊗ pt s ⟶ Z),
      (twistPt (!s)).hom ▷ pt s ≫ Pivotal.monodromy (pt (!s)) (pt s) ≫ g =
        Pivotal.monodromy (pt (!s)) (pt s) ≫ (twistPt (!s)).hom ▷ pt s ≫ g := by
    intro Z g
    rw [← Category.assoc, Pivotal.monodromy_naturality_left, Category.assoc]
  have e2 : ∀ {Z : RibbonCat} (g : pt (!s) ⊗ pt s ⟶ Z),
      pt (!s) ◁ (twistPt s).hom ≫ Pivotal.monodromy (pt (!s)) (pt s) ≫ g =
        Pivotal.monodromy (pt (!s)) (pt s) ≫ pt (!s) ◁ (twistPt s).hom ≫ g := by
    intro Z g
    rw [← Category.assoc, Pivotal.monodromy_naturality_right, Category.assoc]
  have h1 : pt (!s) ◁ ((twistPt s).hom ≫ (twistPt s).hom) ≫
      Pivotal.monodromy (pt (!s)) (pt s) ≫ cap s = cap s := by
    have h := (cap'_eq s).symm.trans (cap'_eq_inv s)
    have h' := congrArg (fun f => (β_ (pt (!s)) (pt s)).hom ≫ (twistPt s).hom ▷ pt (!s) ≫ f) h
    simp only [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
      Iso.hom_inv_id_assoc] at h'
    rw [Pivotal.monodromy, Category.assoc, BraidedCategory.braiding_naturality_right_assoc]
    exact h'
  have h2 : (twistPt (!s)).hom ▷ pt s ≫ pt (!s) ◁ (twistPt s).hom ≫
      Pivotal.monodromy (pt (!s)) (pt s) ≫ cap s = cap s := by
    have h := twist_comp_cap s
    rw [tensorHom_def, Category.assoc] at h
    rw [e2, e1]
    exact h
  have h3 : pt (!s) ◁ (twistPt s).hom ≫ (twistPt (!s)).hom ▷ pt s ≫
      Pivotal.monodromy (pt (!s)) (pt s) ≫ cap s =
      pt (!s) ◁ (twistPt s).hom ≫ pt (!s) ◁ (twistPt s).hom ≫
        Pivotal.monodromy (pt (!s)) (pt s) ≫ cap s := by
    rw [whisker_exchange_assoc, h2, ← MonoidalCategory.whiskerLeft_comp_assoc, h1]
  rw [cancel_epi, e1, e2] at h3
  have : Epi (Pivotal.monodromy (pt (!s)) (pt s)) := by
    unfold Pivotal.monodromy
    infer_instance
  exact (cancel_epi _).1 h3

/-- The mate of the twist of a strand is the twist of the dual strand. -/
theorem rightMate_twistPt (s : Bool) :
    @Pivotal.rightMate _ _ _ (pt s) (pt (!s)) (pt s) (pt (!s)) (pairing s) (pairing s)
      (twistPt s).hom = (twistPt (!s)).hom := by
  let _ := pairing s
  apply Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := pt s) (X' := pt (!s))
  rw [Pivotal.rightMate_evaluation (pt s) (pt (!s)) (pt s) (pt (!s)) (twistPt s).hom]
  exact (twist_whiskerRight_comp_cap s).symm

/-- The twist is compatible with duals. -/
theorem rightAdjointMate_twistApp (w : RibbonCat) :
    rightAdjointMate (twistApp w) = twistApp wᘁ := by
  induction w using obj_induction with
  | unit => exact rightAdjointMate_id
  | tensor s w ih =>
    let _ := pairing s
    have h := Pivotal.rightMate_monodromy_comp_tensorHom (pt s) (pt (!s)) w (wᘁ)
      (twistPt s).hom (twistApp w)
    rw [rightMate_twistPt s] at h
    have ih' : Pivotal.rightMate w (wᘁ) w (wᘁ) (twistApp w) = twistApp wᘁ := ih
    rw [ih', ← twistApp_pt, ← twistApp_tensor, ← twistApp_pt, ← twistApp_tensor] at h
    exact h

/-- The presented ribbon category is a ribbon category. -/
theorem isRibbon_twist : TensorCat.IsRibbon twist :=
  ⟨isTwist_twist, fun w => rightAdjointMate_twistApp w⟩

end RibbonCat

end TangleB
