import Canon.Lemmas.Tangle.Coloured.Naturality

/-!
# The value of a coloured class is dinatural in a string with both ends on the lower line

Let `f` be a class of framed tangles from a sign word to the empty word, and let two
neighbouring letters `false`, `true` of the word be the ends of one string, said with colours:
admitted colours are equal at the two letters.  A morphism `g : X ⟶ Y` may be moved from one of
the two letters to the other (`TangleB.FramedHom.prefixMap_comp_cval`).  The proof reads the
naturality of the evaluation in the additive envelope for an elementary unipotent automorphism
at an entry that the class does not admit.

* `Autonomous.prefixMap`: a morphism behind a list of passive letters.
* `TangleB.FramedHom.prefixMap_comp_cval`: dinaturality.
-/

universe v u w

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon

namespace Autonomous

variable {L : Type w} {D : Type u} [Category.{v} D] [MonoidalCategory D] (o : L → D)

/-- A morphism of list tensor products behind a list of passive letters. -/
def prefixMap : (l : List L) → {s t : List L} → (listObj o s ⟶ listObj o t) →
    (listObj o (l ++ s) ⟶ listObj o (l ++ t))
  | [], _, _, φ => φ
  | z :: l, _, _, φ => o z ◁ prefixMap l φ

/-- The negative of a morphism behind passive letters. -/
theorem prefixMap_neg [Preadditive D] [MonoidalPreadditive D] :
    ∀ (l : List L) {s t : List L} (φ : listObj o s ⟶ listObj o t),
      prefixMap o l (-φ) = -prefixMap o l φ
  | [], _, _, _ => rfl
  | z :: l, s, t, φ => by
    change o z ◁ prefixMap o l (-φ) = -(o z ◁ prefixMap o l φ)
    rw [prefixMap_neg l φ]
    exact (tensorLeft (o z)).map_neg

end Autonomous

namespace TangleB.RibbonCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] {U : Mat_ C}

/-- An entry of a tensor product of matrices with identities on the diagonal, between two
members that agree on a list of first letters, is the entry for the other letters behind those
letters. -/
theorem listMap_apply_join_prefix_heq (E : ∀ s : Bool, valuationObj U s ⟶ valuationObj U s)
    (hE : ∀ s c, E s c c = 𝟙 ((valuationObj U s).X c)) :
    ∀ (l s : List Bool) (p : (listObj (valuationObj U) l).ι)
      (q q' : (listObj (valuationObj U) s).ι) {l₀ s₀ t₀ : List (C × Bool)},
      memberWord U l p = l₀ → memberWord U s q = s₀ → memberWord U s q' = t₀ →
      ∀ {φ : listObj signedObj s₀ ⟶ listObj signedObj t₀}, HEq (listMap E s q q') φ →
        HEq (listMap E (l ++ s) (Mat_.join (valuationObj U) l s (p, q))
          (Mat_.join (valuationObj U) l s (p, q'))) (prefixMap signedObj l₀ φ)
  | [], _, _, _, _, _, _, _, rfl, rfl, rfl, _, h => h
  | c :: l, s, (p₀, p), q, q', _, _, _, rfl, rfl, rfl, φ, h => by
    change HEq (listMap E (c :: (l ++ s)) (p₀, Mat_.join (valuationObj U) l s (p, q))
      (p₀, Mat_.join (valuationObj U) l s (p, q'))) _
    have e : listMap E (c :: (l ++ s)) (p₀, Mat_.join (valuationObj U) l s (p, q))
        (p₀, Mat_.join (valuationObj U) l s (p, q')) =
        (valuationObj U c).X p₀ ◁ listMap E (l ++ s) (Mat_.join (valuationObj U) l s (p, q))
          (Mat_.join (valuationObj U) l s (p, q')) := by
      rw [Mat_.listMap_cons_apply, hE]
      exact MonoidalCategory.id_tensorHom _ _
    rw [e]
    refine whiskerLeft_heq ?_ ?_ ?_
      (listMap_apply_join_prefix_heq E hE l s p q q' rfl rfl rfl h)
    · cases c <;> rfl
    · exact (listObj_X_eq_listObj_memberWord U _ _).trans
        (congrArg (listObj signedObj) (memberWord_join U l s (p, q)))
    · exact (listObj_X_eq_listObj_memberWord U _ _).trans
        (congrArg (listObj signedObj) (memberWord_join U l s (p, q')))

end TangleB.RibbonCat

namespace TangleB.FramedHom

open RibbonCat CategoryTheory.Mat_

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Dinaturality of the value in a string with both ends on the lower line.** -/
theorem prefixMap_comp_cval (hθ : TensorCat.IsRibbon θ) {v : List Bool} {f : FramedHom v []}
    (hc : f.NoCircles) {l r : List (C × Bool)} {X Y : C} (g : X ⟶ Y)
    (hv : (l ++ (X, false) :: (X, true) :: r).map Prod.snd = v)
    (hA : f.Admits ((l.map Prod.fst).map some ++ none :: none :: (r.map Prod.fst).map some)
      ([] : List (Option C)))
    (hne : ∀ {S : Type} (α β : List S) (a b : S), α.length = l.length →
      f.Admits (α ++ a :: b :: β) ([] : List S) → a = b) :
    prefixMap signedObj l (s := (Y, false) :: (X, true) :: r)
        (t := (X, false) :: (X, true) :: r)
        ((gᘁ) ▷ (X ⊗ listObj signedObj r)) ≫ f.cval hθ (l ++ (X, false) :: (X, true) :: r) [] =
      prefixMap signedObj l (s := (Y, false) :: (X, true) :: r)
        (t := (Y, false) :: (Y, true) :: r)
        ((Yᘁ : C) ◁ (g ▷ listObj signedObj r)) ≫
          f.cval hθ (l ++ (Y, false) :: (Y, true) :: r) [] := by
  classical
  have hv' : l.map Prod.snd ++ false :: true :: r.map Prod.snd = v := by
    rw [← hv, List.map_append, List.map_cons, List.map_cons]
  subst hv'
  let w : List C := l.map Prod.fst ++ r.map Prod.fst
  let U : Mat_ C := ⟨Fin w.length ⊕ Bool, Sum.elim w.get fun b => cond b Y X⟩
  let x : U.ι := Sum.inr false
  let y : U.ι := Sum.inr true
  have hxy : x ≠ y := fun h => Bool.noConfusion (Sum.inr.inj h)
  let idx : C → U.ι := fun c => if h : c ∈ w then
    Sum.inl ⟨w.idxOf c, List.idxOf_lt_length_iff.2 h⟩ else x
  have hidx : ∀ c ∈ w, U.X (idx c) = c := fun c hc' => by
    simp only [idx, dif_pos hc', U, Sum.elim_inl]
    exact List.getElem_idxOf _
  obtain ⟨kL, hkL⟩ := exists_memberColours_eq U (w := l.map Prod.snd)
    (α := (l.map Prod.fst).map idx) (by simp)
  obtain ⟨kR, hkR⟩ := exists_memberColours_eq U (w := r.map Prod.snd)
    (α := (r.map Prod.fst).map idx) (by simp)
  have wL : memberWord U _ kL = l := (memberWord_eq_iff U).2 ⟨by
    rw [hkL, List.map_map]
    conv_rhs => rw [← List.map_id (l.map Prod.fst)]
    exact List.map_congr_left fun c hc' => hidx c (List.mem_append_left _ hc'), rfl⟩
  have wR : memberWord U _ kR = r := (memberWord_eq_iff U).2 ⟨by
    rw [hkR, List.map_map]
    conv_rhs => rw [← List.map_id (r.map Prod.fst)]
    exact List.map_congr_left fun c hc' => hidx c (List.mem_append_right _ hc'), rfl⟩
  let tl (a b : U.ι) : (listObj (valuationObj U) (false :: true :: r.map Prod.snd)).ι := (a, (b, kR))
  let mem (a b : U.ι) : (listObj (valuationObj U) (l.map Prod.snd ++ false :: true ::
      r.map Prod.snd)).ι :=
    join (valuationObj U) (l.map Prod.snd) (false :: true :: r.map Prod.snd) (kL, tl a b)
  have cmem : ∀ a b, memberColours U _ (mem a b) =
      memberColours U _ kL ++ a :: b :: memberColours U _ kR := fun a b =>
    memberColours_join U _ _ _
  have wmem : ∀ a b, memberWord U _ (mem a b) =
      l ++ (U.X a, false) :: (U.X b, true) :: r := fun a b => by
    refine (memberWord_join U _ _ _).trans ?_
    rw [wL]
    change l ++ (U.X a, false) :: (U.X b, true) :: memberWord U _ kR = _
    rw [wR]
  have adm : ∀ z : U.ι, f.Admits (memberColours U _ (mem z z))
      (memberColours U ([] : List Bool) PUnit.unit) := fun z => by
    have h := hA.map fun o => o.elim z idx
    rw [cmem, hkL, hkR, show memberColours U ([] : List Bool) PUnit.unit = [] from rfl]
    simpa [List.map_map, Function.comp_def] using h
  have lenL : (memberColours U _ kL).length = l.length := by
    rw [length_memberColours, List.length_map]
  -- the automorphism
  let g' : U.X x ⟶ U.X y := g
  let φ := Mat_.unipotent U hxy g'
  have hdiag : ∀ s c, autLetter φ s c c = 𝟙 ((valuationObj U s).X c) :=
    autLetter_unipotent_apply_self hxy g'
  have inv_xy : φ.inv x y = -g' := by
    change (𝟙 U : U ⟶ U) x y - Mat_.elementary U g' x y = _
    rw [Mat_.id_apply_of_ne U x y hxy, Mat_.elementary_apply_self, zero_sub]
  have mate_neg : ((-g : X ⟶ Y)ᘁ : (Yᘁ : C) ⟶ (Xᘁ : C)) = -(gᘁ) := by
    have hl : ∀ {A B : C} (P : C) (a : A ⟶ B), P ◁ (-a) = -(P ◁ a) := fun P a =>
      (tensorLeft P).map_neg
    have hr : ∀ {A B : C} (P : C) (a : A ⟶ B), (-a) ▷ P = -(a ▷ P) := fun P a =>
      (tensorRight P).map_neg
    simp [rightAdjointMate, hl, hr]
  have tailId : listMap (autLetter φ) (r.map Prod.snd) kR kR = 𝟙 _ :=
    Mat_.listMap_apply_self (valuationObj U) _ hdiag _ kR
  have objR : (listObj (valuationObj U) (r.map Prod.snd)).X kR = listObj signedObj r :=
    (listObj_X_eq_listObj_memberWord U _ kR).trans (congrArg (listObj signedObj) wR)
  obtain ⟨m, hm⟩ : ∃ m, m = FT.wordHom (v := ofList (l.map Prod.snd ++ false :: true ::
    r.map Prod.snd)) (w := ofList []) f := ⟨_, rfl⟩
  have hreal : FramedHom.stacking.real m = f := hm ▸ real_wordHom f
  let i := mem y x
  let k : (listObj (valuationObj U) ([] : List Bool)).ι := PUnit.unit
  have nat : evalMat hθ U m ≫ listMap (autLetter φ) [] =
      listMap (autLetter φ) _ ≫ evalMat hθ U m :=
    eval_map_comp_listMap_autLetter (Mat_.isRibbon_twist hθ) U φ m
  have hzero : evalMat hθ U m i k = 0 := by
    by_contra h
    have a₁ := evalMat_apply_ne_zero FramedHom.stacking U hθ m h
    rw [hreal] at a₁
    rw [show i = mem y x from rfl, cmem] at a₁
    exact hxy (hne _ _ y x lenL a₁).symm
  have hj : ∀ j, listMap (autLetter φ) _ i j ≫ evalMat hθ U m j k ≠ 0 →
      j = mem x x ∨ j = mem y y := fun j h => by
    have n₁ : listMap (autLetter φ) _ i j ≠ 0 := fun e => h (by rw [e, Limits.zero_comp])
    have n₂ : evalMat hθ U m j k ≠ 0 := fun e => h (by rw [e, Limits.comp_zero])
    have a₁ := evalMat_apply_ne_zero FramedHom.stacking U hθ m n₂
    rw [hreal] at a₁
    have a₂ := listMap_autLetter_unipotent_apply_ne_zero hxy g' _ n₁
    rw [show i = mem y x from rfl, cmem] at a₂
    have hold : ∀ {L L' : List U.ι}, (∀ z ∈ L, z ≠ x ∧ z ≠ y) →
        List.Forall₂ (fun a b => a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)) L L' → L' = L := by
      intro L L' hL h'
      induction h' with
      | nil => rfl
      | @cons a b _ _ hab _ ih =>
        obtain ⟨h₁, h₂⟩ := hL a (by simp)
        rcases hab with rfl | ⟨e, -⟩ | ⟨e, -⟩
        · rw [ih fun z hz => hL z (by simp [hz])]
        · exact absurd e h₁
        · exact absurd e h₂
    have hw₀ : ∀ (L : List C), L ⊆ w → ∀ z ∈ L.map idx, z ≠ x ∧ z ≠ y := fun L hL z hz => by
      obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hz
      simp only [idx, dif_pos (hL hc'), x, y]
      exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩
    generalize hγ : memberColours U _ j = γ at a₁ a₂
    have t₁ := List.forall₂_take (memberColours U _ kL).length a₂
    have t₂ := List.forall₂_drop (memberColours U _ kL).length a₂
    rw [List.take_left] at t₁
    rw [List.drop_left] at t₂
    have e₁ : γ.take (memberColours U _ kL).length = memberColours U _ kL :=
      hold (hkL ▸ hw₀ _ (List.subset_append_left _ _)) t₁
    obtain ⟨a, γ₃, ha, t₃, e₃⟩ := List.forall₂_cons_left_iff.1 t₂
    obtain ⟨b, γ₄, hb, t₄, rfl⟩ := List.forall₂_cons_left_iff.1 t₃
    have e₄ : γ₄ = memberColours U _ kR :=
      hold (hkR ▸ hw₀ _ (List.subset_append_right _ _)) t₄
    have eγ : γ = memberColours U _ kL ++ a :: b :: memberColours U _ kR := by
      rw [← List.take_append_drop (memberColours U _ kL).length γ, e₁, e₃, e₄]
    rw [eγ] at a₁
    obtain rfl : a = b := hne _ _ a b lenL a₁
    have hax : a = x ∨ a = y := by
      rcases ha with rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    rcases hax with rfl | rfl
    · exact Or.inl (memberColours_injective U _ (by rw [hγ, eγ, cmem]))
    · exact Or.inr (memberColours_injective U _ (by rw [hγ, eγ, cmem]))
  have hi : Nonempty U.ι := ⟨x⟩
  -- the two entries of the action
  have hf₀ : autLetter φ false y x = -(g'ᘁ) :=
    (Mat_.rightAdjointMate_apply φ.inv y x).trans ((congrArg rightAdjointMate inv_xy).trans mate_neg)
  have inner₁ : HEq (listMap (autLetter φ) (false :: true :: r.map Prod.snd)
      (tl y x)
      (tl x x))
      ((-(gᘁ)) ▷ (X ⊗ listObj signedObj r)) := by
    change HEq (autLetter φ false y x ⊗ₘ (autLetter φ true x x ⊗ₘ
      listMap (autLetter φ) (r.map Prod.snd) kR kR)) _
    rw [hf₀, show autLetter φ true x x = 𝟙 _ from hdiag true x, tailId,
      MonoidalCategory.id_tensorHom_id]
    have e : ∀ {A B : C} (a : A ⟶ B) (P P' : C), P = P' → HEq (a ⊗ₘ 𝟙 P) (a ▷ P') := by
      rintro A B a P _ rfl; rw [MonoidalCategory.tensorHom_id]
    exact e (-(gᘁ)) _ _ (congrArg (X ⊗ ·) objR)
  have inner₂ : HEq (listMap (autLetter φ) (false :: true :: r.map Prod.snd)
      (tl y x)
      (tl y y))
      ((Yᘁ : C) ◁ (g ▷ listObj signedObj r)) := by
    change HEq (autLetter φ false y y ⊗ₘ (autLetter φ true x y ⊗ₘ
      listMap (autLetter φ) (r.map Prod.snd) kR kR)) _
    rw [show autLetter φ false y y = 𝟙 _ from hdiag false y, tailId,
      MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
    exact whiskerLeft_heq rfl (congrArg (X ⊗ ·) objR) (congrArg (Y ⊗ ·) objR)
      (whiskerRight_heq rfl rfl objR (heq_of_eq (Mat_.unipotent_hom_apply U hxy g')))
  have wtail : ∀ a b, memberWord U (false :: true :: r.map Prod.snd)
      (tl a b) =
      (U.X a, false) :: (U.X b, true) :: r := fun a b => by
    change (U.X a, false) :: (U.X b, true) :: memberWord U _ kR = _
    rw [wR]
  have h₁ : HEq (listMap (autLetter φ) _ i (mem x x))
      (prefixMap signedObj l (s := (Y, false) :: (X, true) :: r)
        (t := (X, false) :: (X, true) :: r) ((-(gᘁ)) ▷ (X ⊗ listObj signedObj r))) :=
    listMap_apply_join_prefix_heq _ hdiag _ _ _ _ _ wL (wtail y x) (wtail x x) inner₁
  have h₂ : HEq (listMap (autLetter φ) _ i (mem y y))
      (prefixMap signedObj l (s := (Y, false) :: (X, true) :: r)
        (t := (Y, false) :: (Y, true) :: r) ((Yᘁ : C) ◁ (g ▷ listObj signedObj r))) :=
    listMap_apply_join_prefix_heq _ hdiag _ _ _ _ _ wL (wtail y x) (wtail y y) inner₂
  have hsum : listMap (autLetter φ) _ i (mem x x) ≫ evalMat hθ U m (mem x x) k +
      listMap (autLetter φ) _ i (mem y y) ≫ evalMat hθ U m (mem y y) k = 0 := by
    have hne' : mem x x ≠ mem y y := fun e => by
      have := congrArg (memberColours U _) e
      rw [cmem, cmem, List.append_cancel_left_eq] at this
      exact hxy (List.cons.inj this).1
    have e₁ : (evalMat hθ U m ≫ listMap (autLetter φ) []) i k = 0 := by
      refine (Mat_.comp_apply_eq_of_forall_ne _ _ i k k fun j hj' =>
        absurd (Subsingleton.elim (α := PUnit) j k) hj').trans ?_
      rw [hzero, Limits.zero_comp]
    have e₂ : (listMap (autLetter φ) _ ≫ evalMat hθ U m) i k =
        listMap (autLetter φ) _ i (mem x x) ≫ evalMat hθ U m (mem x x) k +
          listMap (autLetter φ) _ i (mem y y) ≫ evalMat hθ U m (mem y y) k := by
      rw [Mat_.comp_apply]
      refine Finset.sum_eq_add (mem x x) (mem y y) hne' (fun j _ hj' => ?_)
        (fun h => absurd (Finset.mem_univ _) h) fun h => absurd (Finset.mem_univ _) h
      by_contra h
      rcases hj j h with e | e
      · exact hj'.1 e
      · exact hj'.2 e
    exact e₂.symm.trans ((congrArg (fun F => F i k) nat).symm.trans e₁)
  have hval : ∀ z, f.cval hθ (l ++ (U.X z, false) :: (U.X z, true) :: r) [] =
      eqToHom ((congrArg (listObj signedObj) (wmem z z).symm).trans
        (listObj_X_eq_listObj_memberWord U _ (mem z z)).symm) ≫
        evalMat hθ U m (mem z z) k := fun z => by
    refine (cval_eq_entry hθ hc (vb := l ++ (U.X z, false) :: (U.X z, true) :: r) (vt := [])
      ⟨U, hi, mem z z, k, wmem z z, rfl, adm z⟩).trans ?_
    rw [hm]
    simp only [ColourSystem.entry]
    rw [eqToHom_refl]
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  have oi := ((listObj_X_eq_listObj_memberWord U _ i).trans
    (congrArg (listObj signedObj) (wmem y x))).symm
  have ox := ((listObj_X_eq_listObj_memberWord U _ (mem x x)).trans
    (congrArg (listObj signedObj) (wmem x x))).symm
  have oy := ((listObj_X_eq_listObj_memberWord U _ (mem y y)).trans
    (congrArg (listObj signedObj) (wmem y y))).symm
  have hx := hval x
  have hy := hval y
  change f.cval hθ (l ++ (X, false) :: (X, true) :: r) [] = _ at hx
  change f.cval hθ (l ++ (Y, false) :: (Y, true) :: r) [] = _ at hy
  have hsum' := congrArg (eqToHom oi ≫ ·) hsum
  simp only [Preadditive.comp_add, Limits.comp_zero] at hsum'
  have c₁ := (conj_eqToHom_iff_heq _ _ oi ox).2 h₁.symm
  have c₂ := (conj_eqToHom_iff_heq _ _ oi oy).2 h₂.symm
  have hneg : prefixMap signedObj l (s := (Y, false) :: (X, true) :: r)
      (t := (X, false) :: (X, true) :: r) ((-(gᘁ)) ▷ (X ⊗ listObj signedObj r)) =
      -prefixMap signedObj l (s := (Y, false) :: (X, true) :: r)
        (t := (X, false) :: (X, true) :: r) ((gᘁ) ▷ (X ⊗ listObj signedObj r)) := by
    exact (congrArg (prefixMap signedObj l (s := (Y, false) :: (X, true) :: r)
      (t := (X, false) :: (X, true) :: r)) ((tensorRight (X ⊗ listObj signedObj r)).map_neg)).trans
      (prefixMap_neg _ _ _)
  rw [hneg] at c₁
  have fin : ∀ {S A B P A' B' : C} (o : S ⟶ A) (L₁ : A ⟶ A') (L₂ : A ⟶ B') (a₁ : A' = B)
      (u : A' ⟶ P) (v : B' ⟶ P) {B'' : C} (b₁ : B' = B'') (p : S ⟶ B) (q : S ⟶ B''),
      o ≫ L₁ ≫ u + o ≫ L₂ ≫ v = 0 → -p = o ≫ L₁ ≫ eqToHom a₁ → q = o ≫ L₂ ≫ eqToHom b₁ →
        p ≫ eqToHom a₁.symm ≫ u = q ≫ eqToHom b₁.symm ≫ v := by
    intro S A B P A' B' o L₁ L₂ a₁ u v B'' b₁ p q h hp hq
    subst a₁ b₁
    rw [neg_eq_iff_eq_neg.1 hp, hq]
    simpa [neg_eq_iff_add_eq_zero] using h
  rw [hx, hy]
  exact fin _ _ _ _ _ _ _ _ _ hsum' c₁ c₂

end TangleB.FramedHom
