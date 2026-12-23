import Canon.Lemmas.StringNet.EdgeMoveChoices
import Canon.Lemmas.StringNet.LabelNatural
import Canon.Lemmas.StringNet.PairingTurn

/-!
# The duality of a face is compatible with turning the face

The nested caps of a word cut in two are the caps of the first part inside those of the second.
In a spherical category the duality of the colours of the two orientations of a face therefore
does not depend on the side from which the face is read, when both colours are turned.

## Main results

* `StringNet.wordEval_append`: the nested caps of a word cut in two.
* `StringNet.turnList_wordEval_pairing`: turning two vertices keeps the pairing of their words.
* `StringNet.faceDuality_turnWalk`: the duality of a face commutes with the cyclic rotations.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L : Type t} (g g' : L → C)

/-- Three caps nested one inside the other, from either bracketing. -/
theorem nestCap_assoc {A₁ A₂ A₃ B₁ B₂ B₃ : C} (a : B₁ ⊗ A₁ ⟶ 𝟙_ C) (b : B₂ ⊗ A₂ ⟶ 𝟙_ C)
    (c : B₃ ⊗ A₃ ⟶ 𝟙_ C) :
    ((α_ B₃ B₂ B₁).hom ⊗ₘ (α_ A₁ A₂ A₃).inv) ≫ nestCap (nestCap a b) c =
      nestCap a (nestCap b c) := by
  simp only [nestCap, tensorHom_def]
  monoidal

/-- The product of a list cut in three: the last letter split off before or after the first
part. -/
theorem appIso_reverseCons (x : L) {V U W T T₀ : List L} (hW : W = V ++ U) (hT : T = W ++ [x])
    (hT₀ : T₀ = U ++ [x]) (hT' : T = V ++ T₀) :
    (castIso g hT).hom ≫ (appIso g W [x]).hom ≫ listObj g W ◁ (ρ_ (g x)).hom ≫
        ((castIso g hW).hom ≫ (appIso g V U).hom) ▷ g x ≫ (α_ _ _ _).hom =
      (castIso g hT').hom ≫ (appIso g V T₀).hom ≫
        listObj g V ◁ ((castIso g hT₀).hom ≫ (appIso g U [x]).hom ≫
          listObj g U ◁ (ρ_ (g x)).hom) := by
  subst hW hT hT₀
  simp only [castIso_refl, Iso.refl_hom, Category.id_comp, MonoidalCategory.whiskerLeft_comp]
  rw [whisker_exchange_assoc]
  have h := appIso_assoc g V U [x]
  rw [← reassoc_of% h]
  dsimp only [listObj]
  monoidal

variable (p : ∀ x, ExactPairing (g x) (g' x))

/-- The nested caps of a word cut in two: those of the first part inside those of the second. -/
theorem wordEval_append : ∀ u v : List L,
    wordEval g g' p (u ++ v) =
      (((castIso g' List.reverse_append).hom ≫ (appIso g' v.reverse u.reverse).hom) ⊗ₘ
        (appIso g u v).hom) ≫ nestCap (wordEval g g' p u) (wordEval g g' p v)
  | [], v => by
    have key : ∀ {T : List L} (h : v.reverse = T ++ []) (h' : T = v.reverse),
        wordEval g g' p v =
          (((castIso g' h).hom ≫ (appIso g' T []).hom) ⊗ₘ (appIso g [] v).hom) ≫
            nestCap (ρ_ (𝟙_ C)).hom ((castIso g' h').hom ▷ listObj g v ≫ wordEval g g' p v) := by
      intro T h h'
      subst h'
      rw [appIso_nil_right, appIso_nil_hom]
      simp only [castIso, eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        id_whiskerRight, nestCap, tensorHom_def]
      monoidal
    have h := key (T := v.reverse) (List.reverse_append (as := []) (bs := v)) rfl
    simp only [castIso_refl, Iso.refl_hom, id_whiskerRight, Category.id_comp] at h
    exact h
  | x :: u, v => by
    change wordEval g g' p (x :: (u ++ v)) = _
    rw [wordEval_cons, wordEval_cons, wordEval_append u v]
    have h : (listObjReverseCons g' x (u ++ v)).hom ≫
          ((castIso g' List.reverse_append).hom ≫ (appIso g' v.reverse u.reverse).hom) ▷ g' x ≫
            (α_ _ _ _).hom =
        ((castIso g' List.reverse_append).hom ≫ (appIso g' v.reverse (x :: u).reverse).hom) ≫
          listObj g' v.reverse ◁ (listObjReverseCons g' x u).hom := by
      simp only [listObjReverseCons, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
      exact appIso_reverseCons g' x List.reverse_append (List.reverse_cons (a := x))
        List.reverse_cons (List.reverse_append (as := x :: u) (bs := v))
    have hout : ∀ {A B A' : C} (b : A' ⟶ A) (e : A ⊗ B ⟶ 𝟙_ C) {A₂ B₂ : C}
        (e₂ : A₂ ⊗ B₂ ⟶ 𝟙_ C),
        nestCap (b ▷ B ≫ e) e₂ = ((A₂ ◁ b) ⊗ₘ 𝟙 (B ⊗ B₂)) ≫ nestCap e e₂ := by
      intro A B A' b e A₂ B₂ e₂
      rw [← id_tensorHom, ← id_tensorHom_id, tensorHom_nestCap, id_tensorHom_id, Category.id_comp,
        tensorHom_id]
    rw [← Category.id_comp (ε_ (g x) (g' x)), ← id_tensorHom_id, ← tensorHom_nestCap,
      ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
      ← nestCap_assoc, tensorHom_comp_tensorHom_assoc, tensorHom_id, Category.assoc, h,
      id_tensorHom_id, Category.id_comp, hout, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, id_tensorHom, appIso_cons_hom]

section Turn

variable [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]

/-- **Turning two vertices keeps the pairing of their words.** When the first legs of one vertex
are turned to the end and the dual legs of the other are turned along, the nested caps give the
same value. -/
theorem turnList_wordEval_pairing {K K' : List L} (L₁ L₂ : List L) (e₁ : K = L₁ ++ L₂)
    (e₂ : K' = L₂ ++ L₁) (f₁ : K.reverse = L₂.reverse ++ L₁.reverse)
    (f₂ : K'.reverse = L₁.reverse ++ L₂.reverse) (χ : 𝟙_ C ⟶ listObj g' K.reverse)
    (ψ : 𝟙_ C ⟶ listObj g K) :
    (λ_ (𝟙_ C)).inv ≫
        (turnList g' L₂.reverse L₁.reverse f₁ f₂ χ ⊗ₘ turnList g L₁ L₂ e₁ e₂ ψ) ≫
          wordEval g g' p K' =
      (λ_ (𝟙_ C)).inv ≫ (χ ⊗ₘ ψ) ≫ wordEval g g' p K := by
  subst e₁ e₂
  let _ := listObjPairing g g' p L₁
  let _ := listObjPairing g g' p L₂
  rw [wordEval_append, wordEval_append, turnList_apply, turnList_apply]
  simp only [castIso_refl, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp,
    tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc]
  exact nestCap_pairing_turnEquiv
    (χ ≫ (castIso g' f₁).hom ≫ (appIso g' L₂.reverse L₁.reverse).hom)
    (ψ ≫ (appIso g L₁ L₂).hom)

end Turn

section Face

variable [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)

/-- The pairings of a face read from two of its sides agree, both colours being turned. -/
theorem wordDuality_evaluation_turnWalk (X : E → C)
    (base base' : {b : F → D // ∀ f, M.face (b f) = f}) (f : F)
    (χ : 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f)
    (ψ : 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    (λ_ (𝟙_ C)).inv ≫
        (turnWalk M.mirror (leg M.mirror (mirrorOrientation M o) X)
            (((mirrorBase M base).2 f).trans ((mirrorBase M base').2 f).symm) χ ⊗ₘ
          turnWalk M (leg M o X) ((base.2 f).trans (base'.2 f).symm) ψ) ≫
          (wordDuality M o X base' f).evaluation =
      (λ_ (𝟙_ C)).inv ≫ (χ ⊗ₘ ψ) ≫ (wordDuality M o X base f).evaluation := by
  have h : M.face (base.1 f) = M.face (base'.1 f) := (base.2 f).trans (base'.2 f).symm
  have h' : M.mirror.face (M.rot (base.1 f)) = M.mirror.face (M.rot (base'.1 f)) :=
    ((mirrorBase M base).2 f).trans ((mirrorBase M base').2 f).symm
  have hev : ∀ (b : {b : F → D // ∀ f, M.face (b f) = f}),
      (wordDuality M o X b f).evaluation =
        eqToHom (boundaryWord_mirror M o X b f) ▷ boundaryWord M o b.1 X f ≫
          wordEval (leg M o X) (fun d => leg M o X (M.flip d)) (legDuality M o X)
            (walk M (b.1 f)) :=
    fun _ => rfl
  by_cases hd : base.1 f = base'.1 f
  · have key : ∀ (d : D) (_ : base.1 f = d) (e : M.face (base.1 f) = M.face d)
        (e' : M.mirror.face (M.rot (base.1 f)) = M.mirror.face (M.rot d))
        (ε : boundaryWord M.mirror (mirrorOrientation M o) (fun _ => M.rot d) X f ⊗
          boundaryWord M o (fun _ => d) X f ⟶ 𝟙_ C)
        (_ : HEq ε (wordDuality M o X base f).evaluation),
        (λ_ (𝟙_ C)).inv ≫
            (turnWalk M.mirror (leg M.mirror (mirrorOrientation M o) X) e' χ ⊗ₘ
              turnWalk M (leg M o X) e ψ) ≫ ε =
          (λ_ (𝟙_ C)).inv ≫ (χ ⊗ₘ ψ) ≫ (wordDuality M o X base f).evaluation := by
      rintro d rfl e e' ε hε
      obtain rfl := eq_of_heq hε
      exact congrArg₂ (fun a b => (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b) ≫
        (wordDuality M o X base f).evaluation) (turnWalk_self _ _ χ) (turnWalk_self _ _ ψ)
    refine key _ hd h h' _ ?_
    rw [hev, hev]
    generalize boundaryWord_mirror M o X base f = p₁
    generalize boundaryWord_mirror M o X base' f = p₂
    revert p₁ p₂
    simp only [boundaryWord, mirrorBase]
    rw [hd]
    intros
    rfl
  let s : D → D := ⇑(M.rot⁻¹ * M.flip)
  let n := Function.minimalPeriod s (base.1 f)
  let i := walkIndex M (base.1 f) (base'.1 f)
  have hi : i < n := walkIndex_lt h
  have hid : s^[i] (base.1 f) = base'.1 f := iterate_walkIndex h
  have hi0 : 0 < i := Nat.pos_of_ne_zero fun h0 => hd (by rw [← hid, h0]; rfl)
  let L₁ := List.iterate s (base.1 f) i
  let L₂ := List.iterate s (base'.1 f) (n - i)
  have e₁ : walk M (base.1 f) = L₁ ++ L₂ := walk_eq_append h
  have e₂ : walk M (base'.1 f) = L₂ ++ L₁ := walk_eq_append' h
  have hm : ∀ d, walk M.mirror (M.rot d) = (walk M d).reverse.map M.flip :=
    fun d => walk_mirror_rot M (M' := M.mirror) rfl rfl d
  have hn : Function.minimalPeriod (⇑(M.mirror.rot⁻¹ * M.mirror.flip)) (M.rot (base.1 f)) = n := by
    have := congrArg List.length (hm (base.1 f))
    simp only [walk, List.length_iterate, List.length_map, List.length_reverse] at this
    exact this
  have hj : (⇑(M.mirror.rot⁻¹ * M.mirror.flip))^[n - i] (M.rot (base.1 f)) =
      M.rot (base'.1 f) := by
    rw [iterate_mirror_rot M (M' := M.mirror) rfl rfl _ (Nat.sub_lt (hi0.trans hi) hi0),
      show Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 f) - 1 - (n - i) = i - 1 by
        change n - 1 - (n - i) = i - 1
        omega, ← rot_step M ((⇑(M.rot⁻¹ * M.flip))^[i - 1] (base.1 f)),
      ← Function.iterate_succ_apply' (⇑(M.rot⁻¹ * M.flip)), Nat.succ_eq_add_one,
      Nat.sub_add_cancel hi0]
    exact congrArg M.rot hid
  have hw : walkIndex M.mirror (M.rot (base.1 f)) (M.rot (base'.1 f)) = n - i :=
    walkIndex_eq h' (hn.symm ▸ Nat.sub_lt (hi0.trans hi) hi0) hj
  have q₁ : walk M.mirror (M.rot (base.1 f)) =
      L₂.reverse.map M.flip ++ L₁.reverse.map M.flip := by
    rw [hm, e₁, List.reverse_append, List.map_append]
  have q₂ : walk M.mirror (M.rot (base'.1 f)) =
      L₁.reverse.map M.flip ++ L₂.reverse.map M.flip := by
    rw [hm, e₂, List.reverse_append, List.map_append]
  have r := List.append_inj ((walk_eq_append h').symm.trans q₁) (by
    rw [List.length_iterate, List.length_map, List.length_reverse, hw]
    simp [L₂])
  have f₁ : (walk M (base.1 f)).reverse = L₂.reverse ++ L₁.reverse := by
    rw [e₁, List.reverse_append]
  have f₂ : (walk M (base'.1 f)).reverse = L₁.reverse ++ L₂.reverse := by
    rw [e₂, List.reverse_append]
  let χ' : 𝟙_ C ⟶ listObj (fun d => leg M o X (M.flip d)) (walk M (base.1 f)).reverse :=
    χ ≫ eqToHom (boundaryWord_mirror M o X base f)
  have hA : ∀ d, leg M o X (M.flip d) =
      leg M.mirror (mirrorOrientation M o) X (M.flip d) := fun _ => rfl
  have hχ : turnWalk M.mirror (leg M.mirror (mirrorOrientation M o) X) h' χ =
      turnList (fun d => leg M o X (M.flip d)) L₂.reverse L₁.reverse f₁ f₂ χ' ≫
        eqToHom (boundaryWord_mirror M o X base' f).symm := by
    rw [turnWalk, turnList_congr _ r.1 r.2 _ _ q₁ q₂]
    refine Eq.trans (congrArg _ ?_)
      (turnList_map hA L₂.reverse L₁.reverse (hm _).symm (hm _).symm q₁ q₂ f₁ f₂ χ')
    exact ((Category.assoc _ _ _).trans
      ((congrArg (χ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id χ))).symm
  have hcut : ∀ {A B B' : C} (e : B = B') (a : 𝟙_ C ⟶ B) (b : 𝟙_ C ⟶ A) (ε : B' ⊗ A ⟶ 𝟙_ C),
      (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b) ≫ eqToHom e ▷ A ≫ ε =
        (λ_ (𝟙_ C)).inv ≫ ((a ≫ eqToHom e) ⊗ₘ b) ≫ ε := by
    rintro A B _ rfl a b ε
    simp
  have hψ : turnWalk M (leg M o X) h ψ = turnList (leg M o X) L₁ L₂ e₁ e₂ ψ := by
    rw [turnWalk, turnList_congr (leg M o X) rfl rfl _ _ e₁ e₂]
  refine ((congrArg₂ (fun a b => (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b) ≫
    (wordDuality M o X base' f).evaluation) hχ hψ).trans ?_).trans
      ((congrArg (fun ε => (λ_ (𝟙_ C)).inv ≫ (χ ⊗ₘ ψ) ≫ ε) (hev base)).trans
        (hcut _ _ _ _)).symm
  refine ((congrArg (fun ε => (λ_ (𝟙_ C)).inv ≫ (_ ⊗ₘ _) ≫ ε) (hev base')).trans
    (hcut _ _ _ _)).trans ?_
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact turnList_wordEval_pairing (leg M o X) (fun d => leg M o X (M.flip d))
    (legDuality M o X) L₁ L₂ e₁ e₂ f₁ f₂ χ' ψ

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [IsFusion k C]

/-- **The duality of a face commutes with the cyclic rotations.** When the colours of the two
orientations of a face are turned to another first side of the face, their pairing does not
change. -/
theorem faceDuality_turnWalk (X : E → C)
    (base base' : {b : F → D // ∀ f, M.face (b f) = f}) (f : F)
    (χ : 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f)
    (ψ : 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    faceDuality M o k X base' f
        (turnWalk M.mirror (leg M.mirror (mirrorOrientation M o) X)
          (((mirrorBase M base).2 f).trans ((mirrorBase M base').2 f).symm) χ)
        (turnWalk M (leg M o X) ((base.2 f).trans (base'.2 f).symm) ψ) =
      faceDuality M o k X base f χ ψ := by
  refine smul_id_injective k
    (id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := k) (C := C))) ?_
  change _ • 𝟙 (𝟙_ C) = _ • 𝟙 (𝟙_ C)
  rw [← faceDuality_spec, ← faceDuality_spec, wordDuality_evaluation_turnWalk]

end Face

end StringNet
