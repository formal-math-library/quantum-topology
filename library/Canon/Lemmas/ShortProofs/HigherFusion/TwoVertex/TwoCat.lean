import Canon.HigherFusion.FusionTwo.Classification.GrayCat
import Canon.Lemmas.ShortProofs.HigherFusion.TwoVertex.Category
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The 2-categories of morphisms of the two-vertex model

Composition of 1-morphisms is concatenation of words, so it is strictly associative and unital;
a 2-morphism is whiskered by the identity matrix of the other word.

## Main definitions

* `ShortProofs.HigherFusion.TwoVertex.twoCat k i j`: the linear 2-category from `i` to `j`.
-/

universe u

open CategoryTheory HigherFusion

namespace ShortProofs.HigherFusion.TwoVertex

variable {k : Type u} [Field k] {i j : Fin 2}

theorem exists_split {v w : List Atom} {s : State} {a : List ℕ} (h : a ∈ basis (v ++ w) s) :
    ∃ a₁ a₂, a = a₁ ++ a₂ ∧ a₁.length = v.length ∧ a₁ ∈ basis v s ∧
      a₂ ∈ basis w (endState v s a₁) :=
  ⟨a.take v.length, a.drop v.length, (List.take_append_drop _ _).symm,
    length_of_mem (mem_basis_append.1 h).1, (mem_basis_append.1 h).1, (mem_basis_append.1 h).2⟩

theorem sum_basis_append {M : Type*} [AddCommMonoid M] (v w : List Atom) (s : State)
    (F : List ℕ → M) :
    ∑ a ∈ basis (v ++ w) s, F a =
      ∑ a₁ ∈ basis v s, ∑ a₂ ∈ basis w (endState v s a₁), F (a₁ ++ a₂) := by
  rw [Finset.sum_sigma' (basis v s) (fun a₁ => basis w (endState v s a₁))]
  refine Finset.sum_bij' (fun a _ => (⟨a.take v.length, a.drop v.length⟩ : Σ _ : List ℕ, List ℕ))
    (fun p _ => p.1 ++ p.2) (fun a ha => Finset.mem_sigma.2 (mem_basis_append.1 ha))
    (fun p hp => (append_mem_basis (length_of_mem (Finset.mem_sigma.1 hp).1)).2
      (Finset.mem_sigma.1 hp)) (fun a _ => List.take_append_drop _ _) ?_
    (fun a _ => by simp [List.take_append_drop])
  intro p hp
  have hl := length_of_mem (Finset.mem_sigma.1 hp).1
  simp [← hl]

omit [Field k] in
theorem endState_mem_states {x y : Obj k i j} (V : Arrow x y) {s : State} {a : List ℕ}
    (hs : s ∈ states x.bits) (ha : a ∈ basis V.word s) :
    endState V.word s a ∈ states y.bits :=
  mem_states.2 (length_endState V.typed (mem_states.1 hs) ha)

variable {x y z t : Obj k i j}

/-- The empty word. -/
def idArrow (x : Obj k i j) : Arrow x x where
  word := []
  typed := rfl
  respects s _ a _ := by simp [endState, flux, total]

/-- The concatenation of two words. -/
def compArrow (V : Arrow x y) (W : Arrow y z) : Arrow x z where
  word := V.word ++ W.word
  typed := isTyped_append V.typed W.typed
  respects s hs a ha := by
    obtain ⟨a₁, a₂, rfl, hl, h₁, h₂⟩ := exists_split ha
    obtain ⟨hV, hV'⟩ := V.respects s hs a₁ h₁
    obtain ⟨hW, hW'⟩ := W.respects _ (endState_mem_states V hs h₁) a₂ h₂
    rw [endState_append _ _ _ hl, flux, total_append _ _ _ hl]
    exact ⟨hW.trans hV, by rw [hW', hV', shift_shift]⟩

/-- Whiskering on the left: the identity matrix of the first word. -/
def whiskerLeftMat (V : Arrow x y) {W W' : Arrow y z} (f : W ⟶ W') :
    compArrow V W ⟶ compArrow V W' where
  toFun s a b :=
    if s ∈ states x.bits ∧ a.take V.word.length ∈ basis V.word s ∧
      a.take V.word.length = b.take V.word.length then
      Mat.toFun f (endState V.word s (a.take V.word.length)) (a.drop V.word.length)
        (b.drop V.word.length)
    else 0
  supp s a b h := by
    by_cases hc : s ∈ states x.bits ∧ a.take V.word.length ∈ basis V.word s ∧
        a.take V.word.length = b.take V.word.length
    · rw [if_pos hc] at h
      obtain ⟨hs, ha₁, he⟩ := hc
      obtain ⟨-, ha₂, hb₂, hend, hflux, hpar⟩ := f.supp _ _ _ h
      have hb₁ := ha₁
      have hl := length_of_mem hb₁
      rw [he] at hb₁
      have hl' := length_of_mem hb₁
      refine ⟨hs, mem_basis_append.2 ⟨ha₁, ha₂⟩, mem_basis_append.2 ⟨hb₁, ?_⟩, ?_, ?_, ?_⟩
      · rw [← he]; exact hb₂
      all_goals
        rw [← List.take_append_drop V.word.length a, ← List.take_append_drop V.word.length b]
      · change endState (_ ++ _) _ _ = endState (_ ++ _) _ _
        rw [endState_append _ _ _ hl, endState_append _ _ _ hl', hend, he]
      · change total _ (_ ++ _) _ = total _ (_ ++ _) _
        rw [total_append _ _ _ hl, total_append _ _ _ hl', he]
        exact congrArg _ hflux
      · change total _ (_ ++ _) _ = total _ (_ ++ _) _
        rw [total_append _ _ _ hl, total_append _ _ _ hl', he]
        exact congrArg _ hpar
    · exact absurd (if_neg hc) h
  equivariant s a b h := by
    obtain ⟨hs, ha, hb, hend, hflux, hpar⟩ := h
    obtain ⟨a₁, a₂, rfl, hla, ha₁, ha₂⟩ := exists_split ha
    obtain ⟨b₁, b₂, rfl, hlb, hb₁, hb₂⟩ := exists_split hb
    have hla' : (flip V.word a₁).length = V.word.length := length_of_mem (flip_mem ha₁)
    have hlb' : (flip V.word b₁).length = V.word.length := length_of_mem (flip_mem hb₁)
    have hs' : shift 1 s ∈ states x.bits := by
      rw [mem_states, length_shift]; exact mem_states.1 hs
    simp only [compArrow, flip_append _ _ hla, flip_append _ _ hlb, sign, total_append _ _ _ hla,
      total_append _ _ _ hlb]
    rw [List.take_left' hla', List.take_left' hlb', List.drop_left' hla', List.drop_left' hlb',
      List.take_left' hla, List.take_left' hlb, List.drop_left' hla, List.drop_left' hlb,
      endState_flip ha₁]
    by_cases he : a₁ = b₁
    · subst he
      rw [if_pos ⟨hs', flip_mem ha₁, rfl⟩, if_pos ⟨hs, ha₁, rfl⟩]
      simp only [compArrow, endState_append _ _ _ hla] at hend
      simp only [compArrow, flux, parity, total_append _ _ _ hla, add_right_inj] at hflux hpar
      rw [f.equivariant _ _ _ ⟨endState_mem_states V hs ha₁, ha₂, hb₂, hend, hflux, hpar⟩]
      congr 2
      rw [add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]
    · rw [if_neg, if_neg (fun h' => he h'.2.2), mul_zero]
      rintro ⟨-, -, h'⟩
      exact he ((flip_flip ha₁).symm.trans ((congrArg (flip V.word) h').trans (flip_flip hb₁)))

/-- Whiskering on the right: the identity matrix of the second word. -/
def whiskerRightMat {V V' : Arrow x y} (f : V ⟶ V') (W : Arrow y z) :
    compArrow V W ⟶ compArrow V' W where
  toFun s a b :=
    if a.drop V.word.length ∈ basis W.word (endState V.word s (a.take V.word.length)) ∧
      a.drop V.word.length = b.drop V'.word.length then
      Mat.toFun f s (a.take V.word.length) (b.take V'.word.length)
    else 0
  supp s a b h := by
    by_cases hc : a.drop V.word.length ∈ basis W.word (endState V.word s (a.take V.word.length)) ∧
        a.drop V.word.length = b.drop V'.word.length
    · rw [if_pos hc] at h
      obtain ⟨ha₂, he⟩ := hc
      obtain ⟨hs, ha₁, hb₁, hend, hflux, hpar⟩ := f.supp _ _ _ h
      refine ⟨hs, mem_basis_append.2 ⟨ha₁, ha₂⟩, mem_basis_append.2 ⟨hb₁, ?_⟩, ?_, ?_, ?_⟩
      · rw [← he, ← hend]; exact ha₂
      all_goals
        rw [← List.take_append_drop V.word.length a, ← List.take_append_drop V'.word.length b]
      · change endState (_ ++ _) _ _ = endState (_ ++ _) _ _
        rw [endState_append _ _ _ (length_of_mem ha₁), endState_append _ _ _ (length_of_mem hb₁),
          hend, he]
      · change total _ (_ ++ _) _ = total _ (_ ++ _) _
        rw [total_append _ _ _ (length_of_mem ha₁), total_append _ _ _ (length_of_mem hb₁), he]
        exact congrArg (· + _) hflux
      · change total _ (_ ++ _) _ = total _ (_ ++ _) _
        rw [total_append _ _ _ (length_of_mem ha₁), total_append _ _ _ (length_of_mem hb₁), he]
        exact congrArg (· + _) hpar
    · exact absurd (if_neg hc) h
  equivariant s a b h := by
    obtain ⟨hs, ha, hb, hend, hflux, hpar⟩ := h
    obtain ⟨a₁, a₂, rfl, hla, ha₁, ha₂⟩ := exists_split ha
    obtain ⟨b₁, b₂, rfl, hlb, hb₁, hb₂⟩ := exists_split hb
    have hla' : (flip V.word a₁).length = V.word.length := length_of_mem (flip_mem ha₁)
    have hlb' : (flip V'.word b₁).length = V'.word.length := length_of_mem (flip_mem hb₁)
    simp only [compArrow, flip_append _ _ hla, flip_append _ _ hlb, sign, total_append _ _ _ hla,
      total_append _ _ _ hlb]
    rw [List.take_left' hla', List.take_left' hlb', List.drop_left' hla', List.drop_left' hlb',
      List.take_left' hla, List.take_left' hlb, List.drop_left' hla, List.drop_left' hlb,
      endState_flip ha₁]
    by_cases he : a₂ = b₂
    · subst he
      rw [if_pos ⟨flip_mem ha₂, rfl⟩, if_pos ⟨ha₂, rfl⟩]
      by_cases hc : Compatible V.word V'.word x.bits s a₁ b₁
      · rw [f.equivariant _ _ _ hc]
        congr 2
        rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
      · rw [f.eq_zero hc, f.eq_zero, mul_zero]
        intro hn
        apply hc
        have h' := Mat.compatible_flip hn
        rwa [shift_shift, CharTwo.add_self_eq_zero, shift_zero, flip_flip ha₁, flip_flip hb₁] at h'
    · rw [if_neg, if_neg (fun h' => he h'.2), mul_zero]
      rintro ⟨-, h'⟩
      exact he ((flip_flip ha₂).symm.trans ((congrArg (flip W.word) h').trans (flip_flip hb₂)))

theorem toFun_whiskerLeft (V : Arrow x y) {W W' : Arrow y z} (f : W ⟶ W') {s : State}
    {a₁ b₁ : List ℕ} (a₂ b₂ : List ℕ) (hs : s ∈ states x.bits) (ha : a₁ ∈ basis V.word s)
    (hb : b₁.length = V.word.length) :
    Mat.toFun (whiskerLeftMat V f) s (a₁ ++ a₂) (b₁ ++ b₂) =
      if a₁ = b₁ then Mat.toFun f (endState V.word s a₁) a₂ b₂ else 0 := by
  simp only [whiskerLeftMat, List.take_left' (length_of_mem ha), List.drop_left' (length_of_mem ha),
    List.take_left' hb, List.drop_left' hb, hs, ha, true_and]

theorem toFun_whiskerRight {V V' : Arrow x y} (f : V ⟶ V') (W : Arrow y z) {s : State}
    {a₁ a₂ b₁ : List ℕ} (b₂ : List ℕ) (ha : a₁.length = V.word.length)
    (ha₂ : a₂ ∈ basis W.word (endState V.word s a₁)) (hb : b₁.length = V'.word.length) :
    Mat.toFun (whiskerRightMat f W) s (a₁ ++ a₂) (b₁ ++ b₂) =
      if a₂ = b₂ then Mat.toFun f s a₁ b₁ else 0 := by
  simp only [whiskerRightMat, List.take_left' ha, List.drop_left' ha, List.take_left' hb,
    List.drop_left' hb, ha₂, true_and]

/-- The matrix of an equality changes nothing. -/
theorem toFun_eqToHom_comp {V W U : Arrow x y} (h : V = W) (f : W ⟶ U) :
    Mat.toFun (eqToHom h ≫ f) = Mat.toFun f := by
  subst h; rw [eqToHom_refl, Category.id_comp]

/-- The matrix of an equality changes nothing. -/
theorem toFun_comp_eqToHom {V W U : Arrow x y} (h : W = U) (f : V ⟶ W) :
    Mat.toFun (f ≫ eqToHom h) = Mat.toFun f := by
  subst h; rw [eqToHom_refl, Category.comp_id]

theorem toFun_conj {V V' W W' : Arrow x y} (h : V = V') (h' : W' = W) (f : V' ⟶ W') (s : State)
    (a b : List ℕ) : Mat.toFun (eqToHom h ≫ f ≫ eqToHom h') s a b = Mat.toFun f s a b := by
  rw [toFun_eqToHom_comp, toFun_comp_eqToHom]

/-- 2-morphisms are equal when they agree on compatible entries. -/
theorem hom_ext' {V W : Arrow x y} {f g : V ⟶ W}
    (h : ∀ s a b, Compatible V.word W.word x.bits s a b →
      Mat.toFun f s a b = Mat.toFun g s a b) : f = g :=
  hom_ext fun s a b => by
    by_cases hc : Compatible V.word W.word x.bits s a b
    · exact h s a b hc
    · rw [Mat.eq_zero f hc, Mat.eq_zero g hc]

theorem exists_split₃ {u v w : List Atom} {s : State} {a : List ℕ}
    (h : a ∈ basis (u ++ v ++ w) s) :
    ∃ a₁ a₂ a₃, a = a₁ ++ a₂ ++ a₃ ∧ a₁.length = u.length ∧ a₂.length = v.length ∧
      a₁ ∈ basis u s ∧ a₂ ∈ basis v (endState u s a₁) ∧
      a₁ ++ a₂ ∈ basis (u ++ v) s ∧ a₃ ∈ basis w (endState v (endState u s a₁) a₂) := by
  obtain ⟨a₁₂, a₃, rfl, -, h₁₂, h₃⟩ := exists_split h
  obtain ⟨a₁, a₂, rfl, hl, h₁, h₂⟩ := exists_split h₁₂
  rw [endState_append _ _ _ hl] at h₃
  exact ⟨a₁, a₂, a₃, rfl, hl, length_of_mem h₂, h₁, h₂, h₁₂, h₃⟩

theorem whiskerLeftMat_id (V : Arrow x y) (W : Arrow y z) :
    whiskerLeftMat V (𝟙 W) = 𝟙 (compArrow V W) := hom_ext' fun s a b h => by
  obtain ⟨hs, ha, hb, -⟩ := h
  obtain ⟨a₁, a₂, rfl, hla, ha₁, ha₂⟩ := exists_split ha
  obtain ⟨b₁, b₂, rfl, hlb, hb₁, hb₂⟩ := exists_split hb
  rw [toFun_whiskerLeft V _ _ _ hs ha₁ hlb, toFun_id, toFun_id]
  by_cases he : a₁ = b₁
  · subst he; simp [hs, endState_mem_states V hs ha₁, ha₂, ha]
  · simp [he, mt List.append_inj_left (fun h => he (h (hla.trans hlb.symm)))]

theorem whiskerRightMat_id (V : Arrow x y) (W : Arrow y z) :
    whiskerRightMat (𝟙 V) W = 𝟙 (compArrow V W) := hom_ext' fun s a b h => by
  obtain ⟨hs, ha, hb, -⟩ := h
  obtain ⟨a₁, a₂, rfl, hla, ha₁, ha₂⟩ := exists_split ha
  obtain ⟨b₁, b₂, rfl, hlb, hb₁, hb₂⟩ := exists_split hb
  rw [toFun_whiskerRight _ W _ hla ha₂ hlb, toFun_id, toFun_id]
  by_cases he : a₂ = b₂
  · subst he; simp [hs, ha₁, ha]
  · rw [if_neg he, if_neg]
    exact fun h => he (List.append_inj_right h.2.2 (hla.trans hlb.symm))

theorem whiskerLeftMat_eqToHom (V : Arrow x y) {W W' : Arrow y z} (h : W = W') :
    whiskerLeftMat V (eqToHom h) = eqToHom (congrArg (compArrow V) h) := by
  subst h; exact whiskerLeftMat_id V W

theorem whiskerRightMat_eqToHom {V V' : Arrow x y} (h : V = V') (W : Arrow y z) :
    whiskerRightMat (eqToHom h) W = eqToHom (congrArg (compArrow · W) h) := by
  subst h; exact whiskerRightMat_id V W

instance instBicategory : Bicategory.{u, u} (Obj k i j) where
  Hom x y := Arrow x y
  id := idArrow
  comp := compArrow
  homCategory _ _ := inferInstance
  whiskerLeft V _ _ f := whiskerLeftMat V f
  whiskerRight f W := whiskerRightMat f W
  associator V W U := eqToIso (Arrow.ext (List.append_assoc _ _ _))
  leftUnitor V := eqToIso (Arrow.ext (List.nil_append _))
  rightUnitor V := eqToIso (Arrow.ext (List.append_nil _))
  whiskerLeft_id V W := whiskerLeftMat_id V W
  whiskerLeft_comp V W W' W'' f g := hom_ext' fun s a b h => by
    obtain ⟨hs, ha, hb, -⟩ := h
    obtain ⟨a₁, a₂, rfl, hla, ha₁, ha₂⟩ := exists_split ha
    obtain ⟨b₁, b₂, rfl, hlb, hb₁, hb₂⟩ := exists_split hb
    rw [toFun_whiskerLeft V _ _ _ hs ha₁ hlb, toFun_comp, toFun_comp]
    refine Eq.trans ?_ (sum_basis_append V.word W'.word s _).symm
    rw [Finset.sum_eq_single (s := basis V.word s) a₁]
    · by_cases he : a₁ = b₁
      · subst he
        simp [toFun_whiskerLeft V _ _ _ hs ha₁ hla]
      · simp [toFun_whiskerLeft V _ _ _ hs ha₁ hla, toFun_whiskerLeft V _ _ _ hs ha₁ hlb, he]
    · intro c hc hne
      exact Finset.sum_eq_zero fun c₂ _ => by
        rw [toFun_whiskerLeft V _ _ _ hs ha₁ (length_of_mem hc), if_neg hne.symm, zero_mul]
    · exact fun hn => absurd ha₁ hn
  id_whiskerLeft {x y V W} f := hom_ext' fun s a b h => by
    obtain ⟨hs, -, -, -⟩ := h
    simp only [eqToIso.hom, eqToIso.inv, toFun_eqToHom_comp, toFun_comp_eqToHom]
    refine (toFun_whiskerLeft (idArrow x) f (a₁ := []) (b₁ := []) a b hs ?_ rfl).trans ?_
    · exact mem_basis_nil.2 rfl
    · simp [idArrow, endState]
  comp_whiskerLeft {a b c d} V W {U U'} f := hom_ext' fun s p q h => by
    obtain ⟨hs, hp, hq, -⟩ := h
    simp only [eqToIso.hom, eqToIso.inv, toFun_eqToHom_comp, toFun_comp_eqToHom]
    obtain ⟨a₁, a₂, a₃, rfl, hla₁, hla₂, ha₁, ha₂, ha₁₂, -⟩ := exists_split₃ hp
    obtain ⟨b₁, b₂, b₃, rfl, hlb₁, hlb₂, -⟩ := exists_split₃ hq
    have hl : (b₁ ++ b₂).length = (compArrow V W).word.length := by
      simp [compArrow, hlb₁, hlb₂]
    rw [toFun_whiskerLeft (compArrow V W) _ _ _ hs ha₁₂ hl, List.append_assoc, List.append_assoc,
      toFun_whiskerLeft V _ _ _ hs ha₁ hlb₁]
    by_cases he : a₁ = b₁
    · subst he
      rw [if_pos rfl, toFun_whiskerLeft W _ _ _ (endState_mem_states V hs ha₁) ha₂ hlb₂]
      simp [compArrow, endState_append _ _ _ hla₁]
    · rw [if_neg he, if_neg fun h => he (List.append_inj_left h (hla₁.trans hlb₁.symm))]
  id_whiskerRight V W := whiskerRightMat_id V W
  comp_whiskerRight {a b c U V V'} f g W := hom_ext' fun s p q h => by
    obtain ⟨hs, hp, hq, -⟩ := h
    obtain ⟨a₁, a₂, rfl, hla, ha₁, ha₂⟩ := exists_split hp
    obtain ⟨b₁, b₂, rfl, hlb, hb₁, hb₂⟩ := exists_split hq
    rw [toFun_whiskerRight _ W _ hla ha₂ hlb, toFun_comp, toFun_comp]
    refine Eq.trans ?_ (sum_basis_append V.word W.word s _).symm
    by_cases he : a₂ = b₂
    · subst he
      rw [if_pos rfl]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hlc := length_of_mem hc
      by_cases hm : a₂ ∈ basis W.word (endState V.word s c)
      · rw [Finset.sum_eq_single a₂]
        · rw [toFun_whiskerRight f W _ hla ha₂ hlc, toFun_whiskerRight g W _ hlc hm hlb,
            if_pos rfl, if_pos rfl]
        · intro c₂ _ hne
          rw [toFun_whiskerRight f W _ hla ha₂ hlc, if_neg hne.symm, zero_mul]
        · exact fun hn => absurd hm hn
      · have hf : Mat.toFun f s a₁ c = 0 := Mat.eq_zero f fun hn => hm (hn.2.2.2.1 ▸ ha₂)
        rw [hf, zero_mul]
        refine (Finset.sum_eq_zero fun c₂ _ => ?_).symm
        rw [toFun_whiskerRight f W _ hla ha₂ hlc]
        simp [hf]
    · rw [if_neg he]
      refine (Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun c₂ hc₂ => ?_).symm
      rw [toFun_whiskerRight f W _ hla ha₂ (length_of_mem hc),
        toFun_whiskerRight g W _ (length_of_mem hc) hc₂ hlb]
      by_cases h₂ : a₂ = c₂
      · subst h₂; simp [he]
      · simp [h₂]
  whiskerRight_id {x y V W} f := hom_ext' fun s a b h => by
    obtain ⟨-, ha, hb, -⟩ := h
    simp only [eqToIso.hom, eqToIso.inv, toFun_eqToHom_comp, toFun_comp_eqToHom]
    have ha' : a.length = V.word.length := (length_of_mem ha).trans (by simp [compArrow, idArrow])
    have hb' : b.length = W.word.length := (length_of_mem hb).trans (by simp [compArrow, idArrow])
    have key := toFun_whiskerRight f (idArrow y) (s := s) (a₁ := a) (a₂ := []) (b₁ := b) [] ha'
      (mem_basis_nil.2 rfl) hb'
    simpa using key
  whiskerRight_comp {a b c d V V'} f W U := hom_ext' fun s p q h => by
    obtain ⟨hs, hp, hq, -⟩ := h
    simp only [eqToIso.hom, eqToIso.inv, toFun_eqToHom_comp, toFun_comp_eqToHom]
    have hp' : p ∈ basis (V.word ++ W.word ++ U.word) s := by
      rw [List.append_assoc]; exact hp
    have hq' : q ∈ basis (V'.word ++ W.word ++ U.word) s := by
      rw [List.append_assoc]; exact hq
    obtain ⟨a₁, a₂, a₃, rfl, hla₁, hla₂, ha₁, ha₂, -, ha₃⟩ := exists_split₃ hp'
    obtain ⟨b₁, b₂, b₃, rfl, hlb₁, hlb₂, -⟩ := exists_split₃ hq'
    have h23 : a₂ ++ a₃ ∈ basis (compArrow W U).word (endState V.word s a₁) :=
      (append_mem_basis hla₂).2 ⟨ha₂, ha₃⟩
    have ha₃' : a₃ ∈ basis U.word (endState (compArrow V W).word s (a₁ ++ a₂)) := by
      simpa [compArrow, endState_append _ _ _ hla₁] using ha₃
    have hl : (a₁ ++ a₂).length = (compArrow V W).word.length := by
      simp [compArrow, hla₁, hla₂]
    have hl' : (b₁ ++ b₂).length = (compArrow V' W).word.length := by
      simp [compArrow, hlb₁, hlb₂]
    rw [toFun_whiskerRight (whiskerRightMat f W) U _ hl ha₃' hl',
      toFun_whiskerRight f W _ hla₁ ha₂ hlb₁, List.append_assoc, List.append_assoc,
      toFun_whiskerRight f (compArrow W U) _ hla₁ h23 hlb₁]
    by_cases he : a₂ ++ a₃ = b₂ ++ b₃
    · obtain ⟨rfl, rfl⟩ := List.append_inj he (hla₂.trans hlb₂.symm)
      simp
    · rw [if_neg he]
      by_cases h₃ : a₃ = b₃
      · rw [if_pos h₃, if_neg fun h₂ => he (by rw [h₂, h₃])]
      · rw [if_neg h₃]
  whisker_assoc {a b c d} V {W W'} f U := hom_ext' fun s p q h => by
    obtain ⟨hs, hp, hq, -⟩ := h
    simp only [eqToIso.hom, eqToIso.inv, toFun_eqToHom_comp, toFun_comp_eqToHom]
    obtain ⟨a₁, a₂, a₃, rfl, hla₁, hla₂, ha₁, ha₂, -, ha₃⟩ := exists_split₃ hp
    obtain ⟨b₁, b₂, b₃, rfl, hlb₁, hlb₂, -⟩ := exists_split₃ hq
    have ha₃' : a₃ ∈ basis U.word (endState (compArrow V W).word s (a₁ ++ a₂)) := by
      simpa [compArrow, endState_append _ _ _ hla₁] using ha₃
    have hl : (a₁ ++ a₂).length = (compArrow V W).word.length := by
      simp [compArrow, hla₁, hla₂]
    have hl' : (b₁ ++ b₂).length = (compArrow V W').word.length := by
      simp [compArrow, hlb₁, hlb₂]
    rw [toFun_whiskerRight (whiskerLeftMat V f) U _ hl ha₃' hl',
      toFun_whiskerLeft V f _ _ hs ha₁ hlb₁, List.append_assoc, List.append_assoc,
      toFun_whiskerLeft V _ _ _ hs ha₁ hlb₁, toFun_whiskerRight f U _ hla₂ ha₃ hlb₂]
    by_cases h₁ : a₁ = b₁ <;> simp [h₁]
  whisker_exchange {a b c V V' W W'} f g := hom_ext' fun s p q h => by
    obtain ⟨hs, hp, hq, -⟩ := h
    obtain ⟨a₁, a₂, rfl, hla, ha₁, ha₂⟩ := exists_split hp
    obtain ⟨b₁, b₂, rfl, hlb, hb₁, hb₂⟩ := exists_split hq
    rw [toFun_comp, toFun_comp]
    refine (sum_basis_append V.word W'.word s _).trans
      (Eq.trans ?_ (sum_basis_append V'.word W.word s _).symm)
    rw [Finset.sum_eq_single (s := basis V.word s) a₁,
        Finset.sum_eq_single (s := basis V'.word s) b₁]
    · by_cases hend : endState V.word s a₁ = endState V'.word s b₁
      · rw [Finset.sum_eq_single b₂, Finset.sum_eq_single a₂]
        · rw [toFun_whiskerLeft V g _ _ hs ha₁ hla,
            toFun_whiskerRight f W' _ hla (hend ▸ hb₂) hlb,
            toFun_whiskerRight f W _ hla ha₂ hlb, toFun_whiskerLeft V' g _ _ hs hb₁ hlb,
            if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl, hend, mul_comm]
        · intro c _ hne
          rw [toFun_whiskerRight f W _ hla ha₂ hlb, if_neg hne.symm, zero_mul]
        · exact fun hn => absurd (hend ▸ ha₂) hn
        · intro c hc hne
          rw [toFun_whiskerRight f W' _ hla hc hlb, if_neg hne, mul_zero]
        · exact fun hn => absurd (hend ▸ hb₂) hn
      · have hf : Mat.toFun f s a₁ b₁ = 0 := Mat.eq_zero f fun hn => hend hn.2.2.2.1
        refine (Finset.sum_eq_zero fun c hc => ?_).trans (Finset.sum_eq_zero fun c hc => ?_).symm
        · rw [toFun_whiskerRight f W' _ hla hc hlb]; simp [hf]
        · rw [toFun_whiskerRight f W _ hla ha₂ hlb]; simp [hf]
    · intro c hc hne
      refine Finset.sum_eq_zero fun c₂ hc₂ => ?_
      rw [toFun_whiskerLeft V' g _ _ hs hc hlb, if_neg hne, mul_zero]
    · exact fun hn => absurd hb₁ hn
    · intro c hc hne
      refine Finset.sum_eq_zero fun c₂ hc₂ => ?_
      rw [toFun_whiskerLeft V g _ _ hs ha₁ (length_of_mem hc), if_neg hne.symm, zero_mul]
    · exact fun hn => absurd ha₁ hn
  pentagon V W U T := by
    simp only [eqToIso.hom, whiskerLeftMat_eqToHom, whiskerRightMat_eqToHom, eqToHom_trans]
  triangle V W := by
    simp only [eqToIso.hom, whiskerLeftMat_eqToHom, whiskerRightMat_eqToHom, eqToHom_trans]

instance instStrict : Bicategory.Strict (Obj k i j) where
  id_comp _ := Arrow.ext (List.nil_append _)
  comp_id _ := Arrow.ext (List.append_nil _)
  assoc _ _ _ := Arrow.ext (List.append_assoc _ _ _)
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- The finitely many possible entries of a 2-morphism. -/
def entries (V W : Arrow x y) : Finset (State × List ℕ × List ℕ) :=
  (states x.bits).biUnion fun s => (basis V.word s ×ˢ basis W.word s).image (s, ·)

theorem finite_hom (V W : Arrow x y) : Module.Finite k (V ⟶ W) := by
  let e : (V ⟶ W) →ₗ[k] (entries V W → k) :=
    { toFun := fun f t => Mat.toFun f t.1.1 t.1.2.1 t.1.2.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective e fun f g h => hom_ext' fun s a b hc => ?_
  exact congrFun h ⟨(s, a, b), Finset.mem_biUnion.2 ⟨s, hc.1,
    Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨hc.2.1, hc.2.2.1⟩, rfl⟩⟩⟩

instance instPreadditiveHom (x y : Obj k i j) : Preadditive (x ⟶ y) :=
  inferInstanceAs (Preadditive (Arrow x y))

instance instLinearHom (x y : Obj k i j) : Linear k (x ⟶ y) :=
  inferInstanceAs (Linear k (Arrow x y))

theorem locallyLinear : Bicategory.LocallyLinear k (Obj k i j) where
  homFinite _ _ := ⟨fun V W => finite_hom V W⟩
  whiskerLeft_add V _ _ f g := hom_ext fun s a b => by
    change (whiskerLeftMat V (f + g)).toFun s a b =
      (whiskerLeftMat V f).toFun s a b + (whiskerLeftMat V g).toFun s a b
    simp only [whiskerLeftMat]; split_ifs <;> first | rfl | simp
  whiskerLeft_smul V _ _ r f := hom_ext fun s a b => by
    change (whiskerLeftMat V (r • f)).toFun s a b = r * (whiskerLeftMat V f).toFun s a b
    simp only [whiskerLeftMat]; split_ifs <;> first | rfl | simp
  add_whiskerRight f g W := hom_ext fun s a b => by
    change (whiskerRightMat (f + g) W).toFun s a b =
      (whiskerRightMat f W).toFun s a b + (whiskerRightMat g W).toFun s a b
    simp only [whiskerRightMat]; split_ifs <;> first | rfl | simp
  smul_whiskerRight r f W := hom_ext fun s a b => by
    change (whiskerRightMat (r • f) W).toFun s a b = r * (whiskerRightMat f W).toFun s a b
    simp only [whiskerRightMat]; split_ifs <;> first | rfl | simp

variable (k) in
/-- The 2-category of morphisms from the vertex `i` to the vertex `j`. -/
abbrev twoCat (i j : Fin 2) : LinearTwoCat.{u, u} k where
  Obj := Obj k i j
  locallyLinear := locallyLinear

end ShortProofs.HigherFusion.TwoVertex
