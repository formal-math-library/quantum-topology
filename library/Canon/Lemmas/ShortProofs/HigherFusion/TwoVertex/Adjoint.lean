import Canon.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory
import Canon.Lemmas.ShortProofs.HigherFusion.TwoVertex.Lines
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjoints in the two-vertex model

The word read backwards, with the sources and targets of its lines exchanged, is adjoint to the
word on both sides: the unit pairs each line with the same line read backwards.

## Main definitions

* `ShortProofs.HigherFusion.TwoVertex.revArrow`: the word read backwards.
* `ShortProofs.HigherFusion.TwoVertex.adjunction`: the adjunction.
-/

universe u

open CategoryTheory Bicategory

namespace ShortProofs.HigherFusion.TwoVertex

/-- The bundle with sources and targets exchanged. -/
def Core.rev (c : Core) : Core :=
  { c with
    dom := c.cod
    cod := c.dom
    start := c.stop
    stop := c.start
    length_start := c.length_stop
    length_stop := c.length_start
    start_flip := c.stop_flip
    stop_flip := c.start_flip }

/-- The atom read backwards. -/
def Atom.rev (d : Atom) : Atom := ⟨d.pre, d.core.rev, d.post⟩

theorem Atom.rev_rev (d : Atom) : d.rev.rev = d := rfl

theorem Atom.mem_choices_rev {d : Atom} {z : State} {b : ℕ} (hz : z.length = d.dom)
    (h : b ∈ d.choices z) : b ∈ d.rev.choices (d.step z b) ∧ d.rev.step (d.step z b) b = z := by
  have hpre : (z.take d.pre).length = d.pre := by
    simp only [Atom.dom] at hz; rw [List.length_take]; omega
  have hstop := d.core.length_stop b (mem_lines h)
  have hlen : (z.take d.pre ++ d.core.stop b).length = d.pre + d.core.cod := by
    rw [List.length_append, hpre, hstop]
  have hl := mem_lines h
  refine ⟨Finset.mem_filter.2 ⟨hl, ?_⟩, ?_⟩
  · change d.core.stop b = ((d.step z b).drop d.pre).take d.core.cod
    rw [step, List.append_assoc, List.drop_left' hpre, List.take_left' hstop]
  · change (d.step z b).take d.pre ++ d.core.start b ++
      shift (d.core.flux b) ((d.step z b).drop (d.pre + d.core.cod)) = z
    rw [step, List.drop_left' hlen, shift_shift, CharTwo.add_self_eq_zero, shift_zero,
      List.append_assoc (z.take d.pre) (d.core.stop b), List.take_left' hpre, start_eq h,
      List.append_assoc]
    conv_rhs => rw [← List.take_append_drop d.pre z]
    congr 1
    rw [← List.drop_drop, List.take_append_drop]

/-- A word read backwards. -/
def revWord (w : List Atom) : List Atom := (w.map Atom.rev).reverse

theorem revWord_cons (d : Atom) (w : List Atom) : revWord (d :: w) = revWord w ++ [d.rev] := by
  simp [revWord]

theorem revWord_revWord (w : List Atom) : revWord (revWord w) = w := by
  simp [revWord, List.map_reverse, Function.comp_def, Atom.rev_rev]

theorem length_revWord (w : List Atom) : (revWord w).length = w.length := by simp [revWord]

theorem isTyped_revWord : ∀ {w : List Atom} {n m : ℕ}, IsTyped n w m → IsTyped m (revWord w) n
  | [], _, _, h => h.symm
  | d :: w, n, m, h => by
    rw [revWord_cons]
    exact isTyped_append (isTyped_revWord h.2) ⟨rfl, h.1.symm⟩

theorem mem_basis_revWord : ∀ {w : List Atom} {n m : ℕ} {z : State} {a : List ℕ},
    IsTyped n w m → z.length = n → a ∈ basis w z →
      a.reverse ∈ basis (revWord w) (endState w z a) ∧
        endState (revWord w) (endState w z a) a.reverse = z
  | [], _, _, z, a, _, _, h => by simp [mem_basis_nil.1 h, endState, revWord, basis]
  | d :: w, n, m, z, a, hw, hz, h => by
    obtain ⟨b, a', rfl, hb, h'⟩ := mem_basis_cons.1 h
    have hzd : z.length = d.dom := hz.trans hw.1
    obtain ⟨h₁, h₂⟩ := mem_basis_revWord hw.2 (Atom.length_step hzd hb) h'
    obtain ⟨h₃, h₄⟩ := Atom.mem_choices_rev hzd hb
    have hl := length_of_mem h₁
    rw [revWord_cons, List.reverse_cons]
    refine ⟨(append_mem_basis hl).2 ⟨h₁, ?_⟩, ?_⟩
    · change [b] ∈ basis [d.rev] (endState (revWord w) (endState w (d.step z b) a') a'.reverse)
      rw [h₂]
      exact cons_mem_basis.2 ⟨h₃, mem_basis_nil.2 rfl⟩
    · change endState (revWord w ++ [d.rev]) (endState w (d.step z b) a') (a'.reverse ++ [b]) = z
      rw [endState_append _ _ _ hl, h₂]
      exact h₄

theorem total_revWord (q : Core → ℕ → ZMod 2) (hq : ∀ c b, q c.rev b = q c b) :
    ∀ {w : List Atom} {a : List ℕ}, a.length = w.length →
      total q (revWord w) a.reverse = total q w a
  | [], [], _ => rfl
  | d :: w, b :: a, h => by
    rw [revWord_cons, List.reverse_cons,
      total_append _ _ _ (by simpa [length_revWord] using h),
      total_revWord q hq (by simpa using h)]
    simp [total, Atom.rev, hq, add_comm]

theorem flip_revWord : ∀ {w : List Atom} {a : List ℕ}, a.length = w.length →
    flip (revWord w) a.reverse = (flip w a).reverse
  | [], [], _ => rfl
  | d :: w, b :: a, h => by
    rw [revWord_cons, List.reverse_cons, flip_append _ _ (by simpa [length_revWord] using h),
      flip_revWord (by simpa using h)]
    simp [flip, Atom.rev, Core.rev]

variable {k : Type u} [Field k] {i j : Fin 2} {x y : Obj k i j}

/-- A 1-morphism read backwards. -/
def revArrow (V : Arrow x y) : Arrow y x where
  word := revWord V.word
  typed := isTyped_revWord V.typed
  respects u hu a ha := by
    have hV := isTyped_revWord V.typed
    obtain ⟨h₁, h₂⟩ := mem_basis_revWord hV (mem_states.1 hu) ha
    rw [revWord_revWord] at h₁ h₂
    have hz : endState (revWord V.word) u a ∈ states x.bits :=
      mem_states.2 (length_endState hV (mem_states.1 hu) ha)
    obtain ⟨hl, hr⟩ := V.respects _ hz _ h₁
    rw [h₂] at hl hr
    have hf : flux V.word a.reverse = flux (revWord V.word) a := by
      conv_lhs => rw [← revWord_revWord V.word]
      exact total_revWord _ (fun _ _ => rfl) (length_of_mem ha)
    refine ⟨hl.symm, ?_⟩
    rw [hr, hf, shift_shift, CharTwo.add_self_eq_zero, shift_zero]

section

variable (V : Arrow x y) (W : Arrow y x) (h : W.word = revWord V.word)

/-- The unit pairs each line with the same line read backwards. -/
def pairing : idArrow x ⟶ compArrow V W where
  toFun s p q :=
    if p = [] ∧ s ∈ states x.bits ∧ q.take V.word.length ∈ basis V.word s ∧
      q.drop V.word.length = (q.take V.word.length).reverse then 1 else 0
  supp s p q hne := by
    obtain ⟨rfl, hs, hq, he⟩ := of_not_not fun hn => hne (if_neg hn)
    obtain ⟨h₁, h₂⟩ := mem_basis_revWord V.typed (mem_states.1 hs) hq
    rw [← List.take_append_drop V.word.length q, he]
    generalize q.take V.word.length = c at hq h₁ h₂
    have hl := length_of_mem hq
    refine ⟨hs, mem_basis_nil.2 rfl, (append_mem_basis hl).2 ⟨hq, by rw [h]; exact h₁⟩, ?_, ?_, ?_⟩
    · simp only [compArrow, idArrow]
      rw [endState_append _ _ _ hl, h, h₂]
      rfl
    · simp only [compArrow, idArrow]
      rw [flux, total_append _ _ _ hl, h, total_revWord _ (fun _ _ => rfl) hl,
        CharTwo.add_self_eq_zero]
      rfl
    · simp only [compArrow, idArrow]
      rw [parity, total_append _ _ _ hl, h, total_revWord _ (fun _ _ => rfl) hl,
        CharTwo.add_self_eq_zero]
      rfl
  equivariant s p q hc := by
    obtain rfl := mem_basis_nil.1 hc.2.1
    obtain ⟨c, d, rfl, hl, hcm, hdm⟩ := exists_split hc.2.2.1
    have hs := hc.1
    have hl' : (flip V.word c).length = V.word.length := length_of_mem (flip_mem hcm)
    have hlw : d.length = W.word.length := length_of_mem hdm
    simp only [compArrow, idArrow, flip, flip_append _ _ hl, List.take_left' hl',
      List.drop_left' hl', List.take_left' hl, List.drop_left' hl, hs, hcm, flip_mem hcm,
      mem_states.2 (show (shift 1 s).length = x.bits by rw [length_shift, mem_states.1 hs]),
      true_and]
    have hiff : flip W.word d = (flip V.word c).reverse ↔ d = c.reverse := by
      rw [← flip_revWord hl, ← h]
      refine ⟨fun e => ?_, fun e => by rw [e]⟩
      have hd' : c.reverse ∈ basis W.word (endState V.word s c) := by
        rw [h]; exact (mem_basis_revWord V.typed (mem_states.1 hs) hcm).1
      rw [← flip_flip hdm, e, flip_flip hd']
    rw [if_congr hiff rfl rfl]
    split_ifs with hd
    · subst hd
      simp only [sign, total, zero_add]
      rw [total_append _ _ _ hl, h, total_revWord _ (fun _ _ => rfl) hl, CharTwo.add_self_eq_zero,
        unitSign_zero, mul_one]
    · rw [mul_zero]

theorem toFun_pairing {s : State} (hs : s ∈ states x.bits) {c : List ℕ} (d : List ℕ)
    (hc : c ∈ basis V.word s) :
    Mat.toFun (pairing (k := k) V W h) s [] (c ++ d) = if d = c.reverse then 1 else 0 := by
  simp only [pairing, List.take_left' (length_of_mem hc), List.drop_left' (length_of_mem hc), hs,
    hc, true_and]

include h in
omit [Field k] in
theorem revWord_eq : V.word = revWord W.word := by rw [h, revWord_revWord]

/-- The left zigzag changes nothing. -/
theorem toFun_leftZigzag (e : compArrow (compArrow V W) V = compArrow V (compArrow W V))
    (s : State) (a b : List ℕ) :
    Mat.toFun (whiskerRightMat (pairing V W h) V ≫ eqToHom e ≫
      whiskerLeftMat V (transpose (pairing (k := k) W V (revWord_eq V W h)))) s a b =
      if s ∈ states x.bits ∧ a ∈ basis V.word s ∧ a = b then 1 else 0 := by
  by_cases hc : Compatible (compArrow (idArrow x) V).word (compArrow V (idArrow y)).word
      x.bits s a b
  swap
  · rw [Mat.eq_zero _ hc, if_neg]
    rintro ⟨hs, ha, rfl⟩
    exact hc ⟨hs, ha, by simpa [compArrow, idArrow] using ha,
      by simp [compArrow, idArrow], by simp [compArrow, idArrow], by simp [compArrow, idArrow]⟩
  obtain ⟨hs, ha, hb, -⟩ := hc
  have ha' : a ∈ basis V.word s := by simpa [compArrow, idArrow] using ha
  have hb' : b ∈ basis V.word s := by simpa [compArrow, idArrow] using hb
  obtain ⟨hr, hend⟩ := mem_basis_revWord V.typed (mem_states.1 hs) ha'
  have hla : a.length = V.word.length := length_of_mem ha'
  have hlr : a.reverse.length = W.word.length := by simp [h, length_revWord, hla]
  rw [← h] at hr hend
  have hvw : a ++ a.reverse ∈ basis (compArrow V W).word s := (append_mem_basis hla).2 ⟨ha', hr⟩
  have hend' : endState (compArrow V W).word s (a ++ a.reverse) = s := by
    simp only [compArrow]; rw [endState_append _ _ _ hla, hend]
  rw [toFun_comp, toFun_eqToHom_comp, Finset.sum_eq_single (a ++ a.reverse ++ a)]
  · have h₁ : Mat.toFun (whiskerRightMat (pairing (k := k) V W h) V) s a (a ++ a.reverse ++ a) =
        1 := by
      refine (toFun_whiskerRight (pairing V W h) V (a₁ := []) a rfl (s := s) (a₂ := a) ha'
        (length_of_mem hvw)).trans ?_
      rw [if_pos rfl, toFun_pairing V W h hs _ ha', if_pos rfl]
    rw [h₁, one_mul, List.append_assoc]
    refine (congrArg (Mat.toFun _ s _) (List.append_nil b).symm).trans ?_
    rw [toFun_whiskerLeft V _ (a₁ := a) (b₁ := b) (a.reverse ++ a) [] hs ha' (length_of_mem hb'),
      if_congr (show s ∈ states x.bits ∧ a ∈ basis V.word s ∧ a = b ↔ a = b by
        simp [hs, ha']) rfl rfl]
    refine if_congr Iff.rfl ?_ rfl
    rw [toFun_transpose, toFun_pairing W V _ (endState_mem_states V hs ha') _ hr,
      if_pos (List.reverse_reverse a).symm]
  · intro m hm hne
    obtain ⟨m₁₂, m₃, rfl, hl₁₂, hm₁₂, -⟩ := exists_split hm
    obtain ⟨m₁, m₂, rfl, hl₁, hm₁, -⟩ := exists_split hm₁₂
    have h₁ : Mat.toFun (whiskerRightMat (pairing (k := k) V W h) V) s a (m₁ ++ m₂ ++ m₃) =
        if a = m₃ then (if m₂ = m₁.reverse then 1 else 0) else 0 := by
      refine (toFun_whiskerRight (pairing V W h) V (a₁ := []) m₃ rfl (s := s) (a₂ := a) ha'
        hl₁₂).trans ?_
      rw [toFun_pairing V W h hs _ hm₁]
    rw [h₁]
    split_ifs with e₁ e₂
    · subst e₁; subst e₂
      rw [one_mul, List.append_assoc]
      refine (congrArg (Mat.toFun _ s _) (List.append_nil b).symm).trans ?_
      rw [toFun_whiskerLeft V _ (a₁ := m₁) (b₁ := b) _ [] hs hm₁ (length_of_mem hb')]
      split_ifs with e₃
      · subst e₃
        rw [toFun_transpose]
        obtain ⟨hr₁, -⟩ := mem_basis_revWord V.typed (mem_states.1 hs) hm₁
        rw [← h] at hr₁
        rw [toFun_pairing W V _ (endState_mem_states V hs hm₁) _ hr₁, if_neg]
        rw [List.reverse_reverse]
        exact fun e => hne (by rw [e])
      · rfl
    all_goals rw [zero_mul]
  · exact fun hn => absurd ((append_mem_basis (v := (compArrow V W).word) (length_of_mem hvw)).2
      ⟨hvw, by rw [hend']; exact ha'⟩) hn

/-- The right zigzag changes nothing. -/
theorem toFun_rightZigzag (e : compArrow W (compArrow V W) = compArrow (compArrow W V) W)
    (s : State) (a b : List ℕ) :
    Mat.toFun (whiskerLeftMat W (pairing V W h) ≫ eqToHom e ≫
      whiskerRightMat (transpose (pairing (k := k) W V (revWord_eq V W h))) W) s a b =
      if s ∈ states y.bits ∧ a ∈ basis W.word s ∧ a = b then 1 else 0 := by
  by_cases hc : Compatible (compArrow W (idArrow x)).word (compArrow (idArrow y) W).word
      y.bits s a b
  swap
  · rw [Mat.eq_zero _ hc, if_neg]
    rintro ⟨hs, ha, rfl⟩
    exact hc ⟨hs, by simpa [compArrow, idArrow] using ha, ha,
      by simp [compArrow, idArrow], by simp [compArrow, idArrow], by simp [compArrow, idArrow]⟩
  obtain ⟨hs, ha, hb, -⟩ := hc
  have ha' : a ∈ basis W.word s := by simpa [compArrow, idArrow] using ha
  have hb' : b ∈ basis W.word s := by simpa [compArrow, idArrow] using hb
  obtain ⟨hr, hend⟩ := mem_basis_revWord W.typed (mem_states.1 hs) ha'
  rw [← revWord_eq V W h] at hr hend
  have hla : a.length = W.word.length := length_of_mem ha'
  have hs' := endState_mem_states W hs ha'
  have hlr : a.reverse.length = V.word.length := length_of_mem hr
  have hr' : a ∈ basis W.word (endState V.word (endState W.word s a) a.reverse) := by
    rw [hend]; exact ha'
  rw [toFun_comp, toFun_eqToHom_comp, Finset.sum_eq_single (a ++ (a.reverse ++ a))]
  · have h₁ : Mat.toFun (whiskerLeftMat W (pairing (k := k) V W h)) s a (a ++ (a.reverse ++ a)) =
        1 := by
      refine (congrArg (Mat.toFun _ s · _) (List.append_nil a).symm).trans ?_
      rw [toFun_whiskerLeft W _ (a₁ := a) (b₁ := a) [] _ hs ha' hla, if_pos rfl,
        toFun_pairing V W h hs' _ hr, if_pos (List.reverse_reverse a).symm]
    rw [h₁, one_mul, ← List.append_assoc]
    refine (toFun_whiskerRight _ W (b₁ := []) b (s := s) (a₁ := a ++ a.reverse) (a₂ := a)
      (by simp [compArrow, hla, hlr]) ?_ rfl).trans ?_
    · simp only [compArrow]; rw [endState_append _ _ _ hla]; exact hr'
    · rw [if_congr (show s ∈ states y.bits ∧ a ∈ basis W.word s ∧ a = b ↔ a = b by
        simp [hs, ha']) rfl rfl]
      refine if_congr Iff.rfl ?_ rfl
      rw [toFun_transpose, toFun_pairing W V _ hs _ ha', if_pos rfl]
  · intro m hm hne
    obtain ⟨m₁, m₂₃, rfl, hl₁, hm₁, hm₂₃⟩ := exists_split hm
    obtain ⟨m₂, m₃, rfl, hl₂, hm₂, hm₃⟩ := exists_split hm₂₃
    have h₁ : Mat.toFun (whiskerLeftMat W (pairing (k := k) V W h)) s a (m₁ ++ (m₂ ++ m₃)) =
        if a = m₁ then Mat.toFun (pairing (k := k) V W h) (endState W.word s a) [] (m₂ ++ m₃)
        else 0 := by
      refine (congrArg (Mat.toFun _ s · _) (List.append_nil a).symm).trans ?_
      exact toFun_whiskerLeft W _ (a₁ := a) (b₁ := m₁) [] _ hs ha' hl₁
    rw [h₁]
    split_ifs with e₁
    · subst e₁
      rw [toFun_pairing V W h hs' _ hm₂]
      split_ifs with e₂
      · subst e₂
        rw [one_mul, ← List.append_assoc]
        refine (toFun_whiskerRight _ W (b₁ := []) b (s := s) (a₁ := a ++ m₂) (a₂ := m₂.reverse)
          (by simp [compArrow, hla, hl₂]) ?_ rfl).trans ?_
        · simp only [compArrow]; rw [endState_append _ _ _ hla]; exact hm₃
        · split_ifs with e₃
          · rw [toFun_transpose, toFun_pairing W V _ hs _ ha', if_neg]
            exact fun e => hne (by rw [e, List.reverse_reverse])
          · rfl
      · rw [zero_mul]
    · rw [zero_mul]
  · exact fun hn => absurd ((append_mem_basis hla).2 ⟨ha', (append_mem_basis hlr).2 ⟨hr, hr'⟩⟩) hn

/-- A 1-morphism is left adjoint to itself read backwards. -/
def adjunction : Bicategory.Adjunction (B := Obj k i j) (a := x) (b := y) V W where
  unit := pairing V W h
  counit := transpose (pairing W V (revWord_eq V W h))
  left_triangle := by
    refine Eq.trans ?_ (eqToHom_trans (Arrow.ext (List.nil_append _))
      (Arrow.ext (List.append_nil _).symm)).symm
    refine hom_ext fun s a b => ?_
    simp only [bicategoricalComp, BicategoricalCoherence.iso, Bicategory.Strict.associator_eqToIso,
      Iso.trans_hom, eqToIso.hom, Iso.refl_hom, whiskerRightIso_hom, Bicategory.id_whiskerRight,
      Category.comp_id]
    refine (toFun_leftZigzag V W h (Arrow.ext (List.append_assoc _ _ _)) s a b).trans ?_
    exact (toFun_eqToHom (x := x) (y := y) (V := compArrow (idArrow x) V)
      (W := compArrow V (idArrow y))
      (Arrow.ext ((List.nil_append _).trans (List.append_nil _).symm)) s a b).symm
  right_triangle := by
    refine Eq.trans ?_ (eqToHom_trans (Arrow.ext (List.append_nil _))
      (Arrow.ext (List.nil_append _).symm)).symm
    refine hom_ext fun s a b => ?_
    simp only [bicategoricalComp, BicategoricalCoherence.iso, Bicategory.Strict.associator_eqToIso,
      Iso.trans_hom, Iso.symm_hom, eqToIso.inv, Iso.refl_hom, whiskerRightIso_hom,
      Bicategory.id_whiskerRight, Category.id_comp]
    refine (toFun_rightZigzag V W h (Arrow.ext (List.append_assoc _ _ _).symm) s a b).trans ?_
    have key := (toFun_eqToHom (k := k) (x := y) (y := x) (V := compArrow W (idArrow x))
      (W := compArrow (idArrow y) W)
      (Arrow.ext ((List.append_nil _).trans (List.nil_append _).symm)) s a b).symm
    refine Eq.trans ?_ key
    simp [compArrow, idArrow]

end

theorem hasAdjoints (V : x ⟶ y) : HasAdjoints V :=
  ⟨⟨revArrow V, ⟨adjunction V (revArrow V) rfl⟩⟩,
    revArrow V, ⟨adjunction (revArrow V) V (revWord_revWord V.word).symm⟩⟩

end ShortProofs.HigherFusion.TwoVertex
