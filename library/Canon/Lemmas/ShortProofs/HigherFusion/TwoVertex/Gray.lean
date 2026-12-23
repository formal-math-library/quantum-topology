import Canon.Lemmas.ShortProofs.HigherFusion.TwoVertex.Interchange

/-!
# The two-vertex linear Gray category

The 2-categories of words, glued tensor products and the exchange of the two factors form a
linear Gray category on two objects.

## Main definitions

* `ShortProofs.HigherFusion.TwoVertex.gray`: the linear Gray category.
-/

universe u v

open CategoryTheory Bicategory HigherFusion

namespace ShortProofs.HigherFusion.TwoVertex

variable {k : Type u} [Field k] {h i j l m : Fin 2}

/-- Functors to 1-morphisms with the same words and entries agree. -/
theorem heq_functor {A : Type v} [Category.{u} A] {x y x' y' : Obj k i j} (hx : x = x')
    (hy : y = y') {F : A ⥤ Arrow x y} {G : A ⥤ Arrow x' y'}
    (hobj : ∀ P, (F.obj P).word = (G.obj P).word)
    (hmap : ∀ {P Q : A} (f : P ⟶ Q) (s : State) (a b : List ℕ),
      Mat.toFun (F.map f) s a b = Mat.toFun (G.map f) s a b) : HEq F G := by
  subst hx; subst hy
  refine heq_of_eq (CategoryTheory.Functor.ext (fun P => Arrow.ext (hobj P)) fun P Q f => ?_)
  exact hom_ext fun s a b => (hmap f s a b).trans (toFun_conj _ _ _ s a b).symm

/-- 2-morphisms between the same words with the same entries agree. -/
theorem heq_mat {x y x' y' : Obj k i j} (hx : x = x') (hy : y = y') {V W : Arrow x y}
    {V' W' : Arrow x' y'} (hV : V.word = V'.word) (hW : W.word = W'.word) {f : V ⟶ W}
    {g : V' ⟶ W'} (h : ∀ s a b, Mat.toFun f s a b = Mat.toFun g s a b) : HEq f g := by
  subst hx; subst hy
  obtain rfl := Arrow.ext hV
  obtain rfl := Arrow.ext hW
  exact heq_of_eq (hom_ext h)

/-- The entries of a 2-morphism at flipped lines. -/
theorem toFun_flipBy {x y : Obj k i j} {V W : Arrow x y} (θ : V ⟶ W) (c : ZMod 2) {s : State}
    {a b : List ℕ} (ha : a ∈ basis V.word s) (hb : b ∈ basis W.word s) :
    Mat.toFun θ (shift c s) (flipBy c V.word a) (flipBy c W.word b) =
      unitSign k (c * (sign V.word a + sign W.word b)) * Mat.toFun θ s a b := by
  rcases eq_zero_or_one c with rfl | rfl
  · simp [flipBy, unitSign_zero]
  · simp only [flipBy, one_ne_zero, if_false, one_mul]
    by_cases h : Compatible V.word W.word x.bits s a b
    · exact θ.equivariant s a b h
    · rw [Mat.eq_zero θ h, Mat.eq_zero θ, mul_zero]
      intro hn
      apply h
      have h' := Mat.compatible_flip hn
      rwa [shift_shift, CharTwo.add_self_eq_zero, shift_zero, flip_flip ha, flip_flip hb] at h'

/-- Matrices of equalities around a composite change nothing. -/
theorem toFun_chain {x y : Obj k i j} {V₀ V₁ V W W' U U₁ U₂ : Arrow x y} (e₁ : V₀ = V₁)
    (e₂ : V₁ = V) (A : V ⟶ W) (e : W = W') (B : W' ⟶ U) (e₃ : U = U₁) (e₄ : U₁ = U₂) :
    Mat.toFun (eqToHom e₁ ≫ eqToHom e₂ ≫ A ≫ eqToHom e ≫ B ≫ eqToHom e₃ ≫ eqToHom e₄) =
      Mat.toFun (A ≫ eqToHom e ≫ B) := by
  subst e₁; subst e₂; subst e; subst e₃; subst e₄
  simp

section

variable {a a' : Obj k i j} {b b' : Obj k j l}

/-- The entries of the interchange. -/
theorem toFun_interchange' (V : Arrow a a') (W : Arrow b b') (s : State) (p q : List ℕ) :
    Mat.toFun (interchange V W).hom s p q =
      if s ∈ states (tensorObj a b).bits ∧
        p ∈ basis (compArrow (rightArrow b V) (leftArrow a' W)).word s ∧
        flipBy (flux V.word (p.take V.word.length)) W.word (p.drop V.word.length) ++
          p.take V.word.length = q then
        unitSign k (flux V.word (p.take V.word.length) * sign W.word (p.drop V.word.length) +
          parity V.word (p.take V.word.length) * parity W.word (p.drop V.word.length))
      else 0 :=
  rfl

/-- The interchange is natural in the first factor. -/
theorem interchange_naturality_left {V V' : Arrow a a'} (η : V ⟶ V') (W : Arrow b b') :
    whiskerRightMat (rightMat b η) (leftArrow a' W) ≫ (interchange V' W).hom =
      (interchange V W).hom ≫ whiskerLeftMat (leftArrow a W) (rightMat b' η) := by
  refine hom_ext' fun s p q hpq => ?_
  obtain ⟨hs, hp, hq, -⟩ := hpq
  obtain ⟨c, d, rfl, hl, hc, hd⟩ := exists_split hp
  obtain ⟨e, c₂, rfl, hle, he, hc₂⟩ := exists_split hq
  have hl' : c.length = V.word.length := hl.trans (by simp [rightArrow])
  have hle' : e.length = W.word.length := hle.trans (by simp [leftArrow])
  have hl₂ : c₂.length = V'.word.length := (length_of_mem hc₂).trans (by simp [rightArrow])
  obtain ⟨-, hdrop, -⟩ := first_facts V (b := b) hs hc
  obtain ⟨he', hu, -⟩ := second_facts W (a := a) hs he
  have hd' : d ∈ basis W.word (shift (flux V.word c) (s.drop (a.bits - j.val))) := by
    rw [leftArrow, basis_padLeft] at hd
    · rwa [hdrop] at hd
    · rw [mem_states.1 (endState_mem_states (rightArrow b V) hs hc), bits_tensorObj_left]; omega
  have h₁ := flipBy_mem (flux V.word c) hd'
  refine ((interchangeEquiv V' W).comp_hom _ s _ _ hs hq).trans
    (Eq.trans ?_ ((interchangeEquiv V W).hom_comp _ s _ _ hs hp).symm)
  simp only [interchangeEquiv, List.take_left' hle', List.drop_left' hle', List.take_left' hl',
    List.drop_left' hl', List.take_left' hl₂, List.drop_left' hl₂]
  rw [toFun_whiskerRight (rightMat b η) _ _ hl hd (hl₂.trans (by simp [rightArrow])),
    toFun_whiskerLeft (leftArrow a W) (rightMat b' η) _ _ hs
      (by rw [leftArrow, basis_padLeft _ (by rw [mem_states.1 hs, bits_tensorObj_left]; omega)]
          simpa [CharTwo.add_self_eq_zero] using h₁)
      hle]
  by_cases hη : Mat.toFun η (s.take a.bits) c c₂ = 0
  · have h₂ : Mat.toFun (rightMat b η) s c c₂ = 0 := by simp [rightMat, hs, hη]
    rw [h₂, ite_self, zero_mul]
    split_ifs with hh
    · subst hh
      simp [rightMat, hu, hη]
    · simp
  · obtain ⟨-, hc', hc₂', -, hf, hpar⟩ := η.supp _ _ _ hη
    rw [← hf, ← hpar]
    have hiff : d = flipBy (flux V.word c) W.word e ↔ flipBy (flux V.word c) W.word d = e := by
      constructor
      · rintro rfl; rw [flipBy_flipBy _ _ he', CharTwo.add_self_eq_zero]; simp [flipBy]
      · rintro rfl; rw [flipBy_flipBy _ _ hd', CharTwo.add_self_eq_zero]; simp [flipBy]
    by_cases hde : flipBy (flux V.word c) W.word d = e
    · subst hde
      rw [if_pos (hiff.2 rfl), if_pos rfl, ← hiff.2 rfl]
      simp [rightMat, hs, hu, endState_mem_states (leftArrow a W) hs he, mul_comm]
    · rw [if_neg (mt hiff.1 hde), if_neg hde, zero_mul, mul_zero]

/-- The interchange is natural in the second factor. -/
theorem interchange_naturality_right (V : Arrow a a') {W W' : Arrow b b'} (θ : W ⟶ W') :
    whiskerLeftMat (rightArrow b V) (leftMat a' θ) ≫ (interchange V W').hom =
      (interchange V W).hom ≫ whiskerRightMat (leftMat a θ) (rightArrow b' V) := by
  refine hom_ext' fun s p q hpq => ?_
  obtain ⟨hs, hp, hq, -⟩ := hpq
  obtain ⟨c, d, rfl, hl, hc, hd⟩ := exists_split hp
  obtain ⟨e, c₂, rfl, hle, he, hc₂⟩ := exists_split hq
  have hl' : c.length = V.word.length := hl.trans (by simp [rightArrow])
  have hle' : e.length = W'.word.length := hle.trans (by simp [leftArrow])
  have hl₂ : c₂.length = V.word.length := (length_of_mem hc₂).trans (by simp [rightArrow])
  obtain ⟨-, hdrop, -⟩ := first_facts V (b := b) hs hc
  obtain ⟨he', -, -⟩ := second_facts W' (a := a) hs he
  have hd' : d ∈ basis W.word (shift (flux V.word c) (s.drop (a.bits - j.val))) := by
    rw [leftArrow, basis_padLeft] at hd
    · rwa [hdrop] at hd
    · rw [mem_states.1 (endState_mem_states (rightArrow b V) hs hc), bits_tensorObj_left]; omega
  refine ((interchangeEquiv V W').comp_hom _ s _ _ hs hq).trans
    (Eq.trans ?_ ((interchangeEquiv V W).hom_comp _ s _ _ hs hp).symm)
  simp only [interchangeEquiv, List.take_left' hle', List.drop_left' hle', List.take_left' hl',
    List.drop_left' hl', List.take_left' hl₂, List.drop_left' hl₂]
  obtain ⟨hfd, hcu, -⟩ := exchange_facts V W (b' := b') hs hc hd'
  rw [toFun_whiskerLeft (rightArrow b V) (leftMat a' θ) _ _ hs hc
      (hl₂.trans (by simp [rightArrow])),
    toFun_whiskerRight (leftMat a θ) (rightArrow b' V) _ (length_of_mem hfd) hcu hle]
  by_cases hcc : c = c₂
  · subst hcc
    rw [if_pos rfl, if_pos rfl]
    have hes := endState_mem_states (rightArrow b V) hs hc
    simp only [leftMat, hs, hes, if_true, hdrop]
    have he'' := flipBy_mem (flux V.word c) he'
    have key := toFun_flipBy θ (flux V.word c) hd' he''
    rw [shift_shift, CharTwo.add_self_eq_zero, shift_zero, flipBy_flipBy _ _ he',
      CharTwo.add_self_eq_zero, show flipBy 0 W'.word e = e from if_pos rfl,
      sign_flipBy _ he'] at key
    rw [key]
    by_cases h0 : Mat.toFun θ (shift (flux V.word c) (s.drop (a.bits - j.val))) d
        (flipBy (flux V.word c) W'.word e) = 0
    · simp [h0]
    · have hpar := (θ.supp _ _ _ h0).2.2.2.2.2
      rw [parity_flipBy _ he'] at hpar ⊢
      rw [sign_flipBy _ he', hpar, ← mul_assoc, ← unitSign_add,
        show flux V.word c * sign W.word d + parity V.word c * parity W'.word e +
          flux V.word c * (sign W.word d + sign W'.word e) =
          flux V.word c * sign W'.word e + parity V.word c * parity W'.word e +
            (flux V.word c * sign W.word d + flux V.word c * sign W.word d) by ring,
        CharTwo.add_self_eq_zero, add_zero, mul_comm]
  · rw [if_neg hcc, if_neg hcc, zero_mul, mul_zero]

variable {a'' : Obj k i j} {b'' : Obj k j l}

/-- The interchange and composition in the first factor, entrywise. -/
theorem interchange_comp_first (V : Arrow a a') (V' : Arrow a' a'') (W : Arrow b b') :
    Mat.toFun (interchange (compArrow V V') W).hom =
      Mat.toFun (whiskerLeftMat (rightArrow b V) (interchange V' W).hom ≫
        eqToHom (Arrow.ext (by simp [compArrow, List.append_assoc])) ≫
        whiskerRightMat (interchange V W).hom (rightArrow b' V')) := by
  funext s p q
  by_cases hpq : Compatible (compArrow (rightArrow b (compArrow V V')) (leftArrow a'' W)).word
      (compArrow (leftArrow a W) (rightArrow b' (compArrow V V'))).word (tensorObj a b).bits s p q
  swap
  · rw [Mat.eq_zero _ hpq, Mat.eq_zero]
    intro hn
    exact hpq (by simpa [compArrow, rightArrow, List.map_append, List.append_assoc] using hn)
  obtain ⟨hs, hp, hq, -⟩ := hpq
  rw [toFun_comp, toFun_eqToHom_comp]
  have hp' : p ∈ basis ((rightArrow b V).word ++ (rightArrow b V').word ++ (leftArrow a'' W).word)
      s := by simpa [compArrow, rightArrow] using hp
  have hq' : q ∈ basis ((leftArrow a W).word ++ (rightArrow b' V).word ++ (rightArrow b' V').word)
      s := by simpa [compArrow, rightArrow] using hq
  obtain ⟨c, c', d, rfl, hl₁, hl₂, hc, hc', hcc, hd⟩ := exists_split₃ hp'
  obtain ⟨e, e₂, e₃, rfl, hle, hle₂, -⟩ := exists_split₃ hq'
  have hlc : c.length = V.word.length := hl₁.trans (by simp [rightArrow])
  have hlc' : c'.length = V'.word.length := hl₂.trans (by simp [rightArrow])
  have hlcc : (c ++ c').length = (compArrow V V').word.length := by simp [compArrow, hlc, hlc']
  have hs₁ := endState_mem_states (rightArrow b V) hs hc
  obtain ⟨-, hdrop, -⟩ := first_facts V (b := b) hs hc
  obtain ⟨hc'', hdrop', -⟩ := first_facts V' (b := b) hs₁ hc'
  have hd' : d ∈ basis W.word (shift (flux V'.word c')
      (shift (flux V.word c) (s.drop (a.bits - j.val)))) := by
    rw [leftArrow, basis_padLeft] at hd
    · rwa [hdrop', hdrop] at hd
    · rw [mem_states.1 (endState_mem_states (rightArrow b V') hs₁ hc'), bits_tensorObj_left]; omega
  have hd₁ : flipBy (flux V'.word c') W.word d ∈
      basis W.word (shift (flux V.word c) (s.drop (a.bits - j.val))) := by
    simpa [add_assoc, CharTwo.add_self_eq_zero] using flipBy_mem (flux V'.word c') hd'
  have hcd : c' ++ d ∈ basis (compArrow (rightArrow b V') (leftArrow a'' W)).word
      (endState (rightArrow b V).word s c) := (append_mem_basis hl₂).2 ⟨hc', hd⟩
  obtain ⟨hm₁, hm₂, -⟩ := exchange_facts V' W (b' := b') hs₁ hc' (by rwa [hdrop])
  have hm₂' : flipBy (flux V'.word c') W.word d ++ c' ∈
      basis (compArrow (leftArrow a' W) (rightArrow b' V')).word
        (endState (rightArrow b V).word s c) :=
    (append_mem_basis (length_of_mem hm₁)).2 ⟨hm₁, hm₂⟩
  have hm : c ++ (flipBy (flux V'.word c') W.word d ++ c') ∈
      basis (compArrow (rightArrow b V) (compArrow (leftArrow a' W) (rightArrow b' V'))).word s :=
    (append_mem_basis hl₁).2 ⟨hc, hm₂'⟩
  have hin : c ++ flipBy (flux V'.word c') W.word d ∈
      basis (compArrow (rightArrow b V) (leftArrow a' W)).word s :=
    (append_mem_basis hl₁).2 ⟨hc, hm₁⟩
  rw [toFun_interchange (compArrow V V') W hs _ hp hlcc,
    show flux (compArrow V V').word (c ++ c') = flux V.word c + flux V'.word c' from
      total_append _ _ _ hlc,
    show parity (compArrow V V').word (c ++ c') = parity V.word c + parity V'.word c' from
      total_append _ _ _ hlc,
    Finset.sum_eq_single (c ++ (flipBy (flux V'.word c') W.word d ++ c'))]
  · rw [List.append_assoc c c' d, toFun_whiskerLeft (rightArrow b V) _ _ _ hs hc hl₁, if_pos rfl,
      toFun_interchange V' W hs₁ _ hcd hlc', if_pos rfl,
      ← List.append_assoc c (flipBy (flux V'.word c') W.word d) c',
      toFun_whiskerRight _ (rightArrow b' V') _
        (by simp [compArrow, rightArrow, leftArrow, hlc, length_flipBy _ hd'])
        ?_ (by simp [compArrow, hle, hle₂])]
    · rw [toFun_interchange V W hs _ hin hlc, flipBy_flipBy _ _ hd', sign_flipBy _ hd',
        parity_flipBy _ hd']
      by_cases h₃ : c' = e₃
      · subst h₃
        rw [if_pos rfl, ← List.append_assoc]
        simp only [List.append_left_inj]
        rw [mul_ite, mul_zero, ← unitSign_add]
        congr 2
        ring
      · rw [if_neg h₃, mul_zero, if_neg]
        intro hh
        rw [← List.append_assoc] at hh
        exact h₃ (List.append_inj_right hh (by simp [hle, hle₂, hlc, length_flipBy _ hd',
          leftArrow, rightArrow]))
    · simp only [compArrow]
      rw [endState_append _ _ _ hl₁]
      exact hm₂
  · intro x hx hne
    obtain ⟨x₁, x₂, rfl, hlx, -, -⟩ := exists_split hx
    rw [List.append_assoc c c' d, toFun_whiskerLeft (rightArrow b V) _ _ _ hs hc hlx]
    by_cases h₁ : c = x₁
    · subst h₁
      rw [if_pos rfl, toFun_interchange V' W hs₁ _ hcd hlc', if_neg, zero_mul]
      exact fun h => hne (by rw [h])
    · rw [if_neg h₁, zero_mul]
  · exact fun hn => absurd hm hn

/-- The interchange and composition in the second factor, entrywise. -/
theorem interchange_comp_second (V : Arrow a a') (W : Arrow b b') (W' : Arrow b' b'') :
    Mat.toFun (interchange V (compArrow W W')).hom =
      Mat.toFun (whiskerRightMat (interchange V W).hom (leftArrow a' W') ≫
        eqToHom (Arrow.ext (by simp [compArrow, List.append_assoc])) ≫
        whiskerLeftMat (leftArrow a W) (interchange V W').hom) := by
  funext s p q
  by_cases hpq : Compatible (compArrow (rightArrow b V) (leftArrow a' (compArrow W W'))).word
      (compArrow (leftArrow a (compArrow W W')) (rightArrow b'' V)).word (tensorObj a b).bits s p q
  swap
  · rw [Mat.eq_zero _ hpq, Mat.eq_zero]
    intro hn
    exact hpq (by simpa [compArrow, leftArrow, List.map_append, List.append_assoc] using hn)
  obtain ⟨hs, hp, hq, -⟩ := hpq
  rw [toFun_comp, toFun_eqToHom_comp]
  have hp' : p ∈ basis ((rightArrow b V).word ++ (leftArrow a' W).word ++ (leftArrow a' W').word)
      s := by simpa [compArrow, leftArrow] using hp
  have hq' : q ∈ basis ((leftArrow a W).word ++ (leftArrow a W').word ++ (rightArrow b'' V).word)
      s := by simpa [compArrow, leftArrow] using hq
  obtain ⟨c, d, d', rfl, hl₁, hl₂, hc, hd, hcd, hd'⟩ := exists_split₃ hp'
  obtain ⟨e, e', e₃, rfl, hle, hle', -⟩ := exists_split₃ hq'
  have hlc : c.length = V.word.length := hl₁.trans (by simp [rightArrow])
  have hld : d.length = W.word.length := hl₂.trans (by simp [leftArrow])
  have hs₁ := endState_mem_states (rightArrow b V) hs hc
  obtain ⟨-, hdrop, -⟩ := first_facts V (b := b) hs hc
  have hdW : d ∈ basis W.word (shift (flux V.word c) (s.drop (a.bits - j.val))) := by
    rw [leftArrow, basis_padLeft] at hd
    · rwa [hdrop] at hd
    · rw [mem_states.1 hs₁, bits_tensorObj_left]; omega
  obtain ⟨hm₁, hm₂, hm₃⟩ := exchange_facts V W (b' := b') hs hc hdW
  set g := flipBy (flux V.word c) W.word d with hg
  have hlg : g.length = W.word.length := length_flipBy _ hdW
  have hus := endState_mem_states (leftArrow a W) hs hm₁
  have hd'' : d' ∈ basis (leftArrow a' W').word
      (endState (rightArrow b' V).word (endState (leftArrow a W).word s g) c) := by rwa [hm₃]
  have hdW' : d' ∈ basis W'.word
      (shift (flux V.word c) ((endState (leftArrow a W).word s g).drop (a.bits - j.val))) := by
    obtain ⟨-, hdrop', -⟩ := first_facts V (b := b') hus hm₂
    rw [leftArrow, basis_padLeft] at hd''
    · rwa [← hdrop']
    · rw [mem_states.1 (endState_mem_states (rightArrow b' V) hus hm₂), bits_tensorObj_left]; omega
  have hrest : c ++ d' ∈ basis (compArrow (rightArrow b' V) (leftArrow a' W')).word
      (endState (leftArrow a W).word s g) :=
    (append_mem_basis (length_of_mem hm₂)).2 ⟨hm₂, hd''⟩
  have hm : g ++ c ++ d' ∈
      basis (compArrow (compArrow (leftArrow a W) (rightArrow b' V)) (leftArrow a' W')).word s := by
    refine (append_mem_basis (v := (compArrow (leftArrow a W) (rightArrow b' V)).word)
      (by simp [compArrow, leftArrow, rightArrow, hlg, hlc])).2 ⟨?_, ?_⟩
    · exact (append_mem_basis (length_of_mem hm₁)).2 ⟨hm₁, hm₂⟩
    · simp only [compArrow]
      rw [endState_append _ _ _ (length_of_mem hm₁)]
      exact hd''
  have hin : c ++ d ∈ basis (compArrow (rightArrow b V) (leftArrow a' W)).word s := hcd
  have hpm : c ++ d ++ d' ∈
      basis (compArrow (rightArrow b V) (leftArrow a' (compArrow W W'))).word s := hp
  have hd₂ : d' ∈ basis (leftArrow a' W').word
      (endState (compArrow (rightArrow b V) (leftArrow a' W)).word s (c ++ d)) := by
    simp only [compArrow]; rw [endState_append _ _ _ hl₁]; exact hd'
  have hsum : ∀ x, Mat.toFun (whiskerRightMat (interchange V W).hom (leftArrow a' W')) s
      (c ++ d ++ d') x = if x = g ++ c ++ d' then
        unitSign k (flux V.word c * sign W.word d + parity V.word c * parity W.word d) else 0 := by
    intro x
    by_cases hx : x ∈ basis
        (compArrow (compArrow (leftArrow a W) (rightArrow b' V)) (leftArrow a' W')).word s
    · obtain ⟨x₁, x₂, rfl, hlx, -, -⟩ := exists_split hx
      rw [toFun_whiskerRight _ (leftArrow a' W') _ (by simp [compArrow, hl₁, hl₂]) hd₂ hlx,
        toFun_interchange V W hs _ hin hlc, ← ite_and]
      refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨rfl, rfl⟩; rfl
      · intro hh
        obtain ⟨e₁, e₂⟩ := List.append_inj hh (hlx.trans
          (by simp [compArrow, leftArrow, rightArrow, hlg, hlc]))
        exact ⟨e₂.symm, e₁.symm⟩
    · rw [if_neg (fun hxe : x = g ++ c ++ d' => hx (hxe ▸ hm)), Mat.eq_zero]
      exact fun hn => hx hn.2.2.1
  rw [List.append_assoc c d d', toFun_interchange V (compArrow W W') hs _
      (by rw [← List.append_assoc]; exact hp) hlc, ← List.append_assoc c d d',
    show flipBy (flux V.word c) (compArrow W W').word (d ++ d') =
      g ++ flipBy (flux V.word c) W'.word d' from flipBy_append _ _ hld,
    show sign (compArrow W W').word (d ++ d') = sign W.word d + sign W'.word d' from
      total_append _ _ _ hld,
    show parity (compArrow W W').word (d ++ d') = parity W.word d + parity W'.word d' from
      total_append _ _ _ hld,
    Finset.sum_eq_single (g ++ c ++ d')]
  · rw [hsum, if_pos rfl, List.append_assoc g c d', List.append_assoc e e' e₃,
      toFun_whiskerLeft (leftArrow a W) _ _ _ hs hm₁ hle,
      toFun_interchange V W' hus _ hrest hlc]
    by_cases h₁ : g = e
    · subst h₁
      rw [if_pos rfl, List.append_assoc g]
      simp only [List.append_right_inj]
      rw [mul_ite, mul_zero, ← unitSign_add]
      congr 2
      ring
    · rw [if_neg h₁, mul_zero, if_neg]
      intro hh
      rw [List.append_assoc] at hh
      exact h₁ (List.append_inj_left hh (hlg.trans (hle.trans (by simp [leftArrow])).symm))
  · intro x _ hne
    rw [hsum, if_neg hne, zero_mul]
  · exact fun hn => absurd hm hn

end

omit [Field k] in
theorem padded_left (a : Obj k i j) (b : Obj k j l) :
    (a.bits - j.val) + (b.bits - l.val) = (tensorObj a b).bits - l.val := by
  have := a.right_le; have := b.left_le; have := b.right_le; simp only [tensorObj]; omega

omit [Field k] in
theorem padded_right (a : Obj k i j) (b : Obj k j l) :
    (a.bits - i.val) + (b.bits - j.val) = (tensorObj a b).bits - i.val := by
  have := a.right_le; have := b.left_le; have := a.left_le; simp only [tensorObj]; omega

theorem left_unit_map (x y : Obj k i j) :
    HEq (leftMap (unitObj k i) x y) (𝟭 (x ⟶ y)) := by
  refine heq_functor (unit_tensorObj x) (unit_tensorObj y) (fun V => ?_) fun {V W} f s a b => ?_
  · simp [leftMap, leftArrow, unitObj, padLeft_zero]
  · change (if s ∈ _ then _ else _) = Mat.toFun f s a b
    rw [unit_tensorObj]
    by_cases hs : s ∈ states x.bits
    · simp [hs, unitObj]
    · rw [if_neg hs, Mat.eq_zero f fun h => hs h.1]

theorem right_unit_map (x y : Obj k i j) :
    HEq (rightMap (unitObj k j) x y) (𝟭 (x ⟶ y)) := by
  refine heq_functor (tensorObj_unit x) (tensorObj_unit y) (fun V => ?_) fun {V W} f s a b => ?_
  · simp [rightMap, rightArrow, unitObj, padRight_zero]
  · change (if s ∈ _ then _ else _) = Mat.toFun f s a b
    rw [tensorObj_unit]
    by_cases hs : s ∈ states x.bits
    · rw [if_pos hs, List.take_of_length_le (mem_states.1 hs).le]
    · rw [if_neg hs, Mat.eq_zero f fun h => hs h.1]

theorem left_tensor_map (a : Obj k i j) (b : Obj k j l) (x y : Obj k l m) :
    HEq (leftMap b x y ⋙ leftMap a (tensorObj b x) (tensorObj b y))
      (leftMap (tensorObj a b) x y) := by
  refine heq_functor (tensorObj_assoc a b x).symm (tensorObj_assoc a b y).symm (fun V => ?_)
    fun {V W} f s c d => ?_
  · simp [leftMap, leftArrow, padLeft_padLeft, padded_left, List.map_map]
  · change (if s ∈ _ then (if _ then _ else _) else _) = if _ then _ else _
    rw [tensorObj_assoc, List.drop_drop, padded_left]
    by_cases hs : s ∈ states (tensorObj a (tensorObj b x)).bits
    · rw [if_pos hs, if_pos hs, if_pos (mem_states_shrink_left a hs)]
    · rw [if_neg hs, if_neg hs]

theorem right_tensor_map (a : Obj k j l) (b : Obj k l m) (x y : Obj k i j) :
    HEq (rightMap a x y ⋙ rightMap b (tensorObj x a) (tensorObj y a))
      (rightMap (tensorObj a b) x y) := by
  refine heq_functor (tensorObj_assoc x a b) (tensorObj_assoc y a b) (fun V => ?_)
    fun {V W} f s c d => ?_
  · simp [rightMap, rightArrow, padRight_padRight, padded_right, List.map_map]
  · change (if s ∈ _ then (if _ then _ else _) else _) = if _ then _ else _
    rw [← tensorObj_assoc]
    by_cases hs : s ∈ states (tensorObj (tensorObj x a) b).bits
    · rw [if_pos hs, if_pos hs, if_pos (mem_states_shrink_right b hs), List.take_take,
        Nat.min_eq_left (by rw [bits_tensorObj_right]; omega)]
    · rw [if_neg hs, if_neg hs]

theorem left_right_map (a : Obj k i j) (b : Obj k l m) (x y : Obj k j l) :
    HEq (rightMap b x y ⋙ leftMap a (tensorObj x b) (tensorObj y b))
      (leftMap a x y ⋙ rightMap b (tensorObj a x) (tensorObj a y)) := by
  refine heq_functor (tensorObj_assoc a x b).symm (tensorObj_assoc a y b).symm (fun V => ?_)
    fun {V W} f s c d => ?_
  · simp [rightMap, rightArrow, leftMap, leftArrow, padLeft_padRight, List.map_map]
  · change (if s ∈ _ then (if _ then _ else _) else _) = if _ then (if _ then _ else _) else _
    rw [tensorObj_assoc]
    by_cases hs : s ∈ states (tensorObj a (tensorObj x b)).bits
    · rw [if_pos hs, if_pos hs, if_pos (mem_states_shrink_left a hs),
        if_pos (mem_states_shrink_right b (tensorObj_assoc a x b ▸ hs)), List.drop_take,
        show (tensorObj a x).bits - (a.bits - j.val) = x.bits by
          rw [bits_tensorObj_left]; omega]
    · rw [if_neg hs, if_neg hs]

/-- Tensoring an interchange on the left. -/
theorem left_interchange_heq (c : Obj k h i) {a a' : Obj k i j} {b b' : Obj k j l}
    (V : Arrow a a') (W : Arrow b b') :
    HEq (leftMat c (interchange V W).hom) (interchange (leftArrow c V) W).hom := by
  refine heq_mat (tensorObj_assoc c a b).symm (tensorObj_assoc c a' b').symm ?_ ?_ fun s p q => ?_
  · simp [compArrow, leftArrow, rightArrow, List.map_map, padLeft_padRight, padLeft_padLeft,
      padded_left]
  · simp [compArrow, leftArrow, rightArrow, List.map_map, padLeft_padRight, padLeft_padLeft,
      padded_left]
  · change (if s ∈ _ then Mat.toFun (interchange V W).hom (s.drop _) p q else 0) = _
    rw [toFun_interchange', toFun_interchange', congrArg Obj.bits (tensorObj_assoc c a b)]
    by_cases hs : s ∈ states (tensorObj c (tensorObj a b)).bits
    · have hle : c.bits - i.val ≤ s.length := by
        rw [mem_states.1 hs, bits_tensorObj_left]; omega
      have hb : basis (compArrow (rightArrow b (leftArrow c V))
          (leftArrow (tensorObj c a') W)).word s =
          basis (compArrow (rightArrow b V) (leftArrow a' W)).word (s.drop (c.bits - i.val)) := by
        rw [← basis_padLeft _ hle]
        simp [compArrow, leftArrow, rightArrow, List.map_map, padLeft_padRight, padLeft_padLeft,
          padded_left]
      rw [if_pos hs, hb]
      simp [hs, mem_states_shrink_left c hs, leftArrow, flux, parity]
    · simp [hs]

/-- Tensoring an interchange on the right. -/
theorem right_interchange_heq (c : Obj k l m) {a a' : Obj k i j} {b b' : Obj k j l}
    (V : Arrow a a') (W : Arrow b b') :
    HEq (rightMat c (interchange V W).hom) (interchange V (rightArrow c W)).hom := by
  refine heq_mat (tensorObj_assoc a b c) (tensorObj_assoc a' b' c) ?_ ?_ fun s p q => ?_
  · simp [compArrow, leftArrow, rightArrow, List.map_map, ← padLeft_padRight, padRight_padRight,
      padded_right]
  · simp [compArrow, leftArrow, rightArrow, List.map_map, ← padLeft_padRight, padRight_padRight,
      padded_right]
  · change (if s ∈ _ then Mat.toFun (interchange V W).hom (s.take _) p q else 0) = _
    rw [toFun_interchange', toFun_interchange', ← congrArg Obj.bits (tensorObj_assoc a b c)]
    by_cases hs : s ∈ states (tensorObj (tensorObj a b) c).bits
    · have hb : basis (compArrow (rightArrow (tensorObj b c) V)
          (leftArrow a' (rightArrow c W))).word s =
          basis (compArrow (rightArrow b V) (leftArrow a' W)).word
            (s.take (tensorObj a b).bits) := by
        rw [← basis_padRight _ (compArrow (rightArrow b V) (leftArrow a' W)).typed
          (q := c.bits - l.val) (by rw [mem_states.1 hs, bits_tensorObj_right])]
        simp [compArrow, leftArrow, rightArrow, List.map_map, ← padLeft_padRight,
          padRight_padRight, padded_right]
      rw [if_pos hs, hb]
      simp [hs, mem_states_shrink_right c hs, rightArrow, flux, parity, sign,
        flipBy_pad (padRight (c.bits - l.val)) fun _ => rfl]
    · simp [hs]

/-- An object in the middle of an interchange. -/
theorem middle_interchange_heq (c : Obj k i j) {a a' : Obj k h i} {b b' : Obj k j l}
    (V : Arrow a a') (W : Arrow b b') :
    HEq (interchange (rightArrow c V) W).hom (interchange V (leftArrow c W)).hom := by
  refine heq_mat (tensorObj_assoc a c b) (tensorObj_assoc a' c b') ?_ ?_ fun s p q => ?_
  · simp [compArrow, leftArrow, rightArrow, List.map_map, padLeft_padLeft, padded_left,
      padRight_padRight, padded_right]
  · simp [compArrow, leftArrow, rightArrow, List.map_map, padLeft_padLeft, padded_left,
      padRight_padRight, padded_right]
  · rw [toFun_interchange', toFun_interchange', congrArg Obj.bits (tensorObj_assoc a c b)]
    simp [compArrow, leftArrow, rightArrow, List.map_map, padLeft_padLeft, padded_left,
      padRight_padRight, padded_right, flux, parity, sign,
      flipBy_pad (padLeft (c.bits - j.val)) fun _ => rfl]

variable (k) in
/-- The linear Gray category of the two-vertex model. -/
def gray : LinearGrayCat.{u, u} k (Fin 2) where
  hom i j := twoCat k i j
  unit i := unitObj k i
  tensor a b := tensorObj a b
  tensor_assoc := tensorObj_assoc
  unit_tensor := unit_tensorObj
  tensor_unit := tensorObj_unit
  left a := leftFun a
  right b := rightFun b
  left_unit := left_unit_map
  right_unit := right_unit_map
  left_tensor := left_tensor_map
  right_tensor := right_tensor_map
  left_right := left_right_map
  interchange f g := interchange f g
  interchange_natural_left η g := interchange_naturality_left η g
  interchange_natural_right f _ _ θ := interchange_naturality_right f θ
  interchange_comp_left f f' g :=
    Mat.ext ((interchange_comp_first f f' g).trans (toFun_chain _
      (Arrow.ext (List.append_assoc _ _ _)) _ _ _
      (Arrow.ext (List.append_assoc _ _ _)) _).symm)
  interchange_comp_right f g g' :=
    Mat.ext ((interchange_comp_second f g g').trans (toFun_chain _
      (Arrow.ext (List.append_assoc _ _ _).symm) _ _ _
      (Arrow.ext (List.append_assoc _ _ _).symm) _).symm)
  left_interchange c _ _ _ _ f g := left_interchange_heq c f g
  right_interchange c _ _ _ _ f g := right_interchange_heq c f g
  middle_interchange c _ _ _ _ f g := middle_interchange_heq c f g

end ShortProofs.HigherFusion.TwoVertex
