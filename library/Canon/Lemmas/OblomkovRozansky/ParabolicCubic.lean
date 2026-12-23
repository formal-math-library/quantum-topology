import Canon.Lemmas.OblomkovRozansky.Adjacent
import Canon.Lemmas.OblomkovRozansky.CubicSymmetry
import Canon.Lemmas.OblomkovRozansky.Parabolic

/-!
# The cubic relation on any number of strands

On three strands the images of the paths along `0 1 0` are the images of the fibre product of
three crossings, and the reflection exchanges them with the images of the paths along `1 0 1`. So
the same functions vanish on both. A point of a window on `n` strands is a point of its block and
free coordinates, so a relation between the functions on the images of two words on a block holds
in every window.
-/

namespace OblomkovRozansky

open Matrix

universe u

/-- An entry of `X`, of `c` or of `c⁻¹` for `n` strands. -/
abbrev MatrixEntries (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n)

/-- The values of the entries at three matrices. -/
def entriesAt {n : ℕ} {A : Type*} (X c c' : Matrix (Fin n) (Fin n) A) : MatrixEntries n → A :=
  Sum.elim (fun p => X p.1 p.2) (Sum.elim (fun p => c p.1 p.2) fun p => c' p.1 p.2)

theorem comp_entriesAt {n : ℕ} {A B : Type*} (f : A → B) (X c c' : Matrix (Fin n) (Fin n) A) :
    (fun v => f (entriesAt X c c' v)) = entriesAt (X.map f) (c.map f) (c'.map f) := by
  funext v
  rcases v with p | p | p <;> rfl

section ThreeStrands

variable {A : Type*} [CommRing A] {X g g' c c' : Matrix (Fin 3) (Fin 3) A}

omit [CommRing A] in
theorem reflect_reflect (M : Matrix (Fin 3) (Fin 3) A) : reflect (reflect M) = M := by
  ext i j
  simp [reflect]

theorem isUpperTriangular_iff_three {M : Matrix (Fin 3) (Fin 3) A} :
    M.IsUpperTriangular ↔ M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 := by
  refine ⟨fun h => ⟨h (i := 1) (j := 0) (by decide), h (i := 2) (j := 0) (by decide),
    h (i := 2) (j := 1) (by decide)⟩, fun h i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

theorem isParabolic_zero_iff {M : Matrix (Fin 3) (Fin 3) A} :
    IsParabolic 0 2 M ↔ M 2 0 = 0 ∧ M 2 1 = 0 := by
  refine ⟨fun h => ⟨h (i := 2) (j := 0) (by decide), h (i := 2) (j := 1) (by decide)⟩,
    fun h i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [window]

theorem isParabolic_one_iff {M : Matrix (Fin 3) (Fin 3) A} :
    IsParabolic 1 2 M ↔ M 1 0 = 0 ∧ M 2 0 = 0 := by
  refine ⟨fun h => ⟨h (i := 1) (j := 0) (by decide), h (i := 2) (j := 0) (by decide)⟩,
    fun h i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [window]

theorem IsCrossing.reflect_three {t : ℕ} (h : IsCrossing t X g g') :
    IsCrossing (1 - t) (reflect X) (reflect g') (reflect g) := by
  have hu := isUpperTriangular_iff_three.1 h.upper
  have hru : (reflect X).IsUpperTriangular :=
    isUpperTriangular_iff_three.2 ⟨hu.2.2, hu.2.1, hu.1⟩
  have hl : reflect g' * reflect g = 1 := by rw [← reflect_mul, h.mul_left, reflect_one]
  have hr : reflect g * reflect g' = 1 := by rw [← reflect_mul, h.mul_right, reflect_one]
  have ht : t = 0 ∨ t = 1 := by have := h.le; omega
  have e := fun i j => congrFun (congrFun h.mul_right i) j
  rcases ht with rfl | rfl
  · obtain ⟨g20, g21⟩ := isParabolic_zero_iff.1 h.parabolic
    obtain ⟨k20, k21⟩ := isParabolic_zero_iff.1 h.parabolic'
    refine ⟨by omega, hru, hl, hr, isParabolic_one_iff.2 ⟨k21, k20⟩, ?_⟩
    have hf : (X 0 0 - X 1 1) * g 0 0 + X 0 1 * g 1 0 = 0 := h.eqn
    have e00 := e 0 0
    have e10 := e 1 0
    simp only [mul_apply, Fin.sum_univ_three, g20, mul_zero, add_zero, one_apply_eq,
      one_apply_ne (show (1 : Fin 3) ≠ 0 by decide)] at e00 e10
    show (X 1 1 - X 0 0) * g' 1 1 + X 0 1 * g' 1 0 = 0
    linear_combination -((X 1 1 - X 0 0) * g' 1 1 + X 0 1 * g' 1 0) * e00
      + g' 0 0 * (-g' 1 1 * hf + X 0 1 * e10)
      + g' 0 1 * (g' 1 0 * hf + (X 1 1 - X 0 0) * e10)
  · obtain ⟨g10, g20⟩ := isParabolic_one_iff.1 h.parabolic
    obtain ⟨k10, k20⟩ := isParabolic_one_iff.1 h.parabolic'
    refine ⟨by omega, hru, hl, hr, isParabolic_zero_iff.2 ⟨k20, k10⟩, ?_⟩
    have hf : (X 1 1 - X 2 2) * g 1 1 + X 1 2 * g 2 1 = 0 := h.eqn
    have e11 := e 1 1
    have e21 := e 2 1
    simp only [mul_apply, Fin.sum_univ_three, k10, k20, zero_mul, zero_add, one_apply_eq,
      one_apply_ne (show (2 : Fin 3) ≠ 1 by decide)] at e11 e21
    show (X 2 2 - X 1 1) * g' 2 2 + X 1 2 * g' 2 1 = 0
    linear_combination -((X 2 2 - X 1 1) * g' 2 2 + X 1 2 * g' 2 1) * e11
      + g' 1 1 * (-g' 2 2 * hf + X 1 2 * e21)
      + g' 1 2 * (g' 2 1 * hf + (X 2 2 - X 1 1) * e21)

/-- The reflection takes paths to paths along the reflected word. -/
theorem IsPath.reflect_three {w : List ℕ} (h : IsPath w X c c') :
    IsPath (w.map (1 - ·)) (reflect X) (reflect c') (reflect c) := by
  induction h with
  | @nil X hX =>
    obtain ⟨h10, h20, h21⟩ := isUpperTriangular_iff_three.1 hX
    rw [reflect_one]
    exact .nil (isUpperTriangular_iff_three.2 ⟨h21, h20, h10⟩)
  | @cons i w X g g' c c' hg _ ih =>
    rw [List.map_cons, reflect_mul, reflect_mul]
    refine .cons hg.reflect_three ?_
    rwa [← reflect_mul, ← reflect_mul, ← Matrix.mul_assoc]

/-- The image of a path along `0 1 0` is that of a point of the fibre product of three crossings. -/
theorem IsPath.exists_isTriplePoint (h : IsPath [0, 1, 0] X c c') :
    ∃ a a' b b', IsTriplePoint X a a' b b' ∧ a * b = c ∧ b' * a' = c' := by
  cases h with
  | @cons _ _ _ g₁ g₁' d d' h₁ hrest =>
  cases hrest with
  | @cons _ _ _ g₂ g₂' e e' h₂ hrest' =>
  cases hrest' with
  | @cons _ _ _ g₃ g₃' f f' h₃ hnil =>
  cases hnil
  have h0 : 0 + 2 ≤ 3 := by omega
  obtain ⟨r, r', hrr, hrr', hru, -, hg, hg'⟩ :=
    exists_eq_embedWindow_mul h0 h₁.parabolic h₁.mul_left h₁.mul_right
  set p : Matrix (Fin 3) (Fin 3) A := embedWindow 0 (block h0 g₁)
  set p' : Matrix (Fin 3) (Fin 3) A := embedWindow 0 (block h0 g₁')
  have hb3 : block h0 g₃ * block h0 g₃' = 1 := by
    rw [← block_mul h0 h₃.parabolic h₃.parabolic', h₃.mul_left, block_one]
  set b : Matrix (Fin 3) (Fin 3) A := embedWindow 0 (block h0 g₃)
  set b' : Matrix (Fin 3) (Fin 3) A := embedWindow 0 (block h0 g₃')
  have hbb : b * b' = 1 := embedWindow_mul_eq_one h0 hb3
  have hbb' : b' * b = 1 := mul_eq_one_comm.1 hbb
  have hsb : block h0 (g₃ * b') = 1 := by
    rw [block_mul h0 h₃.parabolic (isParabolic_embedWindow _), block_embedWindow, hb3]
  have hsb' : block h0 (b * g₃') = 1 := by
    rw [block_mul h0 (isParabolic_embedWindow _) h₃.parabolic', block_embedWindow, hb3]
  have hss : g₃ * b' * (b * g₃') = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc b', hbb', Matrix.one_mul, h₃.mul_left]
  have hss' : b * g₃' * (g₃ * b') = 1 := mul_eq_one_comm.1 hss
  have hsu : (g₃ * b').IsUpperTriangular := isUpperTriangular_of_block h0
    (h₃.parabolic.mul (isParabolic_embedWindow _)) (hsb.symm ▸ blockTriangular_one)
  have hp : g₁ * r' = p := by rw [hg, Matrix.mul_assoc, hrr, Matrix.mul_one]
  have hp' : r * g₁' = p' := by rw [hg', ← Matrix.mul_assoc, hrr, Matrix.one_mul]
  have c₁ : IsCrossing 0 X p p' := hp ▸ hp' ▸ h₁.mul_upper hrr' hrr
    (blockTriangular_of_mul_eq_one hru hrr')
  have hY : g₁' * X * g₁ = r' * (p' * X * p) * r := by
    rw [hg, hg']
    simp only [Matrix.mul_assoc, p, p']
  have c₂ : IsCrossing 1 (p' * X * p) (r * g₂ * (g₃ * b')) (b * g₃' * (g₂' * r')) :=
    ((hY ▸ h₂).upper_mul c₁.conj_isUpperTriangular hrr hrr' hru).mul_upper hss hss' hsu
  set a := p * (r * g₂ * (g₃ * b'))
  set a' := b * g₃' * (g₂' * r') * p'
  have haZ : a' * X * a = b * g₃' * (g₂' * (g₁' * X * g₁) * g₂) * (g₃ * b') := by
    rw [hY]
    simp only [a, a', Matrix.mul_assoc]
  have hbl : block h0 (a' * X * a) = block h0 (g₂' * (g₁' * X * g₁) * g₂) := by
    have hZ := isParabolic_of_isUpperTriangular h₂.conj_isUpperTriangular 0 2
    rw [haZ, block_mul h0 (((isParabolic_embedWindow _).mul h₃.parabolic').mul hZ)
      (h₃.parabolic.mul (isParabolic_embedWindow _)),
      block_mul h0 ((isParabolic_embedWindow _).mul h₃.parabolic') hZ, hsb, hsb', Matrix.one_mul,
      Matrix.mul_one]
  obtain ⟨X10, X20, X21⟩ := isUpperTriangular_iff_three.1 h₁.upper
  obtain ⟨q10, q20⟩ := isParabolic_one_iff.1 c₂.parabolic
  have q0 := congrFun (congrFun c₂.mul_right 0) 0
  simp only [mul_apply (M := b * g₃' * (g₂' * r')), Fin.sum_univ_three, q10, q20, mul_zero,
    add_zero, one_apply_eq] at q0
  obtain ⟨a20, af, ag⟩ := twoCrossings_of_adjacent X10 X20 X21 c₁.mul_left c₁.mul_right rfl rfl
    rfl rfl rfl c₂.mul_right q10 q20 (IsUnit.of_mul_eq_one_right _ q0) c₁.eqn c₂.eqn
  refine ⟨a, a', b, b', ⟨X10, X20, X21, ?_, ?_, hbb, hbb', rfl, rfl, rfl, rfl, rfl, a20, af, ag,
    ?_⟩, ?_, ?_⟩
  · show p * (r * g₂ * (g₃ * b')) * (b * g₃' * (g₂' * r') * p') = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (r * g₂ * (g₃ * b')), c₂.mul_left, Matrix.one_mul,
      c₁.mul_left]
  · show b * g₃' * (g₂' * r') * p' * (p * (r * g₂ * (g₃ * b'))) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc p', c₁.mul_right, Matrix.one_mul, c₂.mul_right]
  · have he : crossingEq (block h0 (a' * X * a)) (block h0 b) = 0 := by
      rw [hbl, block_embedWindow]
      exact h₃.eqn
    exact he
  · simp only [a, Matrix.mul_one]
    rw [hg]
    simp only [Matrix.mul_assoc]
    rw [hbb', Matrix.mul_one]
  · simp only [a', Matrix.one_mul]
    rw [hg']
    simp only [← Matrix.mul_assoc]
    rw [hbb', Matrix.one_mul]

/-- A point of the fibre product of three crossings gives a path along `0 1 0`. -/
theorem IsTriplePoint.isPath {a a' b b' : Matrix (Fin 3) (Fin 3) A}
    (h : IsTriplePoint X a a' b b') : IsPath [0, 1, 0] X (a * b) (b' * a') := by
  obtain ⟨p, p', q, q', hp, hp', p20, p21, -, -, -, hq, hq', q10, q20, -, rfl, rfl, hf, hg⟩ :=
    exists_adjacent_lift h.x10 h.x20 h.x21 h.mul_left h.mul_right h.a20 h.first h.second
  have c₁ : IsCrossing 0 X p p' := ⟨by omega, isUpperTriangular_iff_three.2 ⟨h.x10, h.x20, h.x21⟩,
    hp, hp', isParabolic_zero_iff.2 ⟨p20, p21⟩, hf⟩
  have c₂ : IsCrossing 1 (p' * X * p) q q' :=
    ⟨by omega, c₁.conj_isUpperTriangular, hq, hq', isParabolic_one_iff.2 ⟨q10, q20⟩, hg⟩
  have c₃ : IsCrossing 0 (q' * (p' * X * p) * q) b b' := by
    refine ⟨by omega, c₂.conj_isUpperTriangular, h.block_left, h.block_right,
      isParabolic_zero_iff.2 ⟨h.b20, h.b21⟩, ?_⟩
    have ht := h.third
    simp only [Matrix.mul_assoc] at ht ⊢
    exact ht
  have := IsPath.cons c₁ (.cons c₂ (.cons c₃ (.nil c₃.conj_isUpperTriangular)))
  simpa [Matrix.mul_assoc] using this

/-- The paths along `0 1` are the solutions of the equations of the product. -/
theorem isPath_zero_one_iff : IsPath [0, 1] X c c' ↔ X.IsUpperTriangular ∧ c * c' = 1 ∧
    c' * c = 1 ∧ c 2 0 = 0 ∧ (X 0 0 - X 1 1) * c 0 0 + X 0 1 * c 1 0 = 0 ∧
      c' 2 2 * (X 2 2 - X 0 0) + c' 2 1 * X 1 2 + c' 2 0 * X 0 2 = 0 := by
  constructor
  · intro h
    refine ⟨h.upper, h.mul_eq_one.1, h.mul_eq_one.2, ?_⟩
    cases h with
    | @cons _ _ _ g g' d d' h₁ hrest =>
    cases hrest with
    | @cons _ _ _ k k' f f' h₂ hnil =>
    cases hnil
    simp only [Matrix.mul_one, Matrix.one_mul]
    have h0 : 0 + 2 ≤ 3 := by omega
    obtain ⟨r, r', hrr, hrr', hru, -, e, e'⟩ :=
      exists_eq_embedWindow_mul h0 h₁.parabolic h₁.mul_left h₁.mul_right
    set p : Matrix (Fin 3) (Fin 3) A := embedWindow 0 (block h0 g)
    set p' : Matrix (Fin 3) (Fin 3) A := embedWindow 0 (block h0 g')
    have hp : g * r' = p := by rw [e, Matrix.mul_assoc, hrr, Matrix.mul_one]
    have hp' : r * g' = p' := by rw [e', ← Matrix.mul_assoc, hrr, Matrix.one_mul]
    have c₁ : IsCrossing 0 X p p' := hp ▸ hp' ▸ h₁.mul_upper hrr' hrr
      (blockTriangular_of_mul_eq_one hru hrr')
    have hY : g' * X * g = r' * (p' * X * p) * r := by
      rw [e, e']
      simp only [Matrix.mul_assoc, p, p']
    have c₂ : IsCrossing 1 (p' * X * p) (r * k) (k' * r') :=
      (hY ▸ h₂).upper_mul c₁.conj_isUpperTriangular hrr hrr' hru
    obtain ⟨X10, X20, X21⟩ := isUpperTriangular_iff_three.1 h₁.upper
    obtain ⟨q10, q20⟩ := isParabolic_one_iff.1 c₂.parabolic
    have q0 := congrFun (congrFun c₂.mul_right 0) 0
    simp only [mul_apply (M := k' * r'), Fin.sum_univ_three, q10, q20, mul_zero, add_zero,
      one_apply_eq] at q0
    have := twoCrossings_of_adjacent X10 X20 X21 c₁.mul_left c₁.mul_right rfl rfl rfl rfl rfl
      c₂.mul_right q10 q20 (IsUnit.of_mul_eq_one_right _ q0) c₁.eqn c₂.eqn
    rwa [← Matrix.mul_assoc, Matrix.mul_assoc k', ← hp, ← hp', Matrix.mul_assoc g, hrr',
      Matrix.mul_one, ← Matrix.mul_assoc r', hrr', Matrix.one_mul] at this
  · rintro ⟨hX, hc, hc', h20, hf, hg⟩
    obtain ⟨X10, X20, X21⟩ := isUpperTriangular_iff_three.1 hX
    obtain ⟨p, p', q, q', hp, hp', p20, p21, -, -, -, hq, hq', q10, q20, -, rfl, rfl, h₁, h₂⟩ :=
      exists_adjacent_lift X10 X20 X21 hc hc' h20 hf hg
    have c₁ : IsCrossing 0 X p p' :=
      ⟨by omega, hX, hp, hp', isParabolic_zero_iff.2 ⟨p20, p21⟩, h₁⟩
    have c₂ : IsCrossing 1 (p' * X * p) q q' :=
      ⟨by omega, c₁.conj_isUpperTriangular, hq, hq', isParabolic_one_iff.2 ⟨q10, q20⟩, h₂⟩
    simpa using IsPath.cons c₁ (.cons c₂ (.nil c₂.conj_isUpperTriangular))

end ThreeStrands

/-- A function that vanishes on the paths along one side of the cubic relation on three strands
vanishes on those along the other side. -/
theorem aeval_eq_zero_cubic_three {k : Type u} [CommRing k] [IsDomain k] {w w' : List ℕ}
    (hw : w = [0, 1, 0] ∧ w' = [1, 0, 1] ∨ w = [1, 0, 1] ∧ w' = [0, 1, 0])
    (s : MvPolynomial (MatrixEntries 3) k)
    (hs : ∀ (A : Type u) [CommRing A] [Algebra k A] (X c c' : Matrix (Fin 3) (Fin 3) A),
      IsPath w X c c' → MvPolynomial.aeval (entriesAt X c c') s = 0)
    {A : Type u} [CommRing A] [Algebra k A] {X c c' : Matrix (Fin 3) (Fin 3) A}
    (h : IsPath w' X c c') : MvPolynomial.aeval (entriesAt X c c') s = 0 := by
  have main : ∀ (t : MvPolynomial (MatrixEntries 3) k),
      (∀ (A : Type u) [CommRing A] [Algebra k A] (X c c' : Matrix (Fin 3) (Fin 3) A),
        IsPath [0, 1, 0] X c c' → MvPolynomial.aeval (entriesAt X c c') t = 0) →
      ∀ {A : Type u} [CommRing A] [Algebra k A] {X c c' : Matrix (Fin 3) (Fin 3) A},
        IsPath [1, 0, 1] X c c' → MvPolynomial.aeval (entriesAt X c c') t = 0 := by
    intro t ht A _ _ X c c' hp
    obtain ⟨a, a', b, b', hT, e, e'⟩ := IsPath.exists_isTriplePoint hp.reflect_three
    have := evalEntries_reflect_eq_zero t
      (fun B _ _ Y a a' b b' hB => ht B Y _ _ hB.isPath) hT
    rwa [e, e', reflect_reflect, reflect_reflect, reflect_reflect] at this
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact main s hs h
  let σ : MatrixEntries 3 → MatrixEntries 3 := Sum.elim (fun p => .inl (p.2.rev, p.1.rev))
    (Sum.elim (fun p => .inr (.inr (p.2.rev, p.1.rev))) fun p => .inr (.inl (p.2.rev, p.1.rev)))
  have hσ : ∀ {B : Type u} [CommRing B] [Algebra k B] (Y d d' : Matrix (Fin 3) (Fin 3) B),
      MvPolynomial.aeval (entriesAt Y d d') (MvPolynomial.rename σ s) =
        MvPolynomial.aeval (entriesAt (reflect Y) (reflect d') (reflect d)) s := by
    intro B _ _ Y d d'
    rw [MvPolynomial.aeval_rename]
    congr 2
    funext v
    rcases v with p | p | p <;> rfl
  have := main (MvPolynomial.rename σ s)
    (fun B _ _ Y d d' hd => (hσ Y d d').trans (hs B _ _ _ hd.reflect_three)) h.reflect_three
  rwa [hσ, reflect_reflect, reflect_reflect, reflect_reflect] at this

theorem map_replaceWindow {A B : Type*} {n m : ℕ} (i : ℕ) (f : A → B)
    (M : Matrix (Fin n) (Fin n) A) (p : Matrix (Fin m) (Fin m) A) :
    (replaceWindow i M p).map f = replaceWindow i (M.map f) (p.map f) := by
  ext k l
  simp only [map_apply, replaceWindow]
  split_ifs <;> rfl

theorem map_embedWindow {A B : Type*} [CommRing A] [CommRing B] {F : Type*} [FunLike F A B]
    [RingHomClass F A B] {n m : ℕ} (i : ℕ) (f : F) (p : Matrix (Fin m) (Fin m) A) :
    (embedWindow i p : Matrix (Fin n) (Fin n) A).map f = embedWindow i (p.map f) := by
  rw [embedWindow, map_replaceWindow, Matrix.map_one f (map_zero f) (map_one f), embedWindow]

/-- A point of the window is a point of the block and free coordinates, so an inclusion of the
vanishing ideals of the paths along two words on a block holds in every window. -/
theorem aeval_eq_zero_window {k : Type u} [CommRing k] [IsDomain k] {n m i : ℕ} (h : i + m ≤ n)
    {w w' : List ℕ} (hw : w ≠ []) (hw' : ∀ t ∈ w', t + 2 ≤ m)
    (H : ∀ (k' : Type u) [CommRing k'] [IsDomain k'] (s : MvPolynomial (MatrixEntries m) k'),
      (∀ (A : Type u) [CommRing A] [Algebra k' A] (X c c' : Matrix (Fin m) (Fin m) A),
        IsPath w X c c' → MvPolynomial.aeval (entriesAt X c c') s = 0) →
      ∀ {A : Type u} [CommRing A] [Algebra k' A] {X c c' : Matrix (Fin m) (Fin m) A},
        IsPath w' X c c' → MvPolynomial.aeval (entriesAt X c c') s = 0)
    (s : MvPolynomial (MatrixEntries n) k)
    (hs : ∀ (A : Type u) [CommRing A] [Algebra k A] (X c c' : Matrix (Fin n) (Fin n) A),
      IsPath (w.map (i + ·)) X c c' → MvPolynomial.aeval (entriesAt X c c') s = 0)
    {A : Type u} [CommRing A] [Algebra k A] {X c c' : Matrix (Fin n) (Fin n) A}
    (hp : IsPath (w'.map (i + ·)) X c c') : MvPolynomial.aeval (entriesAt X c c') s = 0 := by
  let V := (Fin n × Fin n) ⊕ (Fin n × Fin n)
  -- the free coordinates: an upper triangular matrix and an invertible one with block `1`
  let xP : Matrix (Fin n) (Fin n) (MvPolynomial V k) := fun a b =>
    if a ≤ b then .X (.inl (a, b)) else 0
  let uP : Matrix (Fin n) (Fin n) (MvPolynomial V k) := fun a b =>
    if a ≤ b then .X (.inr (a, b)) else 0
  let rP : Matrix (Fin n) (Fin n) (MvPolynomial V k) := replaceWindow (m := m) i uP 1
  have hxP : xP.IsUpperTriangular := fun a b hab => if_neg (not_le.2 hab)
  have huP : uP.IsUpperTriangular := fun a b hab => if_neg (not_le.2 hab)
  have hev : ∀ {B : Type u} [CommRing B] [Algebra k B] (Y r : Matrix (Fin n) (Fin n) B),
      Y.IsUpperTriangular → r.IsUpperTriangular → block h r = 1 →
      xP.map (MvPolynomial.aeval (R := k) (Sum.elim (fun p => Y p.1 p.2) fun p => r p.1 p.2 :
          V → B)) = Y ∧
        rP.map (MvPolynomial.aeval (R := k) (Sum.elim (fun p => Y p.1 p.2) fun p => r p.1 p.2 :
          V → B)) = r := by
    intro B _ _ Y r hY hr hr1
    have key : ∀ (M : Matrix (Fin n) (Fin n) B), M.IsUpperTriangular → ∀ a b,
        (if a ≤ b then M a b else 0) = M a b := fun M hM a b => by
      split_ifs with hab
      · rfl
      · exact (hM (not_le.1 hab)).symm
    constructor
    · ext a b
      rw [← key Y hY a b, map_apply]
      by_cases hab : a ≤ b <;> simp [xP, hab]
    · rw [map_replaceWindow, Matrix.map_one _ (map_zero _) (map_one _), ← hr1]
      convert replaceWindow_block h r using 2
      ext a b
      rw [← key r hr a b, map_apply]
      by_cases hab : a ≤ b <;> simp [uP, hab]
  have hden : rP.det ≠ 0 := fun h0 => by
    have := congrArg (fun M : Matrix (Fin n) (Fin n) k => M.det)
      (hev (B := k) 1 1 blockTriangular_one blockTriangular_one (block_one h)).2
    simp only [det_one] at this
    rw [show rP.map _ = (MvPolynomial.aeval (R := k) _).mapMatrix rP from rfl, ← AlgHom.map_det,
      h0, map_zero] at this
    exact zero_ne_one this
  let k' := Localization.Away rP.det
  have : IsDomain k' := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hden)
  let ι := algebraMap (MvPolynomial V k) k'
  have hr : IsUnit (rP.map ι).det := by
    rw [show rP.map ι = ι.mapMatrix rP from rfl, ← RingHom.map_det]
    exact IsLocalization.Away.algebraMap_isUnit _
  -- the polynomial in the entries of the block
  let C' : k' →+* MvPolynomial (MatrixEntries m) k' := MvPolynomial.C
  let vb := fun (f : Fin m × Fin m → MatrixEntries m) =>
    (Matrix.of fun a b => MvPolynomial.X (R := k') (f (a, b)))
  let Xh := replaceWindow i ((xP.map ι).map C') (vb Sum.inl)
  let ch := embedWindow i (vb (Sum.inr ∘ Sum.inl)) * (rP.map ι).map C'
  let ch' := (rP.map ι)⁻¹.map C' * embedWindow i (vb (Sum.inr ∘ Sum.inr))
  let s' := MvPolynomial.aeval (R := k) (entriesAt Xh ch ch') s
  have heval : ∀ {B : Type u} [CommRing B] [Algebra k B] [Algebra k' B] [IsScalarTower k k' B]
      (Yb db db' : Matrix (Fin m) (Fin m) B),
      MvPolynomial.aeval (entriesAt Yb db db') s' = MvPolynomial.aeval (R := k)
        (entriesAt (replaceWindow i ((xP.map ι).map (algebraMap k' B)) Yb)
          (embedWindow i db * (rP.map ι).map (algebraMap k' B))
          ((rP.map ι)⁻¹.map (algebraMap k' B) * embedWindow i db')) s := by
    intro B _ _ _ _ Yb db db'
    let φ := (MvPolynomial.aeval (R := k') (entriesAt Yb db db')).restrictScalars k
    show φ (MvPolynomial.aeval (R := k) (entriesAt Xh ch ch') s) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, comp_entriesAt]
    have hC : ∀ (M : Matrix (Fin n) (Fin n) k'), (M.map C').map φ = M.map (algebraMap k' B) :=
      fun M => by ext a b; simp [φ, C']
    have hv : ∀ f, (vb f).map φ = Matrix.of fun a b => entriesAt Yb db db' (f (a, b)) :=
      fun f => by ext a b; simp [φ, vb]
    simp only [Xh, ch, ch', Matrix.map_mul, map_replaceWindow, map_embedWindow, hC, hv]
    rfl
  -- on the paths along `w` it vanishes
  have hs' : ∀ (B : Type u) [CommRing B] [Algebra k' B] (Yb db db' : Matrix (Fin m) (Fin m) B),
      IsPath w Yb db db' → MvPolynomial.aeval (entriesAt Yb db db') s' = 0 := by
    intro B _ _ Yb db db' hb
    let : Algebra k B := ((algebraMap k' B).comp (algebraMap k k')).toAlgebra
    have : IsScalarTower k k' B := .of_algebraMap_eq fun _ => rfl
    rw [heval]
    set r := (rP.map ι).map (algebraMap k' B)
    set r' := (rP.map ι)⁻¹.map (algebraMap k' B)
    set Y := replaceWindow i ((xP.map ι).map (algebraMap k' B)) Yb
    have hmapu : ∀ {M : Matrix (Fin n) (Fin n) (MvPolynomial V k)}, M.IsUpperTriangular →
        ((M.map ι).map (algebraMap k' B)).IsUpperTriangular := fun {M} hM a b hab => by
      simp [hM hab]
    have hY : Y.IsUpperTriangular := isUpperTriangular_of_block h
      (isParabolic_replaceWindow (hmapu hxP) _) (by rw [block_replaceWindow]; exact hb.upper)
    have hru : r.IsUpperTriangular := hmapu (isUpperTriangular_of_block h
      (isParabolic_replaceWindow huP _) (by rw [block_replaceWindow]; exact blockTriangular_one))
    have hrr : r * r' = 1 := by
      rw [← Matrix.map_mul, mul_nonsing_inv _ hr, Matrix.map_one _ (map_zero _) (map_one _)]
    refine hs B _ _ _ ((IsPath.extend h hY ?_).mul_upper (by simpa using hw) hrr
      (mul_eq_one_comm.1 hrr) hru)
    rwa [block_replaceWindow]
  -- and the point is one of the block with values of the free coordinates
  have hpar := hp.isParabolic (j := i) (m := m) fun t ht => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact ⟨Nat.le_add_right _ _, by have := hw' u hu; omega⟩
  obtain ⟨r, r', hrr, hrr', hru, hr1, hc, hc'⟩ :=
    exists_eq_embedWindow_mul h hpar.1 hp.mul_eq_one.1 hp.mul_eq_one.2
  obtain ⟨hX, hR⟩ := hev (B := A) X r hp.upper hru hr1
  set e := MvPolynomial.aeval (R := k) (Sum.elim (fun p => X p.1 p.2) fun p => r p.1 p.2 : V → A)
  have hu : IsUnit (e rP.det) := by
    rw [AlgHom.map_det, show e.mapMatrix rP = r from hR]
    exact isUnit_det_of_right_inverse hrr
  let ψ : k' →ₐ[k] A :=
    { toRingHom := IsLocalization.Away.lift rP.det (g := e.toRingHom) hu
      commutes' := fun x => by
        simp [IsScalarTower.algebraMap_apply k (MvPolynomial V k) k'] }
  let : Algebra k' A := ψ.toRingHom.toAlgebra
  have : IsScalarTower k k' A := .of_algebraMap_eq fun x => (ψ.commutes x).symm
  have hψ : ∀ z, algebraMap k' A (ι z) = e z := fun z =>
    IsLocalization.Away.lift_eq rP.det (g := e.toRingHom) hu z
  have hmap : ∀ M : Matrix (Fin n) (Fin n) (MvPolynomial V k),
      (M.map ι).map (algebraMap k' A) = M.map e := fun M => by ext a b; simp [hψ]
  have hR' : (rP.map ι)⁻¹.map (algebraMap k' A) = r' := by
    refine left_inv_eq_right_inv (a := (rP.map ι).map (algebraMap k' A)) ?_ ?_
    · rw [← Matrix.map_mul, nonsing_inv_mul _ hr, Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [hmap, hR, hrr]
  have := H k' s' hs' (hp.restrict h hw')
  rwa [heval, hmap, hmap, hX, hR, hR', replaceWindow_block, ← hc, ← hc'] at this

/-- A function that vanishes on the paths along one side of the cubic relation vanishes on those
along the other side, on any number of strands. -/
theorem aeval_eq_zero_cubic {k : Type u} [CommRing k] [IsDomain k] {n i : ℕ} (h : i + 3 ≤ n)
    {w w' : List ℕ} (hw : w = [i, i + 1, i] ∧ w' = [i + 1, i, i + 1] ∨
      w = [i + 1, i, i + 1] ∧ w' = [i, i + 1, i])
    (s : MvPolynomial (MatrixEntries n) k)
    (hs : ∀ (A : Type u) [CommRing A] [Algebra k A] (X c c' : Matrix (Fin n) (Fin n) A),
      IsPath w X c c' → MvPolynomial.aeval (entriesAt X c c') s = 0)
    {A : Type u} [CommRing A] [Algebra k A] {X c c' : Matrix (Fin n) (Fin n) A}
    (hp : IsPath w' X c c') : MvPolynomial.aeval (entriesAt X c c') s = 0 := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact aeval_eq_zero_window h (w := [0, 1, 0]) (w' := [1, 0, 1]) (by simp) (by simp)
      (fun k' _ _ => aeval_eq_zero_cubic_three (.inl ⟨rfl, rfl⟩)) s hs hp
  · exact aeval_eq_zero_window h (w := [1, 0, 1]) (w' := [0, 1, 0]) (by simp) (by simp)
      (fun k' _ _ => aeval_eq_zero_cubic_three (.inr ⟨rfl, rfl⟩)) s hs hp

end OblomkovRozansky
