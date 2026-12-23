import Canon.Models.LinkingNumber.Mirror

noncomputable section
open Set Function Matrix
open scoped unitInterval ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace Linking.Local

variable {c : C(I × I, E) → ℤ}

/-- The alternating sum of the counts of the six faces of a map of a cube, as in `IsCount.cube`.
-/
def bd (c : C(I × I, E) → ℤ) (H : C(I × I × I, E)) : ℤ :=
  c (face H 0 1) - c (face H 0 0) - (c (face H 1 1) - c (face H 1 0)) +
    (c (face H 2 1) - c (face H 2 0))

/-- `p` lies on the boundary of the cube. -/
def OnBd (p : I × I × I) : Prop :=
  (p.1 = 0 ∨ p.1 = 1) ∨ (p.2.1 = 0 ∨ p.2.1 = 1) ∨ (p.2.2 = 0 ∨ p.2.2 = 1)

/-- The map of the cube at time `τ` of a homotopy. -/
def slice (G : C(I × I × I × I, E)) (τ : I) : C(I × I × I, E) :=
  G.comp ⟨fun p => (τ, p), by fun_prop⟩

/-- `bd` is invariant under a homotopy which does not vanish on the boundary of the cube. -/
theorem bd_homotopy (hc : IsCount c) (G : C(I × I × I × I, E))
    (hG : ∀ τ p, OnBd p → G (τ, p) ≠ 0) : bd c (slice G 0) = bd c (slice G 1) := by
  let X : I → I → C(I × I, E) := fun y z => G.comp ⟨fun q => (q.1, q.2, y, z), by fun_prop⟩
  let Y : I → I → C(I × I, E) := fun x z => G.comp ⟨fun q => (q.1, x, q.2, z), by fun_prop⟩
  let Z : I → I → C(I × I, E) := fun x y => G.comp ⟨fun q => (q.1, x, y, q.2), by fun_prop⟩
  have k0 : ∀ e : I, (e = 0 ∨ e = 1) → c (face (slice G 1) 0 e) - c (face (slice G 0) 0 e) -
      (c (Z e 1) - c (Z e 0)) + (c (Y e 1) - c (Y e 0)) = 0 := fun e he =>
    hc.cube (G.comp ⟨fun q => (q.1, e, q.2.1, q.2.2), by fun_prop⟩)
      fun q => hG _ _ (Or.inl he)
  have k1 : ∀ e : I, (e = 0 ∨ e = 1) → c (face (slice G 1) 1 e) - c (face (slice G 0) 1 e) -
      (c (Z 1 e) - c (Z 0 e)) + (c (X e 1) - c (X e 0)) = 0 := fun e he =>
    hc.cube (G.comp ⟨fun q => (q.1, q.2.1, e, q.2.2), by fun_prop⟩)
      fun q => hG _ _ (Or.inr (Or.inl he))
  have k2 : ∀ e : I, (e = 0 ∨ e = 1) → c (face (slice G 1) 2 e) - c (face (slice G 0) 2 e) -
      (c (Y 1 e) - c (Y 0 e)) + (c (X 1 e) - c (X 0 e)) = 0 := fun e he =>
    hc.cube (G.comp ⟨fun q => (q.1, q.2.1, q.2.2, e), by fun_prop⟩)
      fun q => hG _ _ (Or.inr (Or.inr he))
  have := k0 0 (Or.inl rfl); have := k0 1 (Or.inr rfl)
  have := k1 0 (Or.inl rfl); have := k1 1 (Or.inr rfl)
  have := k2 0 (Or.inl rfl); have := k2 1 (Or.inr rfl)
  unfold bd
  omega

/-- The count of a map of a square is invariant under a homotopy which does not vanish and
keeps the edges off the ray. -/
theorem c_homotopy (hc : IsCount c) (G : C(I × I × I, E)) (hG : ∀ p, G p ≠ 0)
    (hE : ∀ τ a b, (a = 0 ∨ a = 1 ∨ b = 0 ∨ b = 1) → G (τ, a, b) ∉ ray) :
    c (face G 0 0) = c (face G 0 1) := by
  have h := hc.cube G hG
  rw [hc.van (face G 1 1) fun p => hE _ _ _ (by simp), hc.van (face G 1 0) fun p => hE _ _ _
    (by simp), hc.van (face G 2 1) fun p => hE _ _ _ (by simp), hc.van (face G 2 0) fun p =>
    hE _ _ _ (by simp)] at h
  omega

/-- The affine map `(a, b) ↦ (l (a - ½), m, n (b - ½))` of the square. -/
def sqMap (l m n : ℝ) : C(I × I, E) :=
  ⟨fun p => (l * ((p.1 : ℝ) - 1 / 2), m, n * ((p.2 : ℝ) - 1 / 2)), by fun_prop⟩

lemma coef_ne {l l' : ℝ} (h : 0 < l * l') (τ : I) : (1 - (τ : ℝ)) * l + τ * l' ≠ 0 := by
  obtain ⟨t, ht0, ht1⟩ := τ
  intro h0
  have : ((1 - t) * l + t * l') * l = (1 - t) * l ^ 2 + t * (l * l') := by ring
  rw [h0, zero_mul] at this
  have hl : 0 < l ^ 2 := by
    have : l ≠ 0 := by rintro rfl; simp at h
    positivity
  rcases eq_or_lt_of_le ht0 with rfl | ht
  · simp at this; linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 ht1) hl.le, mul_pos ht h]

lemma half_ne (a : I) (h : a = 0 ∨ a = 1) : (a : ℝ) - 1 / 2 ≠ 0 := by
  rcases h with rfl | rfl <;> norm_num

/-- `sqMap` keeps its count when its coefficients keep their signs. -/
theorem c_sqMap_congr (hc : IsCount c) {l m n l' m' n' : ℝ} (hl : 0 < l * l') (hm : 0 < m)
    (hm' : 0 < m') (hn : 0 < n * n') : c (sqMap l m n) = c (sqMap l' m' n') := by
  let G : C(I × I × I, E) := ⟨fun q => (((1 - (q.1 : ℝ)) * l + q.1 * l') * ((q.2.1 : ℝ) - 1 / 2),
    (1 - (q.1 : ℝ)) * m + q.1 * m', ((1 - (q.1 : ℝ)) * n + q.1 * n') * ((q.2.2 : ℝ) - 1 / 2)),
    by fun_prop⟩
  have hy : ∀ τ : I, 0 < (1 - (τ : ℝ)) * m + τ * m' := fun ⟨t, ht0, ht1⟩ => by
    dsimp only
    rcases eq_or_lt_of_le ht0 with rfl | ht
    · simpa using hm
    · nlinarith [mul_nonneg (sub_nonneg.2 ht1) hm.le]
  have h := c_homotopy hc G (fun q h0 => (hy q.1).ne' (congrArg (fun x => x.2.1) h0))
    fun τ a b hab hr => by
      obtain ⟨h1, -, h3⟩ := hr
      rcases hab with h | h | h | h
      · exact mul_ne_zero (coef_ne hl τ) (half_ne a (Or.inl h)) h1
      · exact mul_ne_zero (coef_ne hl τ) (half_ne a (Or.inr h)) h1
      · exact mul_ne_zero (coef_ne hn τ) (half_ne b (Or.inl h)) h3
      · exact mul_ne_zero (coef_ne hn τ) (half_ne b (Or.inr h)) h3
  convert h using 2 <;> ext p <;> simp [G, face, sqMap]

/-- The square `(a, b) ↦ R_θ (s (a - ½), s' (b - ½))` at height `1`, rotated by `θ` in the
`(x, z)`-plane. -/
def rotMap (θ s s' : ℝ) : C(I × I, E) :=
  ⟨fun p => (s * ((p.1 : ℝ) - 1 / 2) * Real.cos θ + s' * ((p.2 : ℝ) - 1 / 2) * Real.sin θ, 1,
    -(s * ((p.1 : ℝ) - 1 / 2)) * Real.sin θ + s' * ((p.2 : ℝ) - 1 / 2) * Real.cos θ),
    by fun_prop⟩

/-- A rotation in the `(x, z)`-plane keeps the count. -/
theorem c_rotMap (hc : IsCount c) (θ s s' : ℝ) (hs : s ≠ 0) (hs' : s' ≠ 0) :
    c (rotMap θ s s') = c (sqMap s 1 s') := by
  let G : C(I × I × I, E) := ⟨fun q =>
    (s * ((q.2.1 : ℝ) - 1 / 2) * Real.cos (q.1 * θ) +
      s' * ((q.2.2 : ℝ) - 1 / 2) * Real.sin (q.1 * θ), 1,
      -(s * ((q.2.1 : ℝ) - 1 / 2)) * Real.sin (q.1 * θ) +
      s' * ((q.2.2 : ℝ) - 1 / 2) * Real.cos (q.1 * θ)), by fun_prop⟩
  have h := c_homotopy hc G (fun q h0 => one_ne_zero (congrArg (fun x => x.2.1) h0))
    fun τ a b hab hr => by
      obtain ⟨h1, -, h3⟩ := hr
      simp only [G, ContinuousMap.coe_mk] at h1 h3
      have key : (s * ((a : ℝ) - 1 / 2)) ^ 2 + (s' * ((b : ℝ) - 1 / 2)) ^ 2 = 0 := by
        have := Real.sin_sq_add_cos_sq ((τ : ℝ) * θ)
        linear_combination (s * ((a : ℝ) - 1 / 2) * Real.cos (τ * θ) +
          s' * ((b : ℝ) - 1 / 2) * Real.sin (τ * θ)) * h1 + (-(s * ((a : ℝ) - 1 / 2)) *
          Real.sin (τ * θ) + s' * ((b : ℝ) - 1 / 2) * Real.cos (τ * θ)) * h3 -
          ((s * ((a : ℝ) - 1 / 2)) ^ 2 + (s' * ((b : ℝ) - 1 / 2)) ^ 2) * this
      have e1 := sq_nonneg (s * ((a : ℝ) - 1 / 2))
      have e2 := sq_nonneg (s' * ((b : ℝ) - 1 / 2))
      have ha : s * ((a : ℝ) - 1 / 2) = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1
        (by linarith)
      have hb : s' * ((b : ℝ) - 1 / 2) = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1
        (by linarith)
      rcases hab with h | h | h | h
      · exact mul_ne_zero hs (half_ne a (Or.inl h)) ha
      · exact mul_ne_zero hs (half_ne a (Or.inr h)) ha
      · exact mul_ne_zero hs' (half_ne b (Or.inl h)) hb
      · exact mul_ne_zero hs' (half_ne b (Or.inr h)) hb
  symm
  convert h using 2 <;> ext p <;> simp [G, face, sqMap, rotMap]

/-- The standard square of `IsCount.std`. -/
def stdSq : C(I × I, E) := ⟨fun p => ((p.1 : ℝ) - 1 / 2, 1, (p.2 : ℝ) - 1 / 2), by fun_prop⟩

lemma stdSq_ne (p : I × I) : stdSq p ≠ 0 := fun h =>
  one_ne_zero (congrArg (fun x => x.2.1) h)

/-- The count of an affine square at positive height is the sign of its `(x, z)`-determinant. -/
theorem c_sqMap (hc : IsCount c) {l m n : ℝ} (hl : l ≠ 0) (hm : 0 < m) (hn : n ≠ 0) :
    c (sqMap l m n) = SignType.sign (l * n) := by
  have hstd : c (sqMap 1 1 1) = 1 := by rw [← hc.std]; congr 1; ext p <;> simp [sqMap]
  have hsw : c (sqMap (-1) 1 1) = -1 := by
    rw [← c_rotMap hc (Real.pi / 2) (-1) 1 (by norm_num) one_ne_zero]
    have e : rotMap (Real.pi / 2) (-1) 1 = stdSq.comp ContinuousMap.prodSwap := by
      ext p <;> simp [rotMap, stdSq]
    rw [e, hc.swap stdSq stdSq_ne, ← hc.std]; rfl
  rcases hl.lt_or_gt with hl | hl <;> rcases hn.lt_or_gt with hn | hn
  · rw [c_sqMap_congr hc (l' := -1) (m' := 1) (n' := -1) (by nlinarith) hm one_pos
      (by nlinarith), ← c_rotMap hc Real.pi (-1) (-1) (by norm_num) (by norm_num),
      sign_pos (mul_pos_of_neg_of_neg hl hn), SignType.coe_one, ← hstd]
    congr 1; ext p <;> simp [rotMap, sqMap]
  · rw [c_sqMap_congr hc (l' := -1) (m' := 1) (n' := 1) (by nlinarith) hm one_pos
      (by nlinarith), hsw, sign_neg (mul_neg_of_neg_of_pos hl hn)]; rfl
  · rw [c_sqMap_congr hc (l' := 1) (m' := 1) (n' := -1) (by nlinarith) hm one_pos
      (by nlinarith), ← c_rotMap hc (-(Real.pi / 2)) 1 (-1) one_ne_zero (by norm_num),
      sign_neg (mul_neg_of_pos_of_neg hl hn), SignType.coe_neg_one, ← hsw,
      ← c_rotMap hc (Real.pi / 2) (-1) 1 (by norm_num) one_ne_zero]
    congr 1; ext p <;> simp [rotMap]
  · rw [c_sqMap_congr hc (l' := 1) (m' := 1) (n' := 1) (by nlinarith) hm one_pos
      (by nlinarith), hstd, sign_pos (mul_pos hl hn)]; rfl

/-- Real `3 × 3` matrices. -/
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-- The vector from a centre `q` to a point `p` of the cube. -/
def vec (q : Fin 3 → ℝ) (p : I × I × I) : Fin 3 → ℝ := ![p.1 - q 0, p.2.1 - q 1, p.2.2 - q 2]

/-- A vector as a point of `E`. -/
def toE (v : Fin 3 → ℝ) : E := (v 0, v 1, v 2)

lemma continuous_vec : Continuous fun x : (Fin 3 → ℝ) × (I × I × I) => vec x.1 x.2 :=
  continuous_pi fun i => by fin_cases i <;> simp [vec] <;> fun_prop

lemma continuous_toE : Continuous toE := by unfold toE; fun_prop

lemma toE_ne {v : Fin 3 → ℝ} (h : v ≠ 0) : toE v ≠ 0 := fun h0 => h <| by
  simp only [toE, Prod.mk_eq_zero] at h0
  ext i; fin_cases i <;> simp [h0]

/-- `q` lies in the open unit cube. -/
def Inner (q : Fin 3 → ℝ) : Prop := ∀ i, 0 < q i ∧ q i < 1

lemma vec_ne {q : Fin 3 → ℝ} (hq : Inner q) {p : I × I × I} (hp : OnBd p) : vec q p ≠ 0 := by
  intro h
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Pi.zero_apply, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  have := hq 0; have := hq 1; have := hq 2
  rcases hp with (h | h) | (h | h) | (h | h) <;> simp only [h] at h0 h1 h2 <;>
    simp at h0 h1 h2 <;> linarith

/-- The linear model `p ↦ M (p - q)` on the cube. -/
def lin (M : Mat) (q : Fin 3 → ℝ) : C(I × I × I, E) :=
  ⟨fun p => toE (M *ᵥ vec q p), continuous_toE.comp <| continuous_const.matrix_mulVec
    (continuous_vec.comp (continuous_const.prodMk continuous_id))⟩

/-- `bd` of the linear model is constant along paths of invertible matrices and of centres. -/
theorem bd_lin_path (hc : IsCount c) (γ : C(I, Mat)) (Q : C(I, Fin 3 → ℝ))
    (hγ : ∀ τ, (γ τ).det ≠ 0) (hQ : ∀ τ, Inner (Q τ)) :
    bd c (lin (γ 0) (Q 0)) = bd c (lin (γ 1) (Q 1)) := by
  let G : C(I × I × I × I, E) := ⟨fun x => toE (γ x.1 *ᵥ vec (Q x.1) x.2),
    continuous_toE.comp <| (γ.continuous.comp continuous_fst).matrix_mulVec
      (continuous_vec.comp ((Q.continuous.comp continuous_fst).prodMk continuous_snd))⟩
  exact bd_homotopy hc G fun τ p hp => toE_ne fun h0 =>
    vec_ne (hQ τ) hp (Matrix.eq_zero_of_mulVec_eq_zero (hγ τ) h0)

/-- `M` and `N` are joined by a path of invertible matrices. -/
def J (M N : Mat) : Prop := ∃ γ : C(I, Mat), γ 0 = M ∧ γ 1 = N ∧ ∀ τ, (γ τ).det ≠ 0

lemma J_mul {A A' B B' : Mat} (hA : J A A') (hB : J B B') : J (A * B) (A' * B') := by
  obtain ⟨γ, h0, h1, hd⟩ := hA
  obtain ⟨δ, e0, e1, ed⟩ := hB
  exact ⟨⟨fun τ => γ τ * δ τ, γ.continuous.matrix_mul δ.continuous⟩, by simp [h0, e0],
    by simp [h1, e1], fun τ => by simpa [Matrix.det_mul] using ⟨hd τ, ed τ⟩⟩

lemma J_refl {A : Mat} (h : A.det ≠ 0) : J A A := ⟨ContinuousMap.const _ A, rfl, rfl, fun _ => h⟩

lemma J_transvec (t : Matrix.TransvectionStruct (Fin 3) ℝ) : J t.toMatrix 1 := by
  refine ⟨⟨fun τ => Matrix.transvection t.i t.j ((1 - (τ : ℝ)) * t.c), ?_⟩, ?_, ?_, ?_⟩
  · unfold Matrix.transvection
    refine continuous_const.add (continuous_pi fun a => continuous_pi fun b => ?_)
    simp only [Matrix.single_apply]
    split_ifs <;> fun_prop
  · simp [Matrix.TransvectionStruct.toMatrix]
  · simp
  · intro τ; simp [Matrix.det_transvection_of_ne _ _ t.hij]

lemma J_list (L : List (Matrix.TransvectionStruct (Fin 3) ℝ)) :
    J (L.map Matrix.TransvectionStruct.toMatrix).prod 1 ∧
      (L.map Matrix.TransvectionStruct.toMatrix).prod.det = 1 := by
  induction L with
  | nil => exact ⟨J_refl (by simp), by simp⟩
  | cons t L ih =>
    refine ⟨?_, by simp [Matrix.det_mul, ih.2]⟩
    simpa using J_mul (J_transvec t) ih.1

/-- The centre of the cube. -/
def ctr : Fin 3 → ℝ := fun _ => 1 / 2

/-- `bd` of a diagonal linear model. -/
theorem bd_diag (hc : IsCount c) (d : Fin 3 → ℝ) (hd : ∀ i, d i ≠ 0) :
    bd c (lin (Matrix.diagonal d) ctr) = -SignType.sign (d 0 * d 1 * d 2) := by
  have fx : ∀ e : I, (e = 0 ∨ e = 1) → c (face (lin (Matrix.diagonal d) ctr) 0 e) = 0 :=
    fun e he => hc.van _ fun p hp => mul_ne_zero (hd 0) (half_ne e he) (by
      simpa [face, lin, toE, vec, ctr, Matrix.mulVec_diagonal] using hp.1)
  have fz : ∀ e : I, (e = 0 ∨ e = 1) → c (face (lin (Matrix.diagonal d) ctr) 2 e) = 0 :=
    fun e he => hc.van _ fun p hp => mul_ne_zero (hd 2) (half_ne e he) (by
      simpa [face, lin, toE, vec, ctr, Matrix.mulVec_diagonal] using hp.2.2)
  have fy : ∀ e : I, face (lin (Matrix.diagonal d) ctr) 1 e = sqMap (d 0) (d 1 * (e - 1 / 2))
      (d 2) := fun e => by ext p <;> simp [face, lin, toE, vec, ctr, sqMap, mulVec_diagonal]
  unfold bd
  rw [fx 0 (Or.inl rfl), fx 1 (Or.inr rfl), fz 0 (Or.inl rfl), fz 1 (Or.inr rfl), fy, fy]
  rw [show d 0 * d 1 * d 2 = d 1 * (d 0 * d 2) by ring, sign_mul]
  rcases (hd 1).lt_or_gt with h1 | h1
  · rw [hc.van (sqMap _ _ _) fun p hp => by
      have := hp.2.1; simp [sqMap] at this; nlinarith,
      c_sqMap hc (hd 0) (by simp; nlinarith) (hd 2), sign_neg h1]
    simp
  · rw [hc.van (sqMap _ (d 1 * ((0 : I) - 1 / 2)) _) fun p hp => by
      have := hp.2.1; simp [sqMap] at this; nlinarith,
      c_sqMap hc (hd 0) (by simp; nlinarith) (hd 2), sign_pos h1]
    simp

/-- `bd` of the linear model `p ↦ M (p - q)` is `-sign (det M)`. -/
theorem bd_lin (hc : IsCount c) (M : Mat) (hM : M.det ≠ 0) {q : Fin 3 → ℝ} (hq : Inner q) :
    bd c (lin M q) = -SignType.sign M.det := by
  obtain ⟨L, L', D, rfl⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  obtain ⟨γ, h0, h1, hγ⟩ := J_mul (J_mul (J_list L).1 (J_refl (A := Matrix.diagonal D) (by
    intro h; apply hM; simp [Matrix.det_mul, h]))) (J_list L').1
  have hD : ∀ i, D i ≠ 0 := fun i h => hM (by
    simp [Matrix.det_mul, Matrix.det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i) h])
  have hQ : ∀ τ : I, Inner ((1 - (τ : ℝ)) • q + (τ : ℝ) • ctr) := fun ⟨t, ht0, ht1⟩ i => by
    have := hq i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ctr]
    constructor <;> nlinarith
  have := bd_lin_path hc γ ⟨fun τ => (1 - (τ : ℝ)) • q + (τ : ℝ) • ctr, by fun_prop⟩ hγ hQ
  simp only [h0, h1, ContinuousMap.coe_mk, Icc.coe_zero, Icc.coe_one, sub_zero, one_smul,
    zero_smul, add_zero, sub_self, zero_add, mul_one, one_mul] at this
  rw [this, bd_diag hc D hD]
  simp [Matrix.det_mul, (J_list L).2, (J_list L').2, Matrix.det_diagonal, Fin.prod_univ_three]

/-- A point of `E` as a vector. -/
def e3 (x : E) : Fin 3 → ℝ := ![x.1, x.2.1, x.2.2]

lemma toE_e3 (x : E) : toE (e3 x) = x := rfl

lemma norm_toE_vec_lt {q : Fin 3 → ℝ} (hq : Inner q) (p : I × I × I) : ‖toE (vec q p)‖ < 1 := by
  have k : ∀ (a : I) (b : ℝ), 0 < b → b < 1 → ‖(a : ℝ) - b‖ < 1 := fun ⟨a, ha0, ha1⟩ b h0 h1 => by
    rw [Real.norm_eq_abs, abs_sub_lt_iff]; constructor <;> dsimp only <;> linarith
  simp only [toE, vec, Prod.norm_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Nat.succ_eq_add_one, Nat.reduceAdd]
  exact max_lt (k _ _ (hq 0).1 (hq 0).2) (max_lt (k _ _ (hq 1).1 (hq 1).2)
    (k _ _ (hq 2).1 (hq 2).2))

lemma continuous_w (q : Fin 3 → ℝ) : Continuous fun p : I × I × I => toE (vec q p) :=
  continuous_toE.comp (continuous_vec.comp (continuous_const.prodMk continuous_id))

/-- The map `p ↦ Φ (p₀ + ε (p - q))` of the cube: a cube of side `ε` around `p₀`, placed so that
`p₀` sits at the point `q` of the unit cube. -/
def cubeMap (Φ : E → E) (hΦ : Continuous Φ) (p₀ : E) (ε : ℝ) (q : Fin 3 → ℝ) :
    C(I × I × I, E) :=
  ⟨fun p => Φ (p₀ + ε • toE (vec q p)), hΦ.comp <| continuous_const.add <|
    (continuous_w q).const_smul ε⟩

end Linking.Local

namespace Linking

open Local

variable {c : C(I × I, E) → ℤ}

/-- At a zero `p₀` of `Φ` where `Φ` has an invertible derivative, given by the matrix `M`, every
small enough cube around `p₀` has `bd = -sign (det M)`. -/
theorem bd_local (hc : IsCount c) (Φ : E → E) (hΦ : Continuous Φ) (L : E →L[ℝ] E) (M : Mat)
    (hLM : ∀ v, L (toE v) = toE (M *ᵥ v)) (hM : M.det ≠ 0) (p₀ : E) (hd : HasFDerivAt Φ L p₀)
    (h0 : Φ p₀ = 0) : ∃ ρ > 0, ∀ ε, 0 < ε → ε < ρ → ∀ q, Inner q →
      bd c (cubeMap Φ hΦ p₀ ε q) = -SignType.sign M.det := by
  have hinj : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : M *ᵥ e3 x = 0 := by
      by_contra h; exact toE_ne h (by rw [← hLM, toE_e3]; exact hx)
    rw [← toE_e3 x, Matrix.eq_zero_of_mulVec_eq_zero hM h1]; rfl
  let e := (LinearEquiv.ofInjectiveEndo (L : E →ₗ[ℝ] E) hinj).toContinuousLinearEquiv
  set C := ‖(e.symm : E →L[ℝ] E)‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  have hlow : ∀ x, ‖x‖ ≤ C * ‖L x‖ := fun x => by
    have h1 : x = (e.symm : E →L[ℝ] E) (L x) := (e.symm_apply_apply x).symm
    calc ‖x‖ = ‖(e.symm : E →L[ℝ] E) (L x)‖ := congrArg _ h1
      _ ≤ ‖(e.symm : E →L[ℝ] E)‖ * ‖L x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖L x‖ := by gcongr; linarith
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (hd.isLittleO.bound
    (show (0 : ℝ) < 1 / (2 * C) by positivity))
  refine ⟨ρ, hρ, fun ε hε hερ q hq => ?_⟩
  let w : I × I × I → E := fun p => toE (vec q p)
  have hw : Continuous w := continuous_toE.comp (continuous_vec.comp
    (continuous_const.prodMk continuous_id))
  let G : C(I × I × I × I, E) := ⟨fun x => (1 - (x.1 : ℝ)) • Φ (p₀ + ε • w x.2) +
    (x.1 : ℝ) • L (w x.2), by fun_prop⟩
  have key : ∀ τ p, OnBd p → G (τ, p) ≠ 0 := fun ⟨τ, hτ0, hτ1⟩ p hp hG => by
    have wne : 0 < ‖w p‖ := norm_pos_iff.2 (toE_ne (vec_ne hq hp))
    have hr := hball (y := p₀ + ε • w p) (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      calc ε * ‖w p‖ < ε * 1 := by gcongr; exact norm_toE_vec_lt hq p
        _ < ρ := by linarith)
    rw [h0, sub_zero, add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos hε] at hr
    set r := Φ (p₀ + ε • w p) - ε • L (w p)
    have hG' : ((1 - τ) * ε + τ) • L (w p) + (1 - τ) • r = 0 := by
      rw [← hG]; simp only [G, ContinuousMap.coe_mk, r]; module
    have hL := hlow (w p)
    have hpos : 0 < (1 - τ) * ε / 2 + τ := by
      rcases eq_or_lt_of_le hτ1 with rfl | h
      · norm_num
      · nlinarith
    have : ((1 - τ) * ε + τ) * ‖L (w p)‖ ≤ (1 - τ) * ‖r‖ := by
      have := congrArg norm (eq_neg_of_add_eq_zero_left hG')
      rw [norm_smul, norm_neg, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by nlinarith), abs_of_nonneg (by linarith)] at this
      exact this.le
    have e1 : (1 - τ) * ‖r‖ ≤ (1 - τ) * (1 / (2 * C) * (ε * ‖w p‖)) :=
      mul_le_mul_of_nonneg_left hr (by linarith)
    have e2 : ‖w p‖ ≤ C * ‖L (w p)‖ := hL
    have e4 : (1 - τ) * (1 / (2 * C) * (ε * ‖w p‖)) ≤ (1 - τ) * ε / 2 * ‖L (w p)‖ := by
      rw [show (1 - τ) * (1 / (2 * C) * (ε * ‖w p‖)) = ((1 - τ) * ε / 2) * (‖w p‖ / C) by
        field_simp]
      gcongr
      rw [div_le_iff₀ hC0]; linarith
    have hLw : 0 < ‖L (w p)‖ := by
      by_contra h; push Not at h; nlinarith [norm_nonneg (L (w p))]
    nlinarith
  have := bd_homotopy hc G key
  have s0 : slice G 0 = cubeMap Φ hΦ p₀ ε q := by ext p <;> simp [slice, G, cubeMap, w]
  have s1 : slice G 1 = lin M q := by ext p <;> simp [slice, G, lin, w, hLM]
  rw [s0, s1] at this
  rw [this, bd_lin hc M hM hq]

/-- The arc `u ↦ f (a + u (b - a))` of a curve on `ℝ`. -/
def arc (f : C(ℝ, E)) (a b : ℝ) : C(I, E) := ⟨fun u => f (a + u * (b - a)), by fun_prop⟩

@[simp] lemma arc_apply (f : C(ℝ, E)) (a b : ℝ) (u : I) : arc f a b u = f (a + u * (b - a)) :=
  rfl

/-- Linear algebra of one transverse crossing: a small perturbation of an invertible `2 × 2`
system has only the trivial solution. -/
lemma cross_zero {p₁ p₃ q₁ q₃ κ x t rx rz : ℝ} (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hsmall : (|p₁| + |q₁| + |p₃| + |q₃|) * κ < |p₃ * q₁ - p₁ * q₃|)
    (hx : |rx| ≤ κ * (|x| + |t|)) (hz : |rz| ≤ κ * (|x| + |t|))
    (h1 : p₁ * x - q₁ * t + (1 - τ) * rx = 0) (h3 : p₃ * x - q₃ * t + (1 - τ) * rz = 0) :
    x = 0 ∧ t = 0 := by
  set D := p₃ * q₁ - p₁ * q₃
  have ex : D * x = -(1 - τ) * (q₁ * rz - q₃ * rx) := by linear_combination q₁ * h3 - q₃ * h1
  have et : D * t = -(1 - τ) * (p₁ * rz - p₃ * rx) := by linear_combination p₁ * h3 - p₃ * h1
  have hS : 0 ≤ |x| + |t| := by positivity
  have b1 : |D| * |x| ≤ (|q₁| + |q₃|) * (κ * (|x| + |t|)) := by
    rw [← abs_mul, ex, abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 1 - τ)]
    have : |q₁ * rz - q₃ * rx| ≤ |q₁| * |rz| + |q₃| * |rx| := by
      rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    have h2 : |q₁| * |rz| + |q₃| * |rx| ≤ (|q₁| + |q₃|) * (κ * (|x| + |t|)) := by
      nlinarith [abs_nonneg q₁, abs_nonneg q₃]
    nlinarith [abs_nonneg (q₁ * rz - q₃ * rx), mul_nonneg hτ0 (abs_nonneg (q₁ * rz - q₃ * rx))]
  have b2 : |D| * |t| ≤ (|p₁| + |p₃|) * (κ * (|x| + |t|)) := by
    rw [← abs_mul, et, abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 1 - τ)]
    have : |p₁ * rz - p₃ * rx| ≤ |p₁| * |rz| + |p₃| * |rx| := by
      rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    have h2 : |p₁| * |rz| + |p₃| * |rx| ≤ (|p₁| + |p₃|) * (κ * (|x| + |t|)) := by
      nlinarith [abs_nonneg p₁, abs_nonneg p₃]
    nlinarith [abs_nonneg (p₁ * rz - p₃ * rx), mul_nonneg hτ0 (abs_nonneg (p₁ * rz - p₃ * rx))]
  have hS0 : |x| + |t| = 0 := by
    by_contra hne
    have hpos : 0 < |x| + |t| := lt_of_le_of_ne hS (Ne.symm hne)
    nlinarith
  constructor
  · have := abs_nonneg t; exact abs_eq_zero.1 (by linarith [abs_nonneg x])
  · have := abs_nonneg x; exact abs_eq_zero.1 (by linarith [abs_nonneg t])

/-- The passage of short arcs of `f` and `g` around one transverse passage `f s₀ - g t₀ ∈ ray`:
the sign of the crossing determinant. The box `(s, t, u) ↦ f s - g t - (0, u, 0)` around the
zero `(s₀, t₀, y₀)` is homotoped to its linear model (`bd_homotopy`, `bd_lin`). -/
theorem pass_local (hc : IsCount c) (f g : C(ℝ, E)) (s₀ t₀ : ℝ) (f' g' : E)
    (hf : HasDerivAt f f' s₀) (hg : HasDerivAt g g' t₀) (hhit : f s₀ - g t₀ ∈ ray)
    (hne : f s₀ ≠ g t₀) (htr : f'.2.2 * g'.1 - f'.1 * g'.2.2 ≠ 0) :
    ∃ δ > 0, ∀ a b a' b', s₀ - δ < a → a < s₀ → s₀ < b → b < s₀ + δ →
      t₀ - δ < a' → a' < t₀ → t₀ < b' → b' < t₀ + δ →
      pass c (arc f a b) (arc g a' b') = SignType.sign (f'.2.2 * g'.1 - f'.1 * g'.2.2) := by
  set D := f'.2.2 * g'.1 - f'.1 * g'.2.2 with hD
  set y₀ := (f s₀ - g t₀).2.1 with hy₀
  obtain ⟨hx0, hy0, hz0⟩ := hhit
  have hy : 0 < y₀ := by
    rcases hy0.lt_or_eq with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 (Prod.ext hx0 (Prod.ext h.symm hz0))) hne
  set K := |f'.1| + |g'.1| + |f'.2.2| + |g'.2.2| with hK
  have hK0 : 0 ≤ K := by positivity
  set κ := |D| / (2 * K + 1) with hκdef
  have hDp : 0 < |D| := abs_pos.2 htr
  have hκ : 0 < κ := div_pos hDp (by positivity)
  have hsmall : (|f'.1| + |g'.1| + |f'.2.2| + |g'.2.2|) * κ < |D| := by
    rw [← hK, hκdef, mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.1 ((hasDerivAt_iff_isLittleO.1 hf).bound hκ)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.1 ((hasDerivAt_iff_isLittleO.1 hg).bound hκ)
  obtain ⟨δ₃, hδ₃, h3⟩ := Metric.continuous_iff.1 f.continuous s₀ (y₀ / 4) (by positivity)
  obtain ⟨δ₄, hδ₄, h4⟩ := Metric.continuous_iff.1 g.continuous t₀ (y₀ / 4) (by positivity)
  set δ := min (min δ₁ δ₂) (min δ₃ δ₄)
  have hδ : 0 < δ := by positivity
  have est : ∀ s t, |s - s₀| < δ → |t - t₀| < δ →
      |(f s - g t).2.1 - y₀| < y₀ / 2 ∧
      |(f s - g t).1 - (f'.1 * (s - s₀) - g'.1 * (t - t₀))| ≤ κ * (|s - s₀| + |t - t₀|) ∧
      |(f s - g t).2.2 - (f'.2.2 * (s - s₀) - g'.2.2 * (t - t₀))| ≤
        κ * (|s - s₀| + |t - t₀|) := by
    intro s t hs ht
    have ds : dist s s₀ < δ := by rwa [Real.dist_eq]
    have dt : dist t t₀ < δ := by rwa [Real.dist_eq]
    have e1 := h1 (lt_of_lt_of_le ds ((min_le_left _ _).trans (min_le_left _ _)))
    have e2 := h2 (lt_of_lt_of_le dt ((min_le_left _ _).trans (min_le_right _ _)))
    have e3 := h3 s (lt_of_lt_of_le ds ((min_le_right _ _).trans (min_le_left _ _)))
    have e4 := h4 t (lt_of_lt_of_le dt ((min_le_right _ _).trans (min_le_right _ _)))
    rw [dist_eq_norm] at e3 e4
    rw [Real.norm_eq_abs] at e1 e2
    set u := f s - f s₀ - (s - s₀) • f'
    set v := g t - g t₀ - (t - t₀) • g'
    have ku1 : |u.1| ≤ ‖u‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le u
    have ku3 : |u.2.2| ≤ ‖u‖ := by
      rw [← Real.norm_eq_abs]; exact (norm_snd_le u.2).trans (norm_snd_le u)
    have kv1 : |v.1| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le v
    have kv3 : |v.2.2| ≤ ‖v‖ := by
      rw [← Real.norm_eq_abs]; exact (norm_snd_le v.2).trans (norm_snd_le v)
    have k3 : |(f s - f s₀).2.1| < y₀ / 4 := by
      rw [← Real.norm_eq_abs]; exact ((norm_fst_le _).trans (norm_snd_le _)).trans_lt e3
    have k4 : |(g t - g t₀).2.1| < y₀ / 4 := by
      rw [← Real.norm_eq_abs]; exact ((norm_fst_le _).trans (norm_snd_le _)).trans_lt e4
    have ex : (f s - g t).1 - (f'.1 * (s - s₀) - g'.1 * (t - t₀)) = u.1 - v.1 := by
      simp only [u, v, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, Prod.fst_sub] at hx0 ⊢
      linear_combination hx0
    have ez : (f s - g t).2.2 - (f'.2.2 * (s - s₀) - g'.2.2 * (t - t₀)) = u.2.2 - v.2.2 := by
      simp only [u, v, Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at hz0 ⊢
      linear_combination hz0
    have ey : (f s - g t).2.1 - y₀ = (f s - f s₀).2.1 - (g t - g t₀).2.1 := by
      simp only [hy₀, Prod.snd_sub, Prod.fst_sub]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [ey]; calc _ ≤ |(f s - f s₀).2.1| + |(g t - g t₀).2.1| := abs_sub _ _
        _ < y₀ / 2 := by linarith
    · rw [ex]; calc _ ≤ |u.1| + |v.1| := abs_sub _ _
        _ ≤ κ * |s - s₀| + κ * |t - t₀| := by linarith
        _ = _ := by ring
    · rw [ez]; calc _ ≤ |u.2.2| + |v.2.2| := abs_sub _ _
        _ ≤ κ * |s - s₀| + κ * |t - t₀| := by linarith
        _ = _ := by ring
  refine ⟨δ, hδ, fun a b a' b' ha1 ha2 hb1 hb2 ha1' ha2' hb1' hb2' => ?_⟩
  have hba : 0 < b - a := by linarith
  have hba' : 0 < b' - a' := by linarith
  have hin : ∀ x : I, |a + (x : ℝ) * (b - a) - s₀| < δ := fun ⟨x, hx0, hx1⟩ => by
    rw [abs_lt]; dsimp only; constructor <;> nlinarith
  have hin' : ∀ x : I, |a' + (x : ℝ) * (b' - a') - t₀| < δ := fun ⟨x, hx0, hx1⟩ => by
    rw [abs_lt]; dsimp only; constructor <;> nlinarith
  have hend : ∀ x : I, (x = 0 ∨ x = 1) → a + (x : ℝ) * (b - a) - s₀ ≠ 0 := by
    rintro x (rfl | rfl) <;> simp <;> linarith
  have hend' : ∀ x : I, (x = 0 ∨ x = 1) → a' + (x : ℝ) * (b' - a') - t₀ ≠ 0 := by
    rintro x (rfl | rfl) <;> simp <;> linarith
  let H : C(I × I × I, E) := ⟨fun p => f (a + p.1 * (b - a)) - g (a' + p.2.1 * (b' - a')) -
    (0, 2 * y₀ * p.2.2, 0), by fun_prop⟩
  let q : Fin 3 → ℝ := ![(s₀ - a) / (b - a), (t₀ - a') / (b' - a'), 1 / 2]
  let M : Mat := !![f'.1 * (b - a), -(g'.1 * (b' - a')), 0; 0, 0, -(2 * y₀);
    f'.2.2 * (b - a), -(g'.2.2 * (b' - a')), 0]
  have hdet : M.det = 2 * y₀ * ((b - a) * (b' - a')) * D := by
    simp [M, Matrix.det_fin_three, hD]; ring
  have hM : M.det ≠ 0 := by rw [hdet]; positivity
  have hq : Inner q := fun i => by
    fin_cases i <;> simp [q]
    · exact ⟨div_pos (by linarith) hba, (div_lt_one hba).2 (by linarith)⟩
    · exact ⟨div_pos (by linarith) hba', (div_lt_one hba').2 (by linarith)⟩
    · norm_num
  have hlin : ∀ p, lin M q p = (f'.1 * (a + p.1 * (b - a) - s₀) -
      g'.1 * (a' + p.2.1 * (b' - a') - t₀), y₀ - 2 * y₀ * p.2.2,
      f'.2.2 * (a + p.1 * (b - a) - s₀) - g'.2.2 * (a' + p.2.1 * (b' - a') - t₀)) := by
    intro p
    simp only [lin, toE, vec, q, M, ContinuousMap.coe_mk]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
  let G : C(I × I × I × I, E) := ⟨fun x => (1 - (x.1 : ℝ)) • H x.2 + (x.1 : ℝ) • lin M q x.2,
    by fun_prop⟩
  have hcross : ∀ (p : I × I × I) (τ : ℝ), 0 ≤ τ → τ ≤ 1 →
      (1 - τ) * (f (a + p.1 * (b - a)) - g (a' + p.2.1 * (b' - a'))).1 +
        τ * (f'.1 * (a + p.1 * (b - a) - s₀) - g'.1 * (a' + p.2.1 * (b' - a') - t₀)) = 0 →
      (1 - τ) * (f (a + p.1 * (b - a)) - g (a' + p.2.1 * (b' - a'))).2.2 +
        τ * (f'.2.2 * (a + p.1 * (b - a) - s₀) - g'.2.2 * (a' + p.2.1 * (b' - a') - t₀)) = 0 →
      a + (p.1 : ℝ) * (b - a) - s₀ = 0 ∧ a' + (p.2.1 : ℝ) * (b' - a') - t₀ = 0 := by
    intro p τ hτ0 hτ1 ex ez
    obtain ⟨-, kx, kz⟩ := est _ _ (hin p.1) (hin' p.2.1)
    exact cross_zero (p₁ := f'.1) (q₁ := g'.1) (p₃ := f'.2.2) (q₃ := g'.2.2) τ hτ0 hτ1 hsmall
      kx kz (by linear_combination ex) (by linear_combination ez)
  have hyb := fun p : I × I × I => (est _ _ (hin p.1) (hin' p.2.1)).1
  have key : ∀ τ p, OnBd p → G (τ, p) ≠ 0 := fun ⟨τ, hτ0, hτ1⟩ p hp hG => by
    have gx := congrArg Prod.fst hG
    have gy := congrArg (fun x => x.2.1) hG
    have gz := congrArg (fun x => x.2.2) hG
    simp only [G, H, hlin, ContinuousMap.coe_mk, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, Prod.fst_zero, Prod.snd_zero,
      sub_zero] at gx gy gz
    have hy' := hyb p
    rw [abs_lt] at hy'
    simp only [Prod.fst_sub, Prod.snd_sub] at hy'
    rcases hp with (h | h) | (h | h) | (h | h)
    · exact hend p.1 (.inl h) (hcross p τ hτ0 hτ1 (by simpa using gx) (by simpa using gz)).1
    · exact hend p.1 (.inr h) (hcross p τ hτ0 hτ1 (by simpa using gx) (by simpa using gz)).1
    · exact hend' p.2.1 (.inl h) (hcross p τ hτ0 hτ1 (by simpa using gx) (by simpa using gz)).2
    · exact hend' p.2.1 (.inr h) (hcross p τ hτ0 hτ1 (by simpa using gx) (by simpa using gz)).2
    · rw [h] at gy
      simp only [Set.Icc.coe_zero, mul_zero, sub_zero] at gy
      generalize (f (a + ↑p.1 * (b - a))).2.1 - (g (a' + ↑p.2.1 * (b' - a'))).2.1 = Fy at gy hy'
      linarith [mul_nonneg (sub_nonneg.2 hτ1) (by linarith : (0 : ℝ) ≤ Fy - y₀ / 2),
        mul_nonneg hτ0 hy.le]
    · rw [h] at gy
      simp only [Set.Icc.coe_one, mul_one] at gy
      generalize (f (a + ↑p.1 * (b - a))).2.1 - (g (a' + ↑p.2.1 * (b' - a'))).2.1 = Fy at gy hy'
      linarith [mul_nonneg (sub_nonneg.2 hτ1) (by linarith : (0 : ℝ) ≤ 3 * y₀ / 2 - Fy),
        mul_nonneg hτ0 hy.le]
  have hbd := bd_homotopy hc G key
  have s0 : slice G 0 = H := by ext p <;> simp [slice, G]
  have s1 : slice G 1 = lin M q := by ext p <;> simp [slice, G]
  rw [s0, s1, bd_lin hc M hM hq, hdet] at hbd
  have hoff : ∀ p : I × I × I, (p.1 = 0 ∨ p.1 = 1 ∨ p.2.1 = 0 ∨ p.2.1 = 1) → H p ∉ ray := by
    intro p hp hr
    obtain ⟨r1, -, r3⟩ := hr
    simp only [H, ContinuousMap.coe_mk, Prod.fst_sub, Prod.snd_sub, sub_zero] at r1 r3
    have := hcross p 0 le_rfl zero_le_one (by simpa using r1) (by simpa using r3)
    rcases hp with h | h | h | h
    · exact hend p.1 (.inl h) this.1
    · exact hend p.1 (.inr h) this.1
    · exact hend' p.2.1 (.inl h) this.2
    · exact hend' p.2.1 (.inr h) this.2
  have hv : ∀ (i : Fin 3) (e : I), i ≠ 2 → (e = 0 ∨ e = 1) → c (face H i e) = 0 := by
    intro i e hi he
    fin_cases i
    · exact hc.van _ fun p => hoff (e, p.1, p.2) (by tauto)
    · exact hc.van _ fun p => hoff (p.1, e, p.2) (by tauto)
    · exact absurd rfl hi
  have htop : c (face H 2 1) = 0 := hc.van _ fun p hr => by
    have := hr.2.1
    have hy' := hyb (p.1, p.2, 1)
    rw [abs_lt] at hy'
    simp only [face, H, Prod.snd_sub, Prod.fst_sub] at this hy'
    simp at this
    linarith
  have hbot : face H 2 0 = (arc f a b).comp ContinuousMap.fst -
      (arc g a' b').comp ContinuousMap.snd := by
    ext p <;> simp [face, H, arc]
  unfold bd at hbd
  rw [hv 0 1 (by decide) (.inr rfl), hv 0 0 (by decide) (.inl rfl), hv 1 1 (by decide)
    (.inr rfl), hv 1 0 (by decide) (.inl rfl), htop, hbot] at hbd
  unfold pass
  have hs : SignType.sign (2 * y₀ * ((b - a) * (b' - a')) * D) = SignType.sign D := by
    rw [sign_mul, sign_pos (by positivity : 0 < 2 * y₀ * ((b - a) * (b' - a'))), one_mul]
  rw [hs] at hbd
  linarith

/-- The map `p ↦ Φ (p₀ + d (p - q))` of the cube (`d` acting coordinatewise): a box of sides
`d` around `p₀`, placed so that `p₀` sits at the point `q` of the unit cube. -/
def boxMap (Φ : E → E) (hΦ : Continuous Φ) (p₀ : E) (d q : Fin 3 → ℝ) : C(I × I × I, E) :=
  ⟨fun p => Φ (p₀ + toE (fun i => d i * vec q p i)), hΦ.comp <| continuous_const.add <|
    continuous_toE.comp <| continuous_pi fun i => continuous_const.mul <|
      (continuous_apply i).comp (continuous_vec.comp (continuous_const.prodMk continuous_id))⟩

lemma norm_toE_le (v : Fin 3 → ℝ) {r : ℝ} (h : ∀ i, |v i| < r) : ‖toE v‖ < r := by
  simp only [toE, Prod.norm_def, Real.norm_eq_abs]
  exact max_lt (h 0) (max_lt (h 1) (h 2))

/-- At a zero `p₀` of `Φ` where `Φ` has an invertible derivative, given by the matrix `M`, `p₀`
is the only zero near `p₀`, and every small enough box around `p₀` has `bd = -sign (det M)`. -/
theorem bd_box (hc : IsCount c) (Φ : E → E) (hΦ : Continuous Φ) (L : E →L[ℝ] E) (M : Mat)
    (hLM : ∀ v, L (toE v) = toE (M *ᵥ v)) (hM : M.det ≠ 0) (p₀ : E) (hd : HasFDerivAt Φ L p₀)
    (h0 : Φ p₀ = 0) : ∃ ρ > 0, (∀ h : E, h ≠ 0 → ‖h‖ < ρ → Φ (p₀ + h) ≠ 0) ∧
      ∀ d : Fin 3 → ℝ, (∀ i, 0 < d i ∧ d i < ρ) → ∀ q, Inner q →
        bd c (boxMap Φ hΦ p₀ d q) = -SignType.sign M.det := by
  have hinj : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : M *ᵥ e3 x = 0 := by
      by_contra h; exact toE_ne h (by rw [← hLM, toE_e3]; exact hx)
    rw [← toE_e3 x, Matrix.eq_zero_of_mulVec_eq_zero hM h1]; rfl
  let e := (LinearEquiv.ofInjectiveEndo (L : E →ₗ[ℝ] E) hinj).toContinuousLinearEquiv
  set C := ‖(e.symm : E →L[ℝ] E)‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  have hlow : ∀ x, ‖x‖ ≤ C * ‖L x‖ := fun x => by
    have h1 : x = (e.symm : E →L[ℝ] E) (L x) := (e.symm_apply_apply x).symm
    calc ‖x‖ = ‖(e.symm : E →L[ℝ] E) (L x)‖ := congrArg _ h1
      _ ≤ ‖(e.symm : E →L[ℝ] E)‖ * ‖L x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖L x‖ := by gcongr; linarith
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (hd.isLittleO.bound
    (show (0 : ℝ) < 1 / (2 * C) by positivity))
  have key : ∀ h : E, h ≠ 0 → ‖h‖ < ρ → ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      (1 - τ) • Φ (p₀ + h) + τ • L h ≠ 0 := by
    intro h hh hρh τ hτ0 hτ1 hG
    have hr := hball (y := p₀ + h) (by rwa [dist_eq_norm, add_sub_cancel_left])
    rw [h0, sub_zero, add_sub_cancel_left] at hr
    set r := Φ (p₀ + h) - L h
    have hG' : L h + (1 - τ) • r = 0 := by rw [← hG]; simp only [r]; module
    have e1 : ‖L h‖ ≤ (1 - τ) * ‖r‖ := by
      have := congrArg norm (eq_neg_of_add_eq_zero_left hG')
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at this
      exact this.le
    have e2 : ‖r‖ ≤ ‖L h‖ / 2 := by
      calc ‖r‖ ≤ 1 / (2 * C) * ‖h‖ := hr
        _ ≤ 1 / (2 * C) * (C * ‖L h‖) := by gcongr; exact hlow h
        _ = ‖L h‖ / 2 := by field_simp
    have hLh : 0 < ‖L h‖ := norm_pos_iff.2 fun h' => hh (hinj (by rw [h', map_zero]))
    have : (1 - τ) * ‖r‖ ≤ ‖r‖ := by nlinarith [norm_nonneg r]
    linarith
  refine ⟨ρ, hρ, fun h hh hρh => by simpa using key h hh hρh 0 le_rfl zero_le_one,
    fun d hd q hq => ?_⟩
  let w : I × I × I → E := fun p => toE (fun i => d i * vec q p i)
  have hw : ∀ p, w p = toE (Matrix.diagonal d *ᵥ vec q p) := fun p => by
    simp only [w]; congr 1; funext i; rw [Matrix.mulVec_diagonal]
  let G : C(I × I × I × I, E) := ⟨fun x => (1 - (x.1 : ℝ)) • boxMap Φ hΦ p₀ d q x.2 +
    (x.1 : ℝ) • lin (M * Matrix.diagonal d) q x.2, by fun_prop⟩
  have hG : ∀ τ p, OnBd p → G (τ, p) ≠ 0 := fun ⟨τ, hτ0, hτ1⟩ p hp => by
    have hne : w p ≠ 0 := by
      rw [hw]; refine toE_ne fun h => vec_ne hq hp ?_
      refine Matrix.eq_zero_of_mulVec_eq_zero ?_ h
      simp [Matrix.det_diagonal, Finset.prod_ne_zero_iff, fun i => (hd i).1.ne']
    have hlt : ‖w p‖ < ρ := norm_toE_le _ fun i => by
      have k := norm_toE_vec_lt hq p
      have hv : |vec q p i| < 1 := by
        have : ‖toE (vec q p)‖ < 1 := k
        simp only [toE, Prod.norm_def, Real.norm_eq_abs] at this
        fin_cases i
        · exact lt_of_le_of_lt (le_max_left _ _) this
        · exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) this
        · exact lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) this
      rw [abs_mul, abs_of_pos (hd i).1]
      calc d i * |vec q p i| ≤ d i * 1 := by gcongr; exact (hd i).1.le
        _ < ρ := by linarith [(hd i).2]
    have := key (w p) hne hlt τ hτ0 hτ1
    have e1 : lin (M * Matrix.diagonal d) q p = L (w p) := by
      simp only [lin, ContinuousMap.coe_mk]; rw [hw, hLM, Matrix.mulVec_mulVec]
    simpa [G, boxMap, e1] using this
  have := bd_homotopy hc G hG
  have s0 : slice G 0 = boxMap Φ hΦ p₀ d q := by ext p <;> simp [slice, G]
  have s1 : slice G 1 = lin (M * Matrix.diagonal d) q := by ext p <;> simp [slice, G]
  have hdet : (M * Matrix.diagonal d).det = M.det * (d 0 * (d 1 * d 2)) := by
    simp [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three, mul_assoc]
  have hpos : 0 < d 0 * (d 1 * d 2) := by
    have := (hd 0).1; have := (hd 1).1; have := (hd 2).1; positivity
  rw [s0, s1, bd_lin hc _ (by rw [hdet]; exact mul_ne_zero hM hpos.ne') hq, hdet, sign_mul,
    sign_pos hpos, mul_one] at this
  exact this

end Linking
