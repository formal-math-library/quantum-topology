/-
In dimension three the first derivative of curvature is controlled by that of the traceless Ricci
tensor.
-/
import Canon.Lemmas.Riemannian.Coordinate.Bianchi
import Canon.Lemmas.Riemannian.Coordinate.CompNorm
import Canon.Lemmas.Riemannian.ThreeDim.Components

/-!
# First derivatives of the curvature in dimension three

The contracted Bianchi identity turns the divergence of `Ric - (R/3) g` into `dR / 6`.

* `Riemannian.ThreeDim.cov_tfRic_eq`, `Riemannian.ThreeDim.cov_rmComp_eq`: the derivatives of the
  traceless Ricci tensor and of the curvature through `∇Ric` and `dR`.
* `Riemannian.ThreeDim.gradInner_scal_le`: `|dR|² ≤ 324 |∇Ric°|²`.
* `Riemannian.ThreeDim.compSq_cov_ricComp_le`: `|∇Ric|² ≤ 144 |∇Ric°|²`.
* `Riemannian.ThreeDim.derivSq_one_le`: `|∇Rm|² ≤ 4000 |∇Ric°|²`.
-/

open Finset
open scoped ContDiff Topology

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The covariant derivative of the Ricci components is `cov2` of the Ricci tensor. -/
theorem cov_ricComp_eq (a : Fin 3 → Fin n) :
    cov g (ricComp g) a y = cov2 g (ric g) (a 0) (a 1) (a 2) y := by
  simp [cov, cov2, ricComp, Fin.sum_univ_two, Fin.tail, Function.update, sub_sub]
  rfl

/-- The metric as a two-tensor has squared norm `n`. -/
theorem inner_gram_gram (hg : IsMetricOn g U) (hy : y ∈ U) :
    TensorCalc.inner (fun a b => ginv g a b y) (fun I : Fin 2 → Fin n => gram g y (I 0) (I 1))
      (fun I => gram g y (I 0) (I 1)) = n := by
  have hL : ∀ i j, ∑ k, ∑ l, ginv g i k y * ginv g j l y * gram g y k l = ginv g i j y := by
    intro i j
    have : ∀ k, ∑ l, ginv g i k y * ginv g j l y * gram g y k l =
        ginv g i k y * (if k = j then 1 else 0) := by
      intro k
      rw [← sum_gram_mul_ginv hg hy k j, mul_sum]
      exact sum_congr rfl fun l _ => by rw [ginv_symm hg y j l]; ring
    simp [this]
  simp only [TensorCalc.inner, sum_two, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  calc ∑ i, ∑ j, ∑ k, ∑ l, ginv g i k y * ginv g j l y * (gram g y i j * gram g y k l)
      = ∑ i, ∑ j, gram g y i j * ∑ k, ∑ l, ginv g i k y * ginv g j l y * gram g y k l := by
        simp only [mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
          sum_congr rfl fun l _ => by ring
    _ = ∑ i, ∑ j, gram g y i j * ginv g j i y := by
        simp only [hL]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [ginv_symm hg y i j]
    _ = (n : ℝ) := by simp [sum_gram_mul_ginv hg hy]

/-- The norm of the metric as a two-tensor. -/
theorem tensorNorm_gram (hg : IsMetricOn g U) (hy : y ∈ U) :
    TensorCalc.tensorNorm (fun a b => ginv g a b y)
      (fun I : Fin 2 → Fin n => gram g y (I 0) (I 1)) = √n := by
  rw [TensorCalc.tensorNorm, inner_gram_gram hg hy]

end Coord

namespace ThreeDim

open Coord

variable {g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {U : Set (Space 3)} {y : Space 3}

/-- The derivative of the traceless Ricci tensor. -/
theorem cov_tfRic_eq (hg : IsMetricOn g U) (hy : y ∈ U) (a : Fin 3 → Fin 3) :
    cov g (tfRic g) a y =
      cov2 g (ric g) (a 0) (a 1) (a 2) y - pd (a 0) (scal g) y / 3 * gram g y (a 1) (a 2) := by
  have hd : ∀ i j, DifferentiableAt ℝ (fun z => gram g z i j) y := fun i j =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_gram hg i j) hy
  have hr : ∀ i j, DifferentiableAt ℝ (ric g i j) y := fun i j =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_ric hg i j) hy
  have hs : DifferentiableAt ℝ (scal g) y :=
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_scal hg) hy
  have hs3 : DifferentiableAt ℝ (fun z => scal g z / 3) y := by
    fun_prop
  have hp : ∀ e i j, pd e (fun z => ric g i j z - scal g z / 3 * gram g z i j) y =
      pd e (ric g i j) y - (pd e (scal g) y / 3 * gram g y i j +
        scal g y / 3 * (∑ l, gamma g l e i y * gram g y l j + ∑ l, gamma g l e j y * gram g y i l))
      := fun e i j => by
    have h : ∀ f k : Space 3 → ℝ, DifferentiableAt ℝ f y → DifferentiableAt ℝ k y →
        pd e (fun z => f z - scal g z / 3 * k z) y =
          pd e f y - (pd e (scal g) y / 3 * k y + scal g y / 3 * pd e k y) := fun f k hf hk => by
      rw [pd_sub hf (hs3.fun_mul hk), pd_mul hs3 hk]
      simp only [div_eq_inv_mul]
      rw [pd_const_mul hs]
    refine (h (ric g i j) (fun z => gram g z i j) (hr i j) (hd i j)).trans ?_
    rw [pd_gram hg hy]
  show pd (a 0) (fun z => ric g (a 1) (a 2) z - scal g z / ((3 : ℕ) : ℝ) * gram g z (a 1) (a 2)) y
    - _ = _
  simp only [Nat.cast_ofNat, hp, cov2, tfRic, Fin.sum_univ_two, Fin.tail, Function.update,
    Fin.sum_univ_three]
  simp
  ring

/-- The derivative of the curvature tensor in dimension three. -/
theorem cov_rmComp_eq (hg : IsMetricOn g U) (hy : y ∈ U) (a : Fin 5 → Fin 3) :
    cov g (rmComp g) a y =
      gram g y (a 2) (a 3) * cov2 g (ric g) (a 0) (a 1) (a 4) y
        + gram g y (a 1) (a 4) * cov2 g (ric g) (a 0) (a 2) (a 3) y
        - gram g y (a 1) (a 3) * cov2 g (ric g) (a 0) (a 2) (a 4) y
        - gram g y (a 2) (a 4) * cov2 g (ric g) (a 0) (a 1) (a 3) y
        - pd (a 0) (scal g) y / 2 * (gram g y (a 2) (a 3) * gram g y (a 1) (a 4)
          - gram g y (a 1) (a 3) * gram g y (a 2) (a 4)) := by
  have hd : ∀ i j, DifferentiableAt ℝ (fun z => gram g z i j) y := fun i j =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_gram hg i j) hy
  have hr : ∀ i j, DifferentiableAt ℝ (ric g i j) y := fun i j =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_ric hg i j) hy
  have hs : DifferentiableAt ℝ (scal g) y :=
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_scal hg) hy
  have hs2 : DifferentiableAt ℝ (fun z => scal g z / 2) y := by
    fun_prop
  have hp : ∀ e i j k l, pd e (fun z => gram g z j k * ric g i l z + gram g z i l * ric g j k z
        - gram g z i k * ric g j l z - gram g z j l * ric g i k z
        - scal g z / 2 * (gram g z j k * gram g z i l - gram g z i k * gram g z j l)) y =
      pd e (fun z => gram g z j k) y * ric g i l y + gram g y j k * pd e (ric g i l) y
        + (pd e (fun z => gram g z i l) y * ric g j k y + gram g y i l * pd e (ric g j k) y)
        - (pd e (fun z => gram g z i k) y * ric g j l y + gram g y i k * pd e (ric g j l) y)
        - (pd e (fun z => gram g z j l) y * ric g i k y + gram g y j l * pd e (ric g i k) y)
        - (pd e (scal g) y / 2 * (gram g y j k * gram g y i l - gram g y i k * gram g y j l)
          + scal g y / 2 * (pd e (fun z => gram g z j k) y * gram g y i l
            + gram g y j k * pd e (fun z => gram g z i l) y
            - (pd e (fun z => gram g z i k) y * gram g y j l
              + gram g y i k * pd e (fun z => gram g z j l) y))) := fun e i j k l => by
    have h : ∀ u₁ u₂ u₃ u₄ r₁ r₂ r₃ r₄ : Space 3 → ℝ, DifferentiableAt ℝ u₁ y →
        DifferentiableAt ℝ u₂ y → DifferentiableAt ℝ u₃ y → DifferentiableAt ℝ u₄ y →
        DifferentiableAt ℝ r₁ y → DifferentiableAt ℝ r₂ y → DifferentiableAt ℝ r₃ y →
        DifferentiableAt ℝ r₄ y →
        pd e (fun z => u₁ z * r₁ z + u₂ z * r₂ z - u₃ z * r₃ z - u₄ z * r₄ z
          - scal g z / 2 * (u₁ z * u₂ z - u₃ z * u₄ z)) y =
        pd e u₁ y * r₁ y + u₁ y * pd e r₁ y + (pd e u₂ y * r₂ y + u₂ y * pd e r₂ y)
          - (pd e u₃ y * r₃ y + u₃ y * pd e r₃ y) - (pd e u₄ y * r₄ y + u₄ y * pd e r₄ y)
          - (pd e (scal g) y / 2 * (u₁ y * u₂ y - u₃ y * u₄ y) + scal g y / 2 *
            (pd e u₁ y * u₂ y + u₁ y * pd e u₂ y - (pd e u₃ y * u₄ y + u₃ y * pd e u₄ y))) := by
      intro u₁ u₂ u₃ u₄ r₁ r₂ r₃ r₄ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
      have e1 := a₁.fun_mul b₁
      have e2 := a₂.fun_mul b₂
      have e3 := a₃.fun_mul b₃
      have e4 := a₄.fun_mul b₄
      have e5 := a₁.fun_mul a₂
      have e6 := a₃.fun_mul a₄
      rw [pd_sub (((e1.fun_add e2).fun_sub e3).fun_sub e4)
          (hs2.fun_mul (e5.fun_sub e6)),
        pd_sub ((e1.fun_add e2).fun_sub e3) e4, pd_sub (e1.fun_add e2) e3, pd_add e1 e2,
        pd_mul a₁ b₁, pd_mul a₂ b₂, pd_mul a₃ b₃, pd_mul a₄ b₄,
        pd_mul hs2 (e5.fun_sub e6), pd_sub e5 e6, pd_mul a₁ a₂, pd_mul a₃ a₄]
      simp only [div_eq_inv_mul]
      rw [pd_const_mul hs]
    exact h (fun z => gram g z j k) (fun z => gram g z i l) (fun z => gram g z i k)
      (fun z => gram g z j l) (ric g i l) (ric g j k) (ric g j l) (ric g i k) (hd j k) (hd i l)
      (hd i k) (hd j l) (hr i l) (hr j k) (hr j l) (hr i k)
  have he : ∀ b : Fin 4 → Fin 3, rmComp g b =ᶠ[𝓝 y] fun z =>
      gram g z (b 1) (b 2) * ric g (b 0) (b 3) z + gram g z (b 0) (b 3) * ric g (b 1) (b 2) z
        - gram g z (b 0) (b 2) * ric g (b 1) (b 3) z - gram g z (b 1) (b 3) * ric g (b 0) (b 2) z
        - scal g z / 2 * (gram g z (b 1) (b 2) * gram g z (b 0) (b 3)
          - gram g z (b 0) (b 2) * gram g z (b 1) (b 3)) := fun b =>
    Filter.eventually_of_mem (hg.isOpen.mem_nhds hy) fun z hz => rmComp_eq hg hz b
  show pd (a 0) (rmComp g (Fin.tail a)) y - _ = _
  rw [pd_congr (he _), hp]
  simp only [pd_gram hg hy, rmComp_eq hg hy, cov2, Fin.sum_univ_four, Fin.sum_univ_three, Fin.tail,
    Function.update]
  simp
  ring

/-- The slots of the product of two factors with slots `Fin p` and `Fin q`, in the order given by
a bijective list. -/
noncomputable def slots {p q : ℕ} (σ : Fin (p + q) → Fin (p + q)) (h : Function.Bijective σ) :
    Fin p ⊕ Fin q ≃ Fin (p + q) :=
  finSumFinEquiv.trans (Equiv.ofBijective σ h)

/-- The norms of `dR`, `∇Ric` and `∇Rm` against that of `∇Ric°` at a point. -/
theorem tensorNorm_le (hg : IsMetricOn g U) (hy : y ∈ U) :
    let G := fun a b => ginv g a b y
    let w := TensorCalc.tensorNorm G fun a => cov g (tfRic g) a y
    TensorCalc.tensorNorm G (fun a : Fin 1 → Fin 3 => pd (a 0) (scal g) y) ≤ 18 * w ∧
      TensorCalc.tensorNorm G (fun a => cov g (ricComp g) a y) ≤ 12 * w ∧
      TensorCalc.tensorNorm G (fun a => cov g (rmComp g) a y) ≤ 63 * w := by
  intro G w
  have hG : TensorCalc.IsGram G := isGram_ginv hg hy
  set W : (Fin 3 → Fin 3) → ℝ := fun a => cov g (tfRic g) a y
  set D : (Fin 1 → Fin 3) → ℝ := fun a => pd (a 0) (scal g) y
  set gg : (Fin 2 → Fin 3) → ℝ := fun I => gram g y (I 0) (I 1)
  set A : (Fin 3 → Fin 3) → ℝ := fun a => cov g (ricComp g) a y
  have hw : 0 ≤ w := TensorCalc.tensorNorm_nonneg _
  have hgg : TensorCalc.tensorNorm G gg ≤ 7 / 4 := by
    rw [tensorNorm_gram hg hy, Real.sqrt_le_left (by norm_num)]
    norm_num
  have hgg0 : 0 ≤ TensorCalc.tensorNorm G gg := TensorCalc.tensorNorm_nonneg _
  -- the divergence of the traceless Ricci tensor
  let c : Fin 3 ≃ Option (Option (Fin 1)) := (finSuccEquiv 2).trans (finSuccEquiv 1).optionCongr
  have hdiv : D = (6 : ℝ) • TensorCalc.contr G (TensorCalc.reindex c W) := by
    funext a
    have h1 : ∀ i l, TensorCalc.reindex c W (TensorCalc.cons i (TensorCalc.cons l a)) =
        cov g (tfRic g) ![i, l, a 0] y := fun i l => by
      refine congrArg (fun b => cov g (tfRic g) b y) (funext fun s => ?_)
      fin_cases s <;> rfl
    have h2 : ∑ i, ∑ l, ginv g i l y * gram g y l (a 0) * pd i (scal g) y =
        pd (a 0) (scal g) y := by
      simp [← sum_mul, sum_ginv_mul_gram hg hy]
    have hb := contracted_bianchi hg hy (a 0)
    show pd (a 0) (scal g) y = 6 * ∑ i, ∑ l, ginv g i l y * _
    simp only [h1, cov_tfRic_eq hg hy, Matrix.cons_val, mul_sub, sum_sub_distrib, hb]
    have h3 : ∑ i, ∑ l, ginv g i l y * (pd i (scal g) y / 3 * gram g y l (a 0)) =
        pd (a 0) (scal g) y / 3 := by
      conv_rhs => rw [← h2]
      simp only [sum_div]
      exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
    rw [h3]
    ring
  have hD : TensorCalc.tensorNorm G D ≤ 18 * w := by
    rw [hdiv, TensorCalc.tensorNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    have := TensorCalc.tensorNorm_contr_le hG (TensorCalc.reindex c W)
    rw [TensorCalc.tensorNorm_reindex, Fintype.card_fin, Nat.cast_ofNat] at this
    linarith
  set X : (Fin 3 → Fin 3) → ℝ :=
    TensorCalc.reindex (slots ![0, 1, 2] (by decide)) (TensorCalc.prod D gg) with hX
  have hXa : ∀ a, X a = pd (a 0) (scal g) y * gram g y (a 1) (a 2) := fun a => rfl
  have hXn : TensorCalc.tensorNorm G X ≤ 63 / 2 * w := by
    rw [hX, TensorCalc.tensorNorm_reindex, TensorCalc.tensorNorm_prod hG]
    calc _ ≤ 18 * w * (7 / 4) := mul_le_mul hD hgg hgg0 (by positivity)
      _ = _ := by ring
  have hA : A = W + (1 / 3 : ℝ) • X := by
    funext a
    simp only [A, W, Pi.add_apply, Pi.smul_apply, hXa, smul_eq_mul, cov_tfRic_eq hg hy,
      cov_ricComp_eq]
    ring
  have hAn : TensorCalc.tensorNorm G A ≤ 23 / 2 * w := by
    rw [hA]
    refine (TensorCalc.tensorNorm_add_le hG _ _).trans ?_
    rw [TensorCalc.tensorNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    linarith
  refine ⟨hD, hAn.trans (by linarith), ?_⟩
  set B : (Fin 3 → Fin 3) → ℝ := W + (-(1 / 6) : ℝ) • X
  have hBn : TensorCalc.tensorNorm G B ≤ 25 / 4 * w := by
    refine (TensorCalc.tensorNorm_add_le hG _ _).trans ?_
    rw [TensorCalc.tensorNorm_smul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
    linarith
  set t₁ : (Fin 5 → Fin 3) → ℝ := TensorCalc.reindex
    (slots (p := 2) (q := 3) ![2, 3, 0, 1, 4] (by decide)) (TensorCalc.prod gg B) with ht₁
  set t₂ : (Fin 5 → Fin 3) → ℝ := TensorCalc.reindex
    (slots (p := 2) (q := 3) ![1, 4, 0, 2, 3] (by decide)) (TensorCalc.prod gg A) with ht₂
  set t₃ : (Fin 5 → Fin 3) → ℝ := TensorCalc.reindex
    (slots (p := 2) (q := 3) ![1, 3, 0, 2, 4] (by decide)) (TensorCalc.prod gg B) with ht₃
  set t₄ : (Fin 5 → Fin 3) → ℝ := TensorCalc.reindex
    (slots (p := 2) (q := 3) ![2, 4, 0, 1, 3] (by decide)) (TensorCalc.prod gg A) with ht₄
  have hsum : (fun a => cov g (rmComp g) a y) = t₁ + t₂ + (-1 : ℝ) • (t₃ + t₄) := by
    funext a
    have e₁ : t₁ a = gram g y (a 2) (a 3) * B ![a 0, a 1, a 4] :=
      congrArg₂ (· * ·) rfl (congrArg B (funext fun s => by fin_cases s <;> rfl))
    have e₂ : t₂ a = gram g y (a 1) (a 4) * A ![a 0, a 2, a 3] :=
      congrArg₂ (· * ·) rfl (congrArg A (funext fun s => by fin_cases s <;> rfl))
    have e₃ : t₃ a = gram g y (a 1) (a 3) * B ![a 0, a 2, a 4] :=
      congrArg₂ (· * ·) rfl (congrArg B (funext fun s => by fin_cases s <;> rfl))
    have e₄ : t₄ a = gram g y (a 2) (a 4) * A ![a 0, a 1, a 3] :=
      congrArg₂ (· * ·) rfl (congrArg A (funext fun s => by fin_cases s <;> rfl))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e₁, e₂, e₃, e₄, B, W, A, hXa,
      cov_tfRic_eq hg hy, cov_ricComp_eq, cov_rmComp_eq hg hy, Matrix.cons_val]
    ring
  have hb : ∀ (e : Fin 2 ⊕ Fin 3 ≃ Fin 5) (F : (Fin 3 → Fin 3) → ℝ) (c : ℝ),
      TensorCalc.tensorNorm G F ≤ c * w →
      TensorCalc.tensorNorm G (TensorCalc.reindex e (TensorCalc.prod gg F)) ≤ 7 / 4 * (c * w) :=
    fun e F c h => by
      rw [TensorCalc.tensorNorm_reindex, TensorCalc.tensorNorm_prod hG]
      exact mul_le_mul hgg h (TensorCalc.tensorNorm_nonneg _) (by norm_num)
  rw [hsum]
  refine (TensorCalc.tensorNorm_add_le hG _ _).trans ?_
  rw [TensorCalc.tensorNorm_smul, abs_neg, abs_one, one_mul]
  have h12 := TensorCalc.tensorNorm_add_le hG t₁ t₂
  have h34 := TensorCalc.tensorNorm_add_le hG t₃ t₄
  linarith [hb (slots (p := 2) (q := 3) ![2, 3, 0, 1, 4] (by decide)) B _ hBn,
    hb (slots (p := 2) (q := 3) ![1, 4, 0, 2, 3] (by decide)) A _ hAn,
    hb (slots (p := 2) (q := 3) ![1, 3, 0, 2, 4] (by decide)) B _ hBn,
    hb (slots (p := 2) (q := 3) ![2, 4, 0, 1, 3] (by decide)) A _ hAn]

/-- A bound of norms gives a bound of squared norms. -/
theorem inner_le_of_tensorNorm_le {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] {G : Fin 3 → Fin 3 → ℝ} (hG : TensorCalc.IsGram G) {T : (κ → Fin 3) → ℝ}
    {S : (κ' → Fin 3) → ℝ} {c : ℝ}
    (h : TensorCalc.tensorNorm G T ≤ c * TensorCalc.tensorNorm G S) :
    TensorCalc.inner G T T ≤ c ^ 2 * TensorCalc.inner G S S := by
  rw [← TensorCalc.sq_tensorNorm hG, ← TensorCalc.sq_tensorNorm hG, ← mul_pow]
  exact pow_le_pow_left₀ (TensorCalc.tensorNorm_nonneg _) h 2

/-- **The scalar curvature has `|dR|² ≤ 324 |∇Ric°|²`.** -/
theorem gradInner_scal_le (hg : IsMetricOn g U) (hy : y ∈ U) :
    gradInner g (scal g) (scal g) y ≤ 324 * compSq g (cov g (tfRic g)) y := by
  rw [← compInner_pd, compInner_eq, compSq_eq]
  exact (inner_le_of_tensorNorm_le (isGram_ginv hg hy) (tensorNorm_le hg hy).1).trans_eq
    (by norm_num)

/-- **The Ricci tensor has `|∇Ric|² ≤ 144 |∇Ric°|²`.** -/
theorem compSq_cov_ricComp_le (hg : IsMetricOn g U) (hy : y ∈ U) :
    compSq g (cov g (ricComp g)) y ≤ 144 * compSq g (cov g (tfRic g)) y := by
  rw [compSq_eq, compSq_eq]
  exact (inner_le_of_tensorNorm_le (isGram_ginv hg hy) (tensorNorm_le hg hy).2.1).trans_eq
    (by norm_num)

/-- **The curvature has `|∇Rm|² ≤ 4000 |∇Ric°|²`.** -/
theorem derivSq_one_le (hg : IsMetricOn g U) (hy : y ∈ U) :
    derivSq g 1 y ≤ 4000 * compSq g (cov g (tfRic g)) y := by
  have h0 := compSq_nonneg hg hy (cov g (tfRic g))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (by norm_num : (63 : ℝ) ^ 2 ≤ 4000) h0)
  rw [derivSq, covIter_succ, compSq_eq, compSq_eq]
  exact inner_le_of_tensorNorm_le (isGram_ginv hg hy) (tensorNorm_le hg hy).2.2

end ThreeDim

end Riemannian
