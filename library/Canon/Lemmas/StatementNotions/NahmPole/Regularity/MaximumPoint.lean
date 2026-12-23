/-
The cut-off squares of the derivatives at a maximum.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.GradeBound

/-!
# The Bernstein quantity at a maximum

For an invariant pairing the rough Laplacian of `u_k = ∑ ‖D^k Φ‖²` is `2 u_{k+1}` plus the pairing
of `D^k Φ` with its rough Laplacian.  With the cut-off `ζ = r - |z - z₀|² / r` of a ball, at a
maximum of `ζ² u_{m+1} + N u_m` this bounds `u_{m+1}` by a polynomial inequality, which leaves an
alternative: the maximum is small, or, for `m = 0` alone, large.

## Main definitions

* `KapustinWitten.StatementNotions.IsInvariantPairing`: the pairing.
* `KapustinWitten.StatementNotions.jetSq`: the sum of the squares of one order.
* `KapustinWitten.StatementNotions.cutoff`: the cut-off.

## Main results

* `KapustinWitten.StatementNotions.IsInvariantPairing.sum_frameDeriv_jetSq`: the Laplacian of `u_k`.
* `KapustinWitten.StatementNotions.IsInteriorSystem.exists_maximum_bound`: the inequality at a
  maximum.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten.StatementNotions

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {Ω : Set Coord}
  {E₀ : Coord → Matrix (Fin 4) (Fin 4) ℝ} {A Φ : Coord → Fin 4 → 𝔸}

/-- A pairing that gives the norm and is invariant under commutation with the connection. -/
structure IsInvariantPairing (Ω : Set Coord) (A : Coord → Fin 4 → 𝔸)
    (B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] ℝ) : Prop where
  symm : ∀ x y, B x y = B y x
  self : ∀ x, B x x = ‖x‖ ^ 2
  skew : ∀ z ∈ Ω ∩ upperPart, ∀ a x y,
    B (A z a * x - x * A z a) y = -B x (A z a * y - y * A z a)

theorem IsInvariantPairing.abs_pairing_le {B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] ℝ} (hB : IsInvariantPairing Ω A B)
    (x y : 𝔸) : |B x y| ≤ ‖x‖ * ‖y‖ := by
  have h1 := hB.self (x + y)
  have h2 := hB.self (x - y)
  simp only [map_add, map_sub, add_apply, sub_apply, hB.self, hB.symm y x] at h1 h2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- One derivative of order `k` of one component. -/
def jetComp (E₀ : Coord → Matrix (Fin 4) (Fin 4) ℝ) (A Φ : Coord → Fin 4 → 𝔸) (k : ℕ)
    (p : (Fin k → Fin 4) × Fin 4) : Coord → 𝔸 :=
  covIter E₀ A (List.ofFn p.1) fun w => Φ w p.2

/-- The sum of the squares of the derivatives of order `k`. -/
def jetSq (E₀ : Coord → Matrix (Fin 4) (Fin 4) ℝ) (A Φ : Coord → Fin 4 → 𝔸) (k : ℕ) (z : Coord) :
    ℝ :=
  ∑ p, ‖jetComp E₀ A Φ k p z‖ ^ 2

theorem jetSq_nonneg (k : ℕ) (z : Coord) : 0 ≤ jetSq E₀ A Φ k z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem hasJetBound_sqrt_jetSq (k : ℕ) {z : Coord} (hz : 0 ≤ z 3) :
    HasJetBound E₀ A Φ k (z 3 ^ (k + 1) * √(jetSq E₀ A Φ k z)) z := by
  rintro l rfl b
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (pow_nonneg hz _)
  have h := Finset.single_le_sum (f := fun p => ‖jetComp E₀ A Φ l.length p z‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ (l.get, b))
  simpa [jetComp, jetSq] using h

theorem jetSq_le_of_hasJetBound {k : ℕ} {M : ℝ} {z : Coord} (hz : 0 ≤ z 3)
    (h : HasJetBound E₀ A Φ k M z) :
    (z 3 ^ (k + 1)) ^ 2 * jetSq E₀ A Φ k z ≤
      Fintype.card ((Fin k → Fin 4) × Fin 4) * M ^ 2 := by
  rw [jetSq, Finset.mul_sum]
  refine (Finset.sum_le_sum fun p _ => ?_).trans
    ((Finset.sum_const (M ^ 2)).trans_le (by simp [Finset.card_univ]))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (h _ (List.length_ofFn) _) 2

theorem sum_covDeriv_jetComp (k : ℕ) (z : Coord) :
    ∑ a, ∑ p, ‖covDeriv E₀ A a (jetComp E₀ A Φ k p) z‖ ^ 2 = jetSq E₀ A Φ (k + 1) z := by
  rw [← Fintype.sum_prod_type', jetSq]
  refine Fintype.sum_equiv ((Equiv.prodAssoc _ _ _).symm.trans
    ((Fin.consEquiv fun _ => Fin 4).prodCongr (Equiv.refl _))) _ _ fun x => ?_
  obtain ⟨a, l, b⟩ := x
  simp [jetComp, covIter, List.ofFn_succ]

/-- The cut-off of the ball of radius `r` around `z₀`. -/
def cutoff (z₀ : Coord) (r : ℝ) (z : Coord) : ℝ :=
  r - (∑ μ, (z μ - z₀ μ) ^ 2) / r

variable (hs : IsInteriorSystem Ω E₀ A Φ)
include hs

theorem IsInteriorSystem.contDiffOn_jetComp (k : ℕ) (p : (Fin k → Fin 4) × Fin 4) :
    ContDiffOn ℝ ∞ (jetComp E₀ A Φ k p) (Ω ∩ upperPart) :=
  (Grade.field (List.ofFn p.1) p.2 le_rfl le_rfl).contDiffOn hs.toIsFrameData

/-- The derivatives of the cut-off along the frame. -/
theorem IsInteriorSystem.exists_cutoff_bound {K : Set Coord} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z₀ : Coord) (r : ℝ), 0 < r → r ≤ R → ∀ z ∈ K,
      (∀ μ, |z μ - z₀ μ| ≤ r) → ∀ a, |frameDeriv E₀ a (cutoff z₀ r) z| ≤ C ∧
        r * |frameDeriv E₀ a (frameDeriv E₀ a (cutoff z₀ r)) z| ≤ C := by
  have hb : ∀ g : Coord → ℝ, ContDiffOn ℝ ∞ g Ω → ∃ L, 0 ≤ L ∧ ∀ z ∈ K, |g z| ≤ L :=
    fun g hg => by
      obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn (hg.continuousOn.mono hKΩ)
      exact ⟨max L 0, le_max_right _ _, fun z hz =>
        ((Real.norm_eq_abs _).ge.trans (hL z hz)).trans (le_max_left _ _)⟩
  choose L hL0 hL using fun p : Fin 4 × Fin 4 => hb _ (hs.frame p.1 p.2)
  choose L' hL'0 hL' using fun p : Fin 4 × Fin 4 =>
    hb _ (contDiffOn_frameDeriv hs.isOpen hs.frame (hs.frame p.1 p.2) p.2)
  set S := ∑ p, (L p + L' p) with hS
  have hLS : ∀ p, L p ≤ S ∧ L' p ≤ S := fun p => by
    have := Finset.single_le_sum (f := fun q => L q + L' q)
      (fun q _ => add_nonneg (hL0 q) (hL'0 q)) (Finset.mem_univ p)
    constructor <;> linarith [hL0 p, hL'0 p]
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun q _ => add_nonneg (hL0 q) (hL'0 q)
  refine ⟨8 * S + 8 * (S * max R 0 + S ^ 2), by positivity, fun z₀ r hr hrR z hz hd a => ?_⟩
  have hcoord : ∀ (μ : Fin 4) (w : Coord),
      DifferentiableAt ℝ (fun v : Coord => v μ - z₀ μ) w :=
    fun μ w => ((differentiableAt_apply μ w).sub_const _)
  have hcd : ∀ (μ : Fin 4) (w : Coord),
      frameDeriv E₀ a (fun v : Coord => v μ - z₀ μ) w = E₀ w μ a := fun μ w => by
    simp [frameDeriv, fderiv_sub_const, (hasFDerivAt_apply μ w).fderiv, frameVec]
  have h1 : ∀ w, frameDeriv E₀ a (cutoff z₀ r) w =
      (-2 / r) * ∑ μ, E₀ w μ a * (w μ - z₀ μ) := fun w => by
    have e : cutoff z₀ r = fun v => r + (-1 / r) * ∑ μ, (v μ - z₀ μ) * (v μ - z₀ μ) := by
      funext v; simp only [cutoff, sq]; ring
    have hsum : DifferentiableAt ℝ (fun v : Coord => ∑ μ, (v μ - z₀ μ) * (v μ - z₀ μ)) w :=
      DifferentiableAt.fun_sum fun μ _ => (hcoord μ w).mul (hcoord μ w)
    rw [e, frameDeriv_add (differentiableAt_const r) (hsum.const_mul _),
      frameDeriv_mul (differentiableAt_const _) hsum,
      frameDeriv_sum _ fun μ _ => (hcoord μ w).fun_mul (hcoord μ w)]
    simp only [frameDeriv_mul (hcoord _ w) (hcoord _ w), hcd]
    simp only [frameDeriv, fderiv_fun_const, Pi.zero_apply, zero_apply, zero_mul, zero_add,
      Finset.mul_sum, Finset.sum_const_zero]
    exact Finset.sum_congr rfl fun μ _ => by ring
  have hE : ∀ μ, DifferentiableAt ℝ (fun w => E₀ w μ a) z := fun μ =>
    ((hs.frame μ a).contDiffAt (hs.isOpen.mem_nhds (hKΩ hz))).differentiableAt (by simp)
  have h2 : frameDeriv E₀ a (frameDeriv E₀ a (cutoff z₀ r)) z = (-2 / r) *
      ∑ μ, (frameDeriv E₀ a (fun w => E₀ w μ a) z * (z μ - z₀ μ) + E₀ z μ a * E₀ z μ a) := by
    rw [show frameDeriv E₀ a (cutoff z₀ r) = _ from funext h1,
      frameDeriv_mul (differentiableAt_const _)
        (DifferentiableAt.fun_sum fun μ _ => (hE μ).fun_mul (hcoord μ z)),
      frameDeriv_sum _ fun μ _ => (hE μ).fun_mul (hcoord μ z)]
    simp only [frameDeriv_mul (hE _) (hcoord _ z), hcd]
    simp [frameDeriv, fderiv_fun_const]
  have habs : ∀ f : Fin 4 → ℝ, ∀ c, (∀ μ, |f μ| ≤ c) → |∑ μ, f μ| ≤ 4 * c := fun f c h =>
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun μ _ => h μ).trans (by simp))
  have hr2 : |(-2 : ℝ) / r| = 2 / r := by rw [abs_div, abs_of_pos hr]; norm_num
  constructor
  · rw [h1, abs_mul, hr2]
    have : |∑ μ, E₀ z μ a * (z μ - z₀ μ)| ≤ 4 * (S * r) := habs _ _ fun μ => by
      rw [abs_mul]
      exact mul_le_mul ((hL (μ, a) z hz).trans (hLS _).1) (hd μ) (abs_nonneg _) hS0
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans ?_
    rw [show 2 / r * (4 * (S * r)) = 8 * S by field_simp; ring]
    have := mul_nonneg hS0 (le_max_right R 0)
    nlinarith
  · rw [h2, abs_mul, hr2]
    have : |∑ μ, (frameDeriv E₀ a (fun w => E₀ w μ a) z * (z μ - z₀ μ) +
        E₀ z μ a * E₀ z μ a)| ≤ 4 * (S * max R 0 + S * S) := habs _ _ fun μ => by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul ((hL' (μ, a) z hz).trans (hLS _).2)
          ((hd μ).trans (hrR.trans (le_max_left _ _))) (abs_nonneg _) hS0
      · rw [abs_mul]
        exact mul_le_mul ((hL (μ, a) z hz).trans (hLS _).1) ((hL (μ, a) z hz).trans (hLS _).1)
          (abs_nonneg _) hS0
    calc r * (2 / r * |_|) ≤ r * (2 / r * (4 * (S * max R 0 + S * S))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by positivity)) hr.le
      _ ≤ _ := by
          rw [show r * (2 / r * (4 * (S * max R 0 + S * S))) = 8 * (S * max R 0 + S * S) by
            field_simp; ring]
          nlinarith

variable {B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] ℝ}

theorem IsInvariantPairing.frameDeriv_jetSq (hB : IsInvariantPairing Ω A B) (k : ℕ) (a : Fin 4) :
    EqOn (frameDeriv E₀ a (jetSq E₀ A Φ k))
      (fun z => ∑ p, 2 * B (covDeriv E₀ A a (jetComp E₀ A Φ k p) z) (jetComp E₀ A Φ k p z))
      (Ω ∩ upperPart) := fun z hz => by
  have hO := hs.isOpen.inter isOpen_upperPart
  have hd : ∀ p, DifferentiableAt ℝ (jetComp E₀ A Φ k p) z := fun p =>
    ((hs.contDiffOn_jetComp k p).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  rw [show jetSq E₀ A Φ k = fun w => ∑ p, B (jetComp E₀ A Φ k p w) (jetComp E₀ A Φ k p w) from
      funext fun w => Finset.sum_congr rfl fun p _ => (hB.self _).symm,
    frameDeriv_sum _ fun p _ => (B.hasFDerivAt_of_bilinear (hd p).hasFDerivAt
      (hd p).hasFDerivAt).differentiableAt]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [frameDeriv_pairing B (hB.skew z hz a) (hd p) (hd p),
    hB.symm (jetComp E₀ A Φ k p z)]
  ring

/-- **The Laplacian of the sum of squares.** -/
theorem IsInvariantPairing.sum_frameDeriv_jetSq (hB : IsInvariantPairing Ω A B) (k : ℕ)
    {z : Coord} (hz : z ∈ Ω ∩ upperPart) :
    ∑ a, frameDeriv E₀ a (frameDeriv E₀ a (jetSq E₀ A Φ k)) z =
      2 * jetSq E₀ A Φ (k + 1) z +
        2 * ∑ p, B (roughLaplace E₀ A (jetComp E₀ A Φ k p) z) (jetComp E₀ A Φ k p z) := by
  have hO := hs.isOpen.inter isOpen_upperPart
  have hc : ∀ p a, ContDiffOn ℝ ∞ (covDeriv E₀ A a (jetComp E₀ A Φ k p)) (Ω ∩ upperPart) :=
    fun p a => contDiffOn_covDeriv hO (fun μ a => (hs.frame μ a).mono inter_subset_left)
      hs.connection (hs.contDiffOn_jetComp k p) a
  have hd : ∀ f : Coord → 𝔸, ContDiffOn ℝ ∞ f (Ω ∩ upperPart) → DifferentiableAt ℝ f z :=
    fun f hf => (hf.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  rw [← sum_covDeriv_jetComp, Finset.mul_sum, Finset.mul_sum]
  simp only [roughLaplace, map_sum, FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun p a => 2 * B _ _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [frameDeriv_congr hO (hB.frameDeriv_jetSq hs k a) a hz,
    frameDeriv_sum _ fun p _ => ((B.hasFDerivAt_of_bilinear (hd _ (hc p a)).hasFDerivAt
      (hd _ (hs.contDiffOn_jetComp k p)).hasFDerivAt).differentiableAt.const_mul 2),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hbil := (B.hasFDerivAt_of_bilinear (hd _ (hc p a)).hasFDerivAt
    (hd _ (hs.contDiffOn_jetComp k p)).hasFDerivAt).differentiableAt
  rw [frameDeriv_mul (differentiableAt_const _) hbil,
    frameDeriv_pairing B (hB.skew z hz a) (hd _ (hc p a)) (hd _ (hs.contDiffOn_jetComp k p)),
    hB.self]
  simp only [frameDeriv, fderiv_fun_const, Pi.zero_apply, zero_apply]
  ring

omit hs in
/-- The polynomial inequality leaves an alternative. -/
theorem le_or_le_of_quadratic {i C N s X X' : ℝ} (hi : i = 0 ∨ i = 1) (hC : 1 ≤ C)
    (hN : 8 * C ^ 2 ≤ N) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hX : 0 ≤ X)
    (h : s ^ 2 * X' ^ 2 + (2 * N - C) * X ^ 2 ≤
      C * s ^ 2 * X * (1 + X + i * X ^ 2 + X') + N * C * (1 + X)) :
    X ^ 2 ≤ 6 * C ^ 2 ∨ (i = 1 ∧ N ≤ 2 * C * (s * X)) := by
  have hss : s ^ 2 ≤ 1 := by nlinarith
  have hN1 : 1 ≤ N := by nlinarith
  have hC2 : C ≤ C ^ 2 := by nlinarith
  have h1 : C * s ^ 2 * X * X' ≤ s ^ 2 * X' ^ 2 + C ^ 2 * X ^ 2 / 4 := by
    nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg (X' - C * X / 2)),
      mul_nonneg (mul_nonneg (sq_nonneg C) (sq_nonneg X)) (sub_nonneg.2 hss)]
  have h2 : C * s ^ 2 * X * (1 + X) ≤ C + 2 * C * X ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hss (mul_nonneg (zero_le_one.trans hC)
      (mul_nonneg hX (add_nonneg zero_le_one hX))),
      mul_nonneg (zero_le_one.trans hC) (sq_nonneg (X - 1))]
  have h3 : N * C * X ≤ N * X ^ 2 / 2 + N * C ^ 2 / 2 := by
    nlinarith [mul_nonneg (zero_le_one.trans hN1) (sq_nonneg (X - C))]
  have h4 : (N / 2 - 3 * C - C ^ 2 / 4 + N) * X ^ 2 ≤
      C * (s ^ 2 * X) * (i * X ^ 2) + 3 * C ^ 2 * N :=
    by nlinarith [mul_le_mul_of_nonneg_left hN1 (sq_nonneg C),
      mul_le_mul_of_nonneg_right hC2 (zero_le_one.trans hN1)]
  have h5 : N * X ^ 2 ≤ C * (s ^ 2 * X) * (i * X ^ 2) + 3 * C ^ 2 * N :=
    le_trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg X)) h4
  have h6 : s ^ 2 * X ≤ s * X := by nlinarith [mul_le_mul_of_nonneg_right hs1 (mul_nonneg hs0 hX)]
  rcases hi with rfl | rfl
  · exact Or.inl (by nlinarith)
  · rcases le_or_gt (C * (s * X)) (N / 2) with h7 | h7
    · left
      nlinarith [mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left h6 (zero_le_one.trans hC)).trans h7) (sq_nonneg X)]
    · exact Or.inr ⟨rfl, by linarith⟩

omit hs in
/-- The inequality at the maximum in the scaling. -/
theorem scaled_maximum {Y ζ N T a c₁ c₀ M u w S₁ S₀ s X X' P : ℝ} (hY : 0 ≤ Y)
    (hw : s ^ 2 * X' ^ 2 = ζ ^ 2 * Y * w) (hu : X ^ 2 = Y * u)
    (k₁ : ζ ^ 2 * Y * |S₁| ≤ s ^ 2 * (c₁ * P * X)) (k₀ : Y * |S₀| ≤ c₀ * (1 + X) * M)
    (h : ζ ^ 2 * w + (2 * N - a) * u - 2 * (ζ ^ 2 * |S₁|) - 2 * (N * |S₀|) ≤ 0)
    (hN : 0 ≤ N) (hX : 0 ≤ X) (hP : 0 ≤ P) (ha : a ≤ T) (h₁ : 2 * c₁ ≤ T)
    (h₀ : 2 * (M * c₀) ≤ T) :
    s ^ 2 * X' ^ 2 + (2 * N - T) * X ^ 2 ≤ T * s ^ 2 * X * P + N * T * (1 + X) := by
  linarith [mul_nonpos_of_nonneg_of_nonpos hY h, mul_le_mul_of_nonneg_left k₀ hN,
    mul_le_mul_of_nonneg_right h₁ (mul_nonneg (mul_nonneg (sq_nonneg s) hX) hP),
    mul_le_mul_of_nonneg_right h₀ (mul_nonneg hN (add_nonneg zero_le_one hX)),
    mul_le_mul_of_nonneg_right ha (sq_nonneg X), congrArg (fun v => a * v) hu,
    congrArg (fun v => N * v) hu]

/-- The Laplacian at a maximum of the cut-off quantity. -/
theorem IsInvariantPairing.laplace_at_maximum (hB : IsInvariantPairing Ω A B) (m : ℕ) {z₀ z : Coord}
    {r Cc N : ℝ} (hzO : z ∈ Ω ∩ upperPart) (hCc : 0 ≤ Cc) (hN0 : 0 ≤ N)
    (hcut : ∀ a, |frameDeriv E₀ a (cutoff z₀ r) z| ≤ Cc ∧
      r * |frameDeriv E₀ a (frameDeriv E₀ a (cutoff z₀ r)) z| ≤ Cc)
    (hζ0 : 0 ≤ cutoff z₀ r z) (hζr : cutoff z₀ r z ≤ r)
    (hmax : IsLocalMax
      (fun w => cutoff z₀ r w ^ 2 * jetSq E₀ A Φ (m + 1) w + N * jetSq E₀ A Φ m w) z) :
    cutoff z₀ r z ^ 2 * jetSq E₀ A Φ (m + 2) z +
        (2 * N - (8 * Cc + 64 * Cc ^ 2)) * jetSq E₀ A Φ (m + 1) z -
      2 * (cutoff z₀ r z ^ 2 * |∑ p, B (roughLaplace E₀ A (jetComp E₀ A Φ (m + 1) p) z)
        (jetComp E₀ A Φ (m + 1) p z)|) -
      2 * (N * |∑ p, B (roughLaplace E₀ A (jetComp E₀ A Φ m p) z) (jetComp E₀ A Φ m p z)|) ≤
      0 := by
  have hO := hs.isOpen.inter isOpen_upperPart
  have hE : ∀ μ a, ContDiffOn ℝ ∞ (fun z => E₀ z μ a) (Ω ∩ upperPart) :=
    fun μ a => (hs.frame μ a).mono inter_subset_left
  set ζ := cutoff z₀ r with hζdef
  have hζs : ContDiffOn ℝ ∞ ζ (Ω ∩ upperPart) := by
    unfold ζ cutoff; fun_prop
  have hus : ∀ k, ContDiffOn ℝ ∞ (jetSq E₀ A Φ k) (Ω ∩ upperPart) := fun k => by
    rw [show jetSq E₀ A Φ k = fun w => ∑ p, B (jetComp E₀ A Φ k p w) (jetComp E₀ A Φ k p w) from
      funext fun w => Finset.sum_congr rfl fun p _ => (hB.self _).symm]
    exact ContDiffOn.sum fun p _ =>
      ((B.contDiff.comp_contDiffOn (hs.contDiffOn_jetComp k p)).clm_apply
        (hs.contDiffOn_jetComp k p))
  have hda : ∀ {g : Coord → ℝ}, ContDiffOn ℝ ∞ g (Ω ∩ upperPart) → ∀ w ∈ Ω ∩ upperPart,
      DifferentiableAt ℝ g w := fun hg w hw =>
    (hg.contDiffAt (hO.mem_nhds hw)).differentiableAt (by simp)
  set u := jetSq E₀ A Φ (m + 1)
  have hζ2 := hζs.mul hζs
  have hfun : (fun w => ζ w ^ 2 * u w + N * jetSq E₀ A Φ m w) =
      fun w => ζ w * ζ w * u w + N * jetSq E₀ A Φ m w := by funext w; ring
  rw [hfun] at hmax
  have hP := (hζ2.mul (hus (m + 1))).add (contDiffOn_const (c := N) |>.mul (hus m))
  have htest := fun a => (frameDeriv_eq_zero_and_nonpos hO hE hP hzO hmax a).2
  have hd1 : ∀ a w, w ∈ Ω ∩ upperPart →
      frameDeriv E₀ a (fun w => ζ w * ζ w * u w + N * jetSq E₀ A Φ m w) w =
        2 * ζ w * frameDeriv E₀ a ζ w * u w + ζ w * ζ w * frameDeriv E₀ a u w +
          N * frameDeriv E₀ a (jetSq E₀ A Φ m) w := fun a w hw => by
    rw [frameDeriv_add ((hda hζ2 w hw).fun_mul (hda (hus _) w hw))
        ((differentiableAt_const N).fun_mul (hda (hus m) w hw)),
      frameDeriv_mul (hda hζ2 w hw) (hda (hus _) w hw),
      frameDeriv_mul (hda hζs w hw) (hda hζs w hw),
      frameDeriv_mul (differentiableAt_const N) (hda (hus m) w hw)]
    simp only [frameDeriv, fderiv_fun_const, Pi.zero_apply, zero_apply]
    ring
  have hd2 : ∀ a, frameDeriv E₀ a
      (frameDeriv E₀ a (fun w => ζ w * ζ w * u w + N * jetSq E₀ A Φ m w)) z =
      (2 * frameDeriv E₀ a ζ z ^ 2 + 2 * ζ z * frameDeriv E₀ a (frameDeriv E₀ a ζ) z) * u z +
        4 * ζ z * frameDeriv E₀ a ζ z * frameDeriv E₀ a u z +
        ζ z * ζ z * frameDeriv E₀ a (frameDeriv E₀ a u) z +
        N * frameDeriv E₀ a (frameDeriv E₀ a (jetSq E₀ A Φ m)) z := fun a => by
    have hDζ := hda (contDiffOn_frameDeriv hO hE hζs a) z hzO
    have hDu := hda (contDiffOn_frameDeriv hO hE (hus (m + 1)) a) z hzO
    have hDv := hda (contDiffOn_frameDeriv hO hE (hus m) a) z hzO
    have hz1 := hda hζs z hzO
    have hu1 := hda (hus (m + 1)) z hzO
    rw [frameDeriv_congr hO (fun w hw => hd1 a w hw) a hzO,
      frameDeriv_add (((((differentiableAt_const (2 : ℝ)).fun_mul hz1).fun_mul hDζ).fun_mul
        hu1).fun_add ((hz1.fun_mul hz1).fun_mul hDu))
        ((differentiableAt_const N).fun_mul hDv),
      frameDeriv_add ((((differentiableAt_const (2 : ℝ)).fun_mul hz1).fun_mul hDζ).fun_mul hu1)
        ((hz1.fun_mul hz1).fun_mul hDu),
      frameDeriv_mul (((differentiableAt_const (2 : ℝ)).fun_mul hz1).fun_mul hDζ) hu1,
      frameDeriv_mul ((differentiableAt_const (2 : ℝ)).fun_mul hz1) hDζ,
      frameDeriv_mul (differentiableAt_const (2 : ℝ)) hz1,
      frameDeriv_mul (hz1.fun_mul hz1) hDu, frameDeriv_mul hz1 hz1,
      frameDeriv_mul (differentiableAt_const N) hDv]
    simp only [frameDeriv, fderiv_fun_const, Pi.zero_apply, zero_apply]
    ring
  have hcross : ∀ a, -(ζ z * ζ z * ∑ p, ‖covDeriv E₀ A a (jetComp E₀ A Φ (m + 1) p) z‖ ^ 2) -
      16 * Cc ^ 2 * u z ≤ 4 * ζ z * frameDeriv E₀ a ζ z * frameDeriv E₀ a u z := fun a => by
    rw [hB.frameDeriv_jetSq hs (m + 1) a hzO]
    simp only [u, jetSq, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have h1 := hB.abs_pairing_le (covDeriv E₀ A a (jetComp E₀ A Φ (m + 1) p) z)
      (jetComp E₀ A Φ (m + 1) p z)
    have h2 : |frameDeriv E₀ a ζ z| ≤ Cc := (hcut a).1
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 (abs_nonneg _) hCc) hζ0
    rw [← abs_mul] at h3
    nlinarith [neg_abs_le (frameDeriv E₀ a ζ z * B (covDeriv E₀ A a (jetComp E₀ A Φ (m + 1) p) z)
      (jetComp E₀ A Φ (m + 1) p z)), sq_nonneg (ζ z * ‖covDeriv E₀ A a
        (jetComp E₀ A Φ (m + 1) p) z‖ - 4 * Cc * ‖jetComp E₀ A Φ (m + 1) p z‖)]
  have hfirst : ∀ a, -(2 * Cc * u z) ≤
      (2 * frameDeriv E₀ a ζ z ^ 2 + 2 * ζ z * frameDeriv E₀ a (frameDeriv E₀ a ζ) z) * u z :=
    fun a => by
      have h2 : r * |frameDeriv E₀ a (frameDeriv E₀ a ζ) z| ≤ Cc := (hcut a).2
      have h3 := mul_le_mul_of_nonneg_right hζr (abs_nonneg (frameDeriv E₀ a (frameDeriv E₀ a ζ) z))
      have h4 := mul_le_mul_of_nonneg_left
        (neg_abs_le (frameDeriv E₀ a (frameDeriv E₀ a ζ) z)) hζ0
      have h5 : -(2 * Cc) ≤
          2 * frameDeriv E₀ a ζ z ^ 2 + 2 * ζ z * frameDeriv E₀ a (frameDeriv E₀ a ζ) z := by
        nlinarith [sq_nonneg (frameDeriv E₀ a ζ z)]
      have := mul_le_mul_of_nonneg_right h5 (jetSq_nonneg (m + 1) z : 0 ≤ u z)
      linarith
  have htot := Finset.sum_nonpos fun a (_ : a ∈ Finset.univ) => htest a
  rw [Finset.sum_congr rfl fun a _ => hd2 a] at htot
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at htot
  rw [hB.sum_frameDeriv_jetSq hs m hzO, hB.sum_frameDeriv_jetSq hs (m + 1) hzO] at htot
  have hc := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hcross a
  have hf := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hfirst a
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    sum_covDeriv_jetComp, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hc
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hf
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hc hf
  linarith [mul_le_mul_of_nonneg_left
    (neg_abs_le (∑ p, B (roughLaplace E₀ A (jetComp E₀ A Φ (m + 1) p) z)
      (jetComp E₀ A Φ (m + 1) p z))) (sq_nonneg (ζ z)),
    mul_le_mul_of_nonneg_left
      (neg_abs_le (∑ p, B (roughLaplace E₀ A (jetComp E₀ A Φ m p) z) (jetComp E₀ A Φ m p z))) hN0]

/-- The pairing of the derivatives of order `k` with their rough Laplacians. -/
theorem IsInvariantPairing.exists_pairing_bound (hB : IsInvariantPairing Ω A B) {K : Set Coord}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {m : ℕ} {M : ℝ}
    (hM : ∀ z ∈ K ∩ upperPart, ∀ j ≤ m, HasJetBound E₀ A Φ j M z) {k : ℕ} (hk : k ≤ m + 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ K ∩ upperPart, ∀ X X' u : ℝ, 0 ≤ X → 0 ≤ X' → 0 ≤ u →
      HasJetBound E₀ A Φ (m + 1) X z → HasJetBound E₀ A Φ (m + 2) X' z →
      HasJetBound E₀ A Φ k u z →
      z 3 ^ (2 * k + 4) *
          |∑ p, B (roughLaplace E₀ A (jetComp E₀ A Φ k p) z) (jetComp E₀ A Φ k p z)| ≤
        c * (1 + firstTier m (k + 3) (k + 1) X + secondTier m (k + 3) (k + 1) X') * u := by
  choose C hC e using fun p : (Fin k → Fin 4) × Fin 4 =>
    (hs.grade_laplace p.2 (List.ofFn p.1)).exists_bound hK hKΩ hM
      (by rw [List.length_ofFn]; omega) (by rw [List.length_ofFn]; omega)
  refine ⟨∑ p, C p, Finset.sum_nonneg fun p _ => hC p,
    fun z hz X X' u hX hX' hu hb hb' hbu => ?_⟩
  have hy : 0 < z 3 := hz.2
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  refine (mul_le_mul_of_nonneg_left (hB.abs_pairing_le _ _) (by positivity)).trans ?_
  have h1 := e p z hz X X' hX hX' hb hb'
  rw [List.length_ofFn] at h1
  calc z 3 ^ (2 * k + 4) * (‖roughLaplace E₀ A (jetComp E₀ A Φ k p) z‖ * ‖jetComp E₀ A Φ k p z‖)
      = z 3 ^ (k + 3) * ‖roughLaplace E₀ A (jetComp E₀ A Φ k p) z‖ *
        (z 3 ^ (k + 1) * ‖jetComp E₀ A Φ k p z‖) := by ring
    _ ≤ _ := mul_le_mul h1 (hbu _ (List.length_ofFn) _) (by positivity)
        (le_trans (by positivity) h1)

/-- **The inequality at a maximum.**  With the derivatives of order at most `m` bounded, at a
maximum of `ζ² u_{m+1} + N u_m` inside the ball, in the scaling either `u_{m+1}` is small or, for
`m = 0` alone, `ζ² u_{m+1}` is of the size `N²`. -/
theorem IsInteriorSystem.exists_maximum_bound (hB : IsInvariantPairing Ω A B) {K : Set Coord}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {m : ℕ} {M : ℝ}
    (hM : ∀ z ∈ K ∩ upperPart, ∀ j ≤ m, HasJetBound E₀ A Φ j M z) (R : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N, 8 * C ^ 2 ≤ N → ∀ (z₀ : Coord) (r : ℝ) (z : Coord), 0 < r → r ≤ R →
      z ∈ K ∩ upperPart → (∀ μ, |z μ - z₀ μ| ≤ r) → r ≤ z 3 → 0 ≤ cutoff z₀ r z →
      cutoff z₀ r z ≤ r →
      IsLocalMax (fun w => cutoff z₀ r w ^ 2 * jetSq E₀ A Φ (m + 1) w + N * jetSq E₀ A Φ m w) z →
      (z 3 ^ (m + 2)) ^ 2 * jetSq E₀ A Φ (m + 1) z ≤ 6 * C ^ 2 ∨
        (m = 0 ∧ N ^ 2 ≤
          4 * C ^ 2 * (cutoff z₀ r z ^ 2 * (z 3 ^ (m + 1)) ^ 2 * jetSq E₀ A Φ (m + 1) z)) := by
  obtain ⟨Cc, hCc, hcut⟩ := hs.exists_cutoff_bound hK hKΩ R
  obtain ⟨c₁, hc₁, e₁⟩ := hB.exists_pairing_bound hs hK hKΩ hM (le_refl (m + 1))
  obtain ⟨c₀, hc₀, e₀⟩ := hB.exists_pairing_bound hs hK hKΩ hM (Nat.le_succ m)
  set T := 1 + 8 * Cc + 64 * Cc ^ 2 + 2 * c₁ + 2 * (max M 0 * c₀) with hT
  have hM0 : 0 ≤ max M 0 * c₀ := by positivity
  have hT1 : 1 ≤ T := by linarith [sq_nonneg Cc]
  have hTc : 8 * Cc + 64 * Cc ^ 2 ≤ T := by linarith
  have hTc₁ : 2 * c₁ ≤ T := by linarith [sq_nonneg Cc]
  have hTc₀ : 2 * (max M 0 * c₀) ≤ T := by linarith [sq_nonneg Cc]
  clear_value T
  refine ⟨T, hT1, fun N hN z₀ r z hr hrR hz hd hry hζ0 hζr hmax => ?_⟩
  have hy : 0 < z 3 := hz.2
  have hzO : z ∈ Ω ∩ upperPart := ⟨hKΩ hz.1, hz.2⟩
  have hN0 : 0 ≤ N := (by positivity : (0 : ℝ) ≤ 8 * T ^ 2).trans hN
  have htot := hB.laplace_at_maximum hs m hzO hCc hN0 (fun a => hcut z₀ r hr hrR z hz.1 hd a)
    hζ0 hζr hmax
  set ζ := cutoff z₀ r
  set u := jetSq E₀ A Φ (m + 1)
  set S₁ := ∑ p, B (roughLaplace E₀ A (jetComp E₀ A Φ (m + 1) p) z) (jetComp E₀ A Φ (m + 1) p z)
  set S₀ := ∑ p, B (roughLaplace E₀ A (jetComp E₀ A Φ m p) z) (jetComp E₀ A Φ m p z)
  set w := jetSq E₀ A Φ (m + 2) z
  set X := z 3 ^ (m + 2) * √(u z) with hXdef
  set X' := z 3 ^ (m + 3) * √w with hX'def
  set s := ζ z / z 3 with hsdef
  have hXsq : X ^ 2 = (z 3 ^ (m + 2)) ^ 2 * u z := by
    rw [hXdef, mul_pow, Real.sq_sqrt (jetSq_nonneg _ _)]
  have hX'sq : s ^ 2 * X' ^ 2 = ζ z ^ 2 * (z 3 ^ (m + 2)) ^ 2 * w := by
    rw [hX'def, hsdef, div_pow, mul_pow, Real.sq_sqrt (show 0 ≤ w from jetSq_nonneg _ _),
      pow_succ (z 3) (m + 2)]
    field_simp
  have hX0 : 0 ≤ X := by positivity
  have hX'0 : 0 ≤ X' := by positivity
  set i : ℝ := if m = 0 then 1 else 0 with hidef
  have hS₁ : z 3 ^ (2 * m + 6) * |S₁| ≤ c₁ * (1 + X + i * X ^ 2 + X') * X := by
    have h := e₁ z hz X X' X hX0 hX'0 hX0 (hasJetBound_sqrt_jetSq (m + 1) hy.le)
      (hasJetBound_sqrt_jetSq (m + 2) hy.le) (hasJetBound_sqrt_jetSq (m + 1) hy.le)
    have ht : 1 + firstTier m (m + 1 + 3) (m + 1 + 1) X + secondTier m (m + 1 + 3) (m + 1 + 1) X' =
        1 + X + i * X ^ 2 + X' := by
      unfold firstTier secondTier i
      split_ifs <;> first | (exfalso; omega) | ring
    rwa [ht, show 2 * (m + 1) + 4 = 2 * m + 6 by omega] at h
  have hS₀ : z 3 ^ (2 * m + 4) * |S₀| ≤ c₀ * (1 + X) * max M 0 := by
    have h := e₀ z hz X X' (max M 0) hX0 hX'0 (le_max_right _ _)
      (hasJetBound_sqrt_jetSq (m + 1) hy.le) (hasJetBound_sqrt_jetSq (m + 2) hy.le)
      fun l hl b => (hM z hz m le_rfl l hl b).trans (le_max_left _ _)
    have ht : 1 + firstTier m (m + 3) (m + 1) X + secondTier m (m + 3) (m + 1) X' = 1 + X := by
      unfold firstTier secondTier
      split_ifs <;> first | (exfalso; omega) | ring
    rwa [ht] at h
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := (div_le_one hy).2 (hζr.trans hry)
  have hi0 : 0 ≤ i := by unfold i; split_ifs <;> norm_num
  have main : s ^ 2 * X' ^ 2 + (2 * N - T) * X ^ 2 ≤
      T * s ^ 2 * X * (1 + X + i * X ^ 2 + X') + N * T * (1 + X) := by
    have k1 : ζ z ^ 2 * (z 3 ^ (m + 2)) ^ 2 * |S₁| ≤
        s ^ 2 * (c₁ * (1 + X + i * X ^ 2 + X') * X) := by
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hS₁ (sq_nonneg s))
      rw [hsdef, div_pow, show 2 * m + 6 = (m + 2) + (m + 2) + 2 by omega, pow_add, pow_add]
      field_simp
      ring
    have k0 : (z 3 ^ (m + 2)) ^ 2 * |S₀| ≤ c₀ * (1 + X) * max M 0 :=
      le_of_eq_of_le (by rw [← pow_mul]; congr 2; omega) hS₀
    exact scaled_maximum (sq_nonneg _) hX'sq hXsq k1 k0 htot hN0 hX0 (by positivity)
      hTc hTc₁ hTc₀
  rcases le_or_le_of_quadratic (by unfold i; split_ifs <;> simp) hT1 hN hs0 hs1 hX0
    main with h | ⟨h1, h2⟩
  · exact Or.inl (hXsq ▸ h)
  · have hm : m = 0 := by by_contra hm; simp [i, hm] at h1
    refine Or.inr ⟨hm, ?_⟩
    have h3 := pow_le_pow_left₀ hN0 h2 2
    rw [mul_pow, mul_pow, mul_pow] at h3
    have h4 : s ^ 2 * X ^ 2 = ζ z ^ 2 * (z 3 ^ (m + 1)) ^ 2 * u z := by
      rw [hsdef, div_pow, hXsq, pow_succ (z 3) (m + 1)]
      field_simp
    rw [h4] at h3
    linarith

end KapustinWitten.StatementNotions

end
