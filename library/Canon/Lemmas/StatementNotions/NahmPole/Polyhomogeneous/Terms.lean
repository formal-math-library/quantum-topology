/-
Complex terms of expansions at the boundary.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Conormal
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Terms of expansions

Scalar expansions at the boundary are written with the complex terms `y ^ γ (log y) ^ p c(x)`, whose
real parts are the terms of `KapustinWitten.IsPolyhomogeneousOn`.  They are conormal of every order
below `Re γ`, derivatives and products of finite sums of them are such sums, and `y ∂_y + r` can be
inverted on them.

## Main definitions

* `KapustinWitten.boundaryBox U Y`: the coordinates over `U` with `|y| < Y`.
* `KapustinWitten.complexTerm γ p c`: a term.
* `KapustinWitten.termSubmodule U`: the finite sums of terms with coefficients smooth on `U`.

## Main results

* `KapustinWitten.isConormal_complexTerm`: the order of a term.
* `KapustinWitten.exists_solution_complexTerm`: a solution of `(y ∂_y + r) u` equal to a term.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten

/-- The coordinates over `U` at height less than `Y` in absolute value. -/
def boundaryBox (U : Set (Fin 3 → ℝ)) (Y : ℝ) : Set Coord := {z | Fin.init z ∈ U ∧ |z 3| < Y}

/-- The projection to the tangential coordinates. -/
def tangentialProj : Coord →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj a.castSucc

/-- Its values. -/
theorem tangentialProj_apply (z : Coord) : tangentialProj z = Fin.init z := rfl

/-- The vertical vector has no tangential part. -/
theorem tangentialProj_normal : (Fin.init (Pi.single 3 1 : Coord) : Fin 3 → ℝ) = 0 :=
  funext fun a => Pi.single_eq_of_ne (M := fun _ : Fin 4 => ℝ)
    (show a.castSucc ≠ (3 : Fin 4) from (Fin.castSucc_lt_last a).ne) _

/-- A tangential vector is its own tangential part. -/
theorem tangentialProj_tangential (a : Fin 3) :
    (Fin.init (Pi.single a.castSucc 1 : Coord) : Fin 3 → ℝ) = Pi.single a 1 :=
  funext fun b => by simp [Fin.init, Pi.single_apply]

/-- The box is open over an open set. -/
theorem isOpen_boundaryBox {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) (Y : ℝ) :
    IsOpen (boundaryBox U Y) :=
  (hU.preimage tangentialProj.continuous).inter
    (isOpen_lt (continuous_apply 3).abs continuous_const)

/-- The term `y ^ γ (log y) ^ p c(x)`. -/
def complexTerm (γ : ℂ) (p : ℕ) (c : (Fin 3 → ℝ) → ℂ) (z : Coord) : ℂ :=
  Complex.exp (γ * Real.log (z 3)) * (Real.log (z 3) : ℂ) ^ p * c (Fin.init z)

/-- The absolute value of the power. -/
theorem norm_exp_mul_log (γ : ℂ) {y : ℝ} (hy : 0 < y) :
    ‖Complex.exp (γ * Real.log y)‖ = y ^ γ.re := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos hy]
  congr 1
  simp [mul_comm]

/-- A product of two terms. -/
theorem complexTerm_mul (γ γ' : ℂ) (p p' : ℕ) (c c' : (Fin 3 → ℝ) → ℂ) (z : Coord) :
    complexTerm γ p c z * complexTerm γ' p' c' z =
      complexTerm (γ + γ') (p + p') (fun x => c x * c' x) z := by
  simp only [complexTerm, add_mul, Complex.exp_add, pow_add]
  ring

variable {U : Set (Fin 3 → ℝ)} {Y : ℝ} {c : (Fin 3 → ℝ) → ℂ}

/-- A term is smooth for `y > 0`. -/
theorem contDiffAt_complexTerm (γ : ℂ) (p : ℕ) (hU : IsOpen U) (hc : ContDiffOn ℝ ∞ c U)
    {z : Coord} (hz : Fin.init z ∈ U) (hy : 0 < z 3) :
    ContDiffAt ℝ ∞ (complexTerm γ p c) z := by
  have hl : ContDiffAt ℝ ∞ (fun w : Coord => (Real.log (w 3) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z
      ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.log hy.ne')
  exact (((Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.comp z (contDiffAt_const.mul hl)).mul
    (hl.pow p)).mul ((hc.contDiffAt (hU.mem_nhds hz)).comp z tangentialProj.contDiff.contDiffAt)

/-- The derivative of a term along `y ∂_y`. -/
theorem normalDeriv_complexTerm (γ : ℂ) (p : ℕ) (hU : IsOpen U) (hc : ContDiffOn ℝ ∞ c U)
    {z : Coord} (hz : Fin.init z ∈ U) (hy : 0 < z 3) :
    conormalDeriv [3] (complexTerm γ p c) z =
      complexTerm γ p (fun x => γ * c x) z + complexTerm γ (p - 1) (fun x => (p : ℂ) * c x) z := by
  set L : Coord →L[ℝ] ℂ := Complex.ofRealCLM.comp
    ((z 3)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)
  have hl : HasFDerivAt (fun w : Coord => (Real.log (w 3) : ℂ)) L z :=
    Complex.ofRealCLM.hasFDerivAt.comp z ((hasFDerivAt_apply (3 : Fin 4) z).log hy.ne')
  have hd := (((hl.const_mul γ).cexp).mul (hl.pow p)).mul
    (((hc.contDiffAt (hU.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.comp z tangentialProj.hasFDerivAt)
  simp only [conormalDeriv]
  rw [show fderiv ℝ (complexTerm γ p c) z = _ from hd.fderiv]
  simp [L, tangentialProj_apply, tangentialProj_normal, complexTerm, Complex.real_smul]
  have hne : (z 3 : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  field_simp
  ring

/-- The derivative of a term along the boundary. -/
theorem tangentDeriv_complexTerm (γ : ℂ) (p : ℕ) (hU : IsOpen U) (hc : ContDiffOn ℝ ∞ c U)
    (a : Fin 3) {z : Coord} (hz : Fin.init z ∈ U) (hy : 0 < z 3) :
    conormalDeriv [a.castSucc] (complexTerm γ p c) z =
      complexTerm γ p (fun x => fderiv ℝ c x (Pi.single a 1)) z := by
  set L : Coord →L[ℝ] ℂ := Complex.ofRealCLM.comp
    ((z 3)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)
  have hl : HasFDerivAt (fun w : Coord => (Real.log (w 3) : ℂ)) L z :=
    Complex.ofRealCLM.hasFDerivAt.comp z ((hasFDerivAt_apply (3 : Fin 4) z).log hy.ne')
  have hd := (((hl.const_mul γ).cexp).mul (hl.pow p)).mul
    (((hc.contDiffAt (hU.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.comp z tangentialProj.hasFDerivAt)
  have ha : (3 : Fin 4) ≠ a.castSucc := (Fin.castSucc_lt_last a).ne'
  simp only [conormalDeriv, if_neg (Ne.symm ha)]
  rw [show fderiv ℝ (complexTerm γ p c) z = _ from hd.fderiv]
  simp [L, tangentialProj_tangential, tangentialProj_apply, complexTerm, ha]

/-- A power of the logarithm is bounded by any negative power, on bounded intervals. -/
theorem exists_abs_log_pow_le (p : ℕ) {δ : ℝ} (hδ : 0 < δ) (B : ℝ) :
    ∃ C : ℝ, ∀ y, 0 < y → y ≤ B → |Real.log y| ^ p ≤ C * y ^ (-δ) := by
  have hq : 0 < δ / (p + 1) := div_pos hδ (by positivity)
  set B' := max B 1
  set C₀ := 1 / (δ / (p + 1)) + |Real.log B'| * B' ^ (δ / (p + 1))
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨C₀ ^ p * B' ^ (δ - δ / (p + 1) * p), fun y hy hyB => ?_⟩
  have hyB' : y ≤ B' := hyB.trans (le_max_left _ _)
  have h1 : |Real.log y| * y ^ (δ / (p + 1)) ≤ C₀ := by
    rcases le_or_gt y 1 with h | h
    · have := Real.abs_log_mul_self_rpow_lt y _ hy h hq
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy _)] at this
      exact this.le.trans (le_add_of_nonneg_right (by positivity))
    · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      refine mul_le_mul ?_ (Real.rpow_le_rpow hy.le hyB' hq.le) (by positivity) (abs_nonneg _)
      rw [abs_of_pos (Real.log_pos h)]
      exact (Real.log_le_log hy hyB').trans (le_abs_self _)
  have h2 : |Real.log y| ^ p * y ^ (δ / (p + 1) * p) ≤ C₀ ^ p := by
    rw [Real.rpow_mul_natCast hy.le, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 p
  have h3 : y ^ (δ - δ / (p + 1) * p) ≤ B' ^ (δ - δ / (p + 1) * p) := by
    refine Real.rpow_le_rpow hy.le hyB' (sub_nonneg.2 ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  rw [Real.rpow_neg hy.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hy _)]
  calc |Real.log y| ^ p * y ^ δ
      = |Real.log y| ^ p * y ^ (δ / (p + 1) * p) * y ^ (δ - δ / (p + 1) * p) := by
        rw [mul_assoc, ← Real.rpow_add hy, add_sub_cancel]
    _ ≤ _ := mul_le_mul h2 h3 (Real.rpow_nonneg hy.le _) (by positivity)

/-- **The order of a term.**  A term is conormal of every order below the real part of its
exponent. -/
theorem isConormal_complexTerm (hU : IsOpen U) (γ : ℂ) (p : ℕ) (hc : ContDiffOn ℝ ∞ c U) {M : ℝ}
    (hM : M < γ.re) : IsConormal M (boundaryBox U Y) (complexTerm γ p c) := by
  intro n
  have hW := isOpen_boundaryBox hU Y
  induction n generalizing p c with
  | zero =>
    refine ⟨fun z hz => contDiffAt_complexTerm γ p hU hc hz.1.1 hz.2, fun l hl K hK hKW => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_apply 3).continuousOn
    obtain ⟨C, hC⟩ := (hK.image tangentialProj.continuous).exists_bound_of_continuousOn
      (hc.continuousOn.mono (image_subset_iff.2 fun z hz => (hKW hz).1))
    obtain ⟨L, hL⟩ := exists_abs_log_pow_le p (sub_pos.2 hM) B
    refine ⟨max L 0 * max C 0, fun z hz => ?_⟩
    have hy : 0 < z 3 := hz.2
    simp only [conormalDeriv, complexTerm, norm_mul, norm_pow, norm_exp_mul_log γ hy,
      Complex.norm_real, Real.norm_eq_abs]
    have h1 := (hL _ hy ((le_abs_self _).trans (hB z hz.1))).trans
      (mul_le_mul_of_nonneg_right (le_max_left L 0) (Real.rpow_nonneg hy.le _))
    have h2 : ‖c (Fin.init z)‖ ≤ max C 0 :=
      (hC _ ⟨z, hz.1, rfl⟩).trans (le_max_left _ _)
    calc z 3 ^ γ.re * |Real.log (z 3)| ^ p * ‖c (Fin.init z)‖
        ≤ z 3 ^ γ.re * (max L 0 * z 3 ^ (-(γ.re - M))) * max C 0 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hy.le _)) h2 (norm_nonneg _)
            (mul_nonneg (Real.rpow_nonneg hy.le _)
              (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hy.le _)))
      _ = max L 0 * max C 0 * (z 3 ^ γ.re * z 3 ^ (-(γ.re - M))) := by ring
      _ = _ := by rw [← Real.rpow_add hy]; ring_nf
  | succ n ih =>
    refine isConormalUpTo_succ.2 ⟨(ih p hc).of_le (Nat.zero_le _), fun μ => ?_⟩
    induction μ using Fin.lastCases with
    | last =>
      exact ((ih p (contDiffOn_const.mul hc)).add hW (ih (p - 1) (contDiffOn_const.mul hc))).congr
        hW fun z hz => (normalDeriv_complexTerm γ p hU hc hz.1.1 hz.2).symm
    | cast a =>
      exact (ih p (c := fun x => fderiv ℝ c x (Pi.single a 1))
        (((hc.fderiv_of_isOpen hU le_rfl)).clm_apply contDiffOn_const)).congr
        hW fun z hz => (tangentDeriv_complexTerm γ p hU hc a hz.1.1 hz.2).symm

/-- The finite sums of terms with coefficients smooth on `U`, as functions on `y > 0` over `U`. -/
def termSubmodule (U : Set (Fin 3 → ℝ)) : Submodule ℂ (Coord → ℂ) :=
  Submodule.span ℂ {f | ∃ γ p c, ContDiffOn ℝ ∞ c U ∧ f = complexTerm γ p c}

/-- A term is a finite sum of terms. -/
theorem complexTerm_mem (γ : ℂ) (p : ℕ) (hc : ContDiffOn ℝ ∞ c U) :
    complexTerm γ p c ∈ termSubmodule U :=
  Submodule.subset_span ⟨γ, p, c, hc, rfl⟩

/-- Products of finite sums of terms are such sums. -/
theorem mul_mem_termSubmodule {f g : Coord → ℂ} (hf : f ∈ termSubmodule U)
    (hg : g ∈ termSubmodule U) : f * g ∈ termSubmodule U := by
  induction hf using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
  | mem x hx =>
    obtain ⟨γ, p, c, hc, rfl⟩ := hx
    induction hg using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
    | mem y hy =>
      obtain ⟨γ', p', c', hc', rfl⟩ := hy
      rw [show complexTerm γ p c * complexTerm γ' p' c' = _ from
        funext (complexTerm_mul γ γ' p p' c c')]
      exact complexTerm_mem _ _ (hc.mul hc')

/-- Finite sums of terms are smooth for `y > 0` and conormal of some order. -/
theorem exists_isConormal_of_mem_termSubmodule (hU : IsOpen U) {f : Coord → ℂ}
    (hf : f ∈ termSubmodule U) : ∃ M : ℝ, IsConormal M (boundaryBox U Y) f := by
  induction hf using Submodule.span_induction with
  | zero => exact ⟨0, IsConormal.zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨M', hM'⟩ := hy
    exact ⟨min M M', (hM.mono (min_le_left _ _)).add (isOpen_boundaryBox hU Y)
      (hM'.mono (min_le_right _ _))⟩
  | smul r x _ hx =>
    obtain ⟨M, hM⟩ := hx
    exact ⟨M, hM.clm (isOpen_boundaryBox hU Y) (ContinuousLinearMap.mul ℝ ℂ r)⟩
  | mem x hx =>
    obtain ⟨γ, p, c, hc, rfl⟩ := hx
    exact ⟨γ.re - 1, isConormal_complexTerm hU γ p hc (by linarith)⟩

/-- Finite sums of terms are smooth for `y > 0` over `U`. -/
theorem contDiffAt_of_mem_termSubmodule (hU : IsOpen U) {f : Coord → ℂ}
    (hf : f ∈ termSubmodule U) {z : Coord} (hz : z ∈ tangentialProj ⁻¹' U ∩ upperPart) :
    ContDiffAt ℝ ∞ f z := by
  obtain ⟨M, hM⟩ := exists_isConormal_of_mem_termSubmodule (Y := |z 3| + 1) hU hf
  exact (hM 0).1 z ⟨⟨hz.1, lt_add_one _⟩, hz.2⟩

/-- Conormal derivatives of finite sums of terms are such sums, where `y > 0` over `U`. -/
theorem exists_deriv_mem_termSubmodule (hU : IsOpen U) (μ : Fin 4) {f : Coord → ℂ}
    (hf : f ∈ termSubmodule U) : ∃ g ∈ termSubmodule U,
      EqOn (conormalDeriv [μ] f) g (tangentialProj ⁻¹' U ∩ upperPart) := by
  have hO := (hU.preimage tangentialProj.continuous).inter isOpen_upperPart
  have hsm : ∀ {f : Coord → ℂ}, f ∈ termSubmodule U → ∀ z ∈ tangentialProj ⁻¹' U ∩ upperPart,
      ContDiffAt ℝ ∞ f z := fun hf _ hz => contDiffAt_of_mem_termSubmodule hU hf hz
  induction hf using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _, fun z _ => by simp [conormalDeriv]⟩
  | add x y hxm hym hx hy =>
    obtain ⟨gx, hgx, ex⟩ := hx
    obtain ⟨gy, hgy, ey⟩ := hy
    exact ⟨gx + gy, add_mem hgx hgy, (conormalDeriv_add hO (hsm hxm) (hsm hym) [μ]).trans
      fun z hz => congrArg₂ (· + ·) (ex hz) (ey hz)⟩
  | smul r x hxm hx =>
    obtain ⟨gx, hgx, ex⟩ := hx
    exact ⟨r • gx, Submodule.smul_mem _ r hgx,
      (conormalDeriv_clm hO (hsm hxm) (ContinuousLinearMap.mul ℝ ℂ r) [μ]).trans
        fun z hz => congrArg (r * ·) (ex hz)⟩
  | mem x hx =>
    obtain ⟨γ, p, c, hc, rfl⟩ := hx
    induction μ using Fin.lastCases with
    | last =>
      exact ⟨_, add_mem (complexTerm_mem γ p (contDiffOn_const.mul hc))
        (complexTerm_mem γ (p - 1) (contDiffOn_const.mul hc)),
        fun z hz => normalDeriv_complexTerm γ p hU hc hz.1 hz.2⟩
    | cast a =>
      exact ⟨_, complexTerm_mem γ p ((hc.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const),
        fun z hz => tangentDeriv_complexTerm γ p hU hc a hz.1 hz.2⟩

/-- **Inverting `y ∂_y + r` on a term.** -/
theorem exists_solution_complexTerm (hU : IsOpen U) (r γ : ℂ) (p : ℕ) (hc : ContDiffOn ℝ ∞ c U) :
    ∃ u ∈ termSubmodule U, EqOn (fun z => conormalDeriv [3] u z + r * u z) (complexTerm γ p c)
      (tangentialProj ⁻¹' U ∩ upperPart) := by
  have hsm : ∀ {γ : ℂ} {p : ℕ} {c : (Fin 3 → ℝ) → ℂ}, ContDiffOn ℝ ∞ c U →
      ∀ z ∈ tangentialProj ⁻¹' U ∩ upperPart, ContDiffAt ℝ ∞ (complexTerm γ p c) z :=
    fun hc z hz => contDiffAt_complexTerm _ _ hU hc hz.1 hz.2
  by_cases h0 : γ + r = 0
  · have hc' : ContDiffOn ℝ ∞ (fun x => ((p : ℂ) + 1)⁻¹ * c x) U := contDiffOn_const.mul hc
    refine ⟨_, complexTerm_mem γ (p + 1) hc', fun z hz => ?_⟩
    simp only []
    rw [normalDeriv_complexTerm γ (p + 1) hU hc' hz.1 hz.2]
    simp only [complexTerm, eq_neg_of_add_eq_zero_right h0]
    push_cast [Nat.add_sub_cancel]
    have : (p : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero p
    field_simp
    ring
  induction p generalizing c with
  | zero =>
    have hc' : ContDiffOn ℝ ∞ (fun x => (γ + r)⁻¹ * c x) U := contDiffOn_const.mul hc
    refine ⟨_, complexTerm_mem γ 0 hc', fun z hz => ?_⟩
    simp only []
    rw [normalDeriv_complexTerm γ 0 hU hc' hz.1 hz.2]
    simp only [complexTerm, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    field_simp
  | succ p ih =>
    have hc' : ContDiffOn ℝ ∞ (fun x => (γ + r)⁻¹ * c x) U := contDiffOn_const.mul hc
    obtain ⟨u, hu, hueq⟩ := ih (c := fun x => -(((p : ℂ) + 1) * ((γ + r)⁻¹ * c x)))
      (contDiffOn_const.mul hc').neg
    refine ⟨_, add_mem (complexTerm_mem γ (p + 1) hc') hu, fun z hz => ?_⟩
    have hO := (hU.preimage tangentialProj.continuous).inter isOpen_upperPart
    have hadd := conormalDeriv_add hO (hsm (γ := γ) (p := p + 1) hc')
      (fun w hw => contDiffAt_of_mem_termSubmodule hU hu hw) [3] hz
    have hu' := hueq hz
    simp only [Pi.add_def] at hadd hu' ⊢
    rw [hadd, normalDeriv_complexTerm γ (p + 1) hU hc' hz.1 hz.2]
    rw [← eq_sub_iff_add_eq] at hu'
    rw [hu']
    simp only [complexTerm, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- `y ∂_y + r` can be inverted on finite sums of terms. -/
theorem exists_solution_termSubmodule (hU : IsOpen U) (r : ℂ) {g : Coord → ℂ}
    (hg : g ∈ termSubmodule U) : ∃ u ∈ termSubmodule U,
      EqOn (fun z => conormalDeriv [3] u z + r * u z) g (tangentialProj ⁻¹' U ∩ upperPart) := by
  have hO := (hU.preimage tangentialProj.continuous).inter isOpen_upperPart
  have hsm : ∀ {f : Coord → ℂ}, f ∈ termSubmodule U → ∀ z ∈ tangentialProj ⁻¹' U ∩ upperPart,
      ContDiffAt ℝ ∞ f z := fun hf _ hz => contDiffAt_of_mem_termSubmodule hU hf hz
  induction hg using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _, fun z _ => by simp [conormalDeriv]⟩
  | add x y _ _ hx hy =>
    obtain ⟨ux, hux, ex⟩ := hx
    obtain ⟨uy, huy, ey⟩ := hy
    refine ⟨ux + uy, add_mem hux huy, fun z hz => ?_⟩
    have := conormalDeriv_add hO (hsm hux) (hsm huy) [3] hz
    simp only [Pi.add_apply, ← ex hz, ← ey hz]
    rw [show (ux + uy) = fun z => ux z + uy z from rfl, this]
    ring
  | smul s x _ hx =>
    obtain ⟨ux, hux, ex⟩ := hx
    refine ⟨s • ux, Submodule.smul_mem _ s hux, fun z hz => ?_⟩
    have := conormalDeriv_clm hO (hsm hux) (ContinuousLinearMap.mul ℝ ℂ s) [3] hz
    simp only [ContinuousLinearMap.mul_apply'] at this
    simp only [Pi.smul_apply, smul_eq_mul, ← ex hz]
    rw [show (s • ux) = fun z => s * ux z from rfl, this]
    ring
  | mem x hx =>
    obtain ⟨γ, p, c, hc, rfl⟩ := hx
    exact exists_solution_complexTerm hU r γ p hc

end KapustinWitten
