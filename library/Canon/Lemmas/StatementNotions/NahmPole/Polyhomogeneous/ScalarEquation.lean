/-
The equation `y ∂_y ρ + r ρ = g` near the boundary.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Terms
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# The scalar equation at the boundary

A conormal solution of `(y ∂_y + r) ρ = g` with `g` conormal of order `b` is, for `b + r < 0`,
conormal of order `b`, and, for `b + r > 0`, the sum of `L(x) y ^ (-r)` with `L` smooth and such a
function.

## Main definitions

* `KapustinWitten.IsScalarSolution`: a conormal solution.
* `KapustinWitten.boundaryValue`: the limit of `y ^ r ρ`.

## Main results

* `KapustinWitten.IsScalarSolution.isConormal`: the case `b + r < 0`.
* `KapustinWitten.IsScalarSolution.isConormal_sub`: the case `0 < b + r`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten

/-- Conormal derivatives commute. -/
theorem conormalDeriv_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Coord → E}
    {z : Coord} (hf : ContDiffAt ℝ ∞ f z) {a : Fin 4} (ha : a ≠ 3) :
    conormalDeriv [3, a] f z = conormalDeriv [a, 3] f z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
  have hd1 : DifferentiableAt ℝ (fun w => fderiv ℝ f w (Pi.single 3 1)) z :=
    hd.clm_apply (differentiableAt_const _)
  simp only [conormalDeriv, if_neg ha, if_true, one_smul]
  rw [fderiv_fun_smul (hasFDerivAt_apply (3 : Fin 4) z).differentiableAt hd1,
    fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
  simp [(hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) (3 : Fin 4) z).fderiv, Ne.symm ha,
    (hf.isSymmSndFDerivAt (by simpa using WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))).eq
      (Pi.single (3 : Fin 4) 1) (Pi.single a 1)]

/-- A conormal solution of `(y ∂_y + r) ρ = g` with a conormal right hand side of order `b`. -/
structure IsScalarSolution (U : Set (Fin 3 → ℝ)) (Y r σ b : ℝ) (ρ g : Coord → ℂ) : Prop where
  conormal : IsConormal σ (boundaryBox U Y) ρ
  conormal_rhs : IsConormal b (boundaryBox U Y) g
  equation : EqOn (fun z => conormalDeriv [3] ρ z + (r : ℂ) * ρ z) g (boundaryBox U Y ∩ upperPart)

variable {U : Set (Fin 3 → ℝ)} {Y r σ b : ℝ} {ρ g : Coord → ℂ}

/-- A tangential derivative of a solution is one. -/
theorem IsScalarSolution.tangential (hU : IsOpen U) (h : IsScalarSolution U Y r σ b ρ g)
    (a : Fin 3) : IsScalarSolution U Y r σ b (conormalDeriv [a.castSucc] ρ)
      (conormalDeriv [a.castSucc] g) := by
  refine ⟨h.conormal.deriv _, h.conormal_rhs.deriv _, fun z hz => ?_⟩
  have hO := (isOpen_boundaryBox hU Y).inter isOpen_upperPart
  have hsm := (h.conormal 0).1
  rw [← conormalDeriv_congr hO h.equation [a.castSucc] hz]
  rw [conormalDeriv_add hO (fun w hw => contDiffAt_conormalDeriv (hsm w hw) [3])
    (fun w hw => contDiffAt_const.mul (hsm w hw)) [a.castSucc] hz]
  have h3 := conormalDeriv_comm (hsm z hz)
    (show a.castSucc ≠ (3 : Fin 4) from (Fin.castSucc_lt_last a).ne)
  have hcl := conormalDeriv_clm hO hsm (ContinuousLinearMap.mul ℝ ℂ (r : ℂ)) [a.castSucc] hz
  simp only [ContinuousLinearMap.mul_apply'] at hcl
  simp only [hcl]
  rw [← conormalDeriv_append [3] a.castSucc ρ, ← conormalDeriv_append [a.castSucc] 3 ρ]
  exact congrArg (· + _) h3

/-- The solution times `y ^ r` along a vertical line. -/
def weightedValue (r : ℝ) (ρ : Coord → ℂ) (x : Fin 3 → ℝ) (y : ℝ) : ℂ :=
  y ^ r • ρ (Fin.snoc x y)

/-- The height of a point over `x`. -/
theorem snoc_height (x : Fin 3 → ℝ) (y : ℝ) : (Fin.snoc x y : Coord) 3 = y :=
  Fin.snoc_last (α := fun _ : Fin 4 => ℝ) y x

/-- The vertical line. -/
theorem hasDerivAt_snoc (x : Fin 3 → ℝ) (y : ℝ) :
    HasDerivAt (fun s : ℝ => (Fin.snoc x s : Coord)) (Pi.single 3 1) y := by
  refine hasDerivAt_pi.2 fun μ => ?_
  induction μ using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact (hasDerivAt_id y).congr_deriv (by simp [show (3 : Fin 4) = Fin.last 3 from rfl])
  | cast a =>
    simp only [Fin.snoc_castSucc]
    exact (hasDerivAt_const y _).congr_deriv
      (Pi.single_eq_of_ne (M := fun _ : Fin 4 => ℝ)
        (show a.castSucc ≠ (3 : Fin 4) from (Fin.castSucc_lt_last a).ne) _).symm

/-- The weighted value of a solution varies by at most a power of the height. -/
theorem IsScalarSolution.exists_weightedValue_sub_le (h : IsScalarSolution U Y r σ b ρ g)
    (he : b + r ≠ 0) {X : Set (Fin 3 → ℝ)} (hX : IsCompact X)
    (hXU : X ⊆ U) {y₀ : ℝ} (hy₀ : y₀ < Y) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ X, ∀ t s, 0 < t → t ≤ s → s ≤ y₀ →
      ‖weightedValue r ρ x s - weightedValue r ρ x t‖ ≤
        C / (b + r) * (s ^ (b + r) - t ^ (b + r)) := by
  have hK : IsCompact
      ((fun p : (Fin 3 → ℝ) × ℝ => (Fin.snoc p.1 p.2 : Coord)) '' (X ×ˢ Icc 0 y₀)) :=
    (hX.prod isCompact_Icc).image (continuous_pi fun μ => by
      induction μ using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact continuous_snd
      | cast a => simp only [Fin.snoc_castSucc]; exact (continuous_apply a).comp continuous_fst)
  have hKW : (fun p : (Fin 3 → ℝ) × ℝ => (Fin.snoc p.1 p.2 : Coord)) '' (X ×ˢ Icc 0 y₀) ⊆
      boundaryBox U Y := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨by simpa [Fin.init_snoc] using hXU hx, by
      simp only [snoc_height, abs_of_nonneg hy.1]; linarith [hy.2]⟩
  obtain ⟨C, hC⟩ := (h.conormal_rhs 0).2 [] le_rfl _ hK hKW
  refine ⟨max C 0, le_max_right _ _, fun x hx t s ht hts hsy => ?_⟩
  set e := b + r
  have hpt : ∀ u ∈ Icc t s,
      (Fin.snoc x u : Coord) ∈ (boundaryBox U Y ∩ upperPart : Set Coord) := fun u hu =>
    ⟨hKW ⟨(x, u), ⟨hx, ⟨ht.le.trans hu.1, hu.2.trans hsy⟩⟩, rfl⟩, by
      simpa [upperPart, snoc_height] using ht.trans_le hu.1⟩
  have hd : ∀ u ∈ Icc t s,
      HasDerivAt (weightedValue r ρ x) (u ^ (r - 1) • g (Fin.snoc x u)) u := fun u hu => by
    have hu0 : 0 < u := ht.trans_le hu.1
    have h1 := (((h.conormal 0).1 _ (hpt u hu)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_snoc x u)
    refine ((Real.hasDerivAt_rpow_const (Or.inl hu0.ne')).smul h1).congr_deriv ?_
    rw [← h.equation (hpt u hu)]
    have e1 : u ^ (r - 1) * u = u ^ r := by rw [← Real.rpow_add_one hu0.ne', sub_add_cancel]
    simp only [conormalDeriv, if_true, snoc_height, Function.comp_apply, Complex.real_smul, ← e1]
    push_cast
    ring
  have hB : ∀ u ∈ Icc t s, HasDerivAt (fun v => max C 0 / e * (v ^ e - t ^ e))
      (max C 0 * u ^ (e - 1)) u := fun u hu => by
    refine (((Real.hasDerivAt_rpow_const (p := e) (Or.inl (ht.trans_le hu.1).ne')).sub_const
      (t ^ e)).const_mul (max C 0 / e)).congr_deriv ?_
    field_simp
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun u => weightedValue r ρ x u - weightedValue r ρ x t)
    (fun u hu => ((hd u hu).continuousAt.sub continuousAt_const).continuousWithinAt)
    (fun u hu => ((hd u (Ico_subset_Icc_self hu)).sub_const _).hasDerivWithinAt)
    (by simp) (fun u hu => (hB u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hB u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    (fun u hu => by
      have hu0 : 0 < u := ht.trans_le hu.1
      have hg := hC _ ⟨⟨(x, u), ⟨hx, ⟨hu0.le, hu.2.le.trans hsy⟩⟩, rfl⟩,
        (hpt u (Ico_subset_Icc_self hu)).2⟩
      simp only [conormalDeriv, snoc_height] at hg
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
      refine (mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
        (Real.rpow_nonneg hu0.le _))) (Real.rpow_nonneg hu0.le _)).trans_eq ?_
      rw [mul_left_comm, ← Real.rpow_add hu0]
      simp only [e]
      ring_nf)
    (right_mem_Icc.2 hts)

/-- **The case `b + r < 0`.** -/
theorem IsScalarSolution.isConormal (hU : IsOpen U) (hY : 0 < Y)
    (h : IsScalarSolution U Y r σ b ρ g) (he : b + r < 0) :
    IsConormal b (boundaryBox U Y) ρ := by
  have hW := isOpen_boundaryBox hU Y
  intro n
  induction n generalizing ρ g with
  | zero =>
    refine ⟨(h.conormal 0).1, fun l hl K hK hKW => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, by simp⟩
    obtain ⟨z₁, hz₁, hmax⟩ := hK.exists_isMaxOn hne (continuous_apply 3).abs.continuousOn
    set y₀ := (|z₁ 3| + Y) / 2
    have hlt : |z₁ 3| < Y := (hKW hz₁).2
    have hy₀ : 0 < y₀ := by simp only [y₀]; linarith [abs_nonneg (z₁ 3)]
    have hy₀Y : y₀ < Y := by simp only [y₀]; linarith
    set X := tangentialProj '' K
    have hX : IsCompact X := hK.image tangentialProj.continuous
    have hXU : X ⊆ U := image_subset_iff.2 fun z hz => (hKW hz).1
    obtain ⟨C, hC0, hC⟩ := h.exists_weightedValue_sub_le he.ne hX hXU hy₀Y
    have hcont : ContinuousOn (fun x => weightedValue r ρ x y₀) X :=
      continuousOn_of_forall_continuousAt fun x hx => ((((h.conormal 0).1 (Fin.snoc x y₀)
        ⟨⟨by simpa [Fin.init_snoc] using hXU hx, by rwa [snoc_height, abs_of_pos hy₀]⟩, by
          simpa [upperPart, snoc_height] using hy₀⟩).continuousAt).comp
        (f := fun x : Fin 3 → ℝ => (Fin.snoc x y₀ : Coord))
        (continuous_pi fun μ => by
          induction μ using Fin.lastCases with
          | last => simp only [Fin.snoc_last]; exact continuous_const
          | cast a =>
            simp only [Fin.snoc_castSucc]
            exact continuous_apply a).continuousAt).const_smul
        (y₀ ^ r)
    obtain ⟨B, hB⟩ := hX.exists_bound_of_continuousOn hcont
    refine ⟨max B 0 / y₀ ^ (b + r) + C / -(b + r), fun z hz => ?_⟩
    have hy : 0 < z 3 := hz.2
    have hyy : z 3 ≤ y₀ := by
      have h1 : |z 3| ≤ |z₁ 3| := hmax hz.1
      simp only [y₀]; linarith [le_abs_self (z 3)]
    have hxX : Fin.init z ∈ X := ⟨z, hz.1, rfl⟩
    have h2 := hC _ hxX _ _ hy hyy le_rfl
    have hzz : (Fin.snoc (Fin.init z) (z 3) : Coord) = z := Fin.snoc_init_self z
    have h3 : z 3 ^ r * ‖ρ z‖ ≤ max B 0 + C / -(b + r) * z 3 ^ (b + r) := by
      have h4 : ‖weightedValue r ρ (Fin.init z) (z 3)‖ = z 3 ^ r * ‖ρ z‖ := by
        rw [weightedValue, norm_smul, hzz, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos hy _)]
      rw [← h4]
      refine (norm_le_norm_add_norm_sub' _ (weightedValue r ρ (Fin.init z) y₀)).trans
        (add_le_add ((hB _ hxX).trans (le_max_left _ _)) ?_)
      rw [norm_sub_rev]
      refine h2.trans ?_
      rw [div_neg, neg_mul]
      have h5 : C / (b + r) * y₀ ^ (b + r) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos hC0 he.le)
          (Real.rpow_nonneg hy₀.le _)
      linarith [mul_sub (C / (b + r)) (y₀ ^ (b + r)) (z 3 ^ (b + r))]
    have h5 : max B 0 ≤ max B 0 / y₀ ^ (b + r) * z 3 ^ (b + r) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hy₀ _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hy hyy he.le) (le_max_right _ _)
    simp only [conormalDeriv]
    have h6 : z 3 ^ r * ‖ρ z‖ ≤
        (max B 0 / y₀ ^ (b + r) + C / -(b + r)) * z 3 ^ b * z 3 ^ r := by
      rw [mul_assoc, ← Real.rpow_add hy, add_mul]; linarith
    rw [mul_comm (z 3 ^ r) ‖ρ z‖] at h6
    exact le_of_mul_le_mul_right h6 (Real.rpow_pos_of_pos hy _)
  | succ n ih =>
    refine isConormalUpTo_succ.2 ⟨(ih h).of_le (Nat.zero_le _), fun μ => ?_⟩
    induction μ using Fin.lastCases with
    | last =>
      refine ((h.conormal_rhs n).add hW
        ((ih h).clm hW (ContinuousLinearMap.mul ℝ ℂ (-(r : ℂ))))).congr hW fun z hz => ?_
      simp only [ContinuousLinearMap.mul_apply', ← h.equation hz]
      rw [show (Fin.last 3 : Fin 4) = 3 from rfl]
      ring
    | cast a => exact ih (h.tangential hU a)

/-- The limit of `y ^ r ρ` at the boundary. -/
def boundaryValue (Y r : ℝ) (ρ : Coord → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  limUnder atTop fun n : ℕ => weightedValue r ρ x (Y / ((n : ℝ) + 2))

/-- The rate of convergence to the boundary value. -/
theorem IsScalarSolution.exists_boundaryValue_sub_le (hY : 0 < Y)
    (h : IsScalarSolution U Y r σ b ρ g) (he : 0 < b + r) {X : Set (Fin 3 → ℝ)}
    (hX : IsCompact X) (hXU : X ⊆ U) {y₀ : ℝ} (hy₀ : y₀ < Y) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ X, ∀ y, 0 < y → y ≤ y₀ →
      ‖weightedValue r ρ x y - boundaryValue Y r ρ x‖ ≤ C * y ^ (b + r) := by
  set y₁ := max y₀ (Y / 2)
  have hy₁ : y₁ < Y := max_lt hy₀ (half_lt_self hY)
  obtain ⟨C, hC0, hC⟩ := h.exists_weightedValue_sub_le he.ne' hX hXU hy₁
  refine ⟨C / (b + r), div_nonneg hC0 he.le, fun x hx y hy hyy => ?_⟩
  have hC' : ∀ t s, 0 < t → t ≤ s → s ≤ y₁ →
      ‖weightedValue r ρ x s - weightedValue r ρ x t‖ ≤ C / (b + r) * s ^ (b + r) := by
    intro t s ht hts hsy
    refine (hC x hx t s ht hts hsy).trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg hC0 he.le))
    linarith [Real.rpow_nonneg ht.le (b + r)]
  set u : ℕ → ℝ := fun n => Y / ((n : ℝ) + 2)
  have hu0 : ∀ n, 0 < u n := fun n => by positivity
  have hu_anti : ∀ {n m}, n ≤ m → u m ≤ u n := fun {n m} hnm => by
    simp only [u]; gcongr
  have hu1 : ∀ n, u n ≤ y₁ := fun n => (hu_anti (Nat.zero_le n)).trans
    (le_of_eq_of_le (by simp [u]) (le_max_right _ _))
  have hulim : Tendsto u atTop (𝓝 0) := Tendsto.const_div_atTop
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) Y
  have hpow : Tendsto (fun n => C / (b + r) * u n ^ (b + r)) atTop (𝓝 0) := by
    simpa [Real.zero_rpow he.ne'] using
      ((Real.continuousAt_rpow_const (0 : ℝ) _ (Or.inr he.le)).tendsto.comp hulim).const_mul
        (C / (b + r))
  have hcauchy : CauchySeq fun n => weightedValue r ρ x (u n) := by
    refine cauchySeq_of_le_tendsto_0' (fun n => C / (b + r) * u n ^ (b + r)) (fun n m hnm => ?_)
      hpow
    rw [dist_eq_norm]
    exact hC' _ _ (hu0 m) (hu_anti hnm) (hu1 n)
  have hlim : Tendsto (fun n => weightedValue r ρ x (u n)) atTop (𝓝 (boundaryValue Y r ρ x)) :=
    hcauchy.tendsto_limUnder
  refine le_of_tendsto (tendsto_const_nhds.sub hlim).norm ?_
  filter_upwards [hulim.eventually (gt_mem_nhds hy)] with n hn
  exact hC' _ _ (hu0 n) hn.le (hyy.trans (le_max_left _ _))

/-- The derivative of the weighted value along the boundary. -/
theorem hasFDerivAt_weightedValue {x : Fin 3 → ℝ} {y : ℝ}
    (hρ : DifferentiableAt ℝ ρ (Fin.snoc x y)) :
    HasFDerivAt (fun x => weightedValue r ρ x y)
      (∑ a : Fin 3, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).smulRight
        (weightedValue r (conormalDeriv [a.castSucc] ρ) x y)) x := by
  let J : (Fin 3 → ℝ) →L[ℝ] Coord :=
    ∑ a, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).smulRight
      (Pi.single a.castSucc 1 : Coord)
  have hJ : HasFDerivAt (fun x : Fin 3 → ℝ => (Fin.snoc x y : Coord)) J x := by
    have he : (fun x : Fin 3 → ℝ => (Fin.snoc x y : Coord)) = fun x => J x + Pi.single 3 y := by
      funext x μ
      induction μ using Fin.lastCases with
      | last => simp [J, snoc_height, show (Fin.last 3 : Fin 4) = 3 from rfl,
          fun a : Fin 3 => Pi.single_eq_of_ne (M := fun _ : Fin 4 => ℝ)
            (show (3 : Fin 4) ≠ a.castSucc from (Fin.castSucc_lt_last a).ne') (1 : ℝ)]
      | cast b => simp [J, Pi.single_apply,
          show b.castSucc ≠ (3 : Fin 4) from (Fin.castSucc_lt_last b).ne]
    rw [he]
    exact J.hasFDerivAt.add_const _
  refine ((hρ.hasFDerivAt.comp x hJ).const_smul (y ^ r)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [J, weightedValue, conormalDeriv, Finset.smul_sum, map_sum, mul_left_comm,
    fun a : Fin 3 => show a.castSucc ≠ (3 : Fin 4) from (Fin.castSucc_lt_last a).ne]

/-- The derivative of the boundary value. -/
theorem IsScalarSolution.hasFDerivAt_boundaryValue (hU : IsOpen U) (hY : 0 < Y)
    (h : IsScalarSolution U Y r σ b ρ g) (he : 0 < b + r) {x : Fin 3 → ℝ} (hx : x ∈ U) :
    HasFDerivAt (boundaryValue Y r ρ)
      (∑ a : Fin 3, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).smulRight
        (boundaryValue Y r (conormalDeriv [a.castSucc] ρ) x)) x := by
  obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  have hX : IsCompact (Metric.closedBall x R) := isCompact_closedBall _ _
  set u : ℕ → ℝ := fun n => Y / ((n : ℝ) + 2)
  have hu0 : ∀ n, 0 < u n := fun n => by positivity
  have hu1 : ∀ n, u n ≤ Y / 2 := fun n => by
    simp only [u]; gcongr; linarith [n.cast_nonneg (α := ℝ)]
  have hulim : Tendsto u atTop (𝓝 0) := Tendsto.const_div_atTop
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) Y
  have hpow : ∀ C, Tendsto (fun n => C * u n ^ (b + r)) atTop (𝓝 0) := fun C => by
    simpa [Real.zero_rpow he.ne'] using
      ((Real.continuousAt_rpow_const (0 : ℝ) _ (Or.inr he.le)).tendsto.comp hulim).const_mul C
  choose C hC0 hC using fun a : Fin 3 =>
    (h.tangential hU a).exists_boundaryValue_sub_le hY he hX hRU (half_lt_self hY)
  obtain ⟨C₀, -, hC₀⟩ := h.exists_boundaryValue_sub_le hY he hX hRU (half_lt_self hY)
  refine hasFDerivAt_of_tendstoUniformlyOn (l := atTop) (s := Metric.ball x R)
    (f := fun n x => weightedValue r ρ x (u n))
    (f' := fun n x => ∑ a : Fin 3, (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => ℝ) a).smulRight
        (weightedValue r (conormalDeriv [a.castSucc] ρ) x (u n)))
    (g' := fun x => ∑ a : Fin 3, (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => ℝ) a).smulRight (boundaryValue Y r (conormalDeriv [a.castSucc] ρ) x))
    Metric.isOpen_ball ?_ (fun n x' hx' => ?_) (fun x' hx' => ?_) (Metric.mem_ball_self hR)
  · set pr := fun a : Fin 3 => ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a‖
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [(hpow (∑ a, pr a * C a)).eventually (gt_mem_nhds hη)] with n hn x' hx'
    rw [dist_comm, dist_eq_norm, ← Finset.sum_sub_distrib]
    refine lt_of_le_of_lt ((norm_sum_le _ _).trans ?_) hn
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (norm_nonneg _) (hC0 a)) (Real.rpow_nonneg (hu0 n).le _)) fun v => ?_
    simp only [sub_apply, ContinuousLinearMap.smulRight_apply, ← smul_sub, norm_smul]
    calc _ ≤ (pr a * ‖v‖) * (C a * u n ^ (b + r)) :=
          mul_le_mul (ContinuousLinearMap.le_opNorm _ v)
            (hC a x' (Metric.ball_subset_closedBall hx') _ (hu0 n) (hu1 n)) (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
  · refine hasFDerivAt_weightedValue
      (((h.conormal 0).1 _ ⟨⟨?_, ?_⟩, ?_⟩).differentiableAt (by simp))
    · simpa [Fin.init_snoc] using hRU (Metric.ball_subset_closedBall hx')
    · rw [snoc_height, abs_of_pos (hu0 n)]; linarith [hu1 n]
    · simpa [upperPart, snoc_height] using hu0 n
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _)
      (fun n => hC₀ x' (Metric.ball_subset_closedBall hx') _ (hu0 n) (hu1 n)) (hpow C₀)

/-- The boundary value is smooth. -/
theorem IsScalarSolution.contDiffOn_boundaryValue (hU : IsOpen U) (hY : 0 < Y)
    (h : IsScalarSolution U Y r σ b ρ g) (he : 0 < b + r) :
    ContDiffOn ℝ ∞ (boundaryValue Y r ρ) U := by
  refine contDiffOn_infty.2 fun n => ?_
  induction n generalizing ρ g with
  | zero =>
    exact contDiffOn_zero.2 fun x hx =>
      (h.hasFDerivAt_boundaryValue hU hY he hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 from by push_cast; rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx =>
      (h.hasFDerivAt_boundaryValue hU hY he hx).differentiableAt.differentiableWithinAt,
      fun hn => absurd hn (WithTop.natCast_ne_top n), ?_⟩
    refine ContDiffOn.congr (ContDiffOn.sum (s := Finset.univ) fun a _ =>
      (contDiffOn_const (c := ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 3 => ℝ) a)).smulRight (ih (h.tangential hU a)))
      fun x hx => ?_
    exact (h.hasFDerivAt_boundaryValue hU hY he hx).fderiv

/-- **The case `0 < b + r`.** -/
theorem IsScalarSolution.isConormal_sub (hU : IsOpen U) (hY : 0 < Y)
    (h : IsScalarSolution U Y r σ b ρ g) (he : 0 < b + r) :
    IsConormal b (boundaryBox U Y)
      fun z => ρ z - complexTerm (-r : ℂ) 0 (boundaryValue Y r ρ) z := by
  have hW := isOpen_boundaryBox hU Y
  have hO := hW.inter isOpen_upperPart
  have hterm : ∀ {c : (Fin 3 → ℝ) → ℂ} {z : Coord}, 0 < z 3 →
      complexTerm (-r : ℂ) 0 c z = (z 3 ^ (-r) : ℝ) • c (Fin.init z) := fun {c z} hz => by
    rw [complexTerm, pow_zero, mul_one, Complex.real_smul, Real.rpow_def_of_pos hz,
      Complex.ofReal_exp]
    push_cast
    ring_nf
  intro n
  induction n generalizing ρ g with
  | zero =>
    have hL := h.contDiffOn_boundaryValue hU hY he
    refine ⟨fun z hz => ((h.conormal 0).1 z hz).sub
      (contDiffAt_complexTerm _ _ hU hL hz.1.1 hz.2), fun l hl K hK hKW => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, by simp⟩
    obtain ⟨z₁, hz₁, hmax⟩ := hK.exists_isMaxOn hne (continuous_apply 3).abs.continuousOn
    obtain ⟨C, -, hC⟩ := h.exists_boundaryValue_sub_le hY he
      (hK.image tangentialProj.continuous) (image_subset_iff.2 fun z hz => (hKW hz).1)
      (hKW hz₁).2
    refine ⟨C, fun z hz => ?_⟩
    have hy : 0 < z 3 := hz.2
    have hh := hC _ ⟨z, hz.1, rfl⟩ (z 3) hy ((le_abs_self _).trans (hmax hz.1))
    rw [tangentialProj_apply, weightedValue,
      show (Fin.snoc (Fin.init z) (z 3) : Coord) = z from Fin.snoc_init_self z] at hh
    simp only [conormalDeriv, hterm hy]
    have e1 : ρ z - (z 3 ^ (-r)) • boundaryValue Y r ρ (Fin.init z) =
        (z 3 ^ (-r)) • (z 3 ^ r • ρ z - boundaryValue Y r ρ (Fin.init z)) := by
      rw [smul_sub, smul_smul, ← Real.rpow_add hy, neg_add_cancel, Real.rpow_zero, one_smul]
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hy _)]
    refine (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hy.le _)).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add hy]
    ring_nf
  | succ n ih =>
    have hL := h.contDiffOn_boundaryValue hU hY he
    refine isConormalUpTo_succ.2 ⟨(ih h).of_le (Nat.zero_le _), fun μ => ?_⟩
    set T := complexTerm (-r : ℂ) 0 (boundaryValue Y r ρ)
    have hT : ∀ z ∈ boundaryBox U Y ∩ upperPart, ContDiffAt ℝ ∞ T z := fun z hz =>
      contDiffAt_complexTerm _ _ hU hL hz.1.1 hz.2
    have hsub : ∀ z ∈ boundaryBox U Y ∩ upperPart,
        conormalDeriv [μ] (fun w => ρ w - T w) z =
          conormalDeriv [μ] ρ z - conormalDeriv [μ] T z := fun z hz => by
      simp only [conormalDeriv]
      rw [fderiv_fun_sub (((h.conormal 0).1 z hz).differentiableAt (by simp))
        ((hT z hz).differentiableAt (by simp))]
      simp [smul_sub]
    induction μ using Fin.lastCases with
    | last =>
      refine ((h.conormal_rhs n).add hW
        ((ih h).clm hW (ContinuousLinearMap.mul ℝ ℂ (-(r : ℂ))))).congr hW fun z hz => ?_
      have h3 : (Fin.last 3 : Fin 4) = 3 := rfl
      rw [h3] at hsub ⊢
      rw [hsub z hz, normalDeriv_complexTerm _ 0 hU hL hz.1.1 hz.2]
      simp only [ContinuousLinearMap.mul_apply', ← h.equation hz, complexTerm]
      push_cast
      ring
    | cast a =>
      refine (ih (h.tangential hU a)).congr hW fun z hz => ?_
      rw [hsub z hz, tangentDeriv_complexTerm _ 0 hU hL a hz.1.1 hz.2]
      simp only [complexTerm]
      rw [(h.hasFDerivAt_boundaryValue hU hY he hz.1.1).fderiv]
      simp [Pi.single_apply]

end KapustinWitten
