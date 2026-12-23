import Canon.Other.Proofs.Lemmas.FiniteType.KZ.NilpotentExp
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Matrix.Normed

/-!
# Jets of holomorphic functions as triangular matrices

The Taylor coefficients up to order `n` at zero of a function with values in a normed algebra,
placed along the diagonals of a matrix, multiply as the functions do. So a function of `z` built
from `z • x` by algebra and limits has as jet the same expression in the nilpotent element
`shift x`.

## Main definitions

* `Canon.Jet.jet`: the triangular matrix of Taylor coefficients.
* `Canon.Jet.strictUpper`: the nilpotent space in which the jets of functions vanishing at zero lie.
-/

noncomputable section

open Filter Topology NormedSpace Metric Finset

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

namespace Canon.Jet

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {n : ℕ}

/-- The coefficient of `z ^ k` in the Taylor series at zero. -/
def taylor (f : ℂ → 𝔸) (k : ℕ) : 𝔸 := ((k.factorial : ℂ))⁻¹ • iteratedDeriv k f 0

variable (n) in
/-- The jet of order `n` at zero. -/
def jet (f : ℂ → 𝔸) : Matrix (Fin n) (Fin n) 𝔸 :=
  Matrix.of fun i j => if i ≤ j then taylor f ((j : ℕ) - i) else 0

variable (n) in
/-- The matrix with `x` directly above the diagonal, the jet of `z ↦ z • x`. -/
def shift (x : 𝔸) : Matrix (Fin n) (Fin n) 𝔸 :=
  Matrix.of fun i j => if (j : ℕ) = i + 1 then x else 0

omit [NormedAlgebra ℂ 𝔸] in
theorem completeSpace_matrix [CompleteSpace 𝔸] : CompleteSpace (Matrix (Fin n) (Fin n) 𝔸) :=
  inferInstanceAs (CompleteSpace (Fin n → Fin n → 𝔸))

attribute [local instance] completeSpace_matrix

theorem jet_apply (f : ℂ → 𝔸) (i j : Fin n) :
    jet n f i j = if i ≤ j then taylor f ((j : ℕ) - i) else 0 := rfl

omit [NormedAlgebra ℂ 𝔸] in
theorem shift_apply (x : 𝔸) (i j : Fin n) :
    shift n x i j = if (j : ℕ) = i + 1 then x else 0 := rfl

theorem taylor_congr {f g : ℂ → 𝔸} (h : f =ᶠ[𝓝 0] g) (k : ℕ) : taylor f k = taylor g k := by
  rw [taylor, taylor, h.iteratedDeriv_eq k]

theorem jet_congr {f g : ℂ → 𝔸} (h : f =ᶠ[𝓝 0] g) : jet n f = jet n g := by
  ext i j
  simp [jet_apply, taylor_congr h]

theorem jet_const (x : 𝔸) : jet n (fun _ => x) = Matrix.diagonal fun _ => x := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [jet_apply, taylor]
  · rw [jet_apply, Matrix.diagonal_apply_ne _ hij]
    split_ifs with hle
    · have : (j : ℕ) - i ≠ 0 := by
        have := lt_of_le_of_ne hle hij
        simp only [Fin.lt_def] at this
        omega
      simp [taylor, iteratedDeriv_const, this]
    · rfl

variable (n) in
theorem jet_one : jet n (fun _ => (1 : 𝔸)) = 1 := by rw [jet_const, Matrix.diagonal_one]

section Complete

variable [CompleteSpace 𝔸]

theorem taylor_add {f g : ℂ → 𝔸} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    taylor (fun z => f z + g z) k = taylor f k + taylor g k := by
  rw [taylor, iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, smul_add, taylor, taylor]

omit [CompleteSpace 𝔸] in
theorem taylor_smul_const {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (x : 𝔸) (k : ℕ) :
    taylor (fun z => f z • x) k = taylor f k • x := by
  rw [taylor, iteratedDeriv_smul_const hf.contDiffAt, taylor, smul_eq_mul, mul_smul]

omit [CompleteSpace 𝔸] in
theorem taylor_const_smul {f : ℂ → 𝔸} (c : ℂ) (k : ℕ) :
    taylor (fun z => c • f z) k = c • taylor f k := by
  rw [taylor, iteratedDeriv_fun_const_smul_field, smul_comm, taylor]

theorem taylor_mul {f g : ℂ → 𝔸} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    taylor (fun z => f z * g z) k = ∑ i ∈ range (k + 1), taylor f i * taylor g (k - i) := by
  have h := iteratedDerivWithin_mul (𝕜 := ℂ) (n := k) (Set.mem_univ (0 : ℂ)) uniqueDiffOn_univ
    hf.contDiffAt.contDiffWithinAt hg.contDiffAt.contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at h
  rw [taylor, show (fun z => f z * g z) = f * g from rfl, h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [taylor, taylor, smul_mul_smul_comm, ← nsmul_eq_mul, smul_mul_assoc,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  rw [Nat.cast_choose ℂ hik]
  have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp

theorem jet_add {f g : ℂ → 𝔸} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet n (fun z => f z + g z) = jet n f + jet n g := by
  ext i j
  simp only [jet_apply, Matrix.add_apply]
  split_ifs <;> simp [taylor_add hf hg]

omit [CompleteSpace 𝔸] in
theorem jet_const_smul {f : ℂ → 𝔸} (c : ℂ) : jet n (fun z => c • f z) = c • jet n f := by
  ext i j
  simp only [jet_apply, Matrix.smul_apply]
  split_ifs <;> simp [taylor_const_smul]

theorem jet_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → 𝔸}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    jet n (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, jet n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext i j
    simp [jet_apply, taylor]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [jet_add (hf a (Finset.mem_insert_self a s))
      (s.analyticAt_fun_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Jets multiply as the functions do. -/
theorem jet_mul {f g : ℂ → 𝔸} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet n (fun z => f z * g z) = jet n f * jet n g := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [jet_apply, taylor_mul hf hg]
  rw [Finset.sum_congr rfl fun (l : Fin n) _ => show
      (if i ≤ l then taylor f ((l : ℕ) - i) else 0) * (if l ≤ j then taylor g ((j : ℕ) - l) else 0)
        = if i ≤ l ∧ l ≤ j then taylor f ((l : ℕ) - i) * taylor g ((j : ℕ) - l) else 0 by
    by_cases h1 : i ≤ l <;> by_cases h2 : l ≤ j <;> simp [h1, h2]]
  split_ifs with hij
  · rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun a ha => ⟨i + a, ?_⟩) (fun l _ => (l : ℕ) - i) ?_ ?_ ?_ ?_ ?_
    · simp only [Finset.mem_range, Fin.le_def] at ha hij; omega
    all_goals intro a ha
    all_goals have ha' := ha
    all_goals try simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and,
      Fin.le_def] at ha' hij ⊢
    · omega
    · omega
    · omega
    · exact Fin.ext (by simp only; omega)
    · congr 1 <;> congr 1 <;> omega
  · exact (Finset.sum_eq_zero fun l _ => if_neg fun h => hij (h.1.trans h.2)).symm

omit [CompleteSpace 𝔸] in
theorem jet_id_smul (x : 𝔸) : jet n (fun z => z • x) = shift n x := by
  ext i j
  simp only [jet_apply, shift, Matrix.of_apply,
    taylor_smul_const (f := fun z => z) analyticAt_id x]
  simp only [taylor, iteratedDeriv_fun_id, Fin.le_def]
  split_ifs <;> first | omega | simp_all

theorem jet_inverse {f : ℂ → 𝔸} (hf : AnalyticAt ℂ f 0) (hu : IsUnit (f 0)) :
    jet n (fun z => Ring.inverse (f z)) = Ring.inverse (jet n f) := by
  obtain ⟨u, hu'⟩ := hu
  have hinv : AnalyticAt ℂ (fun z => Ring.inverse (f z)) 0 :=
    AnalyticAt.comp (f := f) (g := Ring.inverse) (hu' ▸ analyticAt_inverse u) hf
  have hev : ∀ᶠ z in 𝓝 0, IsUnit (f z) :=
    hf.continuousAt.eventually_mem (Units.isOpen.mem_nhds ⟨u, hu'⟩)
  have h1 : jet n f * jet n (fun z => Ring.inverse (f z)) = 1 := by
    rw [← jet_mul hf hinv, ← jet_one n]
    exact jet_congr (hev.mono fun z hz => Ring.mul_inverse_cancel _ hz)
  have h2 : jet n (fun z => Ring.inverse (f z)) * jet n f = 1 := by
    rw [← jet_mul hinv hf, ← jet_one n]
    exact jet_congr (hev.mono fun z hz => Ring.inverse_mul_cancel _ hz)
  exact (Ring.inverse_unit ⟨jet n f, _, h1, h2⟩).symm

theorem taylor_exp_smul (x : 𝔸) (k : ℕ) :
    taylor (fun z => exp (z • x)) k = (k.factorial : ℂ)⁻¹ • x ^ k := by
  have : ∀ k, iteratedDeriv k (fun z : ℂ => exp (z • x)) = fun z => x ^ k * exp (z • x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      funext z
      rw [iteratedDeriv_succ, ih, ((hasDerivAt_exp_smul_const' x z).const_mul (x ^ k)).deriv,
        ← mul_assoc, pow_succ]
  simp [taylor, this]

/-- The Taylor coefficients of a normally convergent series are the sums of theirs. -/
theorem hasSum_taylor {ι : Type*} {F : ι → ℂ → 𝔸} {u : ι → ℝ} {R : ℝ} (hR : 0 < R)
    (hu : Summable u) (hF : ∀ i, DifferentiableOn ℂ (F i) (ball 0 R))
    (hb : ∀ i, ∀ z ∈ ball (0 : ℂ) R, ‖F i z‖ ≤ u i) (k : ℕ) :
    HasSum (fun i => taylor (F i) k) (taylor (fun z => ∑' i, F i z) k) := by
  have hsum := Complex.differentiableOn_tsum_of_summable_norm hu hF isOpen_ball hb
  have hr : (0 : ℝ) < R / 2 := half_pos hR
  have hsub : closedBall (0 : ℂ) (R / 2) ⊆ ball 0 R := closedBall_subset_ball (half_lt_self hR)
  have hbound : ∀ {G : ℂ → 𝔸} {c : ℝ}, DifferentiableOn ℂ G (ball 0 R) →
      (∀ z ∈ ball (0 : ℂ) R, ‖G z‖ ≤ c) → ‖taylor G k‖ ≤ c / (R / 2) ^ k := by
    intro G c hG hc
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr
      (hG.diffContOnCl_ball hsub) fun z hz => hc z (hsub (sphere_subset_closedBall hz))
    rw [taylor, norm_smul, norm_inv, Complex.norm_natCast,
      inv_mul_le_iff₀ (by exact_mod_cast Nat.factorial_pos k)]
    exact h.trans_eq (mul_div_assoc _ _ _)
  have han : ∀ {G : ℂ → 𝔸}, DifferentiableOn ℂ G (ball 0 R) → AnalyticAt ℂ G 0 :=
    fun hG => hG.analyticAt (ball_mem_nhds 0 hR)
  have hsummable : Summable fun i => taylor (F i) k :=
    .of_norm_bounded (hu.div_const _) fun i => hbound (hF i) (hb i)
  refine (hsummable.hasSum_iff).2 ?_
  refine tendsto_nhds_unique (f := fun s : Finset ι => ∑ i ∈ s, taylor (F i) k)
    hsummable.hasSum ?_
  have hpart : ∀ s : Finset ι, taylor (fun z => ∑' i, F i z) k - ∑ i ∈ s, taylor (F i) k =
      taylor (fun z => ∑' i : {i // i ∉ s}, F i z) k := by
    intro s
    have hd := Complex.differentiableOn_tsum_of_summable_norm (hu.subtype fun i => i ∉ s)
      (fun i => hF i) isOpen_ball (fun i => hb i)
    have hs := DifferentiableOn.fun_sum fun i (_ : i ∈ s) => hF i
    rw [taylor_congr (g := fun z => (∑ i ∈ s, F i z) + ∑' i : {i // i ∉ s},
      F i z) (?_ : _ =ᶠ[_] _) k,
      taylor_add (han hs) (han hd), taylor, iteratedDeriv_fun_sum fun i _ =>
        (han (hF i)).contDiffAt,
      Finset.smul_sum]
    · simp [taylor]
    · filter_upwards [ball_mem_nhds 0 hR] with z hz
      exact ((Summable.of_norm_bounded hu fun i => hb i z hz).sum_add_tsum_subtype_compl s).symm
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim := (tendsto_tsum_compl_atTop_zero u).div_const ((R / 2) ^ k)
  rw [zero_div] at hlim
  filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with s hs
  rw [dist_eq_norm, norm_sub_rev, hpart]
  refine lt_of_le_of_lt (hbound (c := ∑' i : {i // i ∉ s}, u i)
    (Complex.differentiableOn_tsum_of_summable_norm
    (hu.subtype fun i => i ∉ s) (fun i => hF i) isOpen_ball (fun i => hb i)) fun z hz => ?_) ?_
  · exact tsum_of_norm_bounded (hu.subtype fun i => i ∉ s).hasSum fun i => hb i z hz
  · rw [Real.dist_eq, sub_zero] at hs
    exact (le_abs_self _).trans_lt hs

/-- The jet of a normally convergent series is the sum of the jets. -/
theorem hasSum_jet {ι : Type*} {F : ι → ℂ → 𝔸} {u : ι → ℝ} {R : ℝ} (hR : 0 < R)
    (hu : Summable u) (hF : ∀ i, DifferentiableOn ℂ (F i) (ball 0 R))
    (hb : ∀ i, ∀ z ∈ ball (0 : ℂ) R, ‖F i z‖ ≤ u i) :
    HasSum (fun i => jet n (F i)) (jet n fun z => ∑' i, F i z) := by
  refine Pi.hasSum.2 fun i => Pi.hasSum.2 fun j => ?_
  simp only [jet_apply]
  split_ifs
  · exact hasSum_taylor hR hu hF hb _
  · exact hasSum_zero

end Complete

variable (𝔸 n) in
/-- The matrices that vanish on and below the diagonal. -/
def strictUpper : Submodule ℂ (Matrix (Fin n) (Fin n) 𝔸) where
  carrier := {M | ∀ i j : Fin n, j ≤ i → M i j = 0}
  add_mem' ha hb i j h := by simp [ha i j h, hb i j h]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' c a ha i j h := by simp [ha i j h]

theorem shift_mem (x : 𝔸) : shift n x ∈ strictUpper 𝔸 n := fun i j h => by
  rw [shift, Matrix.of_apply, if_neg]
  simp only [Fin.le_def] at h
  omega

theorem isNilpotentSpace_strictUpper :
    NilpotentODE.IsNilpotentSpace (strictUpper 𝔸 n) n := by
  refine ⟨Submodule.mul_le.2 fun a ha b hb i j hji => ?_, ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases le_or_gt l i with h | h
    · simp [ha i l h]
    · simp [hb l j (hji.trans h.le)]
  · suffices key : ∀ m, ∀ M ∈ (strictUpper 𝔸 n) ^ m, ∀ i j : Fin n, (j : ℕ) < i + m → M i j = 0 by
      refine (Submodule.eq_bot_iff _).2 fun M hM => Matrix.ext fun i j => key n M hM i j ?_
      omega
    intro m
    induction m with
    | zero =>
      intro M hM i j h
      rw [Submodule.pow_zero, Submodule.one_eq_span, Submodule.mem_span_singleton] at hM
      obtain ⟨c, rfl⟩ := hM
      simp [Matrix.one_apply_ne (show i ≠ j by rintro rfl; simp at h)]
    | succ m ih =>
      intro M hM
      rw [Submodule.pow_succ] at hM
      induction hM using Submodule.mul_induction_on' with
      | mem_mul_mem a ha b hb =>
        intro i j h
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        rcases lt_or_ge (l : ℕ) (i + m) with hl | hl
        · simp [ih a ha i l hl]
        · simp [hb l j (Fin.le_def.2 (by omega))]
      | add x _ y _ hx hy =>
        intro i j h
        simp [hx i j h, hy i j h]

/-- The jet of an exponential is the exponential of the jet. -/
theorem jet_exp_smul [CompleteSpace 𝔸] (x : 𝔸) (c : ℂ) :
    jet n (fun z => exp ((z * c) • x)) = exp (c • shift n x) := by
  have hN := isNilpotentSpace_strictUpper (𝔸 := 𝔸) (n := n)
  refine Eq.trans ?_ (hN.exp_smul_eq_sum (shift_mem x) c).symm
  have e : (fun z : ℂ => exp ((z * c) • x)) = fun z => exp (z • (c • x)) := by
    funext z; rw [smul_smul]
  have hpow : ∀ m (i j : Fin n),
      (shift n x ^ m) i j = if (j : ℕ) = i + m then x ^ m else 0 := by
    intro m
    induction m with
    | zero => intro i j; simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
    | succ m ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      by_cases h : (j : ℕ) = i + (m + 1)
      · rw [if_pos h, Finset.sum_eq_single ⟨i + m, by omega⟩, ih, shift_apply, if_pos rfl,
          if_pos (by simp only; omega), pow_succ]
        · intro l _ hl
          rw [shift_apply, if_neg fun hl' : (j : ℕ) = l + 1 => hl (Fin.ext (by simp only; omega)),
            mul_zero]
        · simp
      · rw [if_neg h]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [ih, shift_apply]
        split_ifs <;> first | omega | simp
  ext i j
  rw [jet_apply, e, taylor_exp_smul, Matrix.sum_apply]
  simp only [Matrix.smul_apply, hpow, smul_ite, smul_zero, Fin.le_def]
  split_ifs with hij
  · rw [Finset.sum_eq_single ((j : ℕ) - i)]
    · rw [if_pos (by omega), smul_pow, smul_smul]
    · intro m _ hm
      rw [if_neg (by omega)]
    · intro hm
      simp only [Finset.mem_range] at hm
      omega
  · exact (Finset.sum_eq_zero fun m _ => if_neg (by omega)).symm

end Canon.Jet
