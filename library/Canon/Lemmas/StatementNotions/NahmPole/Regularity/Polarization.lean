/-
Mixed derivatives from the iterated derivatives along single vectors.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.Differences
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Polarisation of iterated derivatives

The `n + 1`-st derivative along `w + s u` is a polynomial in `s` whose coefficient of `s` is a
multiple of the `n`-th derivative along `w` of the derivative along `u`.  So the latter is a
combination of derivatives along single vectors.

## Main results

* `KapustinWitten.StatementNotions.exists_eq_sum_dirIter`: the combination.
-/

open Set Filter Topology Finset Polynomial NahmPole
open scoped ContDiff

noncomputable section

namespace KapustinWitten.StatementNotions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {O : Set E} {f : E → F}

/-- The coefficient of a monomial from the values at finitely many points. -/
theorem exists_extraction (N i₀ : ℕ) :
    ∃ (t : Finset ℝ) (a : ℝ → ℝ), ∀ i < N,
      ∑ s ∈ t, a s * s ^ i = if i = i₀ then 1 else 0 := by
  classical
  set t : Finset ℝ := (range N).image fun k : ℕ => (k : ℝ)
  have ht : t.card = N := by
    simp [t, Finset.card_image_of_injective _ Nat.cast_injective]
  refine ⟨t, fun s => (Lagrange.basis t id s).coeff i₀, fun i hi => ?_⟩
  have h := Lagrange.eq_interpolate (f := (Polynomial.X ^ i : ℝ[X])) (s := t) (v := id)
    Function.injective_id.injOn (by rw [degree_X_pow, ht]; exact_mod_cast hi)
  have hc := congrArg (fun q => Polynomial.coeff q i₀) h
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, eval_pow, eval_X,
    coeff_X_pow] at hc
  rw [show (∑ s ∈ t, (Lagrange.basis t id s).coeff i₀ * s ^ i) =
    ∑ s ∈ t, id s ^ i * (Lagrange.basis t id s).coeff i₀ from
      Finset.sum_congr rfl fun s _ => mul_comm _ _, ← hc]
  simp [eq_comm]

/-- Derivatives along two vectors commute. -/
theorem fderiv_dirIter_comm (hO : IsOpen O) (hf : ∀ x ∈ O, ContDiffAt ℝ ∞ f x) (w u : E)
    (n : ℕ) : EqOn (fun x => fderiv ℝ (dirIter w n f) x u)
      (dirIter w n fun x => fderiv ℝ f x u) O := by
  induction n with
  | zero => exact fun x _ => rfl
  | succ n ih =>
    intro x hx
    set g := dirIter w n f
    have hg : ContDiffAt ℝ ∞ g x := contDiffAt_tangentialDeriv (hf x hx) _
    have h1 : DifferentiableAt ℝ (fderiv ℝ g) x :=
      (hg.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
    have hsym := hg.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact le_of_lt (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top 2)))
    show fderiv ℝ (fun y => fderiv ℝ g y w) x u =
      fderiv ℝ (dirIter w n fun y => fderiv ℝ f y u) x w
    rw [← (ih.eventuallyEq_of_mem (hO.mem_nhds hx)).fderiv_eq]
    simp [fderiv_clm_apply h1 (differentiableAt_const _), hsym.eq u w]

/-- The derivative along `w + s u` as a polynomial in `s`. -/
theorem exists_dirIter_add_smul (hO : IsOpen O) (hf : ∀ x ∈ O, ContDiffAt ℝ ∞ f x) (w u : E)
    (n : ℕ) : ∃ c : ℕ → E → F, (∀ i, ∀ x ∈ O, ContDiffAt ℝ ∞ (c i) x) ∧
      (∀ i, n + 2 ≤ i → c i = 0) ∧ EqOn (c 0) (dirIter w (n + 1) f) O ∧
      EqOn (c 1) (((n : ℝ) + 1) • dirIter w n fun x => fderiv ℝ f x u) O ∧
      ∀ s : ℝ, EqOn (dirIter (w + s • u) (n + 1) f) (fun x => ∑ i ∈ range (n + 2), s ^ i • c i x)
        O := by
  induction n with
  | zero =>
    refine ⟨fun i => if i = 0 then fun x => fderiv ℝ f x w else
      if i = 1 then fun x => fderiv ℝ f x u else 0, fun i x hx => ?_, fun i hi => ?_,
      fun x _ => by simp [dirIter, tangentialDeriv], fun x _ => by simp [dirIter, tangentialDeriv],
      fun s x _ => by simp [dirIter, tangentialDeriv, Finset.sum_range_succ]⟩
    · simp only []
      split_ifs
      exacts [((hf x hx).fderiv_right le_rfl).clm_apply contDiffAt_const,
        ((hf x hx).fderiv_right le_rfl).clm_apply contDiffAt_const, contDiffAt_const]
    · simp [show i ≠ 0 by omega, show i ≠ 1 by omega]
  | succ n ih =>
    obtain ⟨c, hc, hc0, hw0, hu1, heq⟩ := ih
    have hd : ∀ i (v : E), ∀ x ∈ O, ContDiffAt ℝ ∞ (fun y => fderiv ℝ (c i) y v) x :=
      fun i v x hx => ((hc i x hx).fderiv_right le_rfl).clm_apply contDiffAt_const
    set d : ℕ → E → F := fun i =>
      match i with
      | 0 => fun x => fderiv ℝ (c 0) x w
      | i + 1 => fun x => fderiv ℝ (c (i + 1)) x w + fderiv ℝ (c i) x u with hdd
    refine ⟨d, fun i x hx => ?_, fun i hi => ?_, fun x hx => ?_, fun x hx => ?_,
      fun s x hx => ?_⟩
    · cases i with
      | zero => exact hd 0 w x hx
      | succ i => exact (hd (i + 1) w x hx).add (hd i u x hx)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
      funext x
      simp [hdd, hc0 (i + 1) (by omega), hc0 i (by omega)]
    · show fderiv ℝ (c 0) x w = _
      rw [(hw0.eventuallyEq_of_mem (hO.mem_nhds hx)).fderiv_eq]
      rfl
    · show fderiv ℝ (c 1) x w + fderiv ℝ (c 0) x u = _
      rw [(hu1.eventuallyEq_of_mem (hO.mem_nhds hx)).fderiv_eq,
        (hw0.eventuallyEq_of_mem (hO.mem_nhds hx)).fderiv_eq, fderiv_const_smul
          ((contDiffAt_tangentialDeriv
            (((hf x hx).fderiv_right le_rfl).clm_apply contDiffAt_const) _).differentiableAt
              (by simp))]
      show _ + fderiv ℝ (dirIter w (n + 1) f) x u = _
      rw [show fderiv ℝ (dirIter w (n + 1) f) x u = _ from fderiv_dirIter_comm hO hf w u (n + 1) hx]
      simp only [Pi.smul_apply, smul_apply, dirIter, List.replicate_succ, tangentialDeriv]
      push_cast
      module
    · show fderiv ℝ (dirIter (w + s • u) (n + 1) f) x (w + s • u) = _
      rw [((heq s).eventuallyEq_of_mem (hO.mem_nhds hx)).fderiv_eq,
        fderiv_fun_sum (A := fun i y => s ^ i • c i y)
          fun i _ => ((hc i x hx).differentiableAt (by simp)).const_smul (s ^ i)]
      simp only [fderiv_fun_const_smul ((hc _ x hx).differentiableAt (by simp)),
        _root_.sum_apply, smul_apply, map_add, map_smul]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [hdd, smul_add, Finset.sum_add_distrib, pow_zero, one_smul, pow_succ', mul_smul,
        ← Finset.smul_sum]
      have key : s • ∑ i ∈ range (n + 2), s ^ i • fderiv ℝ (c (i + 1)) x w + fderiv ℝ (c 0) x w =
          ∑ i ∈ range (n + 2), s ^ i • fderiv ℝ (c i) x w := by
        have h := Finset.sum_range_succ' (fun i => s ^ i • fderiv ℝ (c i) x w) (n + 2)
        rw [Finset.sum_range_succ, hc0 (n + 2) le_rfl] at h
        simpa [pow_succ', mul_smul, ← Finset.smul_sum] using h.symm
      rw [← key]
      abel

/-- **Polarisation.**  A derivative along `w` of one along `u` is a combination of derivatives
along single vectors `w + s u`. -/
theorem exists_eq_sum_dirIter (hO : IsOpen O) (hf : ∀ x ∈ O, ContDiffAt ℝ ∞ f x) (w u : E)
    (n : ℕ) : ∃ (t : Finset ℝ) (a : ℝ → ℝ), EqOn (dirIter w n fun x => fderiv ℝ f x u)
      (fun x => ∑ s ∈ t, a s • dirIter (w + s • u) (n + 1) f x) O := by
  obtain ⟨c, -, -, -, hu1, heq⟩ := exists_dirIter_add_smul hO hf w u n
  obtain ⟨t, a, ha⟩ := exists_extraction (n + 2) 1
  refine ⟨t, fun s => ((n : ℝ) + 1)⁻¹ * a s, fun x hx => ?_⟩
  have hsum : ∑ s ∈ t, a s • ∑ i ∈ range (n + 2), s ^ i • c i x = c 1 x := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, Finset.sum_eq_single 1]
    · rw [← Finset.sum_smul, ha 1 (by omega), if_pos rfl, one_smul]
    · intro i hi hne
      rw [← Finset.sum_smul, ha i (Finset.mem_range.1 hi), if_neg hne, zero_smul]
    · simp
  have h1 : ∑ s ∈ t, a s • dirIter (w + s • u) (n + 1) f x = c 1 x :=
    (Finset.sum_congr rfl fun s _ => by rw [heq s hx]).trans hsum
  simp only [mul_smul, ← Finset.smul_sum, h1, hu1 hx, Pi.smul_apply,
    inv_smul_smul₀ (show (n : ℝ) + 1 ≠ 0 by positivity)]

end KapustinWitten.StatementNotions

end
