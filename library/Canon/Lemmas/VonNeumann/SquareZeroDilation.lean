/-
Square-zero dilations of contractions in a von Neumann algebra.
-/
import Canon.Lemmas.VonNeumann.WeakClosure
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Square-zero dilations

Let `p` be a projection in a von Neumann algebra `N` and let `s`, `t` be partial isometries in
`N` with initial projection `p` whose final projections are orthogonal to each other and to `p`.
A contraction `a = p a p` of `N` is the corner `p y p` of the operator
`y = ((p + t) a + s e) (p - t)*`, where `e² = 2 (p - a* a)`.  Since `y² = 0` and `y y* y = 4 y`,
the operators `1`, `y`, `y*`, `y y*`, `y* y` span a `*`-algebra.

## Main statements

* `SquareZeroDilation.exists_finiteDimensional_corner`
-/

namespace SquareZeroDilation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A square root of twice `p - a* a` in the corner at `p`. -/
theorem exists_defect (N : VonNeumannAlgebra H) {p a : H →L[ℂ] H} (hps : star p = p)
    (hpN : p ∈ N) (haN : a ∈ N) (ha : ‖a‖ ≤ 1) (hr : a * p = a) (hpp : p * p = p) :
    ∃ e ∈ N, star e = e ∧ p * e = e ∧ e * p = e ∧ e * e = (2 : ℝ) • (p - star a * a) := by
  set b := (2 : ℝ) • (1 - star a * a) with hb
  have hb0 : 0 ≤ b := by
    refine smul_nonneg two_pos.le (sub_nonneg.2 ?_)
    rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg a),
      CStarRing.norm_star_mul_self]
    nlinarith [norm_nonneg a]
  have hbN : ∀ y : H →L[ℂ] H, (∀ x ∈ N, Commute x y) → Commute b y := fun y hy =>
    ((Commute.one_left y).sub_left (hy _ (mul_mem (star_mem haN) haN))).smul_left _
  have hdN : CFC.sqrt b ∈ N := by
    rw [← VonNeumannAlgebra.commutant_commutant N, VonNeumannAlgebra.mem_commutant_iff]
    intro g hg
    have hc := hbN g fun x hx => VonNeumannAlgebra.mem_commutant_iff.1 hg x hx
    exact (Commute.cfcₙ_nnreal hc NNReal.sqrt).eq.symm
  have hl : p * star a = star a := by
    rw [← hps, ← star_mul, hr]
  have hc : Commute b p :=
    ((Commute.one_left p).sub_left (show star a * a * p = p * (star a * a) by
      rw [mul_assoc, hr, ← mul_assoc, hl])).smul_left _
  have hcs : CFC.sqrt b * p = p * CFC.sqrt b := (Commute.cfcₙ_nnreal hc NNReal.sqrt).eq
  refine ⟨CFC.sqrt b * p, mul_mem hdN hpN, ?_, ?_, ?_, ?_⟩
  · rw [star_mul, hps, (CFC.sqrt_nonneg b).isSelfAdjoint.star_eq, hcs]
  · rw [hcs, ← mul_assoc, hpp]
  · rw [mul_assoc, hpp]
  · rw [mul_assoc, ← mul_assoc p, ← hcs, mul_assoc, hpp, ← mul_assoc,
      CFC.sqrt_mul_sqrt_self _ hb0, hb, smul_mul_assoc, sub_mul, one_mul, mul_assoc _ a, hr]

/-- A contraction in the corner at `p` is the corner of an element of a finite-dimensional
`*`-algebra inside `N`, of norm at most `4`. -/
theorem exists_finiteDimensional_corner (N : VonNeumannAlgebra H) {p s t a : H →L[ℂ] H}
    (hps : star p = p) (hpp : p * p = p) (hss : star s * s = p) (htt : star t * t = p)
    (hsp : p * s = 0) (htp : p * t = 0) (hts : star t * s = 0) (hpN : p ∈ N) (hsN : s ∈ N)
    (htN : t ∈ N) (haN : a ∈ N) (ha : ‖a‖ ≤ 1) (hl : p * a = a) (hr : a * p = a) :
    ∃ (A : StarSubalgebra ℂ (H →L[ℂ] H)) (y : H →L[ℂ] H), FiniteDimensional ℂ A ∧
      (A : Set (H →L[ℂ] H)) ⊆ N ∧ y ∈ A ∧ ‖y‖ ≤ 4 ∧ p * y * p = a := by
  obtain ⟨e, heN, hes, hpe, hep, hee⟩ := exists_defect N hps hpN haN ha hr hpp
  have hst : star s * t = 0 := by simpa [star_mul] using congrArg star hts
  have htp' : star t * p = 0 := by simpa [star_mul, hps] using congrArg star htp
  have hsp' : star s * p = 0 := by simpa [star_mul, hps] using congrArg star hsp
  set u := (p + t) * a + s * e with hu
  set v := p - t with hv
  have hvv : star v * v = (2 : ℝ) • p := by
    simp only [hv, star_sub, hps, mul_sub, sub_mul, htp, htp', hpp, htt, two_smul]
    abel
  have hvu : star v * u = 0 := by
    simp only [hv, hu, star_sub, hps, sub_mul, mul_add, add_mul, ← mul_assoc, hsp, htp, htp', hts,
      hpp, htt]
    simp
  have hla : star a * p = star a := by
    simpa [star_mul, hps] using congrArg star hl
  have huu : star u * u = (2 : ℝ) • p := by
    calc star u * u
        = star a * (star (p + t) * (p + t)) * a + star a * (star (p + t) * s) * e +
            star e * (star s * (p + t)) * a + star e * (star s * s) * e := by
          simp only [hu, star_add, star_mul, add_mul, mul_add, mul_assoc]
          abel
      _ = (2 : ℝ) • (star a * a) + e * e := by
        simp only [star_add, hps, mul_add, add_mul, hsp, htp, htp', hsp', hts, hst, hpp, htt, hss,
          hla, hes, hep, add_zero, zero_add, mul_zero, zero_mul, two_smul]
      _ = (2 : ℝ) • p := by rw [hee, ← smul_add, add_sub_cancel]
  have hup : u * p = u := by simp only [hu, add_mul, mul_assoc, hr, hep]
  have hvp : v * p = v := by
    have htp2 : t * p = t := by
      have h0 : star (t * p - t) * (t * p - t) = 0 := by
        simp only [star_sub, star_mul, hps, sub_mul, mul_sub, mul_assoc]
        simp only [← mul_assoc (star t), htt, hpp, sub_self]
      exact sub_eq_zero.1 ((CStarRing.star_mul_self_eq_zero_iff _).1 h0)
    rw [hv, sub_mul, hpp, htp2]
  set y := u * star v with hy
  have hyy : y * y = 0 := by
    rw [hy, mul_assoc, ← mul_assoc (star v) u, hvu, zero_mul, mul_zero]
  have h3 : y * star y * y = (4 : ℝ) • y := by
    have h1 : y * star y = (2 : ℝ) • (u * star u) := by
      rw [hy, star_mul, star_star, mul_assoc, ← mul_assoc (star v), hvv, smul_mul_assoc,
        mul_smul_comm, ← mul_assoc, hup]
    rw [h1, smul_mul_assoc, hy, mul_assoc, ← mul_assoc (star u), huu, smul_mul_assoc,
      mul_smul_comm, smul_smul, ← mul_assoc, hup]
    norm_num
  have hvpp : star v * p = p := by
    simp only [hv, star_sub, hps, sub_mul, hpp, htp', sub_zero]
  have hcorner : p * y * p = a := by
    have hpu : p * u = a := by
      simp only [hu, mul_add, add_mul, ← mul_assoc, hpp, hsp, htp]
      simp [hl]
    rw [hy, ← mul_assoc, hpu, mul_assoc, hvpp, hr]
  have hyN : y ∈ N :=
    mul_mem (add_mem (mul_mem (add_mem hpN htN) haN) (mul_mem hsN heN))
      (star_mem (sub_mem hpN htN))
  have hnorm : ‖y‖ ≤ 4 := by
    have hp1 : ‖p‖ ≤ 1 := by
      have h : ‖p‖ = ‖p‖ * ‖p‖ := by
        conv_lhs => rw [← hpp]
        conv_lhs => arg 1; arg 1; rw [← hps]
        exact CStarRing.norm_star_mul_self
      nlinarith [norm_nonneg p]
    have h : ∀ w : H →L[ℂ] H, star w * w = (2 : ℝ) • p → ‖w‖ ≤ 2 := fun w hw => by
      have h2 : ‖w‖ * ‖w‖ ≤ 2 := by
        rw [← CStarRing.norm_star_mul_self, hw, norm_smul, Real.norm_ofNat]
        linarith
      nlinarith [norm_nonneg w]
    rw [hy]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_star]
    nlinarith [h u huu, h v hvv, norm_nonneg u, norm_nonneg v]
  -- the algebra spanned by the five operators
  set S : Set (H →L[ℂ] H) := {1, y, star y, y * star y, star y * y} with hS
  have h0' : star y * star y = 0 := by rw [← star_mul, hyy, star_zero]
  have h3' : star y * y * star y = (4 : ℝ) • star y := by
    simpa [star_mul, mul_assoc, star_smul] using congrArg star h3
  have hsub : ∀ z ∈ S, z ∈ Submodule.span ℂ S := fun z hz => Submodule.subset_span hz
  have hsmul : ∀ z ∈ S, (4 : ℝ) • z ∈ Submodule.span ℂ S := fun z hz => by
    rw [show (4 : ℝ) • z = ((4 : ℝ) : ℂ) • z from (Complex.coe_smul (4 : ℝ) z).symm]
    exact Submodule.smul_mem _ _ (hsub z hz)
  have e1 : y * (y * star y) = 0 := by rw [← mul_assoc, hyy, zero_mul]
  have e3 : y * star y * star y = 0 := by rw [mul_assoc, h0', mul_zero]
  have e4 : star y * (star y * y) = 0 := by rw [← mul_assoc, h0', zero_mul]
  have e5 : star y * y * y = 0 := by rw [mul_assoc, hyy, mul_zero]
  have e6 : y * (star y * y) = (4 : ℝ) • y := by rw [← mul_assoc, h3]
  have e7 : star y * (y * star y) = (4 : ℝ) • star y := by rw [← mul_assoc, h3']
  have e8 : y * star y * (y * star y) = (4 : ℝ) • (y * star y) := by
    rw [← mul_assoc, h3, smul_mul_assoc]
  have e9 : star y * y * (star y * y) = (4 : ℝ) • (star y * y) := by
    rw [← mul_assoc, h3', smul_mul_assoc]
  have e10 : y * star y * (star y * y) = 0 := by rw [← mul_assoc, e3, zero_mul]
  have e11 : star y * y * (y * star y) = 0 := by rw [← mul_assoc, e5, zero_mul]
  refine ⟨WeakClosure.spanStarSubalgebra S (hsub 1 (by simp [hS])) ?_ ?_, y,
    FiniteDimensional.span_of_finite ℂ (by simp [hS]), ?_, hsub y (by simp [hS]), hnorm, hcorner⟩
  · intro z hz w hw
    simp only [hS, Set.mem_insert_iff, Set.mem_singleton_iff] at hz hw
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl | rfl <;>
      (try simp only [one_mul, mul_one, hyy, h0', h3, h3', e1, e3, e4, e5, e6, e7, e8, e9, e10,
        e11]) <;>
      first
        | exact Submodule.zero_mem _
        | exact hsmul _ (by simp [hS])
        | exact hsub _ (by simp [hS])
  · intro z hz
    refine hsub _ ?_
    simp only [hS, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp [star_mul]
  · have hS' : S ⊆ (N.toSubalgebra.toSubmodule : Set (H →L[ℂ] H)) := by
      intro z hz
      simp only [hS, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      show z ∈ N
      rcases hz with rfl | rfl | rfl | rfl | rfl
      exacts [one_mem N, hyN, star_mem hyN, mul_mem hyN (star_mem hyN),
        mul_mem (star_mem hyN) hyN]
    exact Submodule.span_le.2 hS'

end SquareZeroDilation
