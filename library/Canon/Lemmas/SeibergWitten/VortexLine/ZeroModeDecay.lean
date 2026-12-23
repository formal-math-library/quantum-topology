/-
The decay of the zero modes of a vortex.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.LinearisedDecay
import Canon.Lemmas.SeibergWitten.PlaneVortex.PolynomialMode
import Canon.Lemmas.SeibergWitten.VortexLine.Framed

/-!
# The decay of the zero modes of a vortex

## Main results

* `SeibergWitten.VortexLine.IsFramed.isDecaying_of_mem_zeroModes`: the zero modes of a vortex decay
  exponentially with all their derivatives.
-/

open Complex DominatedFamily MeasureTheory Metric SeibergWitten.PlaneVortex
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ : ℝ} {m : ℕ} {q α : ℂ → ℂ} {x : ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The zero modes decay exponentially. -/
private theorem exists_norm_le (h : IsVortex κ q α) (hκ : 0 < κ) (hx : x ∈ zeroModes κ q α) :
    ∃ c C : ℝ, 0 < c ∧ ∀ z, ‖x z‖ ≤ C * Real.exp (-c * ‖z‖) := by
  obtain ⟨P, u, hP, hu, hα, -⟩ := h.exists_eq_mul_exp hκ
  obtain ⟨b, hb⟩ := h.exists_basis_polynomialMode hκ hP hu hα
  obtain ⟨c, B, hc, hB, hle⟩ := exists_norm_sq_polynomialMode_le hκ P.natDegree
  have h0 (z : ℂ) : (P.roots.map fun a => Real.exp (-c * ‖z - a‖)).sum ≤
      (P.roots.map fun a => Real.exp (c * ‖a‖)).sum * Real.exp (-c * ‖z‖) := by
    rw [← Multiset.sum_map_mul_right]
    refine Multiset.sum_map_le_sum_map _ _ fun a _ => ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [norm_sub_norm_le z a]
  have h1 (j : Fin P.natDegree) : ∃ C, ∀ z, ‖(b j).1 z‖ ≤ C * Real.exp (-(c / 2) * ‖z‖) := by
    have hR : (Polynomial.X ^ (j : ℕ) : Polynomial ℂ).degree < P.degree := by
      rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hP.ne_zero]
      exact_mod_cast j.2
    obtain ⟨K, hK⟩ := exists_norm_eval_mul_exp_le hκ hP hR
    have hS : 0 ≤ (P.roots.map fun a => Real.exp (c * ‖a‖)).sum :=
      Multiset.sum_nonneg fun y hy => by
        obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hy
        exact (Real.exp_pos _).le
    refine ⟨√(B * max K 1 ^ 2 * (P.roots.map fun a => Real.exp (c * ‖a‖)).sum), fun z => ?_⟩
    have h2 := hle h hP rfl hu hα hR (lt_max_of_lt_right one_pos) (K := max K 1) (fun z => ?_) z
    · rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, hb, mul_pow,
        Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, mul_assoc]
      refine h2.trans (mul_le_mul_of_nonneg_left ((h0 z).trans_eq ?_) (by positivity))
      push_cast
      ring_nf
    · refine le_max_of_le_left ((hK z).trans_eq' ?_)
      rw [norm_mul, norm_mul, norm_exp, h.re_eq_potential hκ hP hu hα, norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
  choose C hC using h1
  refine ⟨c / 2, ∑ j, ‖b.repr ⟨x, hx⟩ j‖ * C j, half_pos hc, fun z => ?_⟩
  have h2 (r : Fin P.natDegree → ℂ) : (∑ j, r j • b j : zeroModes κ q α).1 z =
      ∑ j, r j • (b j).1 z := by simp
  have h3 := (h2 _).symm.trans (congrFun (congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)) z)
  rw [Finset.sum_mul]
  refine (congrArg norm h3).symm.trans_le (norm_sum_le_of_le _ fun j _ => ?_)
  rw [norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC j z) (norm_nonneg _)

/-- **The zero modes decay exponentially** with all their derivatives. -/
theorem IsFramed.isDecaying_of_mem_zeroModes (h : IsFramed κ m q α) (hκ : 0 < κ)
    (hx : x ∈ zeroModes κ q α) : IsDecaying fun _ => x := by
  obtain ⟨c, C, hc, hC⟩ := exists_norm_le h.isVortex hκ hx
  have h1 (n : ℕ) : ∃ K, ∀ (_ : Unit) z, ‖iteratedFDeriv ℝ n q z‖ ≤ K * 1 := by
    obtain ⟨K, hK⟩ := h.exists_connection_le n
    exact ⟨K, fun _ z => (hK z).1.trans_eq (mul_one K).symm⟩
  have h2 (n : ℕ) : ∃ K, ∀ (_ : Unit) z, ‖iteratedFDeriv ℝ n α z‖ ≤ K * 1 := by
    obtain ⟨K, hK⟩ := h.exists_section_le n
    exact ⟨K, fun _ z => (hK z).1.trans_eq (mul_one K).symm⟩
  obtain ⟨h3, h4⟩ : IsDominated (decayWeight c) fun _ : Unit => x := by
    refine isDominated_of_linearised hc.le ⟨fun _ => h.isVortex.contDiff_connection, h1⟩
      ⟨fun _ => h.isVortex.contDiff_section, h2⟩ (f := fun _ _ => 0)
      ⟨fun _ => contDiff_const, fun n => ⟨0, fun _ z => by simp⟩⟩ (fun _ => hx.1) (fun _ => hx.2.2)
      (C := volume.real (ball (0 : ℂ) 2) * (C * Real.exp c * Real.exp (3 * c)) ^ 2) fun _ z => ?_
    have h3 (w : ℂ) (hw : w ∈ ball z 2) :
        ‖x w‖ ^ 2 ≤ (C * Real.exp c * Real.exp (3 * c)) ^ 2 * decayWeight c z ^ 2 := by
      have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC 0)) (Real.exp_pos _)
      have h5 := (decayWeight_bounds hc.le w).1
      have h6 := decayWeight_le hc.le (z := w) (w := z) (by
        linarith [norm_sub_norm_le z w, mem_ball_iff_norm'.1 hw])
      rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ((hC w).trans ?_) 2
      rw [mul_assoc, mul_assoc]
      gcongr
      exact h5.trans (by gcongr)
    refine (setIntegral_mono_on ?_ ?_ measurableSet_ball h3).trans_eq ?_
    · exact (hx.1.continuous.norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall z 2) |>.mono_set ball_subset_closedBall
    · exact integrableOn_const measure_ball_lt_top.ne
    · rw [setIntegral_const, smul_eq_mul, measureReal_def, measureReal_def,
        ← Measure.addHaar_ball_center volume z]
      ring
  refine ⟨(h3 ()).comp contDiff_snd, c, hc, fun n => ?_⟩
  obtain ⟨K, hK⟩ := h4 n
  refine ⟨|K|, fun p => ?_⟩
  have h5 := (ContinuousLinearMap.snd ℝ ℝ ℂ).iteratedFDeriv_comp_right (h3 ()) p (i := n)
    (mod_cast le_top)
  refine (congrArg norm h5).trans_le ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _
    _).trans ?_)
  refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
    fun _ _ => ContinuousLinearMap.norm_snd_le ..)).trans ?_
  exact (hK () p.2).trans (mul_le_mul (le_abs_self K) (decayWeight_bounds hc.le _).2
    (Real.exp_pos _).le (abs_nonneg K))

/-- The variation under translations decays. -/
theorem IsFramed.isDecaying_translationMode (h : IsFramed κ m q α) (hκ : 0 < κ) :
    IsDecaying fun _ => translationMode κ q α :=
  h.isDecaying_of_mem_zeroModes hκ ⟨h.isVortex.contDiff_translationMode,
    h.isVortex.memLp_translationMode hκ, h.isVortex.linearised_translationMode hκ.le⟩

end SeibergWitten.VortexLine
