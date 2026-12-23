import Canon.Other.Proofs.Lemmas.Knot.GenericProjection
import Canon.Other.Proofs.Lemmas.Knot.KnotCurve
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Shears of a knot that meets a plane transversally

A knot that meets the plane `x = 0` transversally and only at height zero has height bounded by a
multiple of its distance from the plane, so a small shear keeps the side of each of its points.
-/

noncomputable section

open Set Filter Topology

namespace Canon.Knot

open GeneralPosition

/-- A shear is linear, so it commutes with derivatives. -/
lemma deriv_shearBy_comp {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (v : ℝ × ℝ) :
    deriv (fun u => shearBy v (γ u)) t = shearBy v (deriv γ t) := by
  have hs : ∀ x : EuclideanSpace ℝ (Fin 3), shearBy v x = x + x 2 • !₂[v.1, v.2, 0] := fun x => by
    ext j; fin_cases j <;> simp [shearBy] <;> ring
  have hz : HasDerivAt (fun u => γ u 2) (deriv γ t 2) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  simp only [hs]
  exact (hγ.hasDerivAt.add (hz.smul_const !₂[v.1, v.2, 0])).deriv

/-- A knot moved by a shear. -/
def shearKnot (K : Knot) (v : ℝ × ℝ) : Knot := ⟨shearLink K.1 v, K.2⟩

lemma shearKnot_curve (K : Knot) (v : ℝ × ℝ) :
    (shearKnot K v).curve = fun t => shearBy v (K.curve t) := rfl

/-- If a knot crosses `x = 0` transversally and only at height zero, its height is bounded by a
multiple of its distance from that plane. -/
lemma exists_abs_height_le (M : Knot)
    (ht : ∀ s, M.curve s 0 = 0 → deriv (fun u => M.curve u 0) s ≠ 0)
    (hflat0 : ∀ u, M.curve u 0 = 0 → M.curve u 2 = 0) :
    ∃ C, 0 ≤ C ∧ ∀ u, |M.curve u 2| ≤ C * |M.curve u 0| := by
  have hxc : Continuous fun u => M.curve u 0 :=
    (contDiff_euclidean.1 M.contDiff_curve 0).continuous
  obtain ⟨C, hC0, hC⟩ : ∃ C, 0 ≤ C ∧ ∀ u ∈ Icc (0 : ℝ) 1, |M.curve u 2| ≤ C * |M.curve u 0| := by
    refine isCompact_Icc.induction_on (p := fun S => ∃ C, 0 ≤ C ∧ ∀ u ∈ S,
      |M.curve u 2| ≤ C * |M.curve u 0|) ⟨0, le_rfl, fun _ h => h.elim⟩
      (fun S T hST ⟨C, h0, hC⟩ => ⟨C, h0, fun u hu => hC u (hST hu)⟩) ?_ ?_
    · rintro S T ⟨C, h0, hC⟩ ⟨C', -, hC'⟩
      refine ⟨max C C', h0.trans (le_max_left _ _), fun u hu => hu.elim (fun hu => ?_) fun hu => ?_⟩
      · exact (hC u hu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      · exact (hC' u hu).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    · intro t _
      by_cases h0 : M.curve t 0 = 0
      · have hd' := (M.contDiff_curve.differentiable (by simp) t).hasDerivAt
        have hc : ∀ j : Fin 3, HasDerivAt (fun u => M.curve u j) (deriv M.curve t j) t :=
          fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hd'
        set a := deriv M.curve t 0
        set b := deriv M.curve t 2
        have ha : 0 < |a| := abs_pos.2 fun e => ht t h0 ((hc 0).deriv.trans e)
        have e0 := (hasDerivAt_iff_isLittleO.1 (hc 0)).def (half_pos ha)
        have e2 := (hasDerivAt_iff_isLittleO.1 (hc 2)).def zero_lt_one
        refine ⟨_, mem_nhdsWithin_of_mem_nhds (inter_mem e0 e2), 2 * (|b| + 1) / |a|,
          by positivity, ?_⟩
        rintro u ⟨h₁, h₂⟩
        simp only [mem_ofPred_eq, Real.norm_eq_abs, h0, hflat0 t h0, sub_zero, smul_eq_mul,
          one_mul] at h₁ h₂
        have h₁' : |u - t| * (|a| / 2) ≤ |M.curve u 0| := by
          have := abs_sub_abs_le_abs_sub ((u - t) * a) (M.curve u 0)
          rw [abs_mul, abs_sub_comm ((u - t) * a)] at this
          nlinarith
        have h₂' : |M.curve u 2| ≤ |u - t| * (|b| + 1) := by
          have := abs_sub_abs_le_abs_sub (M.curve u 2) ((u - t) * b)
          rw [abs_mul] at this
          nlinarith
        rw [div_mul_eq_mul_div, le_div_iff₀ ha]
        nlinarith [mul_le_mul_of_nonneg_right h₁' (by positivity : (0 : ℝ) ≤ |b| + 1),
          mul_le_mul_of_nonneg_left h₂' ha.le]
      · have hcont : ContinuousAt (fun u => |M.curve u 2| / |M.curve u 0|) t :=
          (continuous_abs.comp (contDiff_euclidean.1 M.contDiff_curve 2).continuous).continuousAt.div
            (continuous_abs.comp hxc).continuousAt (abs_pos.2 h0).ne'
        refine ⟨_, mem_nhdsWithin_of_mem_nhds (inter_mem (hcont.eventually (gt_mem_nhds
          (lt_add_one (|M.curve t 2| / |M.curve t 0|)))) (hxc.continuousAt.eventually_ne h0)),
          |M.curve t 2| / |M.curve t 0| + 1, by positivity, ?_⟩
        rintro u ⟨h₁, h₂⟩
        exact ((div_le_iff₀ (abs_pos.2 h₂)).1 h₁.le)
  exact ⟨C, hC0, fun u => by
    obtain ⟨w, hw, he⟩ := M.periodic_curve.exists_mem_Ico₀ one_pos u
    rw [he]
    exact hC w (Ico_subset_Icc_self hw)⟩

end Canon.Knot

end
