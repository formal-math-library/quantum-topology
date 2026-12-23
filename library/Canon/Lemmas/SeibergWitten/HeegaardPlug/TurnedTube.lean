/-
Coordinates near a closed orbit that turn along the orbit.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Tube

/-!
# Turned tubes

In linear coordinates near a closed orbit of the first vector of a frame the other two vectors are
constant.  Coordinates that turn `n` times along the orbit belong to the frame whose last two
vectors turn `n` times.

## Main results

* `SeibergWitten.HeegaardPlug.exists_turnedTube`: the turned coordinates.
* `SeibergWitten.HeegaardPlug.bijective_mfderiv_linearTube`: linear coordinates are local
  diffeomorphisms.
-/

open Complex Manifold Module Set Topology SeibergWitten.VortexLine
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **Coordinates that turn along the orbit.**  In coordinates that turn `n` times the vectors along
the disc turn `n` times, and the rotation of the flow changes by the speed. -/
theorem exists_turnedTube {e f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (R : LinearTube f) {ν : ℝ}
    (hν : ∀ t, R.rotation t = ν ∧ R.shear t = 0) (n : ℤ) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R.radius)
    (he : ∀ p : ℝ × ℂ, ‖p.2‖ < r →
      let a := 2 * Real.pi * n * p.1 / R.period
      e 0 (R p) = f 0 (R p) ∧ e 1 (R p) = Real.cos a • f 1 (R p) + Real.sin a • f 2 (R p) ∧
        e 2 (R p) = Real.cos a • f 2 (R p) - Real.sin a • f 1 (R p)) :
    ∃ R' : LinearTube e, R'.period = R.period ∧ R'.radius = r ∧
      (∀ p : ℝ × ℂ, ∃ z : ℂ, ‖z‖ = ‖p.2‖ ∧ R' p = R (p.1, z)) ∧
      ∀ t, R' (t, 0) = R (t, 0) ∧ R'.shear t = 0 ∧
        R'.rotation t = ν - 2 * Real.pi * n / R.period := by
  have hT := R.period_pos
  let c : ℂ := 2 * Real.pi * n / R.period * I
  let E (t : ℝ) : ℂ := exp (c * t)
  have hEa (t : ℝ) : E t = exp ((2 * Real.pi * n * t / R.period : ℝ) * I) := by
    simp only [E, c]
    push_cast
    ring_nf
  have hE1 (t : ℝ) : ‖E t‖ = 1 := by rw [hEa, norm_exp_ofReal_mul_I]
  have hEk (t : ℝ) (k : ℤ) : E (t + k * R.period) = E t := by
    have h1 : (R.period : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
    have h2 : c * ((t + k * R.period : ℝ) : ℂ) = c * t + ((n * k : ℤ) : ℂ) * (2 * Real.pi * I) := by
      simp only [c]
      push_cast
      field_simp
    simp only [E, h2]
    exact exp_periodic.int_mul (n * k) _
  have hE (t : ℝ) : HasDerivAt E (c * E t) t := by
    have h1 := ((hasDerivAt_id t).ofReal_comp.const_mul c).cexp
    simpa [E, mul_comm] using h1
  have hEs : ContDiff ℝ ∞ E := by
    have hof : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) := ofRealCLM.contDiff
    fun_prop
  let φ (p : ℝ × ℂ) : ℝ × ℂ := (p.1, E p.1 * p.2)
  have hφn (p : ℝ × ℂ) : ‖(φ p).2‖ = ‖p.2‖ := by simp [φ, hE1]
  have hφ : ContDiff ℝ ∞ φ := contDiff_fst.prodMk ((hEs.comp contDiff_fst).mul contDiff_snd)
  have hφ' (p v : ℝ × ℂ) : fderiv ℝ φ p v = (v.1, E p.1 * (v.2 + v.1 * c * p.2)) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℂ => E p.1) _ p :=
      (hE p.1).hasFDerivAt.comp p hasFDerivAt_fst
    have h2 : HasFDerivAt φ _ p := hasFDerivAt_fst.prodMk (h1.mul hasFDerivAt_snd)
    rw [h2.fderiv]
    refine Prod.ext rfl ?_
    simp
    ring
  have hopen (s : ℝ) : IsOpen {p : ℝ × ℂ | ‖p.2‖ < s} := isOpen_lt (by fun_prop) continuous_const
  have hmf (p v : ℝ × ℂ) (hp : ‖p.2‖ < r) :
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p => R (φ p)) p v =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) R (φ p) (v.1, E p.1 * (v.2 + v.1 * c * p.2)) := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) R (φ p) :=
      (R.contMDiffOn.contMDiffAt ((hopen R.radius).mem_nhds
        ((hφn p).trans_lt (hp.trans_le hrR)))).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp p h1 (hφ.differentiable (by simp) p).mdifferentiableAt
    rw [mfderiv_eq_fderiv] at h2
    exact (congrArg (fun L => L v) h2).trans
      (congrArg (fun w => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) R (φ p) w) (hφ' p v))
  have hlin (q : ℝ × ℂ) (x y : ℝ) : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) R q (0, x + y * I) =
      x • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) R q (0, 1) + y • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) R q (0, I) := by
    have h1 : ((0 : ℝ), (x + y * I : ℂ)) = x • ((0 : ℝ), (1 : ℂ)) + y • ((0 : ℝ), I) := by simp
    let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) R q
    have h2 : D (0, x + y * I) = x • D (0, 1) + y • D (0, I) := by
      rw [h1, map_add, map_smul, map_smul]
    exact h2
  have hE2 (t : ℝ) : E t = Real.cos (2 * Real.pi * n * t / R.period) +
      Real.sin (2 * Real.pi * n * t / R.period) * I := by
    rw [hEa, exp_mul_I, ofReal_cos, ofReal_sin]
  refine ⟨{ period := R.period
            radius := r
            rotation := fun _ => ν - 2 * Real.pi * n / R.period
            shear := fun _ => 0
            toFun := fun p => R (φ p)
            period_pos := hT
            radius_pos := hr
            contDiff_rotation := contDiff_const
            contDiff_shear := contDiff_const
            rotation_add := fun _ => rfl
            shear_add := fun _ => rfl
            contMDiffOn := R.contMDiffOn.comp hφ.contMDiff.contMDiffOn fun p hp =>
              (hφn p).trans_lt ((mem_ofPred.1 hp).trans_le hrR)
            eq_iff := fun p p' hp hp' => ?_
            mfderiv_line := fun p hp => ?_
            mfderiv_one := fun p hp => ?_
            mfderiv_I := fun p hp => ?_ }, rfl, rfl, fun p => ⟨_, hφn p, rfl⟩,
              fun t => ⟨?_, rfl, rfl⟩⟩
  · rw [R.eq_iff _ _ ((hφn p).trans_lt (hp.trans_le hrR)) ((hφn p').trans_lt (hp'.trans_le hrR))]
    refine and_congr_left fun ⟨k, hk⟩ => ?_
    have h1 : p'.1 = p.1 + k * R.period := hk
    simp only [φ, h1, hEk]
    exact mul_right_inj' (exp_ne_zero _)
  · have h1 := R.mfderiv_line (φ p) ((hφn p).trans_lt (hp.trans_le hrR))
    rw [(hν _).1, (hν _).2] at h1
    have h2 : E p.1 * (flow (ν - 2 * Real.pi * n / R.period) 0 p.2 + (1 : ℝ) * c * p.2) =
        flow ν 0 (φ p).2 := by
      simp only [flow, φ, c]
      push_cast
      ring
    rw [hmf p _ hp, h2, h1]
    exact (he (φ p) ((hφn p).trans_lt hp)).1.symm
  · rw [hmf p _ hp]
    refine Eq.trans ?_ (he (φ p) ((hφn p).trans_lt hp)).2.1.symm
    rw [← R.mfderiv_one (φ p) ((hφn p).trans_lt (hp.trans_le hrR)),
      ← R.mfderiv_I (φ p) ((hφn p).trans_lt (hp.trans_le hrR))]
    refine Eq.trans ?_ (hlin (φ p) _ _)
    congr 2
    exact Eq.trans (by simp) (hE2 p.1)
  · rw [hmf p _ hp]
    refine Eq.trans ?_ (he (φ p) ((hφn p).trans_lt hp)).2.2.symm
    rw [← R.mfderiv_one (φ p) ((hφn p).trans_lt (hp.trans_le hrR)),
      ← R.mfderiv_I (φ p) ((hφn p).trans_lt (hp.trans_le hrR)), sub_eq_neg_add, ← neg_smul]
    refine Eq.trans ?_ (hlin (φ p) _ _)
    congr 2
    simp only [ofReal_neg, ofReal_zero, zero_mul, add_zero]
    rw [hE2]
    linear_combination (Real.sin (2 * Real.pi * n * p.1 / R.period) : ℂ) * I_mul_I
  · simp [φ]


/-- The coordinates of a tube are local diffeomorphisms. -/
theorem bijective_mfderiv_linearTube {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (R : LinearTube f) {p : ℝ × ℂ} (hp : ‖p.2‖ < R.radius)
    (v : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (R p))) (hv : ∀ k, v k = f k (R p)) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) R p) := by
  have h1 : Function.Surjective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) R p) := by
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.range_eq_top, eq_top_iff, ← v.span_eq,
      Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [hv]
    fin_cases k
    exacts [⟨_, R.mfderiv_line p hp⟩, ⟨_, R.mfderiv_one p hp⟩, ⟨_, R.mfderiv_I p hp⟩]
  have e : finrank ℝ (ℝ × ℂ) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [Complex.finrank_real_complex]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) R p).toLinearMap) e).2 h1, h1⟩

end SeibergWitten.HeegaardPlug
