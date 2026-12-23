/-
The shift of the logarithm of an injective loop of the punctured plane is at most one.
-/
import Canon.Lemmas.Surface.SimpleLoopDegree
import Canon.Lemmas.Jordan.Components
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Injective loops given by their logarithms

Let `θ` be a continuous line with `θ (t + 1) = θ t + d` such that `exp (2πi θ)` is injective on
a period.  Then `|d| ≤ 1`, and if `d ≠ 0` the loop goes around the origin.

* `Surface.natAbs_le_one_of_exp_loop`, `Surface.zero_mem_inside_of_exp_loop`.
-/

open Set Topology Complex

namespace Surface

variable {θ : ℝ → ℂ} {d : ℤ}

/-- The loop of a logarithm, with its degree. -/
theorem exists_circleLoop_of_exp_loop (hθ : Continuous θ) (hd : ∀ t, θ (t + 1) = θ t + d)
    (hinj : ∀ t t' (n : ℤ), θ t' = θ t + n → ∃ l : ℤ, t' = t + l) :
    ∃ (γ : C(Circle, ℂ)) (h0 : ∀ z, γ z ≠ 0), Function.Injective γ ∧
      range γ = range (fun t => Complex.exp (2 * Real.pi * I * θ t)) ∧
      Circle.degree (Disc.directionFrom 0 γ h0) = d := by
  set g : ℝ → ℂ := fun t => Complex.exp (2 * Real.pi * I * θ t) with hg
  have hper : Function.Periodic g 1 := fun t => by
    simp only [hg, hd]
    rw [mul_add, Complex.exp_add, show (2 * Real.pi * I * d : ℂ) = d * (2 * Real.pi * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hlc : Continuous hper.lift := by
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    exact Complex.continuous_exp.comp (continuous_const.mul hθ)
  set e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero with he
  set γ : C(Circle, ℂ) := ⟨fun w => hper.lift (e.symm w), hlc.comp e.symm.continuous⟩ with hγ
  have hγs : ∀ s : ℝ, γ (Circle.exp s) = g (s / (2 * Real.pi)) := fun s => by
    have : e ((s / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) = Circle.exp s := by
      rw [he, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
      congr 1
      field_simp
    rw [hγ, ← this]
    simp only [ContinuousMap.coe_mk, Homeomorph.symm_apply_apply]
    rfl
  have h0 : ∀ z, γ z ≠ 0 := fun z => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    rw [hγs]
    exact Complex.exp_ne_zero _
  refine ⟨γ, h0, fun a b hab => ?_, ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective a
    obtain ⟨r, rfl⟩ := Circle.exp_surjective b
    rw [hγs, hγs] at hab
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hab.symm
    obtain ⟨l, hl⟩ := hinj (s / (2 * Real.pi)) (r / (2 * Real.pi)) n
      (mul_left_cancel₀ two_pi_I_ne_zero (by rw [hn]; ring))
    refine Circle.exp_eq_exp.2 ⟨-l, ?_⟩
    rw [div_eq_iff (by positivity)] at hl
    field_simp at hl
    push_cast
    linarith
  · ext z
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective w
      exact ⟨_, (hγs s).symm⟩
    · rintro ⟨t, rfl⟩
      refine ⟨Circle.exp (2 * Real.pi * t), ?_⟩
      rw [hγs, mul_div_cancel_left₀ _ (by positivity)]
  · refine Circle.degree_eq_of_lift (F := fun s => 2 * Real.pi * (θ (s / (2 * Real.pi))).re)
      (continuous_const.mul (Complex.continuous_re.comp (hθ.comp (continuous_id.div_const _))))
      (fun s => Circle.ext ?_) (t := 0) ?_
    · rw [Circle.coe_exp, Disc.coe_directionFrom, sub_zero, hγs, hg]
      simp only [Complex.norm_exp]
      rw [Complex.ofReal_exp, ← Complex.exp_sub]
      congr 1
      refine Complex.ext ?_ ?_ <;> simp
    · simp only [zero_add, zero_div]
      rw [div_self (by positivity : (2 * Real.pi) ≠ 0)]
      have := hd 0
      rw [zero_add] at this
      rw [this]
      simp
      ring

/-- **An injective loop winds at most once.** -/
theorem natAbs_le_one_of_exp_loop (hθ : Continuous θ) (hd : ∀ t, θ (t + 1) = θ t + d)
    (hinj : ∀ t t' (n : ℤ), θ t' = θ t + n → ∃ l : ℤ, t' = t + l) : d.natAbs ≤ 1 := by
  obtain ⟨γ, h0, hγ, -, hdeg⟩ := exists_circleLoop_of_exp_loop hθ hd hinj
  simpa [hdeg] using SimpleLoop.natAbs_degree_directionFrom_zero_le_one γ hγ h0

/-- An injective loop with nonzero winding has the origin inside. -/
theorem zero_mem_inside_of_exp_loop (hθ : Continuous θ) (hd : ∀ t, θ (t + 1) = θ t + d)
    (hinj : ∀ t t' (n : ℤ), θ t' = θ t + n → ∃ l : ℤ, t' = t + l) (hd0 : d ≠ 0) :
    (0 : ℂ) ∈ Jordan.inside (range fun t => Complex.exp (2 * Real.pi * I * θ t)) := by
  obtain ⟨γ, h0, -, hr, hdeg⟩ := exists_circleLoop_of_exp_loop hθ hd hinj
  rw [← hr]
  refine ⟨fun ⟨z, hz⟩ => h0 z hz, ?_⟩
  by_contra hb
  have := SimpleLoop.nullhomotopic_directionFrom_of_not_isBounded γ h0 hb
  rw [← Circle.degree_eq_zero_iff_nullhomotopic, hdeg] at this
  exact hd0 this

end Surface
