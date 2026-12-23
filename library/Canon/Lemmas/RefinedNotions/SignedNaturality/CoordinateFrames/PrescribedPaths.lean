/-
Fields of invertible real matrices on a torus with paths of matrices prescribed near finitely many
points.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.RealFrames
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Prescribed paths of frames near finitely many points

Near finitely many points of a torus paths of invertible matrices that start at the identity are
given.  They extend to a path of fields of invertible matrices on the torus that starts at the
identity: the paths are run through with a speed that is one near one of the points and zero near
the others, and multiplied.

## Main results

* `RefinedNotions.SignedNaturality.exists_matrixField_of_paths`: the path of fields.
-/

open Set Filter FloerAnalysis.Orientation
open scoped ContDiff Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ}

/-- A function on the torus, smooth in the angles, that is one near a point and zero near finitely
many others. -/
theorem exists_torusBump {P : Set (Fin d → Circle)} (hP : P.Finite) {x : Fin d → Circle}
    (hx : x ∉ P) : ∃ ρ : (Fin d → Circle) → ℝ,
      (ContDiff ℝ ∞ fun φ : Fin d → ℝ => ρ fun k => Circle.exp (φ k)) ∧
      (∀ᶠ σ in 𝓝 x, ρ σ = 1) ∧ ∀ y ∈ P, ∀ᶠ σ in 𝓝 y, ρ σ = 0 := by
  classical
  let D : (Fin d → Circle) → (Fin d → Circle) → ℝ := fun σ τ =>
    ∑ k, Complex.normSq ((σ k : ℂ) - (τ k : ℂ))
  have hD : ∀ {σ τ}, σ ≠ τ → D σ τ ≠ 0 := fun {σ τ} h h0 => h (funext fun k => Subtype.ext (by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _).1 h0 k
      (Finset.mem_univ k)
    exact sub_eq_zero.1 (Complex.normSq_eq_zero.1 this)))
  let b : (Fin d → Circle) → ℝ := fun σ => ∏ y ∈ hP.toFinset, D σ y / D x y
  have hbc : Continuous b := by
    refine continuous_finsetProd _ fun y _ => Continuous.div_const (continuous_finsetSum _
      fun k _ => Complex.continuous_normSq.comp ?_) _
    exact (continuous_subtype_val.comp (continuous_apply k)).sub continuous_const
  have hbs : ContDiff ℝ ∞ fun φ : Fin d → ℝ => b fun k => Circle.exp (φ k) := by
    refine contDiff_prod fun y _ => ContDiff.div_const (ContDiff.sum fun k _ => ?_) _
    simp only [Complex.normSq_apply, Circle.coe_exp, Complex.sub_re, Complex.sub_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    fun_prop
  have hbx : b x = 1 := Finset.prod_eq_one fun y hy =>
    div_self (hD fun e => hx (e ▸ hP.mem_toFinset.1 hy))
  have hby : ∀ y ∈ P, b y = 0 := fun y hy =>
    Finset.prod_eq_zero (hP.mem_toFinset.2 hy) (by simp [D])
  refine ⟨fun σ => Real.smoothTransition (3 * b σ - 1), Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul hbs).sub contDiff_const), ?_, fun y hy => ?_⟩
  · filter_upwards [hbc.continuousAt.eventually (lt_mem_nhds (show 2 / 3 < b x by
      rw [hbx]; norm_num))] with σ hσ
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · filter_upwards [hbc.continuousAt.eventually (gt_mem_nhds (show b y < 1 / 3 by
      rw [hby y hy]; norm_num))] with σ hσ
    exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- **Prescribed paths of frames.**  There is a path of fields of invertible real matrices on the
torus, smooth in the angles, that starts at the identity and near finitely many points is a given
path of matrices. -/
theorem exists_matrixField_of_paths {n : Type*} [Fintype n] [DecidableEq n]
    {P : Set (Fin d → Circle)} (hP : P.Finite) (A : (Fin d → Circle) → ℝ → Matrix n n ℝ)
    (hA : ∀ σ ∈ P, ∀ i j, ContDiff ℝ ∞ fun t => A σ t i j) (hAd : ∀ σ ∈ P, ∀ t, (A σ t).det ≠ 0)
    (hA0 : ∀ σ ∈ P, A σ 0 = 1) :
    ∃ M : ℝ → (Fin d → Circle) → Matrix n n ℝ,
      (∀ i j, ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) => M p.1 (fun k => Circle.exp (p.2 k)) i j) ∧
      (∀ t σ, (M t σ).det ≠ 0) ∧ (∀ σ, M 0 σ = 1) ∧
      ∀ σ ∈ P, ∀ᶠ τ in 𝓝 σ, ∀ t, M t τ = A σ t := by
  induction P, hP using Set.Finite.induction_on with
  | empty =>
    exact ⟨fun _ _ => 1, fun _ _ => contDiff_const, fun _ _ => by simp, fun _ => rfl, nofun⟩
  | @insert x P hx hP ih =>
    obtain ⟨M, hM, hMd, hM0, hMP⟩ := ih (fun σ hσ => hA σ (mem_insert_of_mem x hσ))
      (fun σ hσ => hAd σ (mem_insert_of_mem x hσ)) fun σ hσ => hA0 σ (mem_insert_of_mem x hσ)
    obtain ⟨ρ, hρ, hρx, hρP⟩ := exists_torusBump hP hx
    have hxP := mem_insert x P
    have hρ' : ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) => ρ fun k => Circle.exp (p.2 k) :=
      hρ.comp contDiff_snd
    refine ⟨fun t σ => M (t * (1 - ρ σ)) σ * A x (t * ρ σ), contDiff_mul_entries
      (fun i j => (hM i j).comp ((contDiff_fst.mul (contDiff_const.sub hρ')).prodMk contDiff_snd))
      fun i j => (hA x hxP i j).comp (contDiff_fst.mul hρ'), fun t σ => ?_, fun σ => ?_, ?_⟩
    · rw [Matrix.det_mul]
      exact mul_ne_zero (hMd _ _) (hAd x hxP _)
    · simp [hM0, hA0 x hxP]
    · rintro σ (rfl | hσ)
      · filter_upwards [hρx] with τ hτ t
        simp [hτ, hM0]
      · filter_upwards [hρP σ hσ, hMP σ hσ] with τ hτ h t
        simp [hτ, h, hA0 x hxP]

end RefinedNotions.SignedNaturality

end
