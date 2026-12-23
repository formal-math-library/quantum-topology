import Canon.Lemmas.TorusBundle.Homeomorphic
import Canon.Lemmas.TorusBundle.Rademacher
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sign

/-!
# Coordinates in which the deck group of a hyperbolic torus bundle preserves the Sol metric

For a hyperbolic matrix the lines of the eigenvectors give coordinates on `ℝ² × ℝ` in which
every deck transformation of the torus bundle has the form
`(x, y, t) ↦ (a + σ e^c x, b + σ e^(-c) y, c + t)` with `σ = ±1`: a left translation of the group
Sol, composed with the point reflection of the planes when the trace is negative.

## Main results

* `TorusBundle.exists_eigenCoordinates`: the coordinates of the plane.
* `TorusBundle.exists_solCoordinates`: the coordinates of the covering space.
* `TorusBundle.exists_solCovering`: the torus bundle is covered by `ℝ³` so that any two points
  of a fibre are exchanged by such a map over the bundle.
-/

open Matrix Real
open scoped MatrixGroups

noncomputable section

namespace TorusBundle

/-- A hyperbolic matrix is diagonal in suitable coordinates of the plane, with eigenvalues
`σ e^s` and `σ e^(-s)` for a sign `σ` and a non-zero `s`. -/
theorem exists_eigenCoordinates {B : SL(2, ℤ)}
    (hB : 2 < |Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℤ)|) :
    ∃ (P : (Fin 2 → ℝ) ≃ₗ[ℝ] ℝ × ℝ) (s σ : ℝ), s ≠ 0 ∧ σ * σ = 1 ∧
      ∀ v, P (((realMatrix B : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) =
        (σ * exp s * (P v).1, σ * exp (-s) * (P v).2) := by
  obtain ⟨-, hc⟩ := offDiag_ne_zero hB
  rw [trace_fin_two] at hB
  have hdet : ((B 0 0 : ℤ) : ℝ) * (B 1 1 : ℤ) - (B 0 1 : ℤ) * (B 1 0 : ℤ) = 1 := by
    exact_mod_cast (det_fin_two (B : Matrix (Fin 2) (Fin 2) ℤ)).symm.trans B.det_coe
  set a : ℝ := ((B 0 0 : ℤ) : ℝ) with ha
  set b : ℝ := ((B 0 1 : ℤ) : ℝ) with hb
  set c : ℝ := ((B 1 0 : ℤ) : ℝ) with hc'
  set d : ℝ := ((B 1 1 : ℤ) : ℝ) with hd
  have hc0 : c ≠ 0 := by simpa [hc'] using hc
  have hτ : 2 < |a + d| := by
    rw [ha, hd, ← Int.cast_add, ← Int.cast_abs]
    exact_mod_cast hB
  set r := √((a + d) ^ 2 - 4) with hr
  have hdisc : 0 < (a + d) ^ 2 - 4 := by nlinarith [abs_mul_abs_self (a + d)]
  have hr2 : r ^ 2 = (a + d) ^ 2 - 4 := sq_sqrt hdisc.le
  have hr0 : 0 < r := sqrt_pos.2 hdisc
  set μ₁ := (a + d + r) / 2 with hμ₁
  set μ₂ := (a + d - r) / 2 with hμ₂
  have hmul : μ₁ * μ₂ = 1 := by
    rw [hμ₁, hμ₂]
    linear_combination -(1 / 4 : ℝ) * hr2
  have hμ0 : μ₁ ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  have hμabs : |μ₁| ≠ 1 := fun h => by
    have h1 : μ₁ * μ₁ = 1 := by rw [← abs_mul_abs_self, h, one_mul]
    have : μ₁ = μ₂ := mul_left_cancel₀ hμ0 (h1.trans hmul.symm)
    rw [hμ₁, hμ₂] at this
    linarith
  let F : (Fin 2 → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    LinearMap.prod (c • LinearMap.proj 0 + (μ₁ - a) • LinearMap.proj 1)
      (c • LinearMap.proj 0 + (μ₂ - a) • LinearMap.proj 1)
  have hF : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    simp only [F, LinearMap.prod_apply, Function.prod_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, Prod.mk_eq_zero] at hv
    have h1 : r * v 1 = 0 := by
      have : μ₁ - μ₂ = r := by rw [hμ₁, hμ₂]; ring
      linear_combination hv.1 - hv.2 - v 1 * this
    have hv1 : v 1 = 0 := (mul_eq_zero.1 h1).resolve_left hr0.ne'
    have hv0 : v 0 = 0 := by simpa [hv1, hc0] using hv.1
    funext i
    fin_cases i <;> assumption
  let P := LinearEquiv.ofInjectiveOfFinrankEq F hF (by simp)
  refine ⟨P, Real.log |μ₁|, Real.sign μ₁, ?_, ?_, fun v => ?_⟩
  · exact Real.log_ne_zero_of_pos_of_ne_one (abs_pos.2 hμ0) hμabs
  · rcases hμ0.lt_or_gt with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
  have hexp : Real.sign μ₁ * exp (Real.log |μ₁|) = μ₁ := by
    rw [exp_log (abs_pos.2 hμ0)]
    rcases hμ0.lt_or_gt with h | h <;>
      simp [Real.sign_of_neg, Real.sign_of_pos, abs_of_neg, abs_of_pos, h]
  have hexp' : Real.sign μ₁ * exp (-Real.log |μ₁|) = μ₂ := by
    rw [exp_neg, exp_log (abs_pos.2 hμ0)]
    apply mul_left_cancel₀ hμ0
    rw [hmul]
    rcases hμ0.lt_or_gt with h | h <;>
      simp [Real.sign_of_neg, Real.sign_of_pos, abs_of_neg, abs_of_pos, h, hμ0]
  rw [hexp, hexp']
  change F _ = (μ₁ * (F v).1, μ₂ * (F v).2)
  simp only [F, LinearMap.prod_apply, Function.prod_apply, LinearMap.add_apply,
    LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, SpecialLinearGroup.map_apply_coe,
    RingHom.mapMatrix_apply, mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
    Int.coe_castRingHom, ← ha, ← hb, ← hc', ← hd]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [hμ₁]
    linear_combination (-v 1) * hdet - v 1 / 4 * hr2
  · rw [hμ₂]
    linear_combination (-v 1) * hdet - v 1 / 4 * hr2

/-- **In suitable coordinates the deck group of a hyperbolic torus bundle acts by left
translations of Sol composed with point reflections of the planes.** -/
theorem exists_solCoordinates {B : SL(2, ℤ)}
    (hB : 2 < |Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℤ)|) :
    ∃ H : (Fin 2 → ℝ) × ℝ ≃ₜ ℝ × ℝ × ℝ, ∀ g : Deck B, ∃ a b c σ : ℝ, σ * σ = 1 ∧
      ∀ e, H (g • e) =
        (a + σ * exp c * (H e).1, b + σ * exp (-c) * (H e).2.1, c + (H e).2.2) := by
  obtain ⟨P, s, σ, hs, hσ, hP⟩ := exists_eigenCoordinates hB
  have hσ0 : σ ≠ 0 := left_ne_zero_of_mul_eq_one hσ
  have hpow : ∀ (n : ℤ) v, P (((realMatrix (B ^ n) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) =
      (σ ^ n * exp (n * s) * (P v).1, σ ^ n * exp (-(n * s)) * (P v).2) := by
    intro n
    induction n using Int.induction_on with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [_root_.zpow_add_one, map_mul, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, ih, hP,
        zpow_add_one₀ hσ0]
      refine Prod.ext ?_ ?_ <;> push_cast <;> rw [show ∀ x : ℝ, (x + 1) * s = x * s + s from
        fun x => by ring] <;> simp only [neg_add, exp_add] <;> ring
    | pred k ih =>
      intro v
      have hinv : ∀ w, P (((realMatrix B⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w) =
          (σ * exp (-s) * (P w).1, σ * exp s * (P w).2) := fun w => by
        have h := hP (((realMatrix B⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w)
        rw [mulVec_mulVec, ← SpecialLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one,
          SpecialLinearGroup.coe_one, one_mulVec, Prod.ext_iff] at h
        have hes : exp s * exp (-s) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
        refine Prod.ext ?_ ?_ <;> dsimp only at h ⊢
        · rw [h.1]; linear_combination (-(P _).1 * σ * σ) * hes - (P _).1 * hσ
        · rw [h.2]; linear_combination (-(P _).2 * σ * σ) * hes - (P _).2 * hσ
      rw [_root_.zpow_sub_one, map_mul, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, ih, hinv,
        zpow_sub_one₀ hσ0, inv_eq_of_mul_eq_one_right hσ]
      refine Prod.ext ?_ ?_ <;> push_cast <;> rw [show ∀ x : ℝ, (x - 1) * s = x * s + -s from
        fun x => by ring] <;> simp only [neg_add, neg_neg, exp_add] <;> ring
  refine ⟨(P.toContinuousLinearEquiv.toHomeomorph.prodCongr (Homeomorph.mulLeft₀ s hs)).trans
    (Homeomorph.prodAssoc ℝ ℝ ℝ), fun g => ⟨(P fun i => (g.vec i : ℝ)).1,
      (P fun i => (g.vec i : ℝ)).2, g.deg * s, σ ^ g.deg, ?_, fun e => ?_⟩⟩
  · rw [← mul_zpow, hσ, one_zpow]
  rw [Deck.smul_def]
  simp only [Homeomorph.trans_apply, Homeomorph.coe_prodCongr, Prod.map, Homeomorph.prodAssoc,
    Homeomorph.homeomorph_mk_coe, Equiv.prodAssoc_apply, ContinuousLinearEquiv.coe_toHomeomorph,
    LinearEquiv.coe_toContinuousLinearEquiv', map_add, hpow, Homeomorph.coe_mulLeft₀]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

/-- **A hyperbolic torus bundle is covered by `ℝ³` with deck maps of the form
`(x, y, t) ↦ (a + σ e^c x, b + σ e^(-c) y, c + t)`.** -/
theorem exists_solCovering {A : SL(2, ℤ)}
    (hA : 2 < |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ)|) :
    ∃ p : ℝ × ℝ × ℝ → Manifold3.TorusBundle A, IsCoveringMap p ∧ Function.Surjective p ∧
      ∀ u w, p u = p w → ∃ a b c σ : ℝ, σ * σ = 1 ∧
        w = (a + σ * exp c * u.1, b + σ * exp (-c) * u.2.1, c + u.2.2) ∧
        ∀ z, p (a + σ * exp c * z.1, b + σ * exp (-c) * z.2.1, c + z.2.2) = p z := by
  have hA' : 2 < |Matrix.trace ((A⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)| := by
    rwa [SpecialLinearGroup.coe_inv, adjugate_fin_two, trace_fin_two_of, add_comm,
      ← trace_fin_two]
  obtain ⟨H, hH⟩ := exists_solCoordinates hA'
  have hq := isQuotientCoveringMap_deck isOpenQuotientMap_torusProj torusProj_eq_iff
    (torusAutomorphism_torusProj A⁻¹) (MappingTorusB.isPresentation_mk
      (Manifold3.torusAutomorphism A⁻¹).toHomeomorph)
  refine ⟨_, hq.isCoveringMap.comp_homeomorph H.symm, hq.toIsQuotientMap.surjective.comp
    H.symm.surjective, fun u w h => ?_⟩
  obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 h.symm
  obtain ⟨a, b, c, σ, hσ, hg'⟩ := hH g
  refine ⟨a, b, c, σ, hσ, ?_, fun z => ?_⟩
  · have h1 := hg' (H.symm u)
    rw [show g • H.symm u = H.symm w from hg] at h1
    simpa using h1
  · simp only [Function.comp_apply]
    have h1 : H.symm (a + σ * exp c * z.1, b + σ * exp (-c) * z.2.1, c + z.2.2) =
        g • H.symm z := by
      rw [Homeomorph.symm_apply_eq, hg', Homeomorph.apply_symm_apply]
    rw [h1]
    exact hq.map_smul g

end TorusBundle
