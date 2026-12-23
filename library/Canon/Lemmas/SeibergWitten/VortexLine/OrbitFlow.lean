/-
The flow on the zero modes of a vortex of degree one along a closed orbit.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Mode
import Canon.Lemmas.SeibergWitten.VortexLine.Approximate
import Canon.Lemmas.SeibergWitten.VortexLine.FormalSolution
import Canon.Lemmas.SeibergWitten.VortexLine.ModeFlow
import Canon.Lemmas.SeibergWitten.VortexLine.Translate
import Canon.Lemmas.SeibergWitten.VortexLine.ZeroModeDecay

/-!
# The translations of a vortex along a closed orbit

The zero modes of a vortex of degree one are its translations. Along a closed orbit they satisfy the
linearised equation of the orbit.

## Main result

* `SeibergWitten.VortexLine.IsCorrection.exists_isModeFlow`: this equation.
-/

open Complex SeibergWitten.PlaneVortex
open scoped ComplexConjugate Manifold

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e} {κ : ℝ} {q α : ℂ → ℂ}
  {η : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The real linear map with the values `a` and `b` at `1` and `i`. -/
private def realMap {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (a b : G) : ℂ →L[ℝ] G :=
  .smulRightL ℝ ℂ G reCLM a + .smulRightL ℝ ℂ G imCLM b

/-- **The linearised equation on the translations** of a vortex of degree one: they move with the
flow of the orbit. -/
theorem IsCorrection.exists_translation (h : IsCorrection T κ q α η) (hκ : 0 < κ)
    (hα : IsFramed κ 1 q α) : ∃ N : ℝ × ℂ → ℂ →L[ℝ] EuclideanSpace ℂ (Fin 2), HasDecay N ∧
      (∀ t z, N (t + T.period, z) = N (t, z)) ∧ ∀ t z ζ,
        adjointLinearised κ q α (fun w => N (t, w) ζ) z +
          bracketFirst κ (ζ • translationMode κ q α z) (η t z) +
          I • (transport q (T.rotation t) (T.shear t) (fun w => ζ • translationMode κ q α w) z +
            flow (T.rotation t) (T.shear t) ζ • translationMode κ q α z) = 0 := by
  obtain ⟨h1, h2, h3⟩ := hasSlowGrowth_flow T.contDiff_rotation T.contDiff_shear T.rotation_add
    T.shear_add T.period_pos
  let n (p : ℝ × ℂ) (ζ : ℂ) : EuclideanSpace ℂ (Fin 2) := !₂[fderiv ℝ (fun w => η p.1 w 0) p.2 ζ +
    (flow (T.rotation p.1) (T.shear p.1) p.2 * conj ζ).im * translationMode κ q α p.2 0,
      along q (fun w => η p.1 w 1) ζ p.2]
  have hc (ζ : ℂ) : ζ = ζ.re + ζ.im * I ∧ conj ζ = ζ.re - ζ.im * I :=
    ⟨(re_add_im ζ).symm, by apply Complex.ext <;> simp⟩
  have hn (p : ℝ × ℂ) (ζ : ℂ) : realMap (n p 1) (n p I) ζ = n p ζ := by
    have h4 (L : ℂ →L[ℝ] ℂ) (ζ : ℂ) : L ζ = ζ.re * L 1 + ζ.im * L I := by
      conv_lhs => rw [(hc ζ).1, map_add, ← mul_one (ζ.re : ℂ)]
      simp only [← real_smul, map_smul]
    ext i
    fin_cases i
    · simp [realMap, n, h4 _ ζ]
      ring
    · simp [realMap, n, along]
      linear_combination -(del q (fun w => η p.1 w 1) p.2 / 2) * (hc ζ).1 -
        dbar q (fun w => η p.1 w 1) p.2 / 2 * (hc ζ).2
  have hn' (ζ : ℂ) : HasDecay fun p => n p ζ := by
    have hq := hα.hasExpBound.1.hasSlowGrowth
    have hζ := (HasExpBound.const ζ).hasSlowGrowth
    refine isDecaying_iff.1 (HasDecay.isDecaying (b := fun p => along q (fun w => η p.1 w 1) ζ p.2)
      (.add ((h.isDecaying.apply 0).fderiv_snd hζ) (.mul ((h3.mul hζ.conj).clm (ofRealCLM ∘L imCLM))
        ((hα.isDecaying_translationMode hκ).apply 0))) ?_)
    simpa only [along, div_eq_inv_mul] using (((h.isDecaying.apply 1).del hq).const_mul ζ |>.add
      (((h.isDecaying.apply 1).dbar hq).const_mul (conj ζ))).const_mul 2⁻¹
  refine ⟨fun p => realMap (n p 1) (n p I), ((hn' 1).clm _).add ((hn' I).clm _), fun t z => ?_,
    fun t z ζ => ?_⟩
  · simp only [n, T.rotation_add, T.shear_add, h.periodic]
  · simp only [hn]
    exact hα.isVortex.adjointLinearised_translate hκ (h.isDecaying.1.comp (contDiff_prodMk_right t))
      (h.equation t) ζ z

/-- **The flow on the zero modes** of a vortex of degree one along a nondegenerate orbit. -/
theorem IsCorrection.exists_isModeFlow (h : IsCorrection T κ q α η) (hκ : 0 < κ)
    (hα : IsFramed κ 1 q α) (hd : ∫ z, κ * (1 - ‖α z‖ ^ 2) = 2 * Real.pi) (hT : T.IsNondegenerate) :
    ∃ (m : Module.Basis (Fin 1) ℂ (zeroModes κ q α)) (A : _) (N : _),
      IsModeFlow T κ q α η m A N := by
  obtain ⟨m, hm⟩ := hα.isVortex.exists_basis_zeroModes hκ hd
  obtain ⟨N, hN, hNp, hNe⟩ := h.exists_translation hκ hα
  let A (t : ℝ) : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) := (I * T.rotation t) • .id ℝ (Fin 1 → ℂ) +
    T.shear t • .pi fun j => conjCLE ∘L .proj j
  have hA (t : ℝ) (s : Fin 1 → ℂ) : A t s = fun _ => flow (T.rotation t) (T.shear t) (s 0) :=
    funext fun j => by
      rw [Subsingleton.elim j 0]
      rfl
  let p : (Fin 1 → ℂ) →L[ℝ] ℂ := .proj 0
  refine ⟨m, A, fun x => N x ∘L p, ?_, hN.clm (.precomp (EuclideanSpace ℂ (Fin 2)) p),
    fun t z => ?_, fun t z s => ?_, fun s hs hp => ?_⟩
  · exact ((contDiff_const.mul (ofRealCLM.contDiff.comp T.contDiff_rotation)).smul
      contDiff_const).add (T.contDiff_shear.smul contDiff_const)
  · simp only [A, T.rotation_add, T.shear_add, hNp, and_self]
  · have h5 (c : ℂ) : (c • m 0 : zeroModes κ q α).1 = fun w => c • translationMode κ q α w := by
      rw [← hm]
      rfl
    simp only [hA, Fin.sum_univ_one, h5]
    exact hNe t z (s 0)
  · have h4 := hT (fun t => s t 0) (fun t => ?_) fun t => congrFun (hp t) 0
    · exact funext fun t => funext fun j => by
        rw [Subsingleton.elim j 0]
        exact congrFun h4 t
    · have h5 := hs t
      rw [hA] at h5
      exact hasDerivAt_pi.1 h5 0

end SeibergWitten.VortexLine
