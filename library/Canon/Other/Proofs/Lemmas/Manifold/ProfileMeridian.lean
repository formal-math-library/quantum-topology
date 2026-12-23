import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Meridians of a curve that is a graph over the height

In coordinates in which a curve is the graph of a function of the height near a level, and the set
it lies in is the curve alone there, a small closed curve round it in the level is a meridian.

## Main results

* `Canon.exists_isMeridianLoop_profile`
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Space squeezed into the cube of half side `k π / 2` and sheared along the graph of `g` over the
heights next to `z₀`. -/
private def shear (g : ℝ → ℝ) (z₀ k : ℝ) (x : E3) : E3 :=
  !₂[g (z₀ + k * arctan (x 2)) + k * arctan (x 0), k * arctan (x 1), z₀ + k * arctan (x 2)]

private lemma arctan_bound {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : |δ / 2 * arctan u| < δ := by
  rw [abs_mul, abs_of_pos (half_pos hδ)]
  have : |arctan u| < 2 := lt_of_lt_of_le
    (abs_lt.2 ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩) (by linarith [pi_le_four])
  nlinarith

private lemma shear_diffeo {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (z₀ : ℝ) {k : ℝ} (hk : 0 < k) :
    Injective (shear g z₀ k) ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (shear g z₀ k) ∧
      IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) (shear g z₀ k) := by
  let pr : Fin 3 → E3 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hA : ∀ i, ContDiff ℝ ∞ fun y : E3 => k * arctan (y i) := fun i =>
    contDiff_const.mul (contDiff_arctan.comp (pr i).contDiff)
  have hS : ContDiff ℝ ∞ (shear g z₀ k) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · simpa [shear] using (hg.comp (contDiff_const.add (hA 2))).add (hA 0)
    · simpa [shear] using hA 1
    · simpa [shear] using contDiff_const.add (hA 2)
  have hinj : Injective (shear g z₀ k) := fun x y e => by
    have e0 := congrArg (fun p : E3 => p 0) e
    have e1 := congrArg (fun p : E3 => p 1) e
    have e2 := congrArg (fun p : E3 => p 2) e
    simp [shear, hk.ne', arctan_injective.eq_iff] at e0 e1 e2
    simp [e2, hk.ne', arctan_injective.eq_iff] at e0
    ext i; fin_cases i
    exacts [e0, e1, e2]
  have hdet : ∀ x, 0 < LinearMap.det (fderiv ℝ (shear g z₀ k) x).toLinearMap := fun x => by
    set a : Fin 3 → ℝ := fun i => k * (1 / (1 + x i ^ 2))
    have hp : ∀ i, HasFDerivAt (fun y : E3 => k * arctan (y i)) (a i • pr i) x := fun i =>
      ((pr i).hasFDerivAt.arctan.const_mul k).congr_fderiv (by rw [smul_smul]; rfl)
    let L : E3 →L[ℝ] E3 :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![(deriv g (z₀ + k * arctan (x 2)) * a 2) • pr 2 + a 0 • pr 0, a 1 • pr 1, a 2 • pr 2])
    have hL : HasFDerivAt (shear g z₀ k) L x := by
      rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
      intro i
      rw [hasFDerivWithinAt_univ]
      fin_cases i
      · refine (((hg.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x
          ((hp 2).const_add z₀)).add (hp 0)).congr_fderiv ?_
        ext v; simp [L, pr]; ring
      · exact (hp 1).congr_fderiv (by ext v; simp [L, pr])
      · exact ((hp 2).const_add z₀).congr_fderiv (by ext v; simp [L, pr])
    rw [hL.fderiv, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    have ha : ∀ i, 0 < a i := fun i => mul_pos hk (by positivity)
    have := mul_pos (mul_pos (ha 0) (ha 1)) (ha 2)
    simp [LinearMap.toMatrix_apply, L, pr]
    linarith
  refine ⟨hinj, fun x => isLocalDiffeomorphAt_of_injOn isOpen_univ hS.contMDiff.contMDiffOn
    hinj.injOn (fun y _ => ?_) (mem_univ x), fun x => ?_⟩
  · rw [show mfderiv (𝓡 3) (𝓡 3) (shear g z₀ k) y = fderiv ℝ (shear g z₀ k) y from
      mfderiv_eq_fderiv]
    exact (LinearMap.equivOfDetNeZero _ (hdet y).ne').bijective
  · refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [differential, mfderiv_eq_fderiv]
    exact hdet x

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

/-- A curve that in coordinates is the graph of `g` over the heights near `z₀`, in a set that is
this curve alone near it, has a small closed curve round it at height `z₀` as a meridian. -/
theorem exists_isMeridianLoop_profile {ψ : E3 → M} (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ)
    (hψi : Injective ψ) (hψo : IsOrientationPreserving (standardOrientation 3) o ψ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) {z₀ δ : ℝ} (hδ : 0 < δ) {K : Set M}
    (hK : ∀ u v z : ℝ, |u| < δ → |v| < δ → |z - z₀| < δ →
      (ψ !₂[g z + u, v, z] ∈ K ↔ u = 0 ∧ v = 0))
    {a : ℝ → M} {D : Set ℝ} {zf : ℝ → ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hzc : ContinuousOn zf (Icc t₁ t₂)) (hzm : StrictMonoOn zf (Icc t₁ t₂))
    (hlo : zf t₁ ≤ z₀ - δ) (hhi : z₀ + δ ≤ zf t₂) (hD : Icc t₁ t₂ ⊆ D)
    (ha : ∀ t ∈ Icc t₁ t₂, |zf t - z₀| < δ → a t = ψ !₂[g (zf t), 0, zf t]) :
    ∃ γ : C(Circle, ↥Kᶜ), IsMeridianLoop o K a D γ ∧
      ∀ w : Circle, (γ w : M) =
        ψ !₂[g z₀ + δ / 2 * arctan (w : ℂ).re, δ / 2 * arctan (w : ℂ).im, z₀] := by
  have hk : 0 < δ / 2 := half_pos hδ
  obtain ⟨hΦi, hΦl, hΦo⟩ := shear_diffeo hg z₀ hk
  set Φ := shear g z₀ (δ / 2)
  have hmem : ∀ x, ψ (Φ x) ∈ K ↔ x 0 = 0 ∧ x 1 = 0 := fun x => by
    refine (hK _ _ _ (arctan_bound hδ (x 0)) (arctan_bound hδ (x 1)) ?_).trans (by simp [hδ.ne'])
    simpa using arctan_bound hδ (x 2)
  set h : ℝ → ℝ := fun z => z₀ + δ / 2 * arctan z
  have hh : ∀ z, |h z - z₀| < δ := fun z => by simpa [h] using arctan_bound hδ z
  have hex : ∀ z, ∃ t ∈ Icc t₁ t₂, zf t = h z := fun z => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hh z)
    exact intermediate_value_Icc ht hzc ⟨by linarith, by linarith⟩
  choose σ hσ hσe using hex
  have hσlt : ∀ z, σ z ∈ Ioo t₁ t₂ := fun z => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hh z)
    refine ⟨(hσ z).1.lt_of_ne fun e => ?_, (hσ z).2.lt_of_ne fun e => ?_⟩
    · have := hσe z; rw [← e] at this; linarith
    · have := hσe z; rw [e] at this; linarith
  have hhm : StrictMono h := fun x y hxy =>
    add_lt_add_right (mul_lt_mul_of_pos_left (arctan_strictMono hxy) hk) _
  have hσm : StrictMono σ := fun x y hxy => (hzm.lt_iff_lt (hσ x) (hσ y)).1 (by
    rw [hσe, hσe]; exact hhm hxy)
  have hσc : Continuous σ :=
    continuous_iff_continuousAt.2 fun z => Metric.tendsto_nhds.2 fun ε hε => by
    set e := min ε (min (σ z - t₁) (t₂ - σ z)) / 2
    have he : 0 < e :=
      half_pos (lt_min hε (lt_min (sub_pos.2 (hσlt z).1) (sub_pos.2 (hσlt z).2)))
    have he1 : 2 * e ≤ ε := by simp [e, mul_div_cancel₀]
    have he2 : 2 * e ≤ σ z - t₁ := by simp [e, mul_div_cancel₀]
    have he3 : 2 * e ≤ t₂ - σ z := by simp [e, mul_div_cancel₀]
    have hm1 : σ z - e ∈ Icc t₁ t₂ := ⟨by linarith, by linarith⟩
    have hm2 : σ z + e ∈ Icc t₁ t₂ := ⟨by linarith, by linarith⟩
    have hhc : ContinuousAt h z := by fun_prop
    filter_upwards [hhc.preimage_mem_nhds (isOpen_Ioo.mem_nhds (show h z ∈
      Ioo (zf (σ z - e)) (zf (σ z + e)) from
        ⟨hσe z ▸ hzm hm1 (hσ z) (by linarith), hσe z ▸ hzm (hσ z) hm2 (by linarith)⟩))] with u hu
    have a1 := (hzm.lt_iff_lt hm1 (hσ u)).1 (hσe u ▸ hu.1 : zf (σ z - e) < zf (σ u))
    have a2 := (hzm.lt_iff_lt (hσ u) hm2).1 (hσe u ▸ hu.2 : zf (σ u) < zf (σ z + e))
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  let p : Circle → E3 := fun w => !₂[(w : ℂ).re, (w : ℂ).im, 0]
  have hp : Continuous p :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop)
  have hpK : ∀ w, ψ (Φ (p w)) ∈ Kᶜ := fun w e => by
    obtain ⟨h0, h1⟩ := (hmem _).1 e
    simp [p] at h0 h1
    exact Circle.coe_ne_zero w (Complex.ext h0 h1)
  refine ⟨⟨fun w => ⟨_, hpK w⟩, ((hψ.contMDiff.continuous.comp hΦl.contMDiff.continuous).comp
    hp).subtype_mk _⟩, ⟨ψ ∘ Φ, fun x => (hΦl x).comp (K := 𝓡 3) (P := M) (hψ _), hψi.comp hΦi,
      IsOrientationPreserving.comp (fun x => hψo x) hΦo
        (fun y => (hψ y).mdifferentiableAt (by simp))
        (fun y => (hΦl y).mdifferentiableAt (by simp)),
      hmem, ⟨σ, hσm, hσc, fun z => ⟨hD (hσ z), ?_⟩⟩, fun w => rfl⟩, fun w => ?_⟩
  · rw [ha _ (hσ z) (hσe z ▸ hh z), hσe, comp_apply]
    simp [Φ, shear, h]
  · show ψ (Φ (p w)) = _
    simp [Φ, shear, p]

end Canon

end
