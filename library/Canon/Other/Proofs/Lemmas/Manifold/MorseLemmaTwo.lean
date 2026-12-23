import Canon.Other.Proofs.Lemmas.Knot.DiffeoIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# The lemma of Morse in the plane, with parameters

Near a non-degenerate critical point a smooth function of two variables is, in suitable smooth
coordinates, its value plus a sum of two signed squares. In a family of such functions the
critical point and value move smoothly, and so do the coordinates.

## Main results

* `Canon.exists_morse_chart_family`, `Canon.exists_morse_chart_two`
-/

noncomputable section

open Set Filter MeasureTheory Function
open scoped ContDiff Topology

namespace Canon

namespace MorseLemma

-- instance search does not find the norm of bilinear forms on `ℝ × ℝ` by itself
local instance : NormedSpace ℝ (ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The integrated second derivative along the segment from the origin. -/
def secantHessian (g : ℝ × ℝ → ℝ) (u : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ :=
  ∫ s in (0 : ℝ)..1, (1 - s) • fderiv ℝ (fderiv ℝ g) (s • u)

/-- At the origin it is half the second derivative. -/
lemma secantHessian_zero (g : ℝ × ℝ → ℝ) :
    secantHessian g 0 = (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ g) 0 := by
  simp only [secantHessian, smul_zero]
  rw [intervalIntegral.integral_smul_const]
  congr 1
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (continuous_id'.intervalIntegrable _ _)]
  simp [integral_id]
  norm_num

/-- A function vanishing with its derivative at the origin is its integrated second derivative
taken at the point twice. -/
lemma eq_secantHessian_apply {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (h₀ : g 0 = 0)
    (h₁ : fderiv ℝ g 0 = 0) (u : ℝ × ℝ) : g u = secantHessian g u u u := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hH : Continuous fun s : ℝ => fderiv ℝ (fderiv ℝ g) (s • u) :=
    (hd.fderiv_right (m := ∞) (by simp)).continuous.comp (continuous_id.smul continuous_const)
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s • u) u s := fun s => by
    simpa using (hasDerivAt_id s).smul_const u
  have hG : ∀ s : ℝ, HasDerivAt (fun s : ℝ => g (s • u) + (1 - s) * fderiv ℝ g (s • u) u)
      ((1 - s) * fderiv ℝ (fderiv ℝ g) (s • u) u u) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => g (s • u)) (fderiv ℝ g (s • u) u) s :=
      (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hl s)
    have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ g (s • u))
        (fderiv ℝ (fderiv ℝ g) (s • u) u) s :=
      (hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hl s)
    refine (h1.add (((hasDerivAt_id s).const_sub 1).mul
      (((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt).comp_hasDerivAt s h2))).congr_deriv ?_
    simp
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun s _ => hG s)
    (((continuous_const.sub continuous_id).mul
      ((hH.clm_apply continuous_const).clm_apply continuous_const)).intervalIntegrable _ _)
  have happ : secantHessian g u u u =
      ∫ s in (0 : ℝ)..1, (1 - s) * fderiv ℝ (fderiv ℝ g) (s • u) u u := by
    have hi : IntervalIntegrable (fun s : ℝ => (1 - s) • fderiv ℝ (fderiv ℝ g) (s • u))
        volume 0 1 := ((continuous_const.sub continuous_id).smul hH).intervalIntegrable _ _
    have hi' : IntervalIntegrable (fun s : ℝ => ((1 - s) • fderiv ℝ (fderiv ℝ g) (s • u)) u)
        volume 0 1 :=
      (((continuous_const.sub continuous_id).smul hH).clm_apply
        continuous_const).intervalIntegrable _ _
    rw [secantHessian, ContinuousLinearMap.intervalIntegral_apply hi,
      ContinuousLinearMap.intervalIntegral_apply hi']
    simp
  rw [happ, hint]
  simp [h₀, h₁]

/-- A symmetric non-degenerate bilinear form on the plane has an orthogonal basis, on which it
takes values other than zero. -/
lemma exists_orthogonal_basis (B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (hsymm : ∀ u v, B u v = B v u)
    (hB : Injective B) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ, B (L (1, 0)) (L (1, 0)) ≠ 0 ∧ B (L (0, 1)) (L (0, 1)) ≠ 0 ∧
      B (L (1, 0)) (L (0, 1)) = 0 := by
  have hdec : ∀ (T : ℝ × ℝ →L[ℝ] ℝ) (u : ℝ × ℝ), T u = u.1 * T (1, 0) + u.2 * T (0, 1) := by
    intro T u
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    simp [Prod.smul_mk]
  obtain ⟨v, hv⟩ : ∃ v, B v v ≠ 0 := by
    by_contra h
    push Not at h
    have h11 := h (1, 0)
    have h22 := h (0, 1)
    have h12 : B (1, 0) (0, 1) = 0 := by
      have h' := h ((1, 0) + (0, 1))
      simp only [map_add, _root_.add_apply, h11, h22, hsymm (0, 1) (1, 0)] at h'
      linarith
    have h0 : B (1, 0) = 0 := ContinuousLinearMap.ext fun u => by
      rw [hdec, h11, h12]; simp
    simpa [Prod.ext_iff] using hB (h0.trans (map_zero B).symm)
  set w : ℝ × ℝ := (-(B v (0, 1)), B v (1, 0))
  have hvw : B v w = 0 := by rw [hdec]; simp only [w]; ring
  have hw : w ≠ 0 := by
    intro h
    simp only [w, Prod.mk_eq_zero, neg_eq_zero] at h
    exact hv (by rw [hdec, h.1, h.2]; ring)
  let T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight v + (LinearMap.snd ℝ ℝ ℝ).smulRight w
  have hT : Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, y⟩ h
    simp only [T, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.fst_apply,
      LinearMap.snd_apply] at h
    have hx : x = 0 := by
      have := congrArg (B v) h
      simp [map_smul, hvw, hv] at this
      exact this
    simp [hx, hw] at h
    simp [hx, h]
  let L := (LinearEquiv.ofInjectiveEndo T hT).toContinuousLinearEquiv
  have hL1 : L (1, 0) = v := by
    change T (1, 0) = v
    simp [T]
  have hL2 : L (0, 1) = w := by
    change T (0, 1) = w
    simp [T]
  refine ⟨L, by rwa [hL1], ?_, by rwa [hL1, hL2]⟩
  rw [hL2]
  intro hww
  have hall : B w = 0 := ContinuousLinearMap.ext fun u => by
    obtain ⟨z, rfl⟩ := L.surjective u
    rw [show z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul,
      map_smul, hL1, hL2, map_add, map_smul, map_smul, hsymm w v, hvw, hww]
    simp
  exact hw (hB (hall.trans (map_zero B).symm))

/-- A quadratic expression in two variables with smooth coefficients, diagonal at the origin, is a
sum of two signed squares of coordinates near there, which keep the parameter. -/
lemma exists_squares {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {a b c : P × (ℝ × ℝ) → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) (ha₀ : a 0 ≠ 0) (hb₀ : b 0 = 0) (hc₀ : c 0 ≠ 0) :
    ∃ (ψ : OpenPartialHomeomorph (P × (ℝ × ℝ)) (P × (ℝ × ℝ))) (σ τ : ℝ),
      0 ∈ ψ.source ∧ ψ 0 = 0 ∧ (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      ∀ u ∈ ψ.source, (ψ u).1 = u.1 ∧
        a u * u.2.1 ^ 2 + 2 * b u * u.2.1 * u.2.2 + c u * u.2.2 ^ 2 =
          σ * (ψ u).2.1 ^ 2 + τ * (ψ u).2.2 ^ 2 := by
  obtain ⟨σ, hσ, hσa⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * a 0 := by
    rcases ha₀.lt_or_gt with h | h
    exacts [⟨-1, .inr rfl, by linarith⟩, ⟨1, .inl rfl, by linarith⟩]
  obtain ⟨τ, hτ, hτc⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ 0 < τ * c 0 := by
    rcases hc₀.lt_or_gt with h | h
    exacts [⟨-1, .inr rfl, by linarith⟩, ⟨1, .inl rfl, by linarith⟩]
  let d : P × (ℝ × ℝ) → ℝ := fun u => τ * (c u - b u ^ 2 / a u)
  let N₀ : Set (P × (ℝ × ℝ)) := {u | 0 < σ * a u}
  have hN₀ : IsOpen N₀ := isOpen_lt continuous_const (continuous_const.mul ha.continuous)
  have hane : ∀ u ∈ N₀, a u ≠ 0 := fun u hu h => by simp [N₀, h] at hu
  have hd : ContDiffOn ℝ ∞ d N₀ := contDiffOn_const.mul
    (hc.contDiffOn.sub ((hb.pow 2).contDiffOn.div ha.contDiffOn hane))
  let N : Set (P × (ℝ × ℝ)) := N₀ ∩ d ⁻¹' Ioi 0
  have hN : IsOpen N := hd.continuousOn.isOpen_inter_preimage hN₀ isOpen_Ioi
  have h0N : (0 : P × (ℝ × ℝ)) ∈ N := ⟨hσa, by simp [d, hb₀, hτc]⟩
  let f : P × (ℝ × ℝ) → P × (ℝ × ℝ) := fun u =>
    (u.1, √(σ * a u) * (u.2.1 + b u / a u * u.2.2), √(d u) * u.2.2)
  have hf : ∀ u ∈ N, ContDiffAt ℝ ∞ f u := fun u hu => by
    refine contDiffAt_fst.prodMk ((((contDiffAt_const.mul ha.contDiffAt).sqrt hu.1.ne').mul
      (contDiffAt_snd.fst.add ((hb.contDiffAt.div ha.contDiffAt (hane u hu.1)).mul
        contDiffAt_snd.snd))).prodMk ?_)
    exact ((hd.contDiffAt (hN₀.mem_nhds hu.1)).sqrt (ne_of_gt hu.2)).mul contDiffAt_snd.snd
  let D : (P × (ℝ × ℝ)) →L[ℝ] P × (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ P (ℝ × ℝ)).prod
      ((√(σ * a 0) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ P (ℝ × ℝ))).prod
        (√(τ * c 0) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ P (ℝ × ℝ))))
  have hD : HasFDerivAt f D 0 := by
    have e₁ := (((contDiffAt_const.mul ha.contDiffAt).sqrt hσa.ne').differentiableAt
      (n := ∞) (x := (0 : P × (ℝ × ℝ))) (by simp)).hasFDerivAt
    have e₂ := ((hb.contDiffAt.div ha.contDiffAt (hane 0 hσa)).differentiableAt
      (n := ∞) (x := (0 : P × (ℝ × ℝ))) (by simp)).hasFDerivAt
    have e₃ := (((hd.contDiffAt (hN₀.mem_nhds hσa)).sqrt (ne_of_gt h0N.2)).differentiableAt
      (n := ∞) (x := (0 : P × (ℝ × ℝ))) (by simp)).hasFDerivAt
    have h := hasFDerivAt_fst.prodMk ((e₁.mul (hasFDerivAt_snd.fst.add
      (e₂.mul hasFDerivAt_snd.snd))).prodMk (e₃.mul hasFDerivAt_snd.snd))
    refine h.congr_fderiv ?_
    simp [D, d, hb₀]
  have hDinj : Injective D.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨t, x, y⟩ h
    simp only [D, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.mk_eq_zero, mul_eq_zero,
      (Real.sqrt_pos.2 hσa).ne', (Real.sqrt_pos.2 hτc).ne', false_or] at h
    simp [h]
  let De : (P × (ℝ × ℝ)) ≃L[ℝ] P × (ℝ × ℝ) :=
    (LinearEquiv.ofInjectiveEndo _ hDinj).toContinuousLinearEquiv
  have hDe : HasFDerivAt f (De : P × (ℝ × ℝ) →L[ℝ] P × (ℝ × ℝ)) 0 :=
    hD.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  let Φ := (hf 0 h0N).toOpenPartialHomeomorph f hDe (by simp)
  let M : Set (P × (ℝ × ℝ)) := N ∩ fderiv ℝ f ⁻¹' {T | T.IsInvertible}
  have hM : IsOpen M := by
    refine ContinuousOn.isOpen_inter_preimage (fun u hu => ?_) hN ContinuousLinearEquiv.isOpen
    exact ((hf u hu).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  have h0M : (0 : P × (ℝ × ℝ)) ∈ M := ⟨h0N, De, hDe.fderiv.symm⟩
  refine ⟨Φ.restrOpen M hM, σ, τ,
    ⟨(hf 0 h0N).mem_toOpenPartialHomeomorph_source hDe (by simp), h0M⟩, ?_, hσ, hτ,
    fun u hu => (hf u hu.2.1).contDiffWithinAt, fun z hz => ?_, fun u hu => ?_⟩
  · change f 0 = 0
    simp [f]
  · obtain ⟨e, he⟩ := hz.2.2
    refine ((Φ.restrOpen M hM).contDiffAt_symm hz (f₀' := e) ?_ (hf _ hz.2.1)).contDiffWithinAt
    have h := ((hf _ hz.2.1).differentiableAt (by simp)).hasFDerivAt
    rw [← he] at h
    exact h
  · refine ⟨rfl, ?_⟩
    change _ = σ * (f u).2.1 ^ 2 + τ * (f u).2.2 ^ 2
    have hu0 : a u ≠ 0 := hane u hu.2.1.1
    have h1 := Real.sq_sqrt (le_of_lt (show 0 < σ * a u from hu.2.1.1))
    have h2 := Real.sq_sqrt (le_of_lt (show 0 < d u from hu.2.1.2))
    simp only [f, mul_pow, h1, h2, d]
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> (field_simp; ring)

end MorseLemma

open MorseLemma

-- instance search does not find the norm of bilinear forms on `ℝ × ℝ` by itself
local instance : NormedSpace ℝ (ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- A function smooth near a point, moved there, is the restriction of one smooth everywhere. -/
private lemma exists_contDiff_eventuallyEq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {O : Set E}
    (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) {p : E} (hp : p ∈ O) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 0] fun u => f (p + u) := by
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO p hp
  let χ : ContDiffBump (0 : E) := ⟨r / 3, r / 2, by positivity, by linarith⟩
  refine ⟨fun u => χ u • f (p + u), ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun u => ?_
    by_cases hu : p + u ∈ O
    · exact χ.contDiff.contDiffAt.smul ((hf.contDiffAt (hO.mem_nhds hu)).comp u
        (contDiffAt_const.add contDiffAt_id))
    · refine contDiffAt_const (c := (0 : F)) |>.congr_of_eventuallyEq ?_
      have hur : r ≤ ‖u‖ := by
        by_contra! h
        exact hu (hrO (by simpa [dist_eq_norm] using h))
      filter_upwards [(continuous_norm.tendsto u).eventually
        (lt_mem_nhds (show r / 2 < ‖u‖ by linarith))] with v hv
      simp [χ.zero_of_le_dist (x := v) (by simpa [dist_eq_norm] using le_of_lt hv)]
  · filter_upwards [χ.eventuallyEq_one] with u hu
    simp [hu]

/-- The lemma of Morse in the plane with a parameter: near a non-degenerate critical point of one
function a smooth family is a smooth function of the parameter plus two signed squares of smooth
coordinates. -/
theorem exists_morse_chart_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {G : P × (ℝ × ℝ) → ℝ} {O : Set (P × (ℝ × ℝ))} (hO : IsOpen O)
    (hG : ContDiffOn ℝ ∞ G O) {p : P × (ℝ × ℝ)} (hp : p ∈ O)
    (hcrit : fderiv ℝ (fun w => G (p.1, w)) p.2 = 0)
    (hnd : Injective (fderiv ℝ (fderiv ℝ fun w => G (p.1, w)) p.2)) :
    ∃ (ψ : OpenPartialHomeomorph (P × (ℝ × ℝ)) (P × (ℝ × ℝ))) (σ τ : ℝ) (φ : P → ℝ),
      p ∈ ψ.source ∧ ψ.source ⊆ O ∧ ψ p = (p.1, 0) ∧ (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧ ContDiff ℝ ∞ φ ∧
      φ p.1 = G p ∧
      ∀ u ∈ ψ.source, (ψ u).1 = u.1 ∧
        G u = φ u.1 + σ * (ψ u).2.1 ^ 2 + τ * (ψ u).2.2 ^ 2 := by
  obtain ⟨g, hg, hgG⟩ := exists_contDiff_eventuallyEq hO hG hp
  -- the gradient in the plane
  set K : P × (ℝ × ℝ) → ℝ × ℝ →L[ℝ] ℝ := fun u => fderiv ℝ (fun w => g (u.1, w)) u.2
  have hK : ContDiff ℝ ∞ K :=
    ContDiff.fderiv (f := fun (u : P × (ℝ × ℝ)) w => g (u.1, w)) (n := ∞)
      (hg.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd le_rfl
  have hsl : (fun w => g (0, w)) =ᶠ[𝓝 0] fun w => G (p.1, p.2 + w) := by
    filter_upwards [((Continuous.prodMk_right (0 : P)).tendsto' (0 : ℝ × ℝ) 0 rfl).eventually hgG]
      with w hw
    simpa [Prod.add_def] using hw
  have hd1 : fderiv ℝ (fun w => g (0, w)) =ᶠ[𝓝 0]
      fun w => fderiv ℝ (fun w => G (p.1, w)) (p.2 + w) := by
    filter_upwards [hsl.fderiv (𝕜 := ℝ)] with w hw
    rw [hw, fderiv_comp_add_left (f := fun w => G (p.1, w))]
  have hK0 : K 0 = 0 := by simpa [K, hcrit] using hd1.self_of_nhds
  set B := fderiv ℝ (fderiv ℝ fun w => g ((0 : P), w)) 0
  have hB : Injective B := by
    simp only [B]
    rw [hd1.fderiv_eq, fderiv_comp_add_left (f := fderiv ℝ fun w => G (p.1, w)), add_zero]
    exact hnd
  -- the curve of critical points
  set D := fderiv ℝ K 0
  have hDw : ∀ w, D ((0 : P), w) = B w := fun w => by
    have h := ((hK.differentiable (by simp) 0).hasFDerivAt.comp (0 : ℝ × ℝ)
      (f := fun w : ℝ × ℝ => ((0 : P), w))
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : P) (0 : ℝ × ℝ))).fderiv
    exact (DFunLike.congr_fun h w).symm
  set Ψ : P × (ℝ × ℝ) → P × (ℝ × ℝ →L[ℝ] ℝ) := fun u => (u.1, K u)
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_fst.prodMk hK
  have hΨd : HasFDerivAt Ψ ((ContinuousLinearMap.fst ℝ P (ℝ × ℝ)).prod D) 0 :=
    hasFDerivAt_fst.prodMk (hK.differentiable (by simp) 0).hasFDerivAt
  have hDinj : Injective ((ContinuousLinearMap.fst ℝ P (ℝ × ℝ)).prod D).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    obtain ⟨h1, h2⟩ : u.1 = 0 ∧ D u = 0 := Prod.ext_iff.1 hu
    rw [show u = (0, u.2) from Prod.ext h1 rfl, hDw] at h2
    exact Prod.ext h1 (hB (h2.trans (map_zero B).symm))
  let L₀ : (P × (ℝ × ℝ)) ≃L[ℝ] P × (ℝ × ℝ →L[ℝ] ℝ) := (LinearEquiv.ofBijective _
    ⟨hDinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp [Module.finrank_prod, ← (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
        (E := ℝ × ℝ) (F' := ℝ)).finrank_eq])).1 hDinj⟩).toContinuousLinearEquiv
  obtain ⟨Φ, h0Φ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (x := (0 : P × (ℝ × ℝ)))
    isOpen_univ hΨ.contMDiff.contMDiffOn trivial
    (by rw [mfderiv_eq_fderiv, hΨd.fderiv]; exact L₀.bijective)
  have hΨ0 : Ψ 0 = 0 := Prod.ext rfl hK0
  have h0t : ((0 : P), (0 : ℝ × ℝ →L[ℝ] ℝ)) ∈ Φ.target := by
    have := Φ.map_source h0Φ
    rwa [← hΦ h0Φ, hΨ0] at this
  set T : Set P := (fun t => (t, (0 : ℝ × ℝ →L[ℝ] ℝ))) ⁻¹' Φ.target
  have hT : IsOpen T := Φ.open_target.preimage (by fun_prop)
  have hYT : ContDiffOn ℝ ∞ (fun t => (Φ.symm (t, (0 : ℝ × ℝ →L[ℝ] ℝ))).2) T :=
    contDiff_snd.comp_contDiffOn ((Φ.contMDiffOn_invFun.contDiffOn).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun t ht => ht)
  obtain ⟨Y, hY, hYe⟩ := exists_contDiff_eventuallyEq hT hYT (show (0 : P) ∈ T from h0t)
  have hY0 : Y 0 = 0 := by
    have h : Φ.symm ((0 : P), (0 : ℝ × ℝ →L[ℝ] ℝ)) = 0 := by
      have := Φ.left_inv h0Φ
      rwa [← hΦ h0Φ, hΨ0] at this
    rw [hYe.self_of_nhds]
    simp only [add_zero, h, Prod.snd_zero]
  have hYK : ∀ᶠ t in 𝓝 (0 : P), K (t, Y t) = 0 := by
    filter_upwards [hYe, hT.eventually_mem h0t] with t ht htT
    have h := Φ.right_inv htT
    rw [← hΦ (Φ.map_target htT)] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    rw [ht, zero_add, show (t, (Φ.symm (t, (0 : ℝ × ℝ →L[ℝ] ℝ))).2) =
      Φ.symm (t, (0 : ℝ × ℝ →L[ℝ] ℝ)) from Prod.ext (Eq.symm h1) rfl]
    exact h2
  -- the family moved so that its critical point is the origin
  set g' : P → ℝ × ℝ → ℝ := fun t y => g (t, Y t + y) - g (t, Y t)
  have hg' : ∀ t, ContDiff ℝ ∞ (g' t) := fun t =>
    (hg.comp (contDiff_const.prodMk (contDiff_const.add contDiff_id))).sub contDiff_const
  have hg'' : ContDiff ℝ ∞ fun u : P × (ℝ × ℝ) => g' u.1 u.2 :=
    (hg.comp (contDiff_fst.prodMk ((hY.comp contDiff_fst).add contDiff_snd))).sub
      (hg.comp (contDiff_fst.prodMk (hY.comp contDiff_fst)))
  have hd' : ∀ t w, fderiv ℝ (g' t) w = K (t, Y t + w) := fun t w =>
    (fderiv_sub_const _).trans (fderiv_comp_add_left (f := fun w => g (t, w)) (Y t))
  have h10 : ∀ᶠ t in 𝓝 (0 : P), fderiv ℝ (g' t) 0 = 0 :=
    hYK.mono fun t ht => by rw [hd', add_zero, ht]
  have hBg' : fderiv ℝ (fderiv ℝ (g' 0)) 0 = B := by
    rw [show fderiv ℝ (g' 0) = fderiv ℝ fun w => g ((0 : P), w) from funext fun w => by
      rw [hd', hY0, zero_add]]
  have hsymm : ∀ u v, B u v = B v u := fun u v =>
    (hg.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.isSymmSndFDerivAt
      (by simp; exact WithTop.coe_le_coe.2 le_top) u v
  obtain ⟨L, hv, hw, hvw⟩ := exists_orthogonal_basis B hsymm hB
  set v := L (1, 0)
  set w := L (0, 1)
  have hS : ContDiff ℝ ∞ fun u : P × (ℝ × ℝ) => secantHessian (g' u.1) (L u.2) := by
    have hd1 : ContDiff ℝ ∞ fun u : P × (ℝ × ℝ) => fderiv ℝ (g' u.1) u.2 :=
      ContDiff.fderiv (f := fun (u : P × (ℝ × ℝ)) y => g' u.1 y) (n := ∞)
        (hg''.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd le_rfl
    have hd2 : ContDiff ℝ ∞ fun u : P × (ℝ × ℝ) => fderiv ℝ (fderiv ℝ (g' u.1)) u.2 :=
      ContDiff.fderiv (f := fun (u : P × (ℝ × ℝ)) => fderiv ℝ (g' u.1)) (n := ∞)
        (hd1.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd le_rfl
    exact (contDiff_integral_zero_one (F := fun q : (P × (ℝ × ℝ)) × ℝ =>
      (1 - q.2) • fderiv ℝ (fderiv ℝ (g' q.1.1)) (q.2 • L q.1.2))
      ((contDiff_const.sub contDiff_snd).smul (hd2.comp (contDiff_fst.fst.prodMk
        (contDiff_snd.smul (L.contDiff.comp contDiff_fst.snd))))))
  have e0 : secantHessian (g' 0) 0 = (1 / 2 : ℝ) • B := by rw [secantHessian_zero, hBg']
  obtain ⟨ψ, σ, τ, h0ψ, hψ0, hσ, hτ, hs, hs', heq⟩ := exists_squares
    (a := fun u => secantHessian (g' u.1) (L u.2) v v)
    (b := fun u => (secantHessian (g' u.1) (L u.2) v w + secantHessian (g' u.1) (L u.2) w v) / 2)
    (c := fun u => secantHessian (g' u.1) (L u.2) w w)
    ((hS.clm_apply contDiff_const).clm_apply contDiff_const)
    ((((hS.clm_apply contDiff_const).clm_apply contDiff_const).add
      ((hS.clm_apply contDiff_const).clm_apply contDiff_const)).div_const 2)
    ((hS.clm_apply contDiff_const).clm_apply contDiff_const)
    (by simpa [e0] using hv) (by simp [e0, hvw, hsymm w v]) (by simpa [e0] using hw)
  -- the coordinates
  let A : (P × (ℝ × ℝ)) ≃ₜ P × (ℝ × ℝ) :=
    { toFun := fun u => (u.1 - p.1, L.symm (u.2 - p.2 - Y (u.1 - p.1)))
      invFun := fun z => (p.1 + z.1, p.2 + Y z.1 + L z.2)
      left_inv := fun u => by simp
      right_inv := fun z => Prod.ext (by simp) (by simp [add_sub_assoc, add_sub_cancel_left])
      continuous_toFun := by
        have := hY.continuous
        fun_prop
      continuous_invFun := by
        have := hY.continuous
        fun_prop }
  let S : (P × (ℝ × ℝ)) ≃ₜ P × (ℝ × ℝ) := Homeomorph.addLeft (p.1, 0)
  have hA : ContDiff ℝ ∞ A := (contDiff_fst.sub contDiff_const).prodMk
    (L.symm.contDiff.comp ((contDiff_snd.sub contDiff_const).sub
      (hY.comp (contDiff_fst.sub contDiff_const))))
  have hA' : ContDiff ℝ ∞ A.symm := (contDiff_const.add contDiff_fst).prodMk
    ((contDiff_const.add (hY.comp contDiff_fst)).add (L.contDiff.comp contDiff_snd))
  have hA0 : A p = 0 := Prod.ext (sub_self _) (by simp [A, hY0])
  -- near the point the family is the moved one
  have hgood : ∀ᶠ z in 𝓝 (0 : P × (ℝ × ℝ)), fderiv ℝ (g' z.1) 0 = 0 ∧
      g (z.1, Y z.1 + L z.2) = G (p + (z.1, Y z.1 + L z.2)) ∧
        p + (z.1, Y z.1 + L z.2) ∈ O := by
    have hcont : Tendsto (fun z : P × (ℝ × ℝ) => (z.1, Y z.1 + L z.2)) (𝓝 0) (𝓝 0) :=
      (by fun_prop (disch := exact hY.continuous) :
        Continuous fun z : P × (ℝ × ℝ) => (z.1, Y z.1 + L z.2)).tendsto' 0 0 (by simp [hY0])
    refine ((continuous_fst.tendsto' (0 : P × (ℝ × ℝ)) 0 rfl).eventually h10).and
      ((hcont.eventually hgG).and (hcont.eventually (p := fun u => p + u ∈ O) ?_))
    exact ((continuous_const_add p).tendsto' 0 p (add_zero p)).eventually (hO.mem_nhds hp)
  obtain ⟨V, hVsub, hV, h0V⟩ := eventually_nhds_iff.1 hgood
  refine ⟨((A.toOpenPartialHomeomorph.trans ψ).trans S.toOpenPartialHomeomorph).restrOpen
      (A ⁻¹' V) (hV.preimage A.continuous), σ, τ, fun t => g (t - p.1, Y (t - p.1)),
    ⟨⟨⟨trivial, by simpa [hA0] using h0ψ⟩, trivial⟩, by simpa [hA0] using h0V⟩, fun u hu => ?_,
    by simp [hA0, hψ0, S], hσ, hτ,
    (contDiff_const.add contDiff_id).comp_contDiffOn (hs.comp hA.contDiffOn fun u hu => hu.1.1.2),
    hA'.comp_contDiffOn (hs'.comp (contDiff_const.add contDiff_id).contDiffOn
      fun z hz => hz.1.2.1),
    hg.comp ((contDiff_id.sub contDiff_const).prodMk (hY.comp (contDiff_id.sub contDiff_const))),
    ?_, fun u hu => ?_⟩
  · have := (hVsub _ hu.2).2.2
    simpa [A, Prod.add_def] using this
  · simpa [hY0, Prod.mk_zero_zero] using hgG.self_of_nhds
  obtain ⟨hc, hgu, -⟩ := hVsub _ hu.2
  obtain ⟨h1, h2⟩ := heq (A u) hu.1.1.2
  have hu' : p + ((A u).1, Y (A u).1 + L (A u).2) = u := by simp [A, Prod.add_def]
  rw [hu'] at hgu
  have hexp := eq_secantHessian_apply (hg' (A u).1) (by simp [g']) hc (L (A u).2)
  have hlin : L (A u).2 = (A u).2.1 • v + (A u).2.2 • w := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [show (secantHessian (g' (A u).1) (L (A u).2)) (L (A u).2) (L (A u).2) =
      (A u).2.1 * (A u).2.1 * secantHessian (g' (A u).1) (L (A u).2) v v +
        (A u).2.1 * (A u).2.2 * (secantHessian (g' (A u).1) (L (A u).2) v w +
          secantHessian (g' (A u).1) (L (A u).2) w v) +
        (A u).2.2 * (A u).2.2 * secantHessian (g' (A u).1) (L (A u).2) w w by
    conv_lhs => arg 2; rw [hlin]
    conv_lhs => arg 1; arg 2; rw [hlin]
    simp [map_add, map_smul]
    ring] at hexp
  refine ⟨?_, ?_⟩
  · show p.1 + (ψ (A u)).1 = u.1
    rw [h1]
    exact add_sub_cancel _ _
  · show G u = g ((A u).1, Y (A u).1) +
      σ * (0 + (ψ (A u)).2).1 ^ 2 + τ * (0 + (ψ (A u)).2).2 ^ 2
    rw [zero_add, add_assoc, ← h2, ← hgu]
    simp only [g'] at hexp ⊢
    linear_combination hexp

/-- The lemma of Morse in the plane: near a non-degenerate critical point a smooth function is its
value plus two signed squares of smooth coordinates. -/
theorem exists_morse_chart_two {f : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) {p : ℝ × ℝ} (hp : p ∈ O) (hcrit : fderiv ℝ f p = 0)
    (hnd : Injective (fderiv ℝ (fderiv ℝ f) p)) :
    ∃ (ψ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (σ τ : ℝ),
      p ∈ ψ.source ∧ ψ.source ⊆ O ∧ ψ p = 0 ∧ (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      ∀ u ∈ ψ.source, f u = f p + σ * (ψ u).1 ^ 2 + τ * (ψ u).2 ^ 2 := by
  let ι : (ℝ × ℝ) ≃ₜ (Fin 0 → ℝ) × (ℝ × ℝ) :=
    { toFun := fun w => (0, w)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun _ => Prod.ext (Subsingleton.elim _ _) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_snd }
  obtain ⟨ψ, σ, τ, φ, hpψ, hψO, hψp, hσ, hτ, hs, hs', -, hφ, heq⟩ :=
    exists_morse_chart_family (G := fun u : (Fin 0 → ℝ) × (ℝ × ℝ) => f u.2)
      (hO.preimage continuous_snd) (hf.comp contDiff_snd.contDiffOn fun _ hu => hu)
      (p := ι p) hp hcrit hnd
  refine ⟨(ι.toOpenPartialHomeomorph.trans ψ).trans ι.symm.toOpenPartialHomeomorph, σ, τ,
    ⟨⟨trivial, hpψ⟩, trivial⟩, fun u hu => hψO hu.1.2, congrArg Prod.snd hψp, hσ, hτ,
    contDiff_snd.comp_contDiffOn (hs.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun u hu => hu.1.2),
    contDiff_snd.comp_contDiffOn (hs'.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun z hz => hz.2.1), fun u hu => ?_⟩
  have h := (heq (ι u) hu.1.2).2
  rwa [Subsingleton.elim (ι u).1 (ι p).1, hφ] at h

end Canon
