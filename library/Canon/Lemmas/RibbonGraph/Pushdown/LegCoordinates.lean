/-
A leg of a coupon in coordinates around its point of attachment.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.FrontTube
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# A leg in coordinates around its base

In coordinates that carry the plane of first coordinate zero onto a square, a curve attached
to a base of the square is, near the end that is attached, a curve whose first two coordinates
are stationary at the end and whose third coordinate moves away from the square at a speed that
is not zero; the first coordinate of the framing vector at the end is positive.

## Main results

* `RibbonGraphB.Pushdown.exists_smooth_inverse`: the smooth local inverse of a map of space.
* `RibbonGraphB.Pushdown.exists_legCoordinates`: the coordinates of a leg.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace RibbonGraphB.Pushdown

/-- Near a point at which a smooth map of space keeps the orientation it has a smooth inverse. -/
theorem exists_smooth_inverse {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ ∞ Φ) {p : ℝ × ℝ × ℝ}
    (hdet : 0 < det3 (fderiv ℝ Φ p (1, 0, 0)) (fderiv ℝ Φ p (0, 1, 0))
      (fderiv ℝ Φ p (0, 0, 1))) :
    ∃ (O : Set (ℝ × ℝ × ℝ)) (inv : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), IsOpen O ∧ Φ p ∈ O ∧
      ContDiffOn ℝ ∞ inv O ∧ inv (Φ p) = p ∧ ∀ y ∈ O, Φ (inv y) = y := by
  set equiv : ∀ x, Function.Injective (fderiv ℝ Φ x) → (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
    fun x h => (LinearEquiv.ofInjectiveEndo
      ((fderiv ℝ Φ x : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)
        h).toContinuousLinearEquiv with he
  have hequiv : ∀ x h, HasFDerivAt Φ (equiv x h : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) x := fun x h => by
    rw [show (equiv x h : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) = fderiv ℝ Φ x from
      ContinuousLinearMap.ext fun _ => rfl]
    exact (hΦ.differentiable (by simp) x).hasFDerivAt
  have hp := injective_of_det3_pos _ hdet
  set h := hΦ.contDiffAt.toOpenPartialHomeomorph Φ (hequiv p hp) (by simp) with hh
  have hc : ∀ w : ℝ × ℝ × ℝ, Continuous fun v => fderiv ℝ Φ v w := fun w =>
    (hΦ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : Continuous fun v => det3 (fderiv ℝ Φ v (1, 0, 0)) (fderiv ℝ Φ v (0, 1, 0))
      (fderiv ℝ Φ v (0, 0, 1)) := by
    have := hc (1, 0, 0)
    have := hc (0, 1, 0)
    have := hc (0, 0, 1)
    simp only [det3]
    fun_prop
  have hcoe : (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) = Φ :=
    ContDiffAt.toOpenPartialHomeomorph_coe (hf := hΦ.contDiffAt) (hn := by simp)
      (hf' := hequiv p hp)
  have hsrc : p ∈ h.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source (hf := hΦ.contDiffAt) (hn := by simp)
      (hf' := hequiv p hp)
  have hleft : h.symm (Φ p) = p := by rw [← hcoe]; exact h.left_inv hsrc
  refine ⟨h.target ∩ h.symm ⁻¹' {x | 0 < det3 (fderiv ℝ Φ x (1, 0, 0))
      (fderiv ℝ Φ x (0, 1, 0)) (fderiv ℝ Φ x (0, 0, 1))}, h.symm,
    h.isOpen_inter_preimage_symm (isOpen_lt continuous_const hdc), ⟨?_, ?_⟩, ?_, hleft, ?_⟩
  · rw [← hcoe]
    exact h.map_source hsrc
  · rw [mem_preimage, hleft]
    exact hdet
  · rintro y ⟨hy, hd⟩
    refine (OpenPartialHomeomorph.contDiffAt_symm h hy (f₀' := equiv (h.symm y)
      (injective_of_det3_pos _ hd)) ?_ ?_).contDiffWithinAt
    · rw [hcoe]
      exact hequiv _ _
    · rw [hcoe]
      exact hΦ.contDiffAt
  · intro y hy
    rw [← hcoe]
    exact h.right_inv hy.1

/-- A curve and a framing in the coordinates `Φ` near the parameter `s₀`: smooth curves `g` and
`μ` that give `γ` and `ν` on the window of radius `ρ`. -/
structure IsCoordinates (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (γ ν g μ : ℝ → ℝ × ℝ × ℝ) (s₀ ρ : ℝ) :
    Prop where
  pos : 0 < ρ
  contDiffOn_point : ContDiffOn ℝ ∞ g (Metric.ball s₀ ρ)
  contDiffOn_frame : ContDiffOn ℝ ∞ μ (Metric.ball s₀ ρ)
  point_eq : ∀ s ∈ Metric.ball s₀ ρ, Φ (g s) = γ s
  frame_eq : ∀ s ∈ Metric.ball s₀ ρ, fderiv ℝ Φ (g s) (μ s) = ν s

/-- **The coordinates of a leg.** Let the smooth map `Φ` extend the square `κ` near the point
`(x, level top)` from the plane of first coordinate zero and keep the orientation there, and let
`γ` with the framing `ν` be attached by its end `e` to `κ` at `(x, level top)`. Then `γ` and `ν`
have coordinates near that end that start at `(0, x, level top)`, with a velocity along the
third axis only, of the sign that leads out of the square, and with the framing on the front
side. -/
theorem exists_legCoordinates {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {κ : ℝ × ℝ → ℝ × ℝ × ℝ}
    {γ ν : ℝ → ℝ × ℝ × ℝ} {e top : Bool} {x : ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hdet : 0 < det3 (fderiv ℝ Φ ((0 : ℝ), x, level top) (1, 0, 0))
      (fderiv ℝ Φ ((0 : ℝ), x, level top) (0, 1, 0))
      (fderiv ℝ Φ ((0 : ℝ), x, level top) (0, 0, 1)))
    (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν) (hleg : IsLegAt γ ν κ e top x)
    (h0 : Φ ((0 : ℝ), x, level top) = κ (x, level top))
    (h1 : ∀ w : ℝ × ℝ, fderiv ℝ Φ ((0 : ℝ), x, level top) (0, w) =
      fderiv ℝ κ (x, level top) w) :
    ∃ (g μ : ℝ → ℝ × ℝ × ℝ) (ρ a b : ℝ), IsCoordinates Φ γ ν g μ (level e) ρ ∧ 0 < b ∧
      g (level e) = (0, x, level top) ∧ deriv g (level e) = (0, a, -outward e * (b * outward top)) ∧
      0 < (μ (level e)).1 := by
  obtain ⟨hend, ⟨a, b, hb, hvel⟩, hfr⟩ := hleg
  obtain ⟨O, inv, hO, hpO, hinv, hinvp, hright⟩ := exists_smooth_inverse hΦ hdet
  have hs₀ : γ (level e) ∈ O := by rw [hend, ← h0]; exact hpO
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hO.preimage hγ.continuous) (level e) hs₀
  set g : ℝ → ℝ × ℝ × ℝ := fun s => inv (γ s)
  set μ : ℝ → ℝ × ℝ × ℝ := fun s => fderiv ℝ inv (γ s) (ν s)
  have hg : ContDiffOn ℝ ∞ g (Metric.ball (level e) ρ) :=
    hinv.comp hγ.contDiffOn fun s hs => hball hs
  have hμ : ContDiffOn ℝ ∞ μ (Metric.ball (level e) ρ) :=
    ((hinv.fderiv_of_isOpen hO (by simp)).comp hγ.contDiffOn fun s hs => hball hs).clm_apply
      hν.contDiffOn
  have hid : ∀ y ∈ O, ∀ v, fderiv ℝ Φ (inv y) (fderiv ℝ inv y v) = v := fun y hy v => by
    have hd : DifferentiableAt ℝ inv y :=
      ((hinv.differentiableOn (by simp)) y hy).differentiableAt (hO.mem_nhds hy)
    have hev : (Φ ∘ inv) =ᶠ[𝓝 y] id := Filter.eventually_of_mem (hO.mem_nhds hy) hright
    have := hev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp y (hΦ.differentiable (by simp) _) hd, fderiv_id] at this
    exact congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => L v) this
  have hg0 : g (level e) = (0, x, level top) := by
    show inv (γ (level e)) = _
    rw [hend, ← h0]
    exact hinvp
  have hinj := injective_of_det3_pos _ hdet
  have hd0 : fderiv ℝ Φ (g (level e)) (deriv g (level e)) = deriv γ (level e) := by
    have hdg : DifferentiableAt ℝ g (level e) :=
      ((hg.differentiableOn (by simp)) _ (Metric.mem_ball_self hρ)).differentiableAt
        (Metric.ball_mem_nhds _ hρ)
    rw [← deriv_comp_space (hΦ.differentiable (by simp) _) hdg]
    exact Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (Metric.ball_mem_nhds _ hρ) fun s hs => hright _ (hball hs))
  refine ⟨g, μ, ρ, -outward e * a, b, ⟨hρ, hg, hμ, fun s hs => hright _ (hball hs),
    fun s hs => hid _ (hball hs) _⟩, hb, hg0, ?_, ?_⟩
  · refine hinj ?_
    rw [← hg0, hd0]
    have hv := congrArg (fun v => (-outward e) • v) hvel
    simp only [smul_smul, neg_mul_neg] at hv
    rw [show outward e * outward e = 1 by cases e <;> simp [outward], one_smul] at hv
    rw [hv, hg0, h1, ← TailExists.clm_apply_eq, ← ContinuousLinearMap.map_smul]
    simp
  · have hμ0 : fderiv ℝ Φ ((0 : ℝ), x, level top) (μ (level e)) = ν (level e) := by
      rw [← hg0]
      exact hid _ hs₀ _
    rw [← hμ0, ← h1, ← h1, det3_map] at hfr
    have := (mul_pos_iff_of_pos_left hdet).1 hfr
    simpa [det3] using this

end RibbonGraphB.Pushdown

end
