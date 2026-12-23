/-
A current whose pages are those of a disc lies on the surface of the disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageCurrent
import Canon.Lemmas.SeibergWitten.MovingPath.SlowCurrent

/-!
# Currents on the surface of a disc

A moving field follows a holomorphic disc. If the pages of a positive current are those of the disc,
then behind the pages the current lies on the surface of the disc. We apply Stokes' theorem to a
one-form that vanishes on the surface and has a positive derivative off it.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.vanishesOn_of_eq`: the current vanishes off the surface.
-/

open Filter Manifold MeasureTheory Set Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {G : ℝ → ExactField o} {Λ : PathForm M →ₗ[ℝ] ℝ}
  {V O : Set M} {X : Set (ℝ × M)} {δ₀ ℓ C γ : ℝ} {ξ Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
  {φ : ℝ → M → ℝ} {α : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- If the pages are those of the disc, then behind them the current vanishes off the set `X`. -/
theorem vanishesOn_of_eq (hΛ : IsPositiveCurrent N.frame (fun s => (G s).field) Λ)
    (h : N.IsSurfaceForm G V X δ₀ ℓ C γ ξ φ α) (hG : ∃ D, ∀ s x, (G s).field x ⬝ᵥ (G s).field x ≤ D)
    (hY : N.IsPageCurrent δ₀ ℓ O Y Λ) {ψ : ℝ → ℝ} {k : M → ℝ} (hk : N.IsPageCutoff V O δ₀ ℓ ψ k)
    (hw : IsSmoothFunctionFamily fun s => (G s).field) (hγ : 0 < γ)
    (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ t ∉ Icc (-ℓ / 2) (-ℓ / 3), deriv ψ t = 0)
    (hYξ : ∀ j s, ∀ t ∈ Ioo (-ℓ) 0, Y j (s, t) = ξ j (s, t)) :
    VanishesOn (fun s => (G s).field) Λ (univ ×ˢ {x | k x ≠ 0} \ X) := by
  refine (hΛ.vanishesOn_of_slowForm N.isFrame hw.continuous hG h.smooth_function h.smooth_form
    h.exists_abs_le h.exists_isBoundedBy hk.contMDiff (fun x => (hk.mem_Icc x).1) (half_pos hγ)
    (fun c hc t x hx => h.isPositiveAt c (hc.trans_eq (mul_div_cancel₀ γ two_ne_zero)) t x
      (by_contra fun h2 => hx (hk.eq_zero x h2))) fun χ hχ hχ0 => ?_)
  -- the term with the derivative of `k`
  rw [hY.apply_gradientWedge hk (hψ.differentiable (by simp)) h.smooth_function h.smooth_form hχ
    hχ0]
  refine Finset.sum_eq_zero fun j _ => setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
  by_cases hx2 : x.2 ∈ Icc (-ℓ / 2) (-ℓ / 3)
  · have h4 : Y j =ᶠ[𝓝 x] ξ j := mem_of_superset
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds hx) fun z hz => hYξ j z.1 z.2 hz.2
    have h5 := h.abs_le j x.1 x.2 ⟨hx2.1, by linarith only [hx2.2, hx.2.1, hx.2.2]⟩ (Y j x)
      (fderiv ℝ (Y j) x (1, 0)) (hY.abs_im_lt j x.1 x.2 hx.2)
    have h6 : C * (‖Y j x - ξ j x‖ ^ 2 +
        ‖fderiv ℝ (Y j) x (1, 0) - fderiv ℝ (ξ j) x (1, 0)‖ ^ 2) = 0 := by
      rw [h4.fderiv_eq, h4.eq_of_nhds, sub_self, sub_self, norm_zero, zero_pow two_ne_zero,
        add_zero, mul_zero]
    refine (congrArg (fun z => zeroSign j * (χ x.1 * (deriv ψ x.2 * z)))
      (abs_nonpos_iff.1 (h5.trans_eq h6))).trans ?_
    rw [mul_zero, mul_zero, mul_zero]
  · rw [hψ0 x.2 hx2, zero_mul, mul_zero, mul_zero]

end SeibergWitten.HeegaardPlug.AlignedField
