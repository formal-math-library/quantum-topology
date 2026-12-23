/-
Equations of order one on the plane that can be solved up to a set of errors.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.PlaneCutoff

/-!
# Equations that can nearly be solved on the plane

Solutions of an equation of order one on a part of the plane are cut off near its edge. What the
cut-off leaves over is near one of given functions.

## Main definition

* `SeibergWitten.DiscSurface.IsPlaneSolvable`: solutions up to a set of errors.

## Main result

* `SeibergWitten.DiscSurface.isPlaneSolvable_of_cutoff`: solutions from an estimate for the adjoint
  and a cut-off.
-/

open Complex MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

/-- Functions of norm at most one that vanish off `X` are values of the operator `D`, up to an
element of `T` and an error of norm `δ`, on functions of norm `K` with support in `X'`. -/
def IsPlaneSolvable (D : (ℂ → ℂ) → ℂ → ℂ) (X X' : Set ℂ) (K δ : ℝ) (T : Set (ℂ → ℂ)) : Prop :=
  ∀ f, IsPlaneTest univ f → (∀ z ∉ X, f z = 0) → ∫ z, ‖f z‖ ^ 2 ≤ 1 →
    ∃ h ∈ T, ∃ g, IsPlaneTest X' g ∧ ∫ z, ‖g z‖ ^ 2 ≤ K ^ 2 ∧
      ∫ z, ‖D g z - f z - h z‖ ^ 2 ≤ δ ^ 2

variable {D : (ℂ → ℂ) → ℂ → ℂ} {A A' C a : ℂ → ℂ →L[ℝ] ℂ} {X X' Q V : Set ℂ} {T : Set (ℂ → ℂ)}

/-- Smooth families of linear maps take test functions to test functions. -/
theorem IsPlaneTest.clm_apply (ha : ContDiff ℝ ∞ a) {f : ℂ → ℂ} (hf : IsPlaneTest V f) :
    IsPlaneTest V fun z => a z (f z) :=
  have h : Function.support (fun z => a z (f z)) ⊆ Function.support f :=
    Function.support_subset_iff'.2 fun z hz => by rw [Function.notMem_support.1 hz, map_zero]
  ⟨ha.clm_apply hf.contDiff, hf.hasCompactSupport.mono h,
    (closure_mono h).trans hf.tsupport_subset⟩

/-- Equations that can nearly be solved stay so for larger bounds, more errors and other parts of
the plane. -/
theorem IsPlaneSolvable.mono {K K' δ δ' : ℝ} {Y Y' : Set ℂ} {S : Set (ℂ → ℂ)}
    (h : IsPlaneSolvable D X X' K δ T) (hK : 0 ≤ K) (hK' : K ≤ K') (hδ : 0 ≤ δ) (hδ' : δ ≤ δ')
    (hY : Y ⊆ X) (hY' : X' ⊆ Y') (hT : T ⊆ S) : IsPlaneSolvable D Y Y' K' δ' S := by
  intro f hf hfY hf1
  obtain ⟨s, hs, g, hg, hgK, hgf⟩ := h f hf (fun z hz => hfY z fun h => hz (hY h)) hf1
  exact ⟨s, hT hs, g, hg.mono hY', hgK.trans (pow_le_pow_left₀ hK hK' 2),
    hgf.trans (pow_le_pow_left₀ hδ hδ' 2)⟩

/-- **Solutions on the plane** from an estimate for the adjoint, cut off by `ψ`. -/
theorem isPlaneSolvable_of_cutoff {N c M δ ε : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hε : 0 ≤ ε) (hV : IsOpen V) (hA : ContDiffOn ℝ ∞ A V) (hA' : ContDiffOn ℝ ∞ A' V)
    (hC : ContDiffOn ℝ ∞ C V)
    (hadj : ∀ w, IsPlaneTest V w → ∫ z, ‖w z‖ ^ 2 ≤ c * ∫ z, ‖planeAdjoint A A' C w z‖ ^ 2)
    (hX : IsClosed X) (hQ : IsClosed Q) (hQV : Q ⊆ V) (hXQ : X' ⊆ Q)
    (hAM : ∀ z ∈ Q, ‖A z‖ ≤ M ∧ ‖A' z‖ ≤ M) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ01 : ∀ z, ψ z ∈ Icc 0 1) (hψX : ∀ z ∈ X, ψ z = 1) (hψX' : tsupport ψ ⊆ X')
    (ha : ContDiff ℝ ∞ a) (haM : ∀ z, ‖a z‖ ≤ M) (hTV : ∀ f ∈ T, IsPlaneTest V f)
    (hT : ∀ g, IsPlaneTest V g → ∫ z in Q, ‖g z‖ ^ 2 ≤ 1 →
      ∫ z in Q, ‖planeOperator A A' C g z‖ ^ 2 ≤ 1 →
        ∃ f ∈ T, ∫ z in tsupport a, ‖g z - f z‖ ^ 2 ≤ ε ^ 2)
    (hψa : ∀ g, IsPlaneTest V g → ∫ z, ‖fderiv ℝ ψ z 1 • A z (g z) +
      fderiv ℝ ψ z I • A' z (g z) - a z (g z)‖ ^ 2 ≤
        δ ^ 2 * (∫ z in Q, (‖g z‖ ^ 2 + ‖planeOperator A A' C g z‖ ^ 2)) +
          N * ∫ z in Q \ X, ‖planeOperator A A' C g z‖ ^ 2) :
    IsPlaneSolvable (planeOperator A A' C) X X' (c + 1) (2 * (c + 1) * (M * ε + 2 * δ))
      {h | ∃ f ∈ T, ∀ z, h z = (2 * (c + 1)) • a z (f z)} := by
  intro f hf hfX hf1
  have hXV : X ⊆ V := fun z hz => hQV (hXQ (hψX' (subset_tsupport _ (by
    show ψ z ≠ 0
    rw [hψX z hz]
    exact one_ne_zero))))
  have hfV : IsPlaneTest V f := ⟨hf.contDiff, hf.hasCompactSupport,
    (closure_minimal (Function.support_subset_iff'.2 hfX) hX).trans hXV⟩
  obtain ⟨g, hg, hgψ, hgc, h, hh, hgh⟩ := exists_integral_planeOperator_cutoff_le le_rfl hc hδ hM hε
    hV hA hA' hC hadj hQ hQV hAM hψ hψ01 (hψX'.trans hXQ) ha haM hTV hT hψa hfV hX hψX hfX hf1
  rw [mul_one] at hgh
  exact ⟨_, ⟨h, hh, fun z => rfl⟩, g, ⟨hg.contDiff, hg.hasCompactSupport, hgψ.trans hψX'⟩,
    hgc.trans (by nlinarith), hgh⟩

end SeibergWitten.DiscSurface
