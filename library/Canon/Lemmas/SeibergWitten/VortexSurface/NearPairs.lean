/-
Static pairs near an explicit pair.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyLine
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowSum

/-!
# Static pairs near an explicit pair

A pair with narrow vortices may change by a variation that moves the vortices by less than their
width. These pairs form a convex set.

## Main definition

* `SeibergWitten.VortexSurface.IsSlowlyNear`: static pairs near an explicit pair.

## Main results

* `SeibergWitten.VortexSurface.IsSlowlySmall.segment`: segments of slowly small variations.
* `SeibergWitten.VortexSurface.convex_isSlowlyNear`: **the convex set** of these pairs.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The static pair `x` is the sum of the explicit pair `(A, φ)` and a variation that moves the
vortices by less than their width. -/
def IsSlowlyNear (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v m : Y → Fin 3 → ℝ) (τ ρ : ℝ) (A φ : Y → ℍ[ℝ])
    (x : MonopoleFloer.Field Y) : Prop :=
  ∃ V : Y → SpinorPair, IsNearbyEnd e τ ρ A φ V x ∧
    IsSlowlySmall he u (fun _ => v) (fun _ => m) τ ρ (fun _ _ => 1) fun _ => V

variable [CompactSpace Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {τ ρ : ℝ}

/-- **Segments** of slowly small variations. -/
theorem IsSlowlySmall.segment {v m : ℝ → Y → Fin 3 → ℝ} {χ : ℝ → Y → ℝ} {V V' : ℝ → Y → SpinorPair}
    (h : IsSlowlySmall he u v m τ ρ χ V) (h' : IsSlowlySmall he u v m τ ρ χ V')
    (hn : Continuous (direction he u)) (hv : Continuous fun p : ℝ × Y => v p.1 p.2)
    (hm : Continuous fun p : ℝ × Y => m p.1 p.2) (hχ : Continuous fun p : ℝ × Y => χ p.1 p.2)
    (hV : Continuous fun p : ℝ × Y => V p.1 p.2) (hV' : Continuous fun p : ℝ × Y => V' p.1 p.2)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsSlowlySmall he u v m τ ρ χ fun t y => a • V t y + b • V' t y := by
  have h1 {f g h : ℝ → Y → SpinorPair} (hf : Continuous fun p : ℝ × Y => f p.1 p.2)
      (hg : Continuous fun p : ℝ × Y => g p.1 p.2) (hfg : ∀ t y, h t y = a • f t y + b • g t y)
      {B t : ℝ} (hB : windowFour e f t ≤ B) (hB' : windowFour e g t ≤ B) :
      windowFour e h t ≤ B := by
    have h2 : Continuous fun p : ℝ × Y => h p.1 p.2 := by
      simp only [hfg]
      exact (hf.const_smul a).add (hg.const_smul b)
    refine (windowFour_le_add he hf hg h2 ha hb (fun t y => ?_) t).trans
      (convex_Iic B hB hB' ha hb hab)
    rw [hfg]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  refine fun t => ⟨h1 hV hV' (fun _ _ => rfl) (h t).1 (h' t).1, h1
    (continuous_fastVariation hn hv hm hχ hV) (continuous_fastVariation hn hv hm hχ hV')
    (fun t y => ?_) (h t).2 (h' t).2⟩
  have h2 := isLinearMap_slowPart (v t y) (m t y) (direction he u y)
  simp only [fastVariation, h2.map_add, h2.map_smul]
  module

/-- **The static pairs near an explicit pair** form a convex set. -/
theorem convex_isSlowlyNear {v m : Y → Fin 3 → ℝ} {A φ : Y → ℍ[ℝ]}
    (hn : Continuous (direction he u)) (hv : Continuous v) (hm : Continuous m) :
    Convex ℝ {x | IsSlowlyNear he u v m τ ρ A φ x} := by
  rintro x ⟨V, hx, hV⟩ x' ⟨V', hx', hV'⟩ a b ha hb hab
  have hVc : Continuous fun p : ℝ × Y => V p.2 := hx.contMDiff.continuous.comp continuous_snd
  have hVc' : Continuous fun p : ℝ × Y => V' p.2 := hx'.contMDiff.continuous.comp continuous_snd
  have h1 (y : Y) : ‖a • V y + b • V' y‖ ≤ a * ‖V y‖ + b * ‖V' y‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h2 {B c c' : ℝ} (hc : c ≤ B) (hc' : c' ≤ B) : a * c + b * c' ≤ B :=
    convex_Iic B hc hc' ha hb hab
  refine ⟨fun y => a • V y + b • V' y, ⟨?_, fun y => ?_, fun y => ?_, fun y => (h1 y).trans
    (h2 (hx.norm_le y) (hx'.norm_le y)), (windowMean_le_add he hVc hVc'
      ((hVc.const_smul a).add (hVc'.const_smul b)) ha hb (fun _ => h1) 0).trans
        (h2 hx.windowMean_le hx'.windowMean_le)⟩,
    hV.segment hV' hn (hv.comp continuous_snd) (hm.comp continuous_snd) continuous_const hVc hVc' ha
      hb hab⟩
  · exact ((contDiff_const_smul a).contMDiff.comp hx.contMDiff).add
      ((contDiff_const_smul b).contMDiff.comp hx'.contMDiff)
  · have h3 : imQ ((a • x + b • x').1 y) = a • imQ (x.1 y) + b • imQ (x'.1 y) := by
      change imQ (a • x.1 y + b • x'.1 y) = _
      rw [imQ_add, imQ_smul, imQ_smul]
    change A y - 2 * star (a • (V y).fst + b • (V' y).fst) = _
    rw [h3, ← hx.form_eq, ← hx'.form_eq, star_add, Quaternion.star_smul, Quaternion.star_smul,
      mul_add, mul_smul_comm, mul_smul_comm]
    nth_rw 1 [← one_smul ℝ (A y), ← hab]
    module
  · change φ y + (a • (V y).snd + b • (V' y).snd) = a • x.2 y + b • x'.2 y
    rw [← hx.spinor_eq, ← hx'.spinor_eq]
    nth_rw 1 [← one_smul ℝ (φ y), ← hab]
    module

end SeibergWitten.VortexSurface
