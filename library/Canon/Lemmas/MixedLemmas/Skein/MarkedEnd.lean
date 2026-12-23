/-
Directed ends over marked points.
-/
import Canon.Lemmas.MixedLemmas.Skein.EndArc
import Canon.Lemmas.MixedLemmas.Skein.MovingEnds

/-!
# Directed ends over marked points

The ends of a link of a marked surface are horizontal arcs over the boundary, each with exactly one
point over the marked points.  Here such arcs are considered with the direction in which the end
charts run along the boundary.

## Main definitions

* `MixedLemmas.Skein.IsMarkedEnd`: directed ends over marked points.

## Main results

* `MixedLemmas.Skein.IsMarkedEnd.comp`: sub-arcs of directed ends.
* `MixedLemmas.Skein.isMarkedEnd_endArc`: horizontal arcs in end charts are directed ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function _root_.Skein Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

/-- The convex combinations of the identity and a sub-arc parameter are sub-arc parameters. -/
theorem isSubArcParam_convex {ψ : ℝ → ℝ} (hψ : IsSubArcParam ψ) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    IsSubArcParam fun t => (1 - w) * t + w * ψ t := by
  refine ⟨(contDiff_const.mul contDiff_id).contDiffOn.add (contDiffOn_const.mul hψ.1),
    fun t ht => ?_, fun t ht => ?_⟩
  · have h1 := (((hasDerivWithinAt_id t (Icc (-1) 1)).const_mul (1 - w)).add
      (((hψ.1.differentiableOn (by simp)) t ht).hasDerivWithinAt.const_mul w)).derivWithin
      (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) t ht)
    have h2 := hψ.2.1 t ht
    change 0 < derivWithin ((fun t => (1 - w) * id t) + fun t => w * ψ t) (Icc (-1) 1) t
    rw [h1]
    rcases hw.1.eq_or_lt with rfl | h0
    · norm_num
    · nlinarith [hw.2, mul_pos h0 h2]
  · exact (convex_Icc (-1 : ℝ) 1) ht (hψ.2.2 ht) (sub_nonneg.2 hw.2) hw.1 (by ring)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  {r k : ℕ} {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {ζ : ℝ → F × ℝ}

/-- The arc `ζ` is a **directed end over a marked point**: it is horizontal, it has exactly one
point over the marked points, and it runs along the boundary of the surface in the direction of the
end charts. -/
structure IsMarkedEnd (B : Set F) (κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2))
    (ζ : ℝ → F × ℝ) : Prop where
  /-- The arc is horizontal. -/
  snd_eq : ∀ t ∈ Icc (-1 : ℝ) 1, (ζ t).2 = (ζ 0).2
  /-- It has exactly one point over the marked points. -/
  existsUnique : ∃! t, t ∈ Icc (-1 : ℝ) 1 ∧ (ζ t).1 ∈ B
  /-- It is directed. -/
  deriv_pos : ∀ i, ∀ p ∈ Icc (-1 : ℝ) 1, (ζ p).1 ∈ (κ i).source →
    0 < derivWithin (fun t => (κ i (ζ t).1).1 1) (Icc (-1) 1) p

variable [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F}

/-- A sub-arc of a directed end which contains its marked point is a directed end. -/
theorem IsMarkedEnd.comp (h : IsMarkedEnd B κ ζ) (hκ : IsEndCharts o B κ)
    (hζ : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ ζ (Icc (-1) 1)) {ψ : ℝ → ℝ}
    (hψ : IsSubArcParam ψ) (hm : ∃ t ∈ Icc (-1 : ℝ) 1, (ζ (ψ t)).1 ∈ B) :
    IsMarkedEnd B κ fun t => ζ (ψ t) := by
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  refine ⟨fun t ht => (h.snd_eq _ (hψ.2.2 ht)).trans (h.snd_eq _ (hψ.2.2 h00)).symm, ?_,
    fun i p hp hi => ?_⟩
  · obtain ⟨t, ht, htB⟩ := hm
    exact ⟨t, ⟨ht, htB⟩, fun s hs => hψ.strictMonoOn.injOn hs.1 ht
      (h.existsUnique.unique ⟨hψ.2.2 hs.1, hs.2⟩ ⟨hψ.2.2 ht, htB⟩)⟩
  · have hU := uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)
    have hd := (((hκ.contMDiffAt_coord hi).comp_contMDiffWithinAt (ψ p)
      (hζ _ (hψ.2.2 hp))).mdifferentiableWithinAt (by simp)).differentiableWithinAt.hasDerivWithinAt
    have hc := hd.comp p ((hψ.1.differentiableOn (by simp)) p hp).hasDerivWithinAt hψ.2.2
    exact (mul_pos (h.deriv_pos i _ (hψ.2.2 hp) hi) (hψ.2.1 p hp)).trans_eq
      (hc.derivWithin (hU p hp)).symm

/-- The horizontal arcs over the boundary are directed ends. -/
theorem isMarkedEnd_endArc (hκ : IsEndCharts o B κ) {β : Fin k → Fin r} (H : Fin k → ℝ)
    {θ : Fin k → ℝ → ℝ} {e : Fin k} (hθ : IsSubArcParam (θ e))
    (hm : ∃ t ∈ Icc (-1 : ℝ) 1, θ e t = 0) : IsMarkedEnd B κ (endArc κ β H θ e) := by
  have hB : ∀ t, (endArc κ β H θ e t).1 ∈ B ↔ θ e t = 0 := fun t => by
    rw [← hκ.range_eq]
    refine ⟨fun ⟨i, hi⟩ => (hκ.eq_of_symm_eq hi).2.symm, fun h => ⟨β e, ?_⟩⟩
    rw [endArc, h]
  refine ⟨fun _ _ => rfl, ?_, fun i p hp hi => ?_⟩
  · obtain ⟨t, ht, ht0⟩ := hm
    exact ⟨t, ⟨ht, (hB t).2 ht0⟩, fun s hs =>
      hθ.strictMonoOn.injOn hs.1 ht (((hB s).1 hs.2).trans ht0.symm)⟩
  · obtain rfl : β e = i := hκ.eq_of_mem (hκ.symm_mem _ _) hi
    simp only [endArc, hκ.apply_symm, halfPoint_val_one]
    exact hθ.2.1 p hp

end MixedLemmas.Skein
