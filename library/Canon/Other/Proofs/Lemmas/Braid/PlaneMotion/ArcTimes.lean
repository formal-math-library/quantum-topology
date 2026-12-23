import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Arcs

/-!
# Arcs run at another speed

Arcs with their times changed by increasing maps that fix the outside of the unit interval are
arcs with the same images, so they give knots that are isotopic near the slab.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.PlaneMotion

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {C S : Set ℂ} {A : ℂ → ℝ → V} {ρ : ℂ → ℝ → ℝ}

lemma mapsTo_unit {f : ℝ → ℝ} (hf : StrictMono f) (h0 : f 0 = 0) (h1 : f 1 = 1) :
    MapsTo f (Icc 0 1) (Icc 0 1) ∧ MapsTo f (Ioo 0 1) (Ioo 0 1) :=
  ⟨fun _ hz => ⟨h0 ▸ hf.monotone hz.1, h1 ▸ hf.monotone hz.2⟩,
    fun _ hz => ⟨h0 ▸ hf hz.1, h1 ▸ hf hz.2⟩⟩

/-- Arcs at another speed are arcs. -/
theorem IsArcs.retime (hA : IsArcs C S A) (hρ : ∀ q ∈ S, ContDiff ℝ ∞ (ρ q))
    (hpos : ∀ q ∈ S, ∀ z, 0 < deriv (ρ q) z) (hfix : ∀ q ∈ S, ∀ z ∉ Ioo (0 : ℝ) 1, ρ q z = z) :
    IsArcs C S fun q z => A q (ρ q z) := by
  have hm : ∀ q ∈ S, StrictMono (ρ q) := fun q hq => strictMono_of_deriv_pos (hpos q hq)
  have hmap := fun q hq => mapsTo_unit (hm q hq) (hfix q hq 0 (by simp)) (hfix q hq 1 (by simp))
  refine ⟨fun q hq => (hA.contDiff q hq).comp (hρ q hq), fun q hq z hz => ?_,
    fun q hq z hz => hA.mem q hq _ ((hmap q hq).1 hz), fun q hq z hz h0 => ?_,
    fun q hq q' hq' z hz z' hz' e => ?_⟩
  · rw [hfix q hq z hz, hA.ends q hq z hz]
  · have hd := (((hA.contDiff q hq).differentiable (by simp) (ρ q z)).hasDerivAt.scomp z
      ((hρ q hq).differentiable (by simp) z).hasDerivAt)
    rw [show (fun w => A q (ρ q w)) = A q ∘ ρ q from rfl, hd.deriv, smul_eq_zero] at h0
    exact h0.elim (hpos q hq z).ne' (hA.deriv_ne_zero q hq _ ((hmap q hq).2 hz))
  · obtain ⟨rfl, e'⟩ :=
      hA.injective q hq q' hq' _ ((hmap q hq).1 hz) _ ((hmap q' hq').1 hz') e
    exact ⟨rfl, (hm q hq).injective e'⟩

/-- Arcs at another speed give knots that are isotopic near the slab. -/
theorem MeetsInLines.isotopicNear_replace_retime {K : Knot} (h : MeetsInLines K C S)
    (hA : IsArcs C S A)
    (hρ : ∀ q ∈ S, ContDiff ℝ ∞ (ρ q)) (hpos : ∀ q ∈ S, ∀ z, 0 < deriv (ρ q) z)
    (hfix : ∀ q ∈ S, ∀ z ∉ Ioo (0 : ℝ) 1, ρ q z = z) :
    (h.replace hA).IsotopicNear (slab C) (h.replace (hA.retime hρ hpos hfix)) := by
  refine h.isotopicNear_replace_of_image_eq hA _ (iUnion₂_congr fun q hq => ?_)
  have hm := strictMono_of_deriv_pos (hpos q hq)
  have h0 := hfix q hq 0 (by simp)
  have h1 := hfix q hq 1 (by simp)
  refine Subset.antisymm (image_subset_iff.2 fun z hz => ?_)
    (image_subset_iff.2 fun z hz => mem_image_of_mem _ ((mapsTo_unit hm h0 h1).1 hz))
  obtain ⟨w, hw, rfl⟩ := intermediate_value_Icc zero_le_one (hρ q hq).continuous.continuousOn
    (show z ∈ Icc (ρ q 0) (ρ q 1) by rwa [h0, h1])
  exact ⟨w, hw, rfl⟩

end Canon.PlaneMotion
