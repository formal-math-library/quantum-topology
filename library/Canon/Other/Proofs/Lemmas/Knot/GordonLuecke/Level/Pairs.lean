import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Setting

/-!
# The heights of a surgery pair

Off the core a point has a height and its image has one. A pair of values is regular when the two
heights are independent at every point over it; otherwise some point over it is a tangency of the
two levels.

## Main definitions

* `Canon.GordonLuecke.SurgeryPair.heights`
* `Canon.GordonLuecke.SurgeryPair.tangencies`
* `Canon.GordonLuecke.SurgeryPair.IsRegularPair`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke.SurgeryPair

variable (S : SurgeryPair)

/-- The height of a point and that of its image. -/
def heights (x : SphereThree) : ℝ × ℝ := (x.1 3, (S.map x).1 3)

/-- The points off the core where the two heights are dependent. -/
def tangencies : Set SphereThree :=
  {x | x ∉ coreCircle S.tube ∧ ¬ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) S.heights x)}

/-- The two heights are independent at every point off the core over the pair. -/
def IsRegularPair (p : ℝ × ℝ) : Prop :=
  ∀ x ∉ coreCircle S.tube, S.heights x = p →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) S.heights x)

variable {S}

/-- A pair is regular when no tangency lies over it. -/
theorem isRegularPair_iff {p : ℝ × ℝ} : S.IsRegularPair p ↔ p ∉ S.heights '' S.tangencies :=
  ⟨fun h ⟨x, ⟨hx, hx'⟩, e⟩ => hx' (h x hx e),
    fun h x hx e => not_not.1 fun hx' => h ⟨x, ⟨hx, hx'⟩, e⟩⟩

/-- The heights are smooth off the core. -/
theorem contMDiffOn_heights :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ S.heights (coreCircle S.tube)ᶜ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x : SphereThree => x.1 3 :=
    ((EuclideanSpace.proj (3 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contMDiff).comp
      contMDiff_coe_sphere
  exact h.contMDiffOn.prodMk_space (h.comp_contMDiffOn S.contMDiffOn_map)

end Canon.GordonLuecke.SurgeryPair

end
