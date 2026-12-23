/-
Maps on homology of cobordisms with dots whose counts are homotopic.
-/
import Mathlib.Algebra.Module.ZMod
import Canon.Lemmas.FurtherTheorems.DottedFoams.InducedMap

/-!
# Homotopic counts

Two cobordisms with dots have the same map on homology if their counts of instantons are homotopic
chain maps.

## Main results

* `FurtherTheorems.DottedFoams.DotCut.inducesMap_iff_of_homotopy`
-/

open scoped Manifold
open Set InstantonWeb

namespace FurtherTheorems.DottedFoams

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' : Set M} {S₄ U₄ w₄ T₄ V₄ v₄ : Set (ℝ × M)} {a : FloerData I S U w}
  {b : FloerData I S' U' w'}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
  {Y : CylinderCobordism a.metric a.perturbation b.metric b.perturbation T₄ V₄ v₄} {ι κ : Type}
  [Finite ι] [Finite κ] {δ : ι → ℝ × M} {δ' : κ → ℝ × M}

/-- **Homotopic counts have the same map on homology.** -/
theorem DotCut.inducesMap_iff_of_homotopy (D : DotCut X δ) (D' : DotCut Y δ')
    (h : D.chainMap ∘ₗ a.differential = b.differential ∘ₗ D.chainMap)
    (h' : D'.chainMap ∘ₗ a.differential = b.differential ∘ₗ D'.chainMap)
    {H : a.Chain →ₗ[ZMod 2] b.Chain}
    (hH : D.chainMap + D'.chainMap = b.differential ∘ₗ H + H ∘ₗ a.differential)
    {f : a.homology →ₗ[ZMod 2] b.homology} : D.InducesMap f ↔ D'.InducesMap f := by
  have key (z : a.cycles) (y y' : b.cycles) (hy : D.chainMap z = y) (hy' : D'.chainMap z = y') :
      (Submodule.Quotient.mk y : b.homology) = Submodule.Quotient.mk y' := by
    refine (Submodule.Quotient.eq _).2 ⟨H z, ?_⟩
    have hz : a.differential z = 0 := z.2
    have e := LinearMap.congr_fun hH z
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hz, map_zero, add_zero] at e
    exact (e.symm.trans (by rw [hy, hy'])).trans (ZModModule.sub_eq_add _ _).symm
  have hc (z : a.cycles) : D.chainMap z ∈ b.cycles :=
    (LinearMap.congr_fun h z.1).symm.trans (by simp [show a.differential z = 0 from z.2])
  have hc' (z : a.cycles) : D'.chainMap z ∈ b.cycles :=
    (LinearMap.congr_fun h' z.1).symm.trans (by simp [show a.differential z = 0 from z.2])
  rw [inducesMap_iff_of_comm h, inducesMap_iff_of_comm h']
  exact ⟨fun hf z y hy => (hf z ⟨_, hc z⟩ rfl).trans (key z _ _ rfl hy),
    fun hf z y hy => (hf z ⟨_, hc' z⟩ rfl).trans (key z _ _ hy rfl).symm⟩

end FurtherTheorems.DottedFoams
