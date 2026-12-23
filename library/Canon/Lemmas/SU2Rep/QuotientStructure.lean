/-
The smooth structure of the irreducible locus is that of the quotient by conjugation.
-/
import Canon.Lemmas.SU2Rep.LocusMap

/-!
# The irreducible locus as a smooth quotient

The irreducible locus of a free group or of the group of a closed surface is the quotient of the
space of irreducible representations in `SU(2)` by conjugation.  Its structure of smooth manifold in
trace coordinates is that of the quotient: a map out of the locus is smooth if and only if it is
smooth along every smooth family of irreducible representations.

## Main results

* `SU2Rep.HasTangentCharts.contMDiff_iff_forall_family`.
-/

open Matrix
open scoped Manifold ContDiff

namespace SU2Rep.HasTangentCharts

variable {Γ : Type*} [Group Γ] {n : ℕ} [HasTraceCharts Γ n]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The irreducible locus has the smooth structure of the quotient** of the space of irreducible
representations by conjugation: a map out of it is smooth if and only if it is smooth along every
smooth family of irreducible representations. -/
theorem contMDiff_iff_forall_family (hΓ : HasTangentCharts Γ n) {f : irreducibleLocus Γ → M} :
    ContMDiff (𝓡 n) I ∞ f ↔ ∀ {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
      {σ : EuclideanSpace ℝ (Fin m) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
      {F : EuclideanSpace ℝ (Fin m) → irreducibleLocus Γ}, IsOpen S →
        (∀ (δ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun z => (σ z δ).1 p q) S) →
          (∀ z ∈ S, (F z).1 = RepSpace.mk (σ z)) → ContMDiffOn (𝓡 m) I ∞ (f ∘ F) S := by
  refine ⟨fun hf m S σ F hS hσ hF z hz =>
    (hf.contMDiffAt.comp z (contMDiffAt_of_family hS hσ hF hz)).contMDiffWithinAt, fun h x => ?_⟩
  obtain ⟨c, hc⟩ := hΓ.exists_chart x.1 x.2
  obtain ⟨e, he, hx, hs, ht, hγ⟩ := c.exists_isTraceChart x hc
  have hF : ∀ y ∈ c.V, (e.symm y).1 = RepSpace.mk (c.σ y) := fun y hy => by
    have hy' : y ∈ e.target := ht ▸ hy
    have h1 : (e.symm y).1 ∈ c.image := hs.subset (e.map_target hy')
    have h2 : c.coord (e.symm y).1 = y := (hγ _).symm.trans (e.right_inv hy')
    rw [← c.mk_coord h1, h2]
  have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e x :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
      (e.open_source.mem_nhds hx)
  have h2 : ContMDiffAt (𝓡 n) I ∞ (f ∘ e.symm) (e x) :=
    (h c.isOpen_V c.contDiffOn hF).contMDiffAt (c.isOpen_V.mem_nhds (ht ▸ e.map_source hx))
  refine (h2.comp x h1).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hx] with z hz
  simp [e.left_inv hz]

end SU2Rep.HasTangentCharts
