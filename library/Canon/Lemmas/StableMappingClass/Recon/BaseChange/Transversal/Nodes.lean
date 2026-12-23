/-
Nodes of the curves of glued points.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.BoundaryPoints
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Transport
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.NodeStrata
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.Presented
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Labelled

/-!
# Nodes under the gluing maps

Under homeomorphisms which turn the maps of the data into gluings of curves relabelling keeps the
number of nodes and each gluing adds one.  The boundary is the locus of curves with nodes.

## Main results

* `IsGluingHomeomorph.moduliNodes_relabel`, `moduliNodes_glueSep`, `moduliNodes_glueNonsep`,
  `moduliNodes_labelGlue`: the nodes of glued points.
* `IsGluingHomeomorph.moduliNodes_eq_zero_iff`: the smooth points are those off the boundary.
-/

open Function Set AlgebraicTopology StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon.IsGluingHomeomorph

variable {M : ModuliIntersectionData.{1}} {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
  (he : IsGluingHomeomorph M e) {g g' n g₁ n₁ g₂ n₂ : ℕ}
include he

/-- Relabelling keeps the nodes. -/
theorem moduliNodes_relabel (σ : Equiv.Perm (Fin n)) (x : M.space g n) :
    moduliNodes (e g n (M.relabel σ x)) = moduliNodes (e g n x) := by
  rw [relabel_eq_relabelMap he.relabel, moduliNodes_relabelMap]

/-- Non-separating gluing adds a node. -/
theorem moduliNodes_glueNonsep (h : g' + 1 = g) (x : M.space g' (n + 2)) :
    moduliNodes (e g n (M.glueNonsep h x)) = moduliNodes (e g' (n + 2) x) + 1 := by
  obtain ⟨C₀, hC₀⟩ := exists_mk_eq (e g' (n + 2) x)
  obtain ⟨D, hD⟩ := exists_isGluing (isGluingPattern_nonsep h) fun _ => C₀
  obtain rfl : x = (e g' (n + 2)).symm (.mk C₀) := by rw [hC₀, Homeomorph.symm_apply_apply]
  rw [he.glueNonsep g g' n h C₀ D hD, ← glueNonsepMap_eq h hD, moduliNodes_glueNonsepMap,
    Homeomorph.apply_symm_apply]

/-- Separating gluing adds a node. -/
theorem moduliNodes_glueSep (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
    (x : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)) :
    moduliNodes (e g n (M.glueSep h h' x)) =
      moduliNodes (e g₁ (n₁ + 1) x.1) + moduliNodes (e g₂ (n₂ + 1) x.2) + 1 := by
  obtain ⟨x, y⟩ := x
  rw [glueSep_eq_glueSepMap he.glueSep, moduliNodes_glueSepMap]

/-- So does gluing with chosen labels. -/
theorem moduliNodes_labelGlue (hg : g₁ + g₂ = g) (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (x : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)) :
    moduliNodes (e g n (labelGlue M hg l x)) =
      moduliNodes (e g₁ (n₁ + 1) x.1) + moduliNodes (e g₂ (n₂ + 1) x.2) + 1 :=
  (he.moduliNodes_relabel _ _).trans (he.moduliNodes_glueSep hg _ x)

/-- **The boundary is the locus of curves with nodes.** -/
theorem moduliNodes_eq_zero_iff {x : M.space g n} :
    moduliNodes (e g n x) = 0 ↔ x ∉ M.toModularGluingData.boundary g n := by
  refine ⟨fun h0 hx => ?_, fun hx => ?_⟩
  · simp only [ModularGluingData.boundary, mem_union, mem_iUnion, mem_range] at hx
    rcases hx with ⟨g₁, n₁, g₂, n₂, h, h', σ, p, rfl⟩ | ⟨g', h, σ, p, rfl⟩
    · rw [TopCat.comp_app, he.moduliNodes_relabel, he.moduliNodes_glueSep] at h0
      omega
    · rw [TopCat.comp_app, he.moduliNodes_relabel, he.moduliNodes_glueNonsep] at h0
      omega
  · obtain ⟨C, hC⟩ := exists_mk_eq (e g n x)
    rw [← hC, moduliNodes_mk]
    by_contra h0
    refine hx ?_
    rw [← (e g n).symm_apply_apply x, ← hC]
    exact mem_boundary_of_nodes_ne_zero M e he.relabel he.glueSep he.glueNonsep C h0

end StableMappingClass.Recon.IsGluingHomeomorph
