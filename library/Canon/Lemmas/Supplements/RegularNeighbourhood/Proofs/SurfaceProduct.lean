/-
The product of a surface and the line as a smooth three-manifold.
-/
import Canon.Topology.ThreeManifold.Moise.Proofs.Smooth.Family
import Canon.Topology.ThreeManifold.Moise.Proofs.Smooth.Surface

/-!
# The product of a surface and the line

A surface has a smooth structure, and so its product with the line has one in which the height is a
coordinate.

## Main result

* `Supplements.RegularNeighbourhood.exists_smoothStructure_surfaceProduct`
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.RegularNeighbourhood

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The coordinates of a point of the plane times the line, the height first. -/
def heightCoord : (ℂ × ℝ) ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.2, p.1.re, p.1.im]
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c p => by
        ext i
        fin_cases i <;> simp
      invFun := fun v => (⟨v 1, v 2⟩, v 0)
      left_inv := fun p => by simp
      right_inv := fun v => by
        ext i
        fin_cases i <;> simp }

theorem heightCoord_apply_zero (p : ℂ × ℝ) : heightCoord p 0 = p.2 := rfl

variable {S : Type*} [TopologicalSpace S]

/-- A chart of a surface gives one of the product with the line. -/
def productChart (χ : OpenPartialHomeomorph S ℂ) : OpenPartialHomeomorph (S × ℝ) E3 :=
  (χ.prod (OpenPartialHomeomorph.refl ℝ)).trans
    heightCoord.toHomeomorph.toOpenPartialHomeomorph

theorem mem_source_productChart {χ : OpenPartialHomeomorph S ℂ} {z : S × ℝ} :
    z ∈ (productChart χ).source ↔ z.1 ∈ χ.source := by
  simp [productChart]

theorem productChart_apply (χ : OpenPartialHomeomorph S ℂ) (z : S × ℝ) :
    productChart χ z = heightCoord (χ z.1, z.2) := rfl

theorem contDiffAt_productChart_comp_symm {χ χ' : OpenPartialHomeomorph S ℂ} {z : S × ℝ}
    (h : ContDiffAt ℝ ∞ (χ' ∘ χ.symm) (χ z.1)) :
    ContDiffAt ℝ ∞ (productChart χ' ∘ (productChart χ).symm) (productChart χ z) := by
  have h1 : productChart χ' ∘ (productChart χ).symm =
      fun w => heightCoord ((χ' ∘ χ.symm) (heightCoord.symm w).1, (heightCoord.symm w).2) := rfl
  rw [h1]
  have h2 : ContDiffAt ℝ ∞ (fun w : E3 => (χ' ∘ χ.symm) (heightCoord.symm w).1)
      (productChart χ z) := by
    refine ContDiffAt.comp (g := χ' ∘ χ.symm) _ ?_
      (contDiff_fst.comp heightCoord.symm.contDiff).contDiffAt
    simpa [productChart_apply] using h
  exact heightCoord.contDiff.contDiffAt.comp _
    (h2.prodMk (contDiff_snd.comp heightCoord.symm.contDiff).contDiffAt)

/-- **The product of a surface and the line.** It has a smooth structure in which the height is a
coordinate about every point. -/
theorem exists_smoothStructure_surfaceProduct [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] (hS : Canon.HasPlaneCharts S) :
    ∃ cs : ChartedSpace E3 (S × ℝ),
      letI := cs
      IsManifold (𝓡 3) ∞ (S × ℝ) ∧
        ∀ z : S × ℝ, ∃ φ ∈ atlas E3 (S × ℝ), z ∈ φ.source ∧ ∀ q ∈ φ.source, φ q 0 = q.2 := by
  obtain ⟨𝒜, h𝒜, hcov⟩ := Canon.exists_isSmoothFamily_cover hS
  have hrel : Manifold3.SmoothlyRelated (productChart '' 𝒜) (productChart '' 𝒜) univ := by
    rintro _ ⟨χ, hχ, rfl⟩ _ ⟨χ', hχ', rfl⟩ z - hz hz'
    rw [mem_source_productChart] at hz hz'
    exact ⟨contDiffAt_productChart_comp_symm (h𝒜 χ' hχ' _ hz' χ hχ hz).contDiffAt,
      contDiffAt_productChart_comp_symm (h𝒜 χ hχ _ hz χ' hχ' hz').contDiffAt⟩
  have hcov' : ∀ z : S × ℝ, ∃ φ ∈ productChart '' 𝒜, z ∈ φ.source ∧ ∀ q ∈ φ.source, φ q 0 = q.2 :=
    fun z => by
      obtain ⟨χ, hχ, hz⟩ := hcov z.1
      exact ⟨productChart χ, mem_image_of_mem _ hχ, mem_source_productChart.2 hz, fun q _ => rfl⟩
  obtain ⟨cs, hcs, hatlas⟩ := Manifold3.exists_chartedSpace_of_smoothCharts hrel
    fun z => (hcov' z).imp fun _ h => ⟨h.1, h.2.1⟩
  exact ⟨cs, hcs, fun z => (hcov' z).imp fun _ h => ⟨hatlas.ge h.1, h.2⟩⟩

end Supplements.RegularNeighbourhood
