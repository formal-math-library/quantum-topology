/-
The cores of the solid tori of Seifert blocks.
-/
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Assembly
import Canon.Manifold3.SolidTorusCore

/-!
# Cores of Seifert blocks

Seifert blocks contain three open solid tori, the images of `ℝ × ℂ` under maps that are periodic in
the real coordinate.  The circle over the origin of `ℂ` is an official core of the closed solid
torus of every radius.

## Main results

* `Published3.Links.BlockCores.isSolidTorusCore_coreSet`: the core of a solid torus of the blocks.
-/

open Set Topology Metric
open scoped Manifold ContDiff

namespace Published3.Links.BlockCores

/-- An embedding of the standard solid torus carries its core to a core of the image. -/
theorem isSolidTorusCore_of_isEmbedding {M : Type*} [TopologicalSpace M]
    {f : closedBall (0 : ℂ) 1 × Circle → M} (hf : IsEmbedding f) :
    Manifold3.IsSolidTorusCore (range f) (f '' {x | (x.1 : ℂ) = 0}) := by
  refine ⟨hf.toHomeomorph.symm, ?_⟩
  rw [← Homeomorph.image_eq_preimage_symm, image_image]
  rfl

open Manifold3 Manifold3.SeifertIsotopy in
/-- **Cores of Seifert blocks**: the core circle of the `i`th solid torus is a core, in the official
sense, of the closed solid torus of each radius around it. -/
theorem isSolidTorusCore_coreSet {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ} (B : SeifertBlocks o α β a b)
    (i : Fin 3) {r : ℝ} (hr : 0 < r) :
    IsSolidTorusCore (B.torus i '' (univ ×ˢ closedBall 0 r)) (coreSet B i) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hf : IsEmbedding fun x : closedBall (0 : ℂ) 1 × Circle => B.openTorus i (r * x.1, x.2) :=
    (B.isOpenEmbedding_openTorus i).isEmbedding.comp
      (((Homeomorph.mulLeft₀ (r : ℂ) hr0).isEmbedding.comp
        .subtypeVal).prodMap .id)
  convert isSolidTorusCore_of_isEmbedding hf using 1
  · ext x
    constructor
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      refine ⟨(⟨(r : ℂ)⁻¹ * w, ?_⟩, Circle.exp t), ?_⟩
      · rw [mem_closedBall_zero_iff] at hw ⊢
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
        exact (inv_mul_le_one₀ hr).2 hw
      · simp [mul_inv_cancel_left₀ hr0, B.openTorus_exp]
    · rintro ⟨⟨w, z⟩, rfl⟩
      refine ⟨(Complex.arg z, r * w), ⟨mem_univ _, ?_⟩, rfl⟩
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 w.2)
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(⟨0, by simp⟩, Circle.exp t), rfl, by simp [B.openTorus_exp]⟩
    · rintro ⟨⟨w, z⟩, hw, rfl⟩
      exact ⟨Complex.arg z, by simp [SeifertBlocks.openTorus, show (w : ℂ) = 0 from hw]⟩

end Published3.Links.BlockCores
