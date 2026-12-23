/-
Diffeomorphisms carry cuts of manifolds to cuts of manifolds.
-/
import Canon.Manifold.CutAlong
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Diffeomorphisms and cuts

## Main results

* `Manifold.IsCutAlong.diffeomorph`: the manifold that is cut, the manifold that results and the
  hypersurface may be replaced by diffeomorphic ones, whatever their models are.
-/

open Set Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {F G : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {E₁ H₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {E₁' H₁' : Type*} [NormedAddCommGroup E₁'] [NormedSpace ℝ E₁']
  [TopologicalSpace H₁'] {I₁' : ModelWithCorners ℝ E₁' H₁'} {F₁ G₁ : Type*} [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [TopologicalSpace G₁] {J₁ : ModelWithCorners ℝ F₁ G₁}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {X' : Type*} [TopologicalSpace X'] [ChartedSpace H' X']
  {Y₁ : Type*} [TopologicalSpace Y₁] [ChartedSpace G₁ Y₁]
  {X₁ : Type*} [TopologicalSpace X₁] [ChartedSpace H₁ X₁]
  {X₁' : Type*} [TopologicalSpace X₁'] [ChartedSpace H₁' X₁']
  {e : Y → X} {π : X' → X} {jp jm : Y → X'}

omit [TopologicalSpace X] [ChartedSpace H X] in
/-- Diffeomorphisms carry immersed embeddings to immersed embeddings. -/
theorem comp_diffeomorph_of_isEmbedding {j : Y → X'}
    (h : ContMDiff J I' ∞ j ∧ IsEmbedding j ∧ ∀ y, Injective (mfderiv J I' j y))
    (Ψ : X' ≃ₘ⟮I', I₁'⟯ X₁') (σ : Y₁ ≃ₘ⟮J₁, J⟯ Y) :
    ContMDiff J₁ I₁' ∞ (Ψ ∘ j ∘ σ) ∧ IsEmbedding (Ψ ∘ j ∘ σ) ∧
      ∀ y, Injective (mfderiv J₁ I₁' (Ψ ∘ j ∘ σ) y) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨Ψ.contMDiff.comp (h.1.comp σ.contMDiff),
    Ψ.toHomeomorph.isEmbedding.comp (h.2.1.comp σ.toHomeomorph.isEmbedding), fun y => ?_⟩
  rw [mfderiv_comp y (Ψ.mdifferentiable hn _) ((h.1.comp σ.contMDiff).mdifferentiable hn y),
    mfderiv_comp y (h.1.mdifferentiable hn _) (σ.mdifferentiable hn y)]
  exact ((Ψ.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv hn).injective.comp
    ((h.2.2 _).comp ((σ.isLocalDiffeomorph y).mfderivToContinuousLinearEquiv hn).injective)

/-- Diffeomorphisms carry cuts to cuts. -/
theorem IsCutAlong.diffeomorph (h : IsCutAlong I I' J e π jp jm)
    (hd : finrank ℝ F₁ + 1 = finrank ℝ E₁) (Φ : X ≃ₘ⟮I, I₁⟯ X₁) (Ψ : X' ≃ₘ⟮I', I₁'⟯ X₁')
    (σ : Y₁ ≃ₘ⟮J₁, J⟯ Y) :
    IsCutAlong I₁ I₁' J₁ (Φ ∘ e ∘ σ) (Φ ∘ π ∘ Ψ.symm) (Ψ ∘ jp ∘ σ) (Ψ ∘ jm ∘ σ) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hΦ : Injective Φ := Φ.injective
  have hΨ : Bijective Ψ := Ψ.bijective
  have hσ : Surjective σ := σ.surjective
  obtain ⟨-, ⟨he, hee, hei, hint⟩, hp, hm, hdis, ⟨hπ, hπp, hπs, hπb⟩, ⟨hpp, hpm, hpe, hinj⟩,
    hbd⟩ := h
  obtain ⟨he', hee', hei'⟩ := comp_diffeomorph_of_isEmbedding ⟨he, hee, hei⟩ Φ σ
  have hre : range (Φ ∘ e ∘ σ) = Φ '' range e := by rw [range_comp, hσ.range_comp]
  have hpre : ∀ s, (Φ ∘ π ∘ Ψ.symm) ⁻¹' (Φ '' s) = Ψ '' (π ⁻¹' s) := fun s => by
    rw [preimage_comp, preimage_image_eq _ hΦ, preimage_comp]
    exact (Ψ.toEquiv.image_eq_preimage_symm _).symm
  refine ⟨hd, ⟨he', hee', hei', ?_⟩, comp_diffeomorph_of_isEmbedding hp Ψ σ,
    comp_diffeomorph_of_isEmbedding hm Ψ σ, ?_, ⟨Φ.contMDiff.comp (hπ.comp Ψ.symm.contMDiff),
    Φ.toHomeomorph.isProperMap.comp (hπp.comp Ψ.symm.toHomeomorph.isProperMap),
    Φ.surjective.comp (hπs.comp Ψ.symm.surjective), fun x => ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hre]
    rintro _ ⟨x, hx, rfl⟩
    exact (Φ.preimage_interior hn).ge (hint hx)
  · rw [range_comp, range_comp Ψ, hσ.range_comp, hσ.range_comp]
    exact (disjoint_image_iff hΨ.1).2 hdis
  · rw [mfderiv_comp x (Φ.mdifferentiable hn _)
        ((hπ.comp Ψ.symm.contMDiff).mdifferentiable hn x),
      mfderiv_comp x (hπ.mdifferentiable hn _) (Ψ.symm.mdifferentiable hn x)]
    exact ((Φ.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv hn).bijective.comp
      ((hπb _).comp ((Ψ.symm.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv hn).bijective)
  · exact funext fun y => congrArg Φ ((congrArg π (Ψ.symm_apply_apply _)).trans (congrFun hpp _))
  · exact funext fun y => congrArg Φ ((congrArg π (Ψ.symm_apply_apply _)).trans (congrFun hpm _))
  · rw [hre, hpre, hpe, image_union, range_comp, range_comp Ψ, hσ.range_comp, hσ.range_comp]
  · rw [hre, hpre, ← image_compl_eq hΨ]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    refine congrArg Ψ (hinj hx hy (hΦ ?_))
    simpa using hxy
  · rw [← Φ.image_boundary hn, hpre, ← Ψ.image_boundary hn, hbd, image_union, image_union,
      range_comp Ψ, range_comp Ψ, hσ.range_comp, hσ.range_comp]

end Manifold
