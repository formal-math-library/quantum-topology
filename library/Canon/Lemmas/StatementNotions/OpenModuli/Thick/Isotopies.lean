/-
Isotopies relative to the collars respect orientations and labels.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Teichmuller

/-!
# Isotopies of surfaces with open boundaries

Diffeomorphisms of a surface with open boundaries that are isotopic to the identity relative to the
collars respect the orientation and the labels.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.isSmoothIso_of_isSimplex`
-/

open ChainFactorization Set Function Topology Manifold
open StableMappingClass.EarleEells
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

attribute [local instance] inhabitedExtendedSimplex

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ} {Y : SurfaceFamily α β 0}

theorem isOpen_collars (Y : SurfaceFamily α β 0) : IsOpen Y.collars :=
  (isOpen_iUnion fun i =>
    ((Y.isCollar_incoming i).isEmbeddingFamily.isOpenEmbedding _).isOpen_range).union
      (isOpen_iUnion fun j =>
        ((Y.isCollar_outgoing j).isEmbeddingFamily.isOpenEmbedding _).isOpen_range)

/-- Isotopies do not change the labels. -/
theorem label_eq_of_mem_isotopyGroup {K : Set Y.carrier} {φ : Equiv.Perm Y.carrier}
    (hφ : φ ∈ isotopyGroup (𝓡∂ 2) K) (x y : (𝓡∂ 2).boundary Y.carrier) (h : φ x = y) :
    Y.label y = Y.label x := by
  have : ConnectedSpace (ExtendedSimplex 1) :=
    (ExtendedSimplex.chart 1).symm.surjective.connectedSpace
      (ExtendedSimplex.chart 1).symm.continuous
  obtain ⟨F, h0, h1, -⟩ := hφ
  have hF := isEmbeddingFamily_move (n := 1) F (σ := fun t => t.1 1)
    ((contDiff_apply ℝ ℝ 1).contMDiff.comp contMDiff_simplexVal)
  let γ : ExtendedSimplex 1 → (𝓡∂ 2).boundary Y.carrier := fun t =>
    ⟨F.toFun (t.1 1, x), (hF.mem_boundary_iff t).2 x.2⟩
  have hγ : Continuous γ := Continuous.subtype_mk (F.contMDiff_toFun.continuous.comp
    (((continuous_apply 1).comp continuous_subtype_val).prodMk continuous_const)) _
  have h2 : γ (HigherBord.ExtSimplex.vertex 0) = x := Subtype.ext (by
    simpa [γ, HigherBord.ExtSimplex.vertex] using h0 x)
  have h3 : γ (HigherBord.ExtSimplex.vertex 1) = y := Subtype.ext (by
    simpa [γ, HigherBord.ExtSimplex.vertex, h] using h1 x)
  have h4 := Y.isLocallyConstant_label.apply_eq_of_isPreconnected (isPreconnected_range hγ)
    (mem_range_self (HigherBord.ExtSimplex.vertex 1))
    (mem_range_self (HigherBord.ExtSimplex.vertex 0))
  rwa [h2, h3] at h4

/-- **Isotopies relative to the collars** are smooth isomorphisms. -/
theorem isSmoothIso_of_isSimplex {φ : ExtendedSimplex n → isotopyGroup (𝓡∂ 2) Y.collars}
    (hφ : (smoothIsotopyGroup (𝓡∂ 2) Y.collars).IsSimplex φ) (J J' : Y.Structures n) :
    IsSmoothIso (family J) (family J') fun b x => (φ b).1 x := by
  have hφ' := isEmbeddingFamily_of_isSimplex hφ
  have h : IsSmoothIso (family (default : Y.Structures n)) (family (default : Y.Structures n))
      fun b x => (φ b).1 x := by
    refine ⟨⟨hφ', fun b x v => ?_, fun b => label_eq_of_mem_isotopyGroup (φ b).2⟩,
      fun b => (φ b).1.surjective, fun i b z => isotopyGroup_apply_eq (φ b).2
        (.inl (mem_iUnion.2 ⟨i, z, rfl⟩)), fun j b z => isotopyGroup_apply_eq (φ b).2
          (.inr (mem_iUnion.2 ⟨j, z, rfl⟩))⟩
    have h1 := IsRelComplexFamily.pullback Y.isOpen_collars
      (Y.isComplexFamily.comp_self default) (default : Y.Structures n).2 hφ
    obtain ⟨s, t, ht, h2⟩ := h1.oriented b x v
    have h3 := congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b).1 x) h2
    rw [mfderiv_pullbackEnd hφ', map_add, map_smul, map_smul] at h3
    exact exists_eq_smul_add_smul_of_eq (E := Plane) ht h3
  exact ((isSmoothIso_family J default).trans h).trans (isSmoothIso_family default J')

end StatementNotions.OpenModuli.SurfaceFamily

end
