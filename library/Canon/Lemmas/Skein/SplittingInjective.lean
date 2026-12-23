/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SplittingPuncture
import Canon.Lemmas.Skein.SplittingTouched
import Canon.Lemmas.Skein.SplittingTriangulated
import Canon.Lemmas.Surface.IdealTriangulation.PuncturedBordered

/-!
# The splitting homomorphism is injective

Let `pr : S₀ → S` glue two boundary edges `a` and `b` of a punctured bordered surface `S₀`, and
let `θ` be the splitting homomorphism from the stated skein algebra of `S` to that of `S₀`.
Then `θ` is injective, over every commutative ring.  The proof reduces the surface to one with
an ideal triangulation, where `θ` is a factor of the triangular decomposition:

* the connected components of `S₀` which meet neither `a` nor `b` only contribute a tensor
  factor on which `θ` is the identity (`Skein.IsSplittingHom.injective_of_forall_touched`), so
  it is enough to prove, for a surface all of whose components meet `a ∪ b`, that `θ ⊗ L` is
  injective for every module `L`;
* the stated skein modules of `S₀` and `S` are retracts of those of `S₀ ∖ Q` and
  `S ∖ pr '' Q`, for a set `Q` of two interior points behind the two edges, compatibly with the
  splitting homomorphisms (`Skein.IsSplittingHom.exists_finite_retract`);
* `S₀ ∖ Q` has a smooth ideal triangulation
  (`Surface.IsPuncturedBordered.exists_idealTriangulation_isSmooth_compl`);
* for a triangulated surface, `θ ⊗ L` is injective
  (`Skein.IsSplittingHom.injective_rTensor_of_isSmooth`).

## Main statements

* `LinearMap.injective_rTensor_of_retract`: injectivity with coefficients passes to a retract.
* `Skein.IsSplittingHom.injective`: the splitting homomorphism is injective.
-/

open scoped Manifold ContDiff TensorProduct
open TopologicalSpace

universe u v

/-- Injectivity with coefficients passes to a retract: if `ι ∘ s = id` and `θ' ∘ s = s₀ ∘ θ`,
then `θ ⊗ L` is injective as soon as `θ' ⊗ L` is. -/
theorem LinearMap.injective_rTensor_of_retract {R : Type*} [CommRing R] {M M' N N' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module R N'] {θ : M →ₗ[R] N} {θ' : M' →ₗ[R] N'} {s : M →ₗ[R] M'}
    {s₀ : N →ₗ[R] N'} {ι : M' →ₗ[R] M} (h1 : ι ∘ₗ s = LinearMap.id) (h2 : θ' ∘ₗ s = s₀ ∘ₗ θ)
    (L : Type*) [AddCommGroup L] [Module R L] (h : Function.Injective (θ'.rTensor L)) :
    Function.Injective (θ.rTensor L) := by
  have hs : Function.Injective (s.rTensor L) := by
    refine Function.LeftInverse.injective (g := ι.rTensor L) fun y => ?_
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, h1, LinearMap.rTensor_id,
      LinearMap.id_apply]
  have h3 : θ'.rTensor L ∘ₗ s.rTensor L = s₀.rTensor L ∘ₗ θ.rTensor L := by
    rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, h2]
  intro y y' hyy'
  refine hs (h ?_)
  have e := LinearMap.congr_fun h3 y
  have e' := LinearMap.congr_fun h3 y'
  simp only [LinearMap.comp_apply] at e e'
  rw [e, e', hyy']

namespace Skein

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {R : Type v} [CommRing R] {r : Rˣ} {a b : Set S₀}
  {pr : S₀ → S}

/-- **The splitting homomorphism is injective** (Lê, *Triangular decomposition of skein
algebras*, Theorem 3.1 (b)): for the gluing `pr : S₀ → S` of two boundary edges of a punctured
bordered surface `S₀`, the splitting homomorphism from the stated skein algebra of `S` to that
of `S₀` is injective. -/
theorem IsSplittingHom.injective (hS₀ : Surface.IsPuncturedBordered o₀)
    {θ : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r} (hθ : IsSplittingHom a b pr θ) :
    Function.Injective θ := by
  refine IsSplittingHom.injective_of_forall_touched
    (fun X₀ X _ _ _ _ _ _ oX₀ oX a' b' pr' θ' hX₀ hθ' hcomp L _ _ => ?_) hS₀ hθ
  have hg := hθ'.1
  have := hg.t2Space_source
  have := hg.t2Space
  -- two interior punctures behind the two edges
  obtain ⟨Q, hQ, hQint, hQ1, hpunct⟩ :=
    IsSplittingHom.exists_finite_retract (R := R) (r := r) hX₀ hg
  let V₀ : Opens X₀ := ⟨Qᶜ, hQ.isClosed.isOpen_compl⟩
  let V : Opens X := ⟨(pr' '' Q)ᶜ, (hQ.image pr').isClosed.isOpen_compl⟩
  have hmaps : ∀ x : V₀, pr' x ∈ V := by
    rintro ⟨x, hx⟩ ⟨q, hq, hqx⟩
    have hqint : q ∉ (𝓡∂ 2).boundary X₀ := by
      have := hQint hq
      rw [← ModelWithCorners.compl_interior]
      exact fun h => h this
    rcases hg.eq_or_mem_of_eq hqx with rfl | ⟨hqa, -⟩ | ⟨hqb, -⟩
    · exact hx hq
    · exact hqint (hg.subset_boundary_left hqa)
    · exact hqint (hg.symm.subset_boundary_left hqb)
  obtain ⟨hglue, hret⟩ := hpunct V₀ V (fun x => ⟨pr' x, hmaps x⟩) rfl rfl (fun _ => rfl)
  obtain ⟨θV, hθV, -⟩ := hglue.existsUnique_isSplittingHom (R := R) (r := r)
  obtain ⟨s, s₀, ι, h1, h2⟩ := hret θV θ' hθV hθ'
  -- the punctured surface has an ideal triangulation
  have hbd : ∀ x : X₀, (connectedComponent x ∩ (𝓡∂ 2).boundary X₀).Nonempty := by
    intro x
    obtain ⟨y, hy, hyab⟩ := hcomp x
    refine ⟨y, hy, ?_⟩
    rcases hyab with hya | hyb
    · exact hg.subset_boundary_left hya
    · exact hg.symm.subset_boundary_left hyb
  have hQ1' : ∀ x : X₀, (Q ∩ connectedComponent x).Nonempty := by
    intro x
    obtain ⟨y, hy, hyab⟩ := hcomp x
    rw [connectedComponent_eq hy]
    exact hQ1 y hyab
  obtain ⟨F, E, lam, hlam⟩ :=
    hX₀.exists_idealTriangulation_isSmooth_compl hbd hQ hQint hQ1' V₀ rfl
  exact LinearMap.injective_rTensor_of_retract h1 h2 L
    (IsSplittingHom.injective_rTensor_of_isSmooth hlam hθV L)

end Skein
