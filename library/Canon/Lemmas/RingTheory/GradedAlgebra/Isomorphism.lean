/-
Isomorphisms of graded rings as isomorphisms of rings.
-/
import Canon.RingTheory.GradedAlgebra.Isomorphism

/-!
# Isomorphisms of graded rings

A homomorphism of graded rings is an isomorphism of graded rings exactly when it is an isomorphism
of rings under which an element has degree `i` if its image has.  Between two gradings the second
condition is automatic.

## Main results

* `GradedRingHom.isIsomorphism_iff_exists_ringEquiv`: isomorphisms that keep the degrees.
* `GradedRingHom.isIsomorphism_iff_bijective`: homomorphisms between gradings.
-/

namespace GradedRingHom

variable {ι A B σ τ : Type*} [Semiring A] [Semiring B] [SetLike σ A] [SetLike τ B]

/-- **Isomorphisms of graded rings** are the isomorphisms of rings that keep the degrees. -/
theorem isIsomorphism_iff_exists_ringEquiv {𝒜 : ι → σ} {ℬ : ι → τ} (f : GradedRingHom 𝒜 ℬ) :
    f.IsIsomorphism ↔ ∃ e : A ≃+* B, (∀ a, e a = f a) ∧ ∀ i a, e a ∈ ℬ i ↔ a ∈ 𝒜 i := by
  refine ⟨fun ⟨g, hg, hf⟩ => ?_, fun ⟨e, he, h⟩ => ?_⟩
  · refine ⟨.ofRingHom f.toRingHom g.toRingHom (RingHom.ext hf) (RingHom.ext hg), fun _ => rfl,
      fun i a => ⟨fun ha => ?_, f.map_mem⟩⟩
    exact hg a ▸ g.map_mem ha
  · refine ⟨⟨e.symm.toRingHom, fun {i b} hb => (h i _).1 ?_⟩, fun a => ?_, fun b => ?_⟩
    · exact (e.apply_symm_apply b).symm ▸ hb
    · exact (congrArg e.symm (he a).symm).trans (e.symm_apply_apply a)
    · exact (he _).symm.trans (e.apply_symm_apply b)

/-- **Between gradings a bijective homomorphism is an isomorphism of graded rings.** -/
theorem isIsomorphism_iff_bijective [AddSubmonoidClass σ A] [AddSubmonoidClass τ B] [DecidableEq ι]
    [AddMonoid ι] {𝒜 : ι → σ} {ℬ : ι → τ} [GradedRing 𝒜] [GradedRing ℬ] (f : GradedRingHom 𝒜 ℬ) :
    f.IsIsomorphism ↔ Function.Bijective f := by
  refine ⟨fun ⟨g, hg, hf⟩ => ⟨Function.LeftInverse.injective hg,
    Function.RightInverse.surjective hf⟩, fun h => f.isIsomorphism_iff_exists_ringEquiv.2
      ⟨.ofBijective f h, fun _ => rfl, fun i a => ⟨fun ha => ?_, f.map_mem⟩⟩⟩
  have key : f (DirectSum.decompose 𝒜 a i) = f a := by
    rw [f.map_directSumDecompose]
    exact DirectSum.decompose_of_mem_same ℬ ha
  exact h.1 key ▸ SetLike.coe_mem (DirectSum.decompose 𝒜 a i)

end GradedRingHom
