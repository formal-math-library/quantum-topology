/-
The orientations of Euclidean space in singular homology.
-/
import Canon.Lemmas.SingularHomology.ConsistentFamily
import Canon.TopManifold.ROrientation

/-!
# Orientations of Euclidean space

## Main results

* `Published3.exists_rOrientation_euclideanSpace`: Euclidean space has an `R`-orientation whose
  values are free generators of the local homology.
* `Published3.smul_ne_self_of_injective`: a free generator differs from its other multiples.
-/

open AlgebraicTopology Set TopManifold

universe v

namespace Published3

/-- A free generator of a module differs from its multiples by the scalars other than `1`. -/
theorem smul_ne_self_of_injective {R A : Type*} [Ring R] [AddCommGroup A] [Module R A] {a : A}
    (ha : Function.Injective fun r : R => r • a) {r : R} (hr : r ≠ 1) : r • a ≠ a :=
  fun h => hr (ha (h.trans (one_smul R a).symm))

/-- Euclidean space has, for every commutative ring, an orientation whose values are free generators
of the local homology. -/
theorem exists_rOrientation_euclideanSpace (R : Type v) [CommRing R] (n : ℕ) :
    ∃ μ : ROrientation R n (EuclideanSpace ℝ (Fin n)), ∀ x,
      Function.Bijective fun r : R => r • (μ.toFun x).val := by
  obtain ⟨α, hα⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source R
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) (mem_univ 0) finrank_euclideanSpace_fin
  obtain ⟨μ, -, hμ, hb⟩ := homologyAlong.exists_isLocallyConsistent_of_singleton R
    (0 : EuclideanSpace ℝ (Fin n)) n α
  have hgen : ∀ x, Submodule.span R {μ x} = ⊤ := fun x =>
    (span_singleton_eq_top_iff_bijective_smul (hb hα x) (μ x)).2 (hb hα x)
  refine ⟨⟨fun x => ⟨μ x, hgen x⟩, fun x => ?_⟩, hb hα⟩
  obtain ⟨U, hU, hxU, z, hz⟩ := hμ x
  exact ⟨U, hU, hxU, z, fun y hy => (hz y hy).symm ▸ hgen y, hz⟩

end Published3
