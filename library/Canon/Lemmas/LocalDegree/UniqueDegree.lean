/-
A map has exactly one local degree.
-/
import Canon.Lemmas.SingularHomology.DetectionGenerator
import Canon.Lemmas.SingularHomology.RelativeFunctor

/-!
# A map has exactly one local degree

Let `E` be a real normed space of finite dimension `n` and `f` a map of an open set `W` to `E` that
takes the value `q` only at the point `x`.  The groups `H_n(W, W ∖ x)` and `H_n(E, E ∖ q)` are
infinite cyclic, and the translation that carries `x` to `q` induces an isomorphism between them.
So the map induced by `f` is exactly one integer multiple of this isomorphism.

## Main results

* `ComparisonTheorems.LocalDegree.existsUnique_eq_zsmul`: a map to an infinite cyclic group is exactly one
  multiple of a given isomorphism.
* `ComparisonTheorems.LocalDegree.existsUnique_map_eq_zsmul_map`: the local degree exists and is unique.
-/

open AlgebraicTopology Module Set

universe u v

namespace ComparisonTheorems.LocalDegree

/-- Every map between two groups is exactly one integer multiple of a given isomorphism between
them, if the groups are infinite cyclic. -/
theorem existsUnique_eq_zsmul {A B : ModuleCat.{v} ℤ} {θ : A ⟶ B} (hθ : Function.Bijective θ.hom)
    {b : B} (hb : Function.Bijective fun r : ℤ => r • b) (φ : A ⟶ B) : ∃! d : ℤ, φ = d • θ := by
  obtain ⟨a, rfl⟩ := hθ.2 b
  obtain ⟨d, hd⟩ := hb.2 (φ.hom a)
  refine ⟨d, ModuleCat.hom_ext (LinearMap.ext fun c => ?_), fun e he => hb.1 ?_⟩
  · obtain ⟨r, hr⟩ := hb.2 (θ.hom c)
    obtain rfl : r • a = c := hθ.1 (by rw [map_zsmul]; exact hr)
    rw [map_zsmul, map_zsmul, ← hd]
    rfl
  · change e • θ.hom a = d • θ.hom a
    rw [show d • θ.hom a = φ.hom a from hd, he]
    rfl

variable {E : Type u} [NormedAddCommGroup E]

/-- A translation restricts to an open embedding of an open set. -/
theorem isOpenEmbedding_of_eq_add {W : Set E} (hW : IsOpen W) {c : E} {t : C(W, E)}
    (ht : ∀ y : W, t y = y + c) : Topology.IsOpenEmbedding t := by
  rw [show (t : W → E) = Homeomorph.addRight c ∘ Subtype.val from funext ht]
  exact (Homeomorph.addRight c).isOpenEmbedding.comp hW.isOpenEmbedding_subtypeVal

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A map has exactly one local degree.**  Let `f : W → E` be continuous on an open subset `W` of
a real normed space of dimension `n`, with the value `q` at no point but `x`.  The map that `f`
induces of `H_n(W, W ∖ x)` to `H_n(E, E ∖ q)` is exactly one integer multiple of the map induced by
the translation that carries `x` to `q`. -/
theorem existsUnique_map_eq_zsmul_map {W : Set E} (hW : IsOpen W) {x : W} {q : E} {f t : C(W, E)}
    (ht : ∀ y : W, t y = y + (q - x)) (hf : MapsTo f {x}ᶜ {q}ᶜ) (htx : MapsTo t {x}ᶜ {q}ᶜ) :
    ∃! d : ℤ, relativeHomology.map ℤ f (subset_univ {x}ᶜ) (subset_univ {q}ᶜ) (mapsTo_univ _ _) hf
        (finrank ℝ E) =
      d • relativeHomology.map ℤ t (subset_univ {x}ᶜ) (subset_univ {q}ᶜ) (mapsTo_univ _ _) htx
        (finrank ℝ E) := by
  obtain rfl : t x = q := by rw [ht]; abel
  obtain ⟨μ, hμ⟩ := homologyAlong.exists_bijective_smul_singleton ℤ (t x)
  exact existsUnique_eq_zsmul (homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ t
    (isOpenEmbedding_of_eq_add hW ht) x isClosed_singleton htx (finrank ℝ E)) (b := μ)
    (by convert hμ using 2; exact (int_smul_eq_zsmul _ _ _).symm) _

end ComparisonTheorems.LocalDegree
