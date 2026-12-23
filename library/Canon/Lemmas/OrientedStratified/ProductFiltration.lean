/-
Filtered spaces that are locally products.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Operations
import Canon.Lemmas.Topology.ProductIsotopy

/-!
# Filtrations that are locally products

A filtered space is a product at a point if near it the difference of steps that contains the point
is a factor of the space and the filtration comes from the other factor.  This is kept by open
embeddings and by products with a line.

## Main definition and results

* `OrientedStratified.IsProductFiltrationAt F x`
* `OrientedStratified.IsProductFiltrationAt.map`, `OrientedStratified.IsProductFiltrationAt.prod`
-/

open Set Topology Filter DecompositionSpace

namespace OrientedStratified

variable {X Y : Type*} {F : ℕ → Set X} {G : ℕ → Set Y}

theorem mem_stratumOf_congr {f : X → Y} {x : X} (h : ∀ j, f x ∈ G j ↔ x ∈ F j) (j : ℕ) :
    f x ∈ stratumOf G j ↔ x ∈ stratumOf F j := by
  simp only [stratumOf, mem_ofPred_eq, h]

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- About `x` the filtered space is the product of the difference that contains `x` with a space in
which `x` is the only point of this difference. -/
def IsProductFiltrationAt (F : ℕ → Set X) (x : X) : Prop :=
  ∀ j, x ∈ stratumOf F j →
    (∀ᶠ y in 𝓝 x, ∀ i < j, y ∉ F i) ∧ IsProductAlong (stratumOf F j) F x

/-- Open embeddings that respect the filtrations carry products along. -/
theorem IsProductFiltrationAt.map {x : X} (h : IsProductFiltrationAt F x) {f : X → Y}
    (hf : IsOpenEmbedding f) (hFG : ∀ j y, f y ∈ G j ↔ y ∈ F j) :
    IsProductFiltrationAt G (f x) := fun j hx => by
  have hs : ∀ j y, f y ∈ stratumOf G j ↔ y ∈ stratumOf F j := fun j y =>
    mem_stratumOf_congr (fun j => hFG j y) j
  obtain ⟨h1, E, Z, _, _, c, z₀, hc, ⟨p, hp⟩, hM, hD⟩ := h j ((hs j x).1 hx)
  refine ⟨?_, E, Z, _, _, f ∘ c, z₀, hf.comp hc, ⟨p, congrArg f hp⟩,
    fun u z => (hs _ _).trans (hM u z), fun i u v z => (hFG _ _).trans ((hD i u v z).trans
      (hFG _ _).symm)⟩
  rw [← hf.map_nhds_eq, eventually_map]
  exact h1.mono fun y hy i hi => (hFG i y).not.2 (hy i hi)

/-- A point that is alone in the lowest step. -/
theorem isProductFiltrationAt_of_eq_singleton {X : Type} [TopologicalSpace X] {F : ℕ → Set X}
    {x : X} (hx : F 0 = {x}) : IsProductFiltrationAt F x := fun j hj => by
  have h0 : x ∈ F 0 := by rw [hx]; rfl
  obtain rfl : j = 0 := by
    by_contra h
    exact hj.2 0 (Nat.pos_of_ne_zero h) h0
  refine ⟨Eventually.of_forall fun y i hi => absurd hi (Nat.not_lt_zero i), Unit, X, inferInstance,
    inferInstance, Prod.snd, x, (Homeomorph.uniqueProd Unit X).isOpenEmbedding, ⟨((), x), rfl⟩,
    fun _ z => ⟨fun h => ?_, fun h => h ▸ hj⟩, fun _ _ _ _ => Iff.rfl⟩
  have := h.1
  rwa [hx] at this

/-- The product with a line. -/
theorem IsProductFiltrationAt.prod {x : X} (h : IsProductFiltrationAt F x) {K : Set ℝ} (t : K) :
    IsProductFiltrationAt (Stratification.prodSkeleton F K) (x, t) := fun j hx => by
  cases j with
  | zero => exact absurd hx.1 id
  | succ j =>
    obtain ⟨h1, E, Z, _, _, c, z₀, hc, ⟨p, hp⟩, hM, hD⟩ :=
      h j (Stratification.mem_stratumOf_prodSkeleton.1 hx)
    refine ⟨?_, E × K, Z, inferInstance, inferInstance, fun q => (c (q.1.1, q.2), q.1.2), z₀, ?_,
      ⟨((p.1, t), p.2), Prod.ext hp rfl⟩,
      fun u z => Stratification.mem_stratumOf_prodSkeleton.trans (hM _ z), ?_⟩
    · filter_upwards [continuous_fst.continuousAt.eventually h1] with y hy i hi
      cases i with
      | zero => exact id
      | succ i => exact hy i (by omega)
    · exact (hc.prodMap .id).comp
        ((Homeomorph.prodAssoc _ _ _).trans (((Homeomorph.refl E).prodCongr
        (Homeomorph.prodComm K Z)).trans (Homeomorph.prodAssoc _ _ _).symm)).isOpenEmbedding
    · intro i u v z
      cases i with
      | zero => exact Iff.rfl
      | succ i => exact hD i _ _ z

end OrientedStratified
