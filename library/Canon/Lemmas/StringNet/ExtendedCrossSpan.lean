import Canon.StringNet.ExtendedClosedSpace

/-!
# The contractions of loops span the relations that fill the vertices in

The relations that fill the vertices of an extended surface in are stated separately at the
unmarked vertices, where they are null graphs, and at the marked points, where they are the
relation of Figure 18. This file gathers them in one set of generators.

## Main results

* `StringNet.extendedCrossRelations_eq_span`: the relations are spanned by the contractions of
  single loops joined to a strand.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

/-- Taken together the relations at the marked and unmarked vertices are the contractions of
single loops joined to a strand, for all darts. -/
theorem extendedCrossRelations_eq_span :
    extendedCrossRelations k C M o base Y = Submodule.span k
      {x | ∃ (A : C) (G : ExtendedGraph C M o base Y) (d₀ : D)
          (φ : ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀ ⟶
            ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀),
        d₀ ∈ walk M (base (M.face d₀)) ∧
        x = loopContraction o base Y A G d₀ φ} := by
  rw [extendedCrossRelations, ← Submodule.span_union]
  refine congrArg (Submodule.span k) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro (⟨A, G, d₀, φ, -, h⟩ | ⟨A, G, d₀, φ, -, h⟩) <;> exact ⟨A, G, d₀, φ, h⟩
  · rintro ⟨A, G, d₀, φ, h⟩
    by_cases hp : ∃ f, (Y f).isSome ∧ M.vert (base f) = M.vert d₀
    · exact Or.inr ⟨A, G, d₀, φ, hp, h⟩
    · exact Or.inl ⟨A, G, d₀, φ, fun f hf he => hp ⟨f, hf, he⟩, h⟩

/-- The contraction of a loop that is joined to a strand is one of the relations that fill the
vertices in. -/
theorem loopContraction_mem_extendedCrossRelations (A : C) (G : ExtendedGraph C M o base Y)
    (d₀ : D) (φ : ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀ ⟶
      ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀)
    (hd₀ : d₀ ∈ walk M (base (M.face d₀))) :
    loopContraction o base Y A G d₀ φ ∈
      extendedCrossRelations k C M o base Y := by
  rw [extendedCrossRelations_eq_span]
  exact Submodule.subset_span ⟨A, G, d₀, φ, hd₀, rfl⟩

end StringNet
