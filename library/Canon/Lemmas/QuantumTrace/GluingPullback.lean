import Canon.Lemmas.QuantumTrace.TorusMap

/-!
# Balanced weights under a gluing of two triangulated surfaces

A balanced weight on the edges of a triangulation glued from two pieces pulls back to a balanced
weight on each piece, and the edge form of the glued triangulation, restricted to the balanced
weights, is the sum of the restricted edge forms of the two pieces at the pulled back weights.
These are the maps of lattices behind the embedding of the balanced Chekhov–Fock algebra of the
glued triangulation in the tensor product of those of the pieces.

## Main definitions and results

* `Surface.IdealTriangulation.Gluing.balancedPullback₁`,
  `Surface.IdealTriangulation.Gluing.balancedPullback₂`: the pull-backs of balanced weights to
  the two pieces, as homomorphisms of groups.
* `Surface.IdealTriangulation.Gluing.restrict_edgeForm_eq`: the restricted edge forms add up.
* `Surface.IdealTriangulation.Gluing.balancedPullback_injective`: a balanced weight is
  determined by its two pull-backs.
-/

namespace Surface.IdealTriangulation

universe u v w

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S]
  {F₁ F₂ F : Type v} {E₁ E₂ E : Type w}
  {T₁ : IdealTriangulation S₁ F₁ E₁} {T₂ : IdealTriangulation S₂ F₂ E₂}
  {T : IdealTriangulation S F E}

/-- The pull-back of balanced weights to the first piece of a gluing, as a homomorphism of the
groups of balanced weights: `k ↦ k ∘ G.edgeMap₁`. -/
def Gluing.balancedPullback₁ (G : Gluing T₁ T₂ T) :
    balancedExponents T.side →+ balancedExponents T₁.side where
  toFun k := ⟨(k : E → ℤ) ∘ G.edgeMap₁, G.comp_edgeMap₁_mem k.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The pull-back of balanced weights to the second piece of a gluing, as a homomorphism of the
groups of balanced weights: `k ↦ k ∘ G.edgeMap₂`. -/
def Gluing.balancedPullback₂ (G : Gluing T₁ T₂ T) :
    balancedExponents T.side →+ balancedExponents T₂.side where
  toFun k := ⟨(k : E → ℤ) ∘ G.edgeMap₂, G.comp_edgeMap₂_mem k.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The edge form of a triangulation glued from two pieces, restricted to the balanced weights,
is the sum of the restricted edge forms of the two pieces at the pulled back weights. -/
theorem Gluing.restrict_edgeForm_eq [Fintype F₁] [Fintype F₂] [Fintype F] (G : Gluing T₁ T₂ T)
    (a b : balancedExponents T.side) :
    (((edgeForm T₁.side).compl₂ (balancedExponents T₁.side).subtype).comp
        (balancedExponents T₁.side).subtype) (G.balancedPullback₁ a) (G.balancedPullback₁ b) +
      (((edgeForm T₂.side).compl₂ (balancedExponents T₂.side).subtype).comp
        (balancedExponents T₂.side).subtype) (G.balancedPullback₂ a) (G.balancedPullback₂ b) =
      (((edgeForm T.side).compl₂ (balancedExponents T.side).subtype).comp
        (balancedExponents T.side).subtype) a b :=
  (G.edgeForm_eq (a : E → ℤ) (b : E → ℤ)).symm

/-- A balanced weight on a triangulation glued from two pieces is determined by its pull-backs
to the two pieces. -/
theorem Gluing.balancedPullback_injective (G : Gluing T₁ T₂ T) :
    Function.Injective fun k : balancedExponents T.side =>
      (G.balancedPullback₁ k, G.balancedPullback₂ k) := by
  intro a b h
  apply Subtype.ext
  funext e
  rcases G.exists_edgeMap e with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact congrFun (congrArg Subtype.val (congrArg Prod.fst h)) x
  · exact congrFun (congrArg Subtype.val (congrArg Prod.snd h)) y

end Surface.IdealTriangulation
