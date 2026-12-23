/-
The operator of a combinatorial cobordism for the opposite square roots of the dimensions.
-/
import Canon.Lemmas.TuraevViro.CobordismBoundary
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.IsOperator

/-!
# The sign of the square roots

The operator of a combinatorial cobordism is written with square roots of the dimensions of the
simple objects, one for every edge on the boundary.  The opposite square roots give a sign for every
one of these edges.

## Main results

* `TuraevViro.CombinatorialCobordism.IsOperator.neg`: the operator for the opposite square roots.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat StringNet

namespace TuraevViro.CombinatorialCobordism

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {W : CombinatorialCobordism N₁ N₂}
  {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C]

omit [IsSpherical C] [IsFusion k C] in
/-- The weights of a labelling for the opposite square roots of the dimensions: one sign for every
edge on the boundary. -/
theorem finprod_edgeWeight_neg (W : CombinatorialCobordism N₁ N₂) (r : SimpleClass C → k)
    (l : W.manifold.toCellGluing.MEdge → SimpleClass C) :
    ∏ᶠ e, W.manifold.edgeWeight k (-r) l e =
      (-1) ^ (Nat.card E₁ + Nat.card E₂) * ∏ᶠ e, W.manifold.edgeWeight k r l e := by
  classical
  have : Finite E₁ := Finite.of_surjective _ N₁.edge_surjective
  have : Finite E₂ := Finite.of_surjective _ N₂.edge_surjective
  have : Fintype W.manifold.toCellGluing.MEdge := Fintype.ofFinite _
  have hc : Nat.card E₁ + Nat.card E₂ =
      (Finset.univ.filter W.manifold.toCellGluing.IsBoundaryEdge).card := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.ofBijective _ W.bijective_edge)]
    exact Nat.subtype_card _ (by simp)
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, hc, ← Finset.prod_const,
    Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  unfold CombinatorialThreeManifold.edgeWeight
  split_ifs
  · exact (neg_one_mul _).symm
  · exact (one_mul _).symm

variable [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C]
  {r r' : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i}}
  {Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out}}
  {o₁ : Orientation N₁} {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}}
  {o₂ : Orientation N₂} {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}}
  {f : surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] surfaceStateSpace k C N₂ o₂ b₂}

/-- **The opposite square roots of the dimensions** give the same operator when the two surfaces
have an even number of edges together. -/
theorem IsOperator.neg (hr : r'.1 = -r.1) (hE : Even (Nat.card E₁ + Nat.card E₂))
    (hf : W.IsOperator k r Dg f) : W.IsOperator k r' Dg f := by
  obtain ⟨o, b, h, rfl⟩ := hf
  refine ⟨o, b, h, congrArg (Dg.1⁻¹ ^ W.manifold.twiceVertexNumber • ·) (finsum_congr fun l =>
    congrArg (· • labelOperator h k l) ?_)⟩
  rw [hr, finprod_edgeWeight_neg, hE.neg_one_pow, one_mul]

end TuraevViro.CombinatorialCobordism
