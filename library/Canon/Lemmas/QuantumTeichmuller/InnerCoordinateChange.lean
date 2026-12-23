import Canon.Lemmas.QuantumTeichmuller.InnerEdges
import Canon.Lemmas.QuantumTeichmuller.CoordinateChange

/-!
# The coordinate changes on the inner edges

For the ideal triangulations of a Farey set with edges indexed by a finite type, this file
computes the coordinate changes on the inner edges of a diagonal exchange and of a re-indexing
on the generators, and extends the coordinate changes on the inner edges of the diagonal
exchanges and of the re-indexings to the family of coordinate changes between the skew fields of
fractions of the Chekhov–Fock algebras on the inner edges of any two triangulations.

## Main results

* `FareySet.IdealTriangulation.innerFlipHom_single_self`,
  `FareySet.IdealTriangulation.innerFlipHom_single_of_nonneg`,
  `FareySet.IdealTriangulation.innerFlipHom_single_of_neg`: the images of the generators under the
  coordinate change on the inner edges of a diagonal exchange.
* `FareySet.IdealTriangulation.innerReindexHom_single`: the images of the generators under the
  coordinate change on the inner edges of a re-indexing.
* `FareySet.IdealTriangulation.algFlipRelations_innerFractionField`: the coordinate changes on
  the inner edges satisfy the relations of the extension theorem.
* `FareySet.IdealTriangulation.existsUnique_innerCoordinateChange`: the family of coordinate
  changes on the inner edges, and its uniqueness.
-/

namespace FareySet

namespace IdealTriangulation

open Skein Skein.QuantumTorus

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} [IsFareyAction G C] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ) {T T' : IdealTriangulation G p cusp ι} {i : ι}

omit [IsFareyAction G C] in
/-- The embedding of the skew field of fractions on the inner edges sends the monomial of the
basis weight of an inner edge to the monomial of the basis weight of that edge. -/
theorem innerHom_single (T : IdealTriangulation G p cusp ι) (i : ι) (hi : T.IsInnerEdge i) :
    innerHom q T (toFractionField q T.edgeFormInner (e q T.edgeFormInner
      (Pi.single (⟨i, hi⟩ : {i : ι // T.IsInnerEdge i}) 1))) =
      toFractionField q T.edgeForm (e q T.edgeForm (Pi.single i 1)) := by
  rw [innerHom_toFractionField_e, innerExtend_single]

/-- The coordinate change on the inner edges of a diagonal exchange in the edge `i` sends the
generator of the new edge `i` to the inverse of the generator of the old one. -/
theorem innerFlipHom_single_self (hf : T.IsFlip T' i) (hi : T.IsInnerEdge i)
    (hi' : T'.IsInnerEdge i) :
    innerFlipHom (R := R) q hf (toFractionField q T'.edgeFormInner (e q T'.edgeFormInner
      (Pi.single (⟨i, hi'⟩ : {i : ι // T'.IsInnerEdge i}) 1))) =
      (toFractionField q T.edgeFormInner (e q T.edgeFormInner
        (Pi.single (⟨i, hi⟩ : {i : ι // T.IsInnerEdge i}) 1)))⁻¹ := by
  apply innerHom_injective q T
  rw [innerHom_innerFlipHom, innerHom_single, map_inv₀, innerHom_single, flipHom_single_self]

/-- The coordinate change on the inner edges of a diagonal exchange in the edge `i` on the
generator of another inner edge `h` with `σ h i ≥ 0` and no corner from `i` to `h`: the generator
is multiplied on the left by `(1 + q Y i) (1 + q ^ 3 Y i) ⋯ (1 + q ^ (2 s - 1) Y i)`,
`s = σ h i`. -/
theorem innerFlipHom_single_of_nonneg (hf : T.IsFlip T' i) {h : ι} (hh : h ≠ i)
    (hi : T.IsInnerEdge i) (hh₁ : T.IsInnerEdge h) (hh₂ : T'.IsInnerEdge h)
    (hc : T.cornerCount i h = 0) (hs : 0 ≤ T.adjacency h i) :
    innerFlipHom (R := R) q hf (toFractionField q T'.edgeFormInner (e q T'.edgeFormInner
      (Pi.single (⟨h, hh₂⟩ : {i : ι // T'.IsInnerEdge i}) 1))) =
      ((List.range (T.adjacency h i).toNat).map fun k : ℕ =>
        1 + (q : R) ^ (2 * k + 1) • toFractionField q T.edgeFormInner (e q T.edgeFormInner
          (Pi.single (⟨i, hi⟩ : {i : ι // T.IsInnerEdge i}) 1))).prod *
        toFractionField q T.edgeFormInner (e q T.edgeFormInner
          (Pi.single (⟨h, hh₁⟩ : {i : ι // T.IsInnerEdge i}) 1)) := by
  apply innerHom_injective q T
  rw [innerHom_innerFlipHom, innerHom_single, map_mul, innerHom_single, map_list_prod,
    List.map_map, flipHom_single_of_nonneg q hf hh hc hs]
  congr 3
  funext k
  rw [Function.comp_apply, map_add, map_one, map_smul, innerHom_single]

/-- The coordinate change on the inner edges of a diagonal exchange in the edge `i` on the
generator of another inner edge `h` with `σ h i = - a i h`: the generator is multiplied on the
left by the inverse of `(1 + q (Y i)⁻¹) (1 + q ^ 3 (Y i)⁻¹) ⋯ (1 + q ^ (2 n - 1) (Y i)⁻¹)`,
`n = a i h`. -/
theorem innerFlipHom_single_of_neg (hf : T.IsFlip T' i) {h : ι} (hh : h ≠ i)
    (hi : T.IsInnerEdge i) (hh₁ : T.IsInnerEdge h) (hh₂ : T'.IsInnerEdge h)
    (hc : T.adjacency h i = -(T.cornerCount i h : ℤ)) :
    innerFlipHom (R := R) q hf (toFractionField q T'.edgeFormInner (e q T'.edgeFormInner
      (Pi.single (⟨h, hh₂⟩ : {i : ι // T'.IsInnerEdge i}) 1))) =
      (((List.range (T.cornerCount i h)).map fun k : ℕ =>
        1 + (q : R) ^ (2 * k + 1) • (toFractionField q T.edgeFormInner (e q T.edgeFormInner
          (Pi.single (⟨i, hi⟩ : {i : ι // T.IsInnerEdge i}) 1)))⁻¹).prod)⁻¹ *
        toFractionField q T.edgeFormInner (e q T.edgeFormInner
          (Pi.single (⟨h, hh₁⟩ : {i : ι // T.IsInnerEdge i}) 1)) := by
  apply innerHom_injective q T
  rw [innerHom_innerFlipHom, innerHom_single, map_mul, innerHom_single, map_inv₀, map_list_prod,
    List.map_map, flipHom_single_of_neg q hf hh hc]
  congr 4
  funext k
  rw [Function.comp_apply, map_add, map_one, map_smul, map_inv₀, innerHom_single]

omit [IsFareyAction G C] in
/-- The coordinate change on the inner edges of a re-indexing by the permutation `α` sends the
generator of the edge `i` of the re-indexed triangulation to the generator of the edge `α i` of
the triangulation. -/
theorem innerReindexHom_single (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (i : ι)
    (hi : T.IsInnerEdge (α i)) (hi' : (T.reindex α).IsInnerEdge i) :
    innerReindexHom (R := R) q T α (toFractionField q (T.reindex α).edgeFormInner
      (e q (T.reindex α).edgeFormInner
        (Pi.single (⟨i, hi'⟩ : {i : ι // (T.reindex α).IsInnerEdge i}) 1))) =
      toFractionField q T.edgeFormInner (e q T.edgeFormInner
        (Pi.single (⟨α i, hi⟩ : {i : ι // T.IsInnerEdge i}) 1)) := by
  apply innerHom_injective q T
  rw [innerHom_innerReindexHom, innerHom_single, innerHom_single,
    isMonomial_reindexHom q T α, reindexMap_single]

/-- The coordinate change on the inner edges of a re-indexing, for a triangulation `T'` equal to
the re-indexing of `T` by the permutation `α`. -/
noncomputable def innerReindexHomOfEq (T T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
    (h : T' = T.reindex α) :
    FractionField R q T'.edgeFormInner →ₐ[R] FractionField R q T.edgeFormInner :=
  h ▸ innerReindexHom q T α

/-- The coordinate changes on the inner edges of the diagonal exchanges and of the re-indexings
satisfy the relations of the extension theorem. -/
theorem algFlipRelations_innerFractionField :
    AlgFlipRelations R (fun T : IdealTriangulation G p cusp ι => FractionField R q T.edgeFormInner)
      (fun _ _ _ h => innerFlipHom q h) (innerReindexHomOfEq q) :=
  (algFlipRelations_fractionField q).of_injective (fun T => innerHom q T)
    (fun T => innerHom_injective q T) (fun T T' i h x => innerHom_innerFlipHom q h x)
    (fun T T' α h x => by subst h; exact innerHom_innerReindexHom q T α x)

/-- The coordinate changes on the inner edges of the diagonal exchanges and of the re-indexings
extend in exactly one way to a family of isomorphisms between the skew fields of fractions on
the inner edges of any two triangulations that is compatible with composition. -/
theorem existsUnique_innerCoordinateChange :
    ∃! Θ : ∀ T T' : IdealTriangulation G p cusp ι,
        FractionField R q T'.edgeFormInner ≃ₐ[R] FractionField R q T.edgeFormInner,
      (∀ (T T' T'' : IdealTriangulation G p cusp ι) (x : FractionField R q T''.edgeFormInner),
        Θ T T' (Θ T' T'' x) = Θ T T'' x) ∧
      (∀ (T T' : IdealTriangulation G p cusp ι) (i : ι) (h : T.IsFlip T' i)
        (x : FractionField R q T'.edgeFormInner), Θ T T' x = innerFlipHom q h x) ∧
      (∀ (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
        (x : FractionField R q (T.reindex α).edgeFormInner),
        Θ T (T.reindex α) x = innerReindexHom q T α x) := by
  obtain ⟨Θ, ⟨h1, h2, h3⟩, huniq⟩ :=
    (algFlipRelations_innerFractionField (G := G) (p := p) (cusp := cusp) (ι := ι) (R := R)
      q).existsUnique_family
  refine ⟨Θ, ⟨h1, h2, fun T α x => h3 T _ α rfl x⟩, fun Θ' ⟨h1', h2', h3'⟩ =>
    huniq Θ' ⟨h1', h2', fun T T' α h x => ?_⟩⟩
  subst h
  exact h3' T α x

end IdealTriangulation

end FareySet
