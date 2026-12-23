/-
Simplicial chains of two complexes whose vertices correspond by an isomorphism of orders.
-/
import Canon.AlgebraicTopology.SimplicialComplex.ChainComplex

/-!
# Simplicial chains under an isomorphism of ordered vertex sets

Let `A` and `B` be abstract simplicial complexes on totally ordered vertex sets `V` and `W`, and
let `e : V ≃o W` be an isomorphism of orders which carries the simplices of `A` exactly to the
simplices of `B`.  Then `e` induces a bijection between the `q`-simplices of `A` and of `B`, and
the induced maps on simplicial chains commute with the differentials of
`AbstractSimplicialComplex.simplicialChainComplex`.

## Main results

* `AbstractSimplicialComplex.Simplex.orderIsoEquiv`: the bijection between the `q`-simplices.
* `AbstractSimplicialComplex.d_hom_succ`: the differential out of degree `q + 1` is the boundary
  map.
* `AbstractSimplicialComplex.d_mapDomain_orderIsoEquiv`: the maps induced on chains commute with
  the differentials.
-/

universe u v w

open Finset

namespace AbstractSimplicialComplex

variable {V : Type u} {W : Type w} [LinearOrder V] [LinearOrder W]
  {A : AbstractSimplicialComplex V} {B : AbstractSimplicialComplex W} (e : V ≃o W)
  (h : ∀ s : Finset V, s ∈ A ↔ s.map e.toEquiv.toEmbedding ∈ B)

include h in
/-- The image of a simplex of `B` under the inverse isomorphism is a simplex of `A`. -/
theorem map_symm_mem_of_mem {t : Finset W} (ht : t ∈ B) :
    t.map e.symm.toEquiv.toEmbedding ∈ A := by
  rw [h, map_map]
  have hid : e.symm.toEquiv.toEmbedding.trans e.toEquiv.toEmbedding = Function.Embedding.refl W :=
    Function.Embedding.ext fun x => e.apply_symm_apply x
  rwa [hid, map_refl]

/-- The bijection between the `q`-simplices of two complexes induced by an isomorphism of the
ordered vertex sets which carries the simplices of one exactly to the simplices of the other:
a simplex goes to the image of its set of vertices. -/
def Simplex.orderIsoEquiv (q : ℕ) : A.Simplex q ≃ B.Simplex q where
  toFun s := ⟨s.vertices.map e.toEquiv.toEmbedding, (h _).1 s.mem, by rw [card_map, s.card_eq]⟩
  invFun t := ⟨t.vertices.map e.symm.toEquiv.toEmbedding, map_symm_mem_of_mem e h t.mem,
    by rw [card_map, t.card_eq]⟩
  left_inv s := Simplex.ext (by
    change (s.vertices.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = s.vertices
    rw [map_map]
    have hid : e.toEquiv.toEmbedding.trans e.symm.toEquiv.toEmbedding =
        Function.Embedding.refl V := Function.Embedding.ext fun x => e.symm_apply_apply x
    rw [hid, map_refl])
  right_inv t := Simplex.ext (by
    change (t.vertices.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding = t.vertices
    rw [map_map]
    have hid : e.symm.toEquiv.toEmbedding.trans e.toEquiv.toEmbedding =
        Function.Embedding.refl W := Function.Embedding.ext fun x => e.apply_symm_apply x
    rw [hid, map_refl])

/-- The vertices of the image of a simplex are the images of its vertices. -/
theorem Simplex.vertices_orderIsoEquiv {q : ℕ} (s : A.Simplex q) :
    (Simplex.orderIsoEquiv e h q s).vertices = s.vertices.map e.toEquiv.toEmbedding :=
  rfl

/-- The increasing list of the vertices of the image of a simplex is the image of the
increasing list of its vertices. -/
theorem Simplex.vertex_orderIsoEquiv {q : ℕ} (s : A.Simplex q) (m : Fin (q + 1)) :
    (Simplex.orderIsoEquiv e h q s).vertex m = e (s.vertex m) :=
  orderEmbOfFin_eq_of_strictMono _ (f := fun m => e (s.vertex m))
    (fun x => mem_map_of_mem _ (s.vertex_mem x))
    (e.strictMono.comp (s.vertices.orderEmbOfFin s.card_eq).strictMono) m

/-- The bijection between simplices commutes with the deletion of the `m`-th vertex. -/
theorem Simplex.deleteVertex_orderIsoEquiv {q : ℕ} (s : A.Simplex (q + 1)) (m : Fin (q + 2)) :
    (Simplex.orderIsoEquiv e h (q + 1) s).deleteVertex m =
      Simplex.orderIsoEquiv e h q (s.deleteVertex m) := by
  refine Simplex.ext ?_
  change (s.vertices.map e.toEquiv.toEmbedding).erase
      ((Simplex.orderIsoEquiv e h (q + 1) s).vertex m) =
    (s.vertices.erase (s.vertex m)).map e.toEquiv.toEmbedding
  rw [Simplex.vertex_orderIsoEquiv, map_erase]
  rfl

variable (R : Type v) [Ring R]

/-- The differential from `(q + 1)`-chains to `q`-chains of the simplicial chain complex is the
boundary map. -/
theorem d_hom_succ (A : AbstractSimplicialComplex V) (q : ℕ) :
    ((A.simplicialChainComplex R).d (q + 1) q).hom = simplicialBoundaryMap A R q := by
  have h : (A.simplicialChainComplex R).d (q + 1) q =
      ModuleCat.ofHom (simplicialBoundaryMap A R q) :=
    ChainComplex.of_d (fun q => ModuleCat.of R (A.Simplex q →₀ R))
      (fun q => ModuleCat.ofHom (simplicialBoundaryMap A R q)) q
  exact congrArg ModuleCat.Hom.hom h

/-- The maps induced on chains by an isomorphism of ordered vertex sets commute with the
boundary maps. -/
theorem simplicialBoundaryMap_mapDomain_orderIsoEquiv (q : ℕ) (c : A.Simplex (q + 1) →₀ R) :
    simplicialBoundaryMap B R q (Finsupp.mapDomain (Simplex.orderIsoEquiv e h (q + 1)) c) =
      Finsupp.mapDomain (Simplex.orderIsoEquiv e h q) (simplicialBoundaryMap A R q c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [Finsupp.mapDomain_zero, map_zero]
  | add c₁ c₂ h₁ h₂ => simp only [Finsupp.mapDomain_add, map_add, h₁, h₂]
  | single s r =>
    have hA : simplicialBoundaryMap A R q (Finsupp.single s r) =
        r • ∑ m : Fin (q + 2), ((-1) ^ (m : ℕ) : ℤ) • Finsupp.single (s.deleteVertex m) (1 : R) :=
      Finsupp.linearCombination_single R r s
    have hB : simplicialBoundaryMap B R q
        (Finsupp.single (Simplex.orderIsoEquiv e h (q + 1) s) r) =
        r • ∑ m : Fin (q + 2), ((-1) ^ (m : ℕ) : ℤ) •
          Finsupp.single ((Simplex.orderIsoEquiv e h (q + 1) s).deleteVertex m) (1 : R) :=
      Finsupp.linearCombination_single R r _
    rw [Finsupp.mapDomain_single, hA, hB, Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_single, Simplex.deleteVertex_orderIsoEquiv]

/-- The maps induced on chains by an isomorphism of ordered vertex sets commute with the
differentials of the simplicial chain complexes. -/
theorem d_mapDomain_orderIsoEquiv (n j : ℕ) (c : A.Simplex n →₀ R) :
    ((B.simplicialChainComplex R).d n j).hom (Finsupp.mapDomain (Simplex.orderIsoEquiv e h n) c) =
      Finsupp.mapDomain (Simplex.orderIsoEquiv e h j)
        (((A.simplicialChainComplex R).d n j).hom c) := by
  by_cases hnj : n = j + 1
  · subst hnj
    rw [d_hom_succ, d_hom_succ]
    exact simplicialBoundaryMap_mapDomain_orderIsoEquiv e h R j c
  · have hA : (A.simplicialChainComplex R).d n j = 0 :=
      (A.simplicialChainComplex R).shape n j fun hr => hnj hr.symm
    have hB : (B.simplicialChainComplex R).d n j = 0 :=
      (B.simplicialChainComplex R).shape n j fun hr => hnj hr.symm
    rw [hA, hB]
    exact (Finsupp.mapDomain_zero).symm

end AbstractSimplicialComplex
