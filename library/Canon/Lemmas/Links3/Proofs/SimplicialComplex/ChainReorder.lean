import Canon.Lemmas.SimplicialComplex.ChainReorder
import Canon.Published3.SimplicialComplex.ChainMap
import Canon.Published3.SimplicialComplex.SimplexImage

/-!
# The maps of simplices and of chains given by a simplicial isomorphism

Some proofs in the library take a bijection `e` of the vertices of two complexes `A` and `B` with
`s ∈ A ↔ e(s) ∈ B` for all finite sets `s` of vertices. These are the simplicial isomorphisms, and
the maps of simplices and of chains that the proofs derive from `e` are the official ones.

## Main results

* `Published3.Links.ChainReorder.isSimplicialIso_iff`: the two notions of a simplicial isomorphism.
* `Published3.Links.ChainReorder.map_eq_simplexEquiv` and
  `Published3.Links.ChainReorder.orderIsoEquiv_eq_simplexEquiv`: the maps of simplices.
* `Published3.Links.ChainReorder.reorderMap_eq` and `Published3.Links.ChainReorder.reorderEquiv_eq`:
  the maps of chains in one degree.
* `Published3.Links.ChainReorder.chainIsoOfEquiv_eq`: the isomorphisms of chain complexes.
-/

open Finset

namespace Published3.Links.ChainReorder

section Simplices

variable {V W : Type*} [LinearOrder V] [LinearOrder W] {A : AbstractSimplicialComplex V}
  {B : AbstractSimplicialComplex W}

/-- A bijection of the vertices carries the simplices of `A` exactly to those of `B` when it is a
simplicial map in both directions. -/
theorem isSimplicialIso_iff (e : V ≃ W) : (∀ s : Finset V, s ∈ A ↔ s.map e.toEmbedding ∈ B) ↔
    A.IsCombinatorial B.toPreAbstractSimplicialComplex e ∧
      B.IsCombinatorial A.toPreAbstractSimplicialComplex e.symm := by
  refine ⟨fun h => ⟨fun s hs => ?_, fun t ht => ?_⟩, fun ⟨h, h'⟩ s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · exact map_eq_image e.toEmbedding s ▸ (h s).1 hs
  · exact map_eq_image e.symm.toEmbedding t ▸
      (AbstractSimplicialComplex.mem_iff_map_symm_mem e h t).1 ht
  · exact (map_eq_image e.toEmbedding s).symm ▸ h s hs
  · have := h' _ hs
    rwa [map_eq_image, image_image, Equiv.coe_toEmbedding, e.symm_comp_self, image_id] at this

/-- The image of a simplex is the official one. -/
theorem map_eq_simplexEquiv (e : V ≃ W) (h : ∀ s : Finset V, s ∈ A ↔ s.map e.toEmbedding ∈ B)
    {q : ℕ} (s : A.Simplex q) : s.map e h = simplexEquiv e ((isSimplicialIso_iff e).1 h).1
      ((isSimplicialIso_iff e).1 h).2 q s :=
  AbstractSimplicialComplex.Simplex.ext (map_eq_image e.toEmbedding s.vertices)

/-- The bijection of the simplices given by an isomorphism of the ordered vertices is the official
one. -/
theorem orderIsoEquiv_eq_simplexEquiv (e : V ≃o W)
    (h : ∀ s : Finset V, s ∈ A ↔ s.map e.toEquiv.toEmbedding ∈ B) (q : ℕ) :
    AbstractSimplicialComplex.Simplex.orderIsoEquiv e h q = simplexEquiv e.toEquiv
      ((isSimplicialIso_iff e.toEquiv).1 h).1 ((isSimplicialIso_iff e.toEquiv).1 h).2 q :=
  Equiv.ext fun s =>
    AbstractSimplicialComplex.Simplex.ext (map_eq_image e.toEquiv.toEmbedding s.vertices)

end Simplices

universe u v

variable {V W : Type u} [LinearOrder V] [LinearOrder W] {A : AbstractSimplicialComplex V}
  {B : AbstractSimplicialComplex W} (e : V ≃ W)
  (h : ∀ s : Finset V, s ∈ A ↔ s.map e.toEmbedding ∈ B) (R : Type v) [Ring R]

omit [LinearOrder W] in
/-- The images of the vertices of a simplex are the vertices of its image. -/
theorem image_comp_vertex [DecidableEq W] {q : ℕ} (s : A.Simplex q) :
    univ.image (e ∘ s.vertex) = (s.map e h).vertices :=
  image_image.symm.trans ((congrArg (image e) (image_orderEmbOfFin_univ _ s.card_eq)).trans
    (map_eq_image e.toEmbedding s.vertices).symm)

/-- The sign of a simplex is the sign of the permutation that sorts the images of its vertices. -/
theorem reorderSign_eq {q : ℕ} (s : A.Simplex q) :
    s.reorderSign e h = Equiv.Perm.sign (Tuple.sort (e ∘ s.vertex)) := by
  have h' := comp_sort_eq_vertex (e.injective.comp s.vertex.injective) (s.map e h)
    (image_comp_vertex e h s)
  have key : s.vertexPerm e h = (Tuple.sort (e ∘ s.vertex)).symm := Equiv.ext fun i =>
    (s.map e h).vertex.injective <| by
      rw [s.vertex_map_vertexPerm e h, ← h', Function.comp_apply, Equiv.apply_symm_apply]
      rfl
  rw [AbstractSimplicialComplex.Simplex.reorderSign, key, Equiv.Perm.sign_symm]

/-- The map of chains in one degree is the official one. -/
theorem reorderMap_eq (q : ℕ) : AbstractSimplicialComplex.reorderMap e h R q =
    ((simplicialChainMap R e ((isSimplicialIso_iff e).1 h).1).f q).hom := by
  refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
  change AbstractSimplicialComplex.reorderMap e h R q (Finsupp.single s 1) =
    simplicialChainMapAt R e ((isSimplicialIso_iff e).1 h).1 q (Finsupp.single s 1)
  rw [AbstractSimplicialComplex.reorderMap_single, simplicialChainMapAt,
    Finsupp.linearCombination_single, one_smul, orientedSimplex,
    dif_pos (e.injective.comp s.vertex.injective), reorderSign_eq, Finsupp.smul_single,
    zsmul_eq_mul, mul_one]
  exact congrArg (Finsupp.single · _)
    (AbstractSimplicialComplex.Simplex.ext (image_comp_vertex e h s).symm)

/-- The isomorphism of simplicial chain complexes is the official one. -/
theorem chainIsoOfEquiv_eq : AbstractSimplicialComplex.chainIsoOfEquiv e h R =
    simplicialChainIso R e ((isSimplicialIso_iff e).1 h).1 ((isSimplicialIso_iff e).1 h).2 :=
  CategoryTheory.Iso.ext <| HomologicalComplex.hom_ext _ _ fun q =>
    ModuleCat.hom_ext (reorderMap_eq e h R q)

/-- The linear equivalence of the chains in one degree is that of the official isomorphism. -/
theorem reorderEquiv_eq (q : ℕ) : AbstractSimplicialComplex.reorderEquiv e h R q =
    ((HomologicalComplex.eval _ _ q).mapIso (simplicialChainIso R e
      ((isSimplicialIso_iff e).1 h).1 ((isSimplicialIso_iff e).1 h).2)).toLinearEquiv :=
  LinearEquiv.toLinearMap_injective (reorderMap_eq e h R q)

end Published3.Links.ChainReorder
