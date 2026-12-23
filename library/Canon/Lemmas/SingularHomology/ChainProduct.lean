/-
The staircase product of singular chains in low degrees.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.AlgebraicTopology.Prism
import Canon.Lemmas.SingularHomology.TupleProduct

/-!
# Products of singular chains in low degrees

A template is a chain of tuples of pairs of points of two standard simplices, for instance the
staircase product of an edge and a triangle of
`Canon/Lemmas/SingularHomology/TupleProduct.lean`.  Read through a simplex of `X` and a simplex
of `Y` it is a chain of `X × Y`, and this is bilinear in the two chains.  For the staircase
templates it has the boundary formula of a product.

## Main definitions

* `AlgebraicTopology.chainProduct Z`: the bilinear product given by the template `Z`.
* `AlgebraicTopology.vertexTriangle`, `AlgebraicTopology.edgeEdge`,
  `AlgebraicTopology.edgeTriangle`, `AlgebraicTopology.triangleEdge`,
  `AlgebraicTopology.triangleTriangle`: the products of the staircase templates.

## Main results

* `AlgebraicTopology.singularChainBoundary_edgeTriangle`,
  `AlgebraicTopology.singularChainBoundary_triangleEdge`,
  `AlgebraicTopology.singularChainBoundary_triangleTriangle`: the boundaries.
* `AlgebraicTopology.chainProduct_mem`: the product is carried by the product of the carriers.
* `AlgebraicTopology.singularChainPush_swap_triangleEdge`: exchanging the factors.
-/

open CategoryTheory Simplicial Opposite SingularSubdivision TupleComplex

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p q k : ℕ}

/-- A chain of tuples of pairs of points of two standard simplices, read through a simplex of
each space. -/
def prodReal (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋q⦌) (k : ℕ) :
    Chain (Splx p × Splx q) (k + 1) →ₗ[ℤ] singularChain (X × Y) k :=
  Finsupp.lmapDomain ℤ ℤ fun w => SingularSimplex.ofMap
    (((SingularSimplex.toMap σ).comp (affine (Prod.fst ∘ w))).prodMk
      ((SingularSimplex.toMap τ).comp (affine (Prod.snd ∘ w))))

/-- A single tuple, read through two simplices. -/
theorem prodReal_single (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋q⦌) (w : Fin (k + 1) → Splx p × Splx q) (a : ℤ) :
    prodReal σ τ k (Finsupp.single w a) = Finsupp.single (SingularSimplex.ofMap
      (((SingularSimplex.toMap σ).comp (affine (Prod.fst ∘ w))).prodMk
        ((SingularSimplex.toMap τ).comp (affine (Prod.snd ∘ w))))) a := by
  rw [prodReal, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Reading through two simplices commutes with boundaries. -/
theorem singularChainBoundary_prodReal (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋q⦌) (c : Chain (Splx p × Splx q) (k + 2)) :
    singularChainBoundary (X × Y) (k + 1) (prodReal σ τ (k + 1) c) =
      prodReal σ τ k (bdry _ (k + 1) c) := by
  suffices h : singularChainBoundary (X × Y) (k + 1) ∘ₗ prodReal σ τ (k + 1) =
      prodReal σ τ k ∘ₗ bdry _ (k + 1) from LinearMap.congr_fun h c
  refine TupleComplex.hom_ext fun w => ?_
  simp only [LinearMap.comp_apply, prodReal_single, singularChainBoundary_single_succ,
    bdry_single, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [SingularSimplex.δ_ofMap]
  congr 1
  ext z
  · exact congrArg (SingularSimplex.toMap σ) (affine_map (Prod.fst ∘ w) i.succAbove z)
  · exact congrArg (SingularSimplex.toMap τ) (affine_map (Prod.snd ∘ w) i.succAbove z)

/-- Reading the image of a template under affine maps of the simplices. -/
theorem prodReal_map_affine {p' q' : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋q⦌) (a : Fin (p' + 1) → Splx p)
    (b : Fin (q' + 1) → Splx q) (c : Chain (Splx p' × Splx q') (k + 1)) :
    prodReal σ τ k (TupleComplex.map (Prod.map (affine a) (affine b)) (k + 1) c) =
      prodReal (SingularSimplex.ofMap ((SingularSimplex.toMap σ).comp (affine a)))
        (SingularSimplex.ofMap ((SingularSimplex.toMap τ).comp (affine b))) k c := by
  suffices h : prodReal σ τ k ∘ₗ TupleComplex.map (Prod.map (affine a) (affine b)) (k + 1) =
      prodReal (SingularSimplex.ofMap ((SingularSimplex.toMap σ).comp (affine a)))
        (SingularSimplex.ofMap ((SingularSimplex.toMap τ).comp (affine b))) k from
    LinearMap.congr_fun h c
  refine TupleComplex.hom_ext fun w => ?_
  simp only [LinearMap.comp_apply, map_single, prodReal_single, SingularSimplex.toMap_ofMap]
  congr 2
  ext z
  · exact congrArg (SingularSimplex.toMap σ) (affine_affine a (Prod.fst ∘ w) z).symm
  · exact congrArg (SingularSimplex.toMap τ) (affine_affine b (Prod.snd ∘ w) z).symm

/-- The product of chains given by a template. -/
def chainProduct (Z : Chain (Splx p × Splx q) (k + 1)) :
    singularChain X p →ₗ[ℤ] singularChain Y q →ₗ[ℤ] singularChain (X × Y) k :=
  Finsupp.linearCombination ℤ fun σ => Finsupp.linearCombination ℤ fun τ => prodReal σ τ k Z

/-- The product of two simplices. -/
theorem chainProduct_single (Z : Chain (Splx p × Splx q) (k + 1))
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌) (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋q⦌)
    (m n : ℤ) :
    chainProduct Z (Finsupp.single σ m) (Finsupp.single τ n) = (m * n) • prodReal σ τ k Z := by
  simp [chainProduct, Finsupp.linearCombination_single, mul_smul]

/-- The product of a simplex and a vertex with a triangle: the template of a triangle. -/
def vertexTriangle : singularChain X 0 →ₗ[ℤ] singularChain Y 2 →ₗ[ℤ] singularChain (X × Y) 2 :=
  chainProduct (Finsupp.single (fun i => (vertices 0 0, vertices 2 i)) 1)

/-- The product of a triangle with a vertex. -/
def triangleVertex : singularChain X 2 →ₗ[ℤ] singularChain Y 0 →ₗ[ℤ] singularChain (X × Y) 2 :=
  chainProduct (Finsupp.single (fun i => (vertices 2 i, vertices 0 0)) 1)

/-- The product of two edges. -/
def edgeEdge : singularChain X 1 →ₗ[ℤ] singularChain Y 1 →ₗ[ℤ] singularChain (X × Y) 2 :=
  chainProduct (prodEdgeEdge (vertices 1) (vertices 1))

/-- The product of an edge with a triangle. -/
def edgeTriangle : singularChain X 1 →ₗ[ℤ] singularChain Y 2 →ₗ[ℤ] singularChain (X × Y) 3 :=
  chainProduct (prodEdgeTriangle (vertices 1) (vertices 2))

/-- The product of a triangle with an edge. -/
def triangleEdge : singularChain X 2 →ₗ[ℤ] singularChain Y 1 →ₗ[ℤ] singularChain (X × Y) 3 :=
  chainProduct (prodTriangleEdge (vertices 2) (vertices 1))

/-- The product of two triangles. -/
def triangleTriangle : singularChain X 2 →ₗ[ℤ] singularChain Y 2 →ₗ[ℤ] singularChain (X × Y) 4 :=
  chainProduct (prodTriangleTriangle (vertices 2) (vertices 2))

/-- Two bilinear maps of chains agree if they agree on simplices. -/
theorem chain_bilinear_ext {M : Type} [AddCommGroup M]
    {f g : singularChain X p →ₗ[ℤ] singularChain Y q →ₗ[ℤ] M}
    (h : ∀ σ τ, f (Finsupp.single σ 1) (Finsupp.single τ 1) =
      g (Finsupp.single σ 1) (Finsupp.single τ 1)) : f = g := by
  refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
  refine Finsupp.lhom_ext' fun τ => LinearMap.ext_ring ?_
  exact h σ τ

/-- An affine face of a simplex. -/
theorem ofMap_comp_affine_succAbove (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p + 1⦌)
    (i : Fin (p + 2)) :
    SingularSimplex.ofMap ((SingularSimplex.toMap σ).comp (affine (vertices (p + 1) ∘ i.succAbove)))
      = (TopCat.toSSet.obj (TopCat.of X)).δ i σ := by
  rw [← face_eq_affine]
  conv_rhs => rw [← SingularSimplex.ofMap_toMap σ, SingularSimplex.δ_ofMap]
  rfl

/-- The whole simplex as an affine image of itself. -/
theorem ofMap_comp_affine_vertices (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌) :
    SingularSimplex.ofMap ((SingularSimplex.toMap σ).comp (affine (vertices p))) = σ :=
  SingularSimplex.ext_toMap fun z => by
    rw [SingularSimplex.toMap_ofMap]
    exact congrArg (SingularSimplex.toMap σ) (affine_vertices z)

/-- The staircase of two edges is natural in its vertices. -/
theorem prodEdgeEdge_eq_map (v : Fin 2 → Splx p) (u : Fin 2 → Splx q) :
    prodEdgeEdge v u = TupleComplex.map (Prod.map (affine v) (affine u)) 3
      (prodEdgeEdge (vertices 1) (vertices 1)) := by
  simp only [prodEdgeEdge, map_sub, map_single]
  congr 2 <;> funext j <;> fin_cases j <;> simp [vertices, affine_vertex]

/-- The staircase of an edge and a triangle is natural in its vertices. -/
theorem prodEdgeTriangle_eq_map (v : Fin 2 → Splx p) (u : Fin 3 → Splx q) :
    prodEdgeTriangle v u = TupleComplex.map (Prod.map (affine v) (affine u)) 4
      (prodEdgeTriangle (vertices 1) (vertices 2)) := by
  simp only [prodEdgeTriangle, map_add, map_sub, map_single]
  congr 3 <;> funext j <;> fin_cases j <;> simp [vertices, affine_vertex]

/-- The staircase of a triangle and an edge is natural in its vertices. -/
theorem prodTriangleEdge_eq_map (v : Fin 3 → Splx p) (u : Fin 2 → Splx q) :
    prodTriangleEdge v u = TupleComplex.map (Prod.map (affine v) (affine u)) 4
      (prodTriangleEdge (vertices 2) (vertices 1)) := by
  simp only [prodTriangleEdge, map_add, map_sub, map_single]
  congr 3 <;> funext j <;> fin_cases j <;> simp [vertices, affine_vertex]

/-- A vertex times a triangle is natural in the vertices. -/
theorem single_vertexTriangle_eq_map (a : Splx p) (w : Fin 3 → Splx q) :
    (Finsupp.single ![(a, w 0), (a, w 1), (a, w 2)] 1 : Chain (Splx p × Splx q) 3) =
      TupleComplex.map (Prod.map (affine fun _ : Fin 1 => a) (affine w)) 3
        (Finsupp.single (fun j => (vertices 0 0, vertices 2 j)) 1) := by
  rw [map_single]
  congr 1
  funext j
  fin_cases j <;> simp [vertices, affine_vertex]

/-- A triangle times a vertex is natural in the vertices. -/
theorem single_triangleVertex_eq_map (v : Fin 3 → Splx p) (b : Splx q) :
    (Finsupp.single ![(v 0, b), (v 1, b), (v 2, b)] 1 : Chain (Splx p × Splx q) 3) =
      TupleComplex.map (Prod.map (affine v) (affine fun _ : Fin 1 => b)) 3
        (Finsupp.single (fun j => (vertices 2 j, vertices 0 0)) 1) := by
  rw [map_single]
  congr 1
  funext j
  fin_cases j <;> simp [vertices, affine_vertex]

/-- The vertices of an edge are its faces. -/
theorem vertices_one_succAbove :
    (fun _ : Fin 1 => vertices 1 1) = vertices 1 ∘ (0 : Fin 2).succAbove ∧
      (fun _ : Fin 1 => vertices 1 0) = vertices 1 ∘ (1 : Fin 2).succAbove := by
  constructor <;> funext j <;> fin_cases j <;> rfl

/-- The edges of a triangle are its faces. -/
theorem vertices_two_succAbove :
    ![vertices 2 1, vertices 2 2] = vertices 2 ∘ (0 : Fin 3).succAbove ∧
      ![vertices 2 0, vertices 2 2] = vertices 2 ∘ (1 : Fin 3).succAbove ∧
      ![vertices 2 0, vertices 2 1] = vertices 2 ∘ (2 : Fin 3).succAbove := by
  refine ⟨?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> rfl

/-- The boundary of a simplex of dimension one or two, in the sum over its faces. -/
theorem singularChainBoundary_single_one_two (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋2⦌) :
    singularChainBoundary X 1 (Finsupp.single σ 1) = ∑ i : Fin 2, ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) 1 ∧
      singularChainBoundary Y 2 (Finsupp.single τ 1) = ∑ i : Fin 3, ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.single ((TopCat.toSSet.obj (TopCat.of Y)).δ i τ) 1 :=
  ⟨singularChainBoundary_single_succ 0 σ 1, singularChainBoundary_single_succ 1 τ 1⟩

/-- The boundary of a product of an edge and a triangle. -/
theorem singularChainBoundary_edgeTriangle (α : singularChain X 1) (c : singularChain Y 2) :
    singularChainBoundary (X × Y) 3 (edgeTriangle α c) =
      vertexTriangle (singularChainBoundary X 1 α) c -
        edgeEdge α (singularChainBoundary Y 2 c) := by
  suffices h : LinearMap.compr₂ edgeTriangle (singularChainBoundary (X × Y) 3) =
      vertexTriangle.comp (singularChainBoundary X 1) -
        LinearMap.compl₂ edgeEdge (singularChainBoundary Y 2) from
    LinearMap.congr_fun (LinearMap.congr_fun h α) c
  refine chain_bilinear_ext fun σ τ => ?_
  obtain ⟨hσ, hτ⟩ := singularChainBoundary_single_one_two σ τ
  have hb : singularChainBoundary (X × Y) 3
      (prodReal σ τ 3 (prodEdgeTriangle (vertices 1) (vertices 2))) =
        prodReal σ τ 2 (bdry _ 3 (prodEdgeTriangle (vertices 1) (vertices 2))) :=
    singularChainBoundary_prodReal σ τ _
  simp only [LinearMap.compr₂_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.compl₂_apply, edgeTriangle, vertexTriangle, edgeEdge]
  rw [chainProduct_single, map_smul, hb, bdry_prodEdgeTriangle, hσ, hτ,
    single_vertexTriangle_eq_map (vertices 1 1), single_vertexTriangle_eq_map (vertices 1 0),
    prodEdgeEdge_eq_map _ ![_, _], prodEdgeEdge_eq_map _ ![_, _], prodEdgeEdge_eq_map _ ![_, _]]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, chainProduct_single, prodReal_map_affine]
  rw [vertices_one_succAbove.1, vertices_one_succAbove.2, vertices_two_succAbove.1,
    vertices_two_succAbove.2.1, vertices_two_succAbove.2.2]
  simp only [ofMap_comp_affine_succAbove, ofMap_comp_affine_vertices]
  simp
  abel

/-- The boundary of a product of a triangle and an edge. -/
theorem singularChainBoundary_triangleEdge (γ : singularChain X 2) (β : singularChain Y 1) :
    singularChainBoundary (X × Y) 3 (triangleEdge γ β) =
      edgeEdge (singularChainBoundary X 2 γ) β +
        triangleVertex γ (singularChainBoundary Y 1 β) := by
  suffices h : LinearMap.compr₂ triangleEdge (singularChainBoundary (X × Y) 3) =
      edgeEdge.comp (singularChainBoundary X 2) +
        LinearMap.compl₂ triangleVertex (singularChainBoundary Y 1) from
    LinearMap.congr_fun (LinearMap.congr_fun h γ) β
  refine chain_bilinear_ext fun τ σ => ?_
  obtain ⟨hσ, hτ⟩ := singularChainBoundary_single_one_two σ τ
  have hb : singularChainBoundary (X × Y) 3
      (prodReal τ σ 3 (prodTriangleEdge (vertices 2) (vertices 1))) =
        prodReal τ σ 2 (bdry _ 3 (prodTriangleEdge (vertices 2) (vertices 1))) :=
    singularChainBoundary_prodReal τ σ _
  simp only [LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.compl₂_apply, triangleEdge, triangleVertex, edgeEdge]
  rw [chainProduct_single, map_smul, hb, bdry_prodTriangleEdge, hσ, hτ,
    single_triangleVertex_eq_map _ (vertices 1 1), single_triangleVertex_eq_map _ (vertices 1 0),
    prodEdgeEdge_eq_map ![_, _], prodEdgeEdge_eq_map ![_, _], prodEdgeEdge_eq_map ![_, _]]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, chainProduct_single, prodReal_map_affine]
  rw [vertices_one_succAbove.1, vertices_one_succAbove.2, vertices_two_succAbove.1,
    vertices_two_succAbove.2.1, vertices_two_succAbove.2.2]
  simp only [ofMap_comp_affine_succAbove, ofMap_comp_affine_vertices]
  simp
  abel

/-- The boundary of a product of two triangles. -/
theorem singularChainBoundary_triangleTriangle (γ : singularChain X 2) (c : singularChain Y 2) :
    singularChainBoundary (X × Y) 4 (triangleTriangle γ c) =
      edgeTriangle (singularChainBoundary X 2 γ) c +
        triangleEdge γ (singularChainBoundary Y 2 c) := by
  suffices h : LinearMap.compr₂ triangleTriangle (singularChainBoundary (X × Y) 4) =
      edgeTriangle.comp (singularChainBoundary X 2) +
        LinearMap.compl₂ triangleEdge (singularChainBoundary Y 2) from
    LinearMap.congr_fun (LinearMap.congr_fun h γ) c
  refine chain_bilinear_ext fun τ τ' => ?_
  have hτ : singularChainBoundary X 2 (Finsupp.single τ 1) = ∑ i : Fin 3, ((-1 : ℤ) ^ (i : ℕ)) •
      Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).δ i τ) 1 :=
    singularChainBoundary_single_succ 1 τ 1
  have hτ' : singularChainBoundary Y 2 (Finsupp.single τ' 1) = ∑ i : Fin 3, ((-1 : ℤ) ^ (i : ℕ)) •
      Finsupp.single ((TopCat.toSSet.obj (TopCat.of Y)).δ i τ') 1 :=
    singularChainBoundary_single_succ 1 τ' 1
  have hb : singularChainBoundary (X × Y) 4
      (prodReal τ τ' 4 (prodTriangleTriangle (vertices 2) (vertices 2))) =
        prodReal τ τ' 3 (bdry _ 4 (prodTriangleTriangle (vertices 2) (vertices 2))) :=
    singularChainBoundary_prodReal τ τ' _
  simp only [LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.compl₂_apply, triangleTriangle, triangleEdge, edgeTriangle]
  rw [chainProduct_single, map_smul, hb, bdry_prodTriangleTriangle, hτ, hτ',
    prodEdgeTriangle_eq_map ![_, _], prodEdgeTriangle_eq_map ![_, _],
    prodEdgeTriangle_eq_map ![_, _], prodTriangleEdge_eq_map _ ![_, _],
    prodTriangleEdge_eq_map _ ![_, _], prodTriangleEdge_eq_map _ ![_, _]]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, chainProduct_single, prodReal_map_affine]
  rw [vertices_two_succAbove.1, vertices_two_succAbove.2.1, vertices_two_succAbove.2.2]
  simp only [ofMap_comp_affine_succAbove, ofMap_comp_affine_vertices]
  simp
  abel

/-- A product of chains is carried by the set into which it maps the products of the carriers. -/
theorem chainProduct_mem (Z : Chain (Splx p × Splx q) (k + 1)) {α : singularChain X p}
    {c : singularChain Y q} {S : Set (X × Y)}
    (h : ∀ σ ∈ α.support, ∀ τ ∈ c.support, ∀ x y,
      (SingularSimplex.toMap σ x, SingularSimplex.toMap τ y) ∈ S) :
    chainProduct Z α c ∈ singularChainsIn (X × Y) S k := by
  rw [← α.sum_single, Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  rw [← c.sum_single, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun τ hτ => ?_
  rw [chainProduct_single]
  refine Submodule.smul_mem _ _ ?_
  rw [← Z.sum_single, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun w _ => ?_
  rw [prodReal_single]
  refine single_mem_singularChainsIn_of_forall_mem _ (fun z => ?_) _
  rw [SingularSimplex.toMap_ofMap]
  exact h σ hσ τ hτ _ _

/-- A product of chains is natural. -/
theorem singularChainPush_chainProduct {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
    (f : C(X, X')) (g : C(Y, Y')) (Z : Chain (Splx p × Splx q) (k + 1)) (α : singularChain X p)
    (c : singularChain Y q) :
    singularChainPush k (f.prodMap g) (chainProduct Z α c) =
      chainProduct Z (singularChainPush p f α) (singularChainPush q g c) := by
  suffices h : LinearMap.compr₂ (chainProduct Z) (singularChainPush k (f.prodMap g)) =
      ((chainProduct Z).comp (singularChainPush p f)).compl₂ (singularChainPush q g) from
    LinearMap.congr_fun (LinearMap.congr_fun h α) c
  refine chain_bilinear_ext fun σ τ => ?_
  simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
    singularChainPush_single, chainProduct_single, map_smul]
  congr 1
  rw [← Z.sum_single, Finsupp.sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [prodReal_single, singularChainPush_single]
  rfl

/-- Exchanging the factors of a product of a triangle and an edge gives that of the edge and the
triangle. -/
theorem singularChainPush_swap_triangleEdge (γ : singularChain X 2) (β : singularChain Y 1) :
    singularChainPush 3 ⟨Prod.swap, continuous_swap⟩ (triangleEdge γ β) = edgeTriangle β γ := by
  suffices h : LinearMap.compr₂ triangleEdge
      (singularChainPush 3 (⟨Prod.swap, continuous_swap⟩ : C(X × Y, Y × X))) =
        edgeTriangle.flip from LinearMap.congr_fun (LinearMap.congr_fun h γ) β
  refine chain_bilinear_ext fun τ σ => ?_
  simp only [LinearMap.compr₂_apply, LinearMap.flip_apply, triangleEdge, edgeTriangle,
    chainProduct_single, map_smul, prodTriangleEdge, prodEdgeTriangle, map_add, map_sub,
    prodReal_single, singularChainPush_single]
  congr 1
  have e : ∀ w : Fin 4 → Splx 2 × Splx 1,
      singularSimplexMap 3 (⟨Prod.swap, continuous_swap⟩ : C(X × Y, Y × X))
        (SingularSimplex.ofMap (((SingularSimplex.toMap τ).comp (affine (Prod.fst ∘ w))).prodMk
          ((SingularSimplex.toMap σ).comp (affine (Prod.snd ∘ w))))) =
        SingularSimplex.ofMap
          (((SingularSimplex.toMap σ).comp (affine (Prod.fst ∘ Prod.swap ∘ w))).prodMk
            ((SingularSimplex.toMap τ).comp (affine (Prod.snd ∘ Prod.swap ∘ w)))) := fun w => rfl
  have e' : ∀ a b c d : Splx 2 × Splx 1,
      Prod.swap ∘ ![a, b, c, d] = ![a.swap, b.swap, c.swap, d.swap] := fun a b c d => by
    funext j; fin_cases j <;> rfl
  simp only [e, e', Prod.swap_prod_mk]
  abel

end AlgebraicTopology
