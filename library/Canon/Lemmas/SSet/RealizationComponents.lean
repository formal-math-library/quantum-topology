import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.SSet.RealizationVertex
import Canon.Lemmas.Topology.LoopSpaceComponents
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

/-!
# Connected components of a simplicial set and path components of its realization

The geometric realization `|X|` of a simplicial set `X` is covered by the characteristic maps of
the simplices of `X`, continuous maps from the topological simplices (`SSet.toTopSimplexMap`,
`SSet.exists_toTopSimplexMap_eq`). As the topological simplices are path connected, every point
of `|X|` is joined by a path to the point at a vertex of `X`, and the end points of an edge are
joined by a path. Conversely the adjunction with the singular simplicial set gives a continuous
map from `|X|` to the discrete space of the connected components of `X`
(`SSet.toTopToπ₀`). Hence:

* `SSet.π₀ToZerothHomotopy_bijective`: the connected components of `X` are the path components
  of `|X|`;
* `SSet.bijective_zerothHomotopyMap_toTop_map_iff`: a map `f` of simplicial sets is a bijection
  on connected components exactly when `|f|` is a bijection on path components;
* `SSet.contractibleSpace_toTop_stdSimplex`: the realization of `Δ[n]` is contractible.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace SSet

variable {X Y : SSet.{u}}

/-- The characteristic map of a simplex `x` of `X`: the continuous map from the topological
simplex to the geometric realization `|X|` that the unit of the adjunction with the singular
simplicial set assigns to `x`. -/
noncomputable def toTopSimplexMap {n : SimplexCategory} (x : X.obj (op n)) :
    C(_root_.stdSimplex ℝ (Fin (n.len + 1)), |X|) :=
  TopCat.toSSetObjEquiv _ _ ((sSetTopAdj.unit.app X).app (op n) x)

/-- The characteristic map of a face or degeneracy of `x` is the characteristic map of `x`
composed with the affine map of topological simplices. -/
theorem toTopSimplexMap_map {n m : SimplexCategory} (f : n ⟶ m) (x : X.obj (op m))
    (z : _root_.stdSimplex ℝ (Fin (n.len + 1))) :
    toTopSimplexMap (X.map f.op x) z = toTopSimplexMap x (_root_.stdSimplex.map f z) := by
  have h := ConcreteCategory.congr_hom ((sSetTopAdj.unit.app X).naturality f.op) x
  unfold toTopSimplexMap
  rw [← TopCat.toSSetObjEquiv_naturality_apply]
  exact congr_arg (fun s => TopCat.toSSetObjEquiv _ _ s z) h

/-- The realization of a map of simplicial sets takes characteristic maps to characteristic
maps. -/
theorem toTop_map_toTopSimplexMap (g : X ⟶ Y) {n : SimplexCategory} (x : X.obj (op n))
    (z : _root_.stdSimplex ℝ (Fin (n.len + 1))) :
    toTop.map g (toTopSimplexMap x z) = toTopSimplexMap (g.app _ x) z := by
  have h := ConcreteCategory.congr_hom (congr_app (sSetTopAdj.unit.naturality g) (op n)) x
  unfold toTopSimplexMap
  exact (congr_arg (fun s => TopCat.toSSetObjEquiv _ _ s z) h).symm

/-- Two continuous maps out of a realization that agree on every characteristic map are
equal. -/
theorem toTop_hom_ext {T : TopCat.{u}} {a b : |X| ⟶ T}
    (h : ∀ (n : SimplexCategory) (x : X.obj (op n)) (z : _root_.stdSimplex ℝ (Fin (n.len + 1))),
      a (toTopSimplexMap x z) = b (toTopSimplexMap x z)) : a = b := by
  apply (sSetTopAdj.homEquiv X T).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  ext ⟨n⟩ x
  apply (TopCat.toSSetObjEquiv T (op n)).injective
  ext z
  exact h n x z

/-- Every point of the realization lies on a characteristic map: otherwise the indicator of the
point and a constant map, into a two-point space with the indiscrete topology, would be two
continuous maps that agree on all characteristic maps. -/
theorem exists_toTopSimplexMap_eq (p : |X|) :
    ∃ (n : SimplexCategory) (x : X.obj (op n)) (z : _root_.stdSimplex ℝ (Fin (n.len + 1))),
      toTopSimplexMap x z = p := by
  classical
  by_contra hp
  let : TopologicalSpace (Option PUnit.{u + 1}) := ⊤
  let a : |X| ⟶ TopCat.of (Option PUnit.{u + 1}) :=
    TopCat.ofHom ⟨fun q => if q = p then none else some ⟨⟩, continuous_top⟩
  let b : |X| ⟶ TopCat.of (Option PUnit.{u + 1}) :=
    TopCat.ofHom ⟨fun _ => some ⟨⟩, continuous_top⟩
  have hab : a = b := toTop_hom_ext fun n x z => by
    change (if toTopSimplexMap x z = p then none else some PUnit.unit) = some PUnit.unit
    rw [if_neg fun h => hp ⟨n, x, z, h⟩]
  have h := ConcreteCategory.congr_hom hab p
  change (if p = p then none else some PUnit.unit) = some PUnit.unit at h
  simp at h

/-- Any two points on one characteristic map are joined by a path in the realization. -/
theorem joined_toTopSimplexMap {n : SimplexCategory} (x : X.obj (op n))
    (z z' : _root_.stdSimplex ℝ (Fin (n.len + 1))) :
    Joined (toTopSimplexMap x z) (toTopSimplexMap x z') := by
  have hc : IsPathConnected (_root_.stdSimplex ℝ (Fin (n.len + 1))) :=
    (convex_stdSimplex ℝ _).isPathConnected ⟨_, z.2⟩
  have : PathConnectedSpace (_root_.stdSimplex ℝ (Fin (n.len + 1))) :=
    isPathConnected_iff_pathConnectedSpace.1 hc
  exact ⟨(PathConnectedSpace.somePath z z').map (toTopSimplexMap x).continuous⟩

/-- The characteristic map of a simplex is the realization of the map `Δ[n] ⟶ X` it
corresponds to, on the realization of `Δ[n]` identified with the topological simplex. -/
theorem toTopSimplexMap_apply {n : SimplexCategory} (x : X.obj (op n))
    (z : _root_.stdSimplex ℝ (Fin (n.len + 1))) :
    toTopSimplexMap x z =
      toTop.map (yonedaEquiv.symm x) (toTopSimplex.inv.app n (ULift.up z)) := by
  have h := sSetTopAdj_unit_app_app_down X (op n) x
  exact ConcreteCategory.congr_hom h (ULift.up z)

/-- The point of the realization at a vertex is the value of the characteristic map of the
vertex. -/
theorem toTopVertex_eq (x : X _⦋0⦌) : X.toTopVertex x = toTopSimplexMap x default := by
  rw [toTopSimplexMap_apply]
  exact congr_arg (fun t => toTop.map (yonedaEquiv.symm x) (toTopSimplex.inv.app ⦋0⦌ t))
    (Subsingleton.elim _ _)

/-- The point of the realization at a vertex of a simplex lies on the characteristic map of the
simplex. -/
theorem toTopVertex_vertex {n : SimplexCategory} (x : X.obj (op n)) (i : Fin (n.len + 1)) :
    X.toTopVertex (HigherCat.vertex x i) =
      toTopSimplexMap x (_root_.stdSimplex.map (⦋0⦌.const n i) default) :=
  (toTopVertex_eq _).trans (toTopSimplexMap_map _ x default)

/-- Every point of the realization is joined by a path to the point at a vertex. -/
theorem exists_joined_toTopVertex (p : |X|) : ∃ x : X _⦋0⦌, Joined (X.toTopVertex x) p := by
  obtain ⟨n, x, z, rfl⟩ := exists_toTopSimplexMap_eq p
  exact ⟨HigherCat.vertex x 0, toTopVertex_vertex x 0 ▸ joined_toTopSimplexMap _ _ _⟩

/-- The points of the realization at the two end points of an edge are joined by a path. -/
theorem joined_toTopVertex_δ (s : X _⦋1⦌) :
    Joined (X.toTopVertex (X.δ 1 s)) (X.toTopVertex (X.δ 0 s)) := by
  have h₁ : X.δ 1 s = HigherCat.vertex s 0 := by
    change X.map (SimplexCategory.δ 1).op _ = X.map _ _
    rw [SimplexCategory.eq_const_of_zero (SimplexCategory.δ 1)]
    rfl
  have h₀ : X.δ 0 s = HigherCat.vertex s 1 := by
    change X.map (SimplexCategory.δ 0).op _ = X.map _ _
    rw [SimplexCategory.eq_const_of_zero (SimplexCategory.δ 0)]
    rfl
  rw [h₁, h₀, toTopVertex_vertex, toTopVertex_vertex]
  exact joined_toTopSimplexMap _ _ _

variable (X) in
/-- The map from `X` to the singular simplicial set of the discrete space of its connected
components: it is constant on every simplex, at the component of the simplex. -/
noncomputable def toSingπ₀ : X ⟶ TopCat.toSSet.obj (TopCat.discrete.obj (π₀ X)) :=
  HigherCat.discreteHomEquiv.symm id ≫ (TopCat.toSSetIsoConst (TopCat.discrete.obj (π₀ X))).inv

variable (X) in
/-- The continuous map from the realization of `X` to the discrete space of the connected
components of `X`, adjoint to `toSingπ₀`. -/
noncomputable def toTopToπ₀ : |X| ⟶ TopCat.discrete.obj (π₀ X) :=
  (sSetTopAdj.homEquiv X _).symm (toSingπ₀ X)

/-- The map to the space of connected components is constant on every characteristic map, at
the component of the vertices of the simplex. -/
theorem toTopToπ₀_toTopSimplexMap {n : SimplexCategory} (x : X.obj (op n))
    (z : _root_.stdSimplex ℝ (Fin (n.len + 1))) :
    toTopToπ₀ X (toTopSimplexMap x z) = π₀.mk (HigherCat.vertex x 0) := by
  have h : sSetTopAdj.unit.app X ≫ TopCat.toSSet.map (toTopToπ₀ X) = toSingπ₀ X :=
    (Adjunction.homEquiv_unit sSetTopAdj X _ (toTopToπ₀ X)).symm.trans
      (Equiv.apply_symm_apply _ _)
  have h' := ConcreteCategory.congr_hom (congr_app h (op n)) x
  exact congr_arg (fun s => TopCat.toSSetObjEquiv _ _ s z) h'

/-- The map to the space of connected components takes the point at a vertex to the component
of the vertex. -/
theorem toTopToπ₀_toTopVertex (x : X _⦋0⦌) : toTopToπ₀ X (X.toTopVertex x) = π₀.mk x := by
  rw [toTopVertex_eq, toTopToπ₀_toTopSimplexMap]
  congr 1
  change X.map _ x = x
  rw [SimplexCategory.const_eq_id]
  simp

/-- Two vertices of a simplicial set lie in the same connected component exactly when the
points of the realization at them are joined by a path. -/
theorem joined_toTopVertex_iff (x y : X _⦋0⦌) :
    Joined (X.toTopVertex x) (X.toTopVertex y) ↔ π₀.mk x = π₀.mk y := by
  constructor
  · rintro ⟨p⟩
    have hc : Continuous (fun t => toTopToπ₀ X (p t)) :=
      (toTopToπ₀ X).hom.continuous.comp p.continuous
    have h := PreconnectedSpace.constant (Y := TopCat.discrete.obj (π₀ X)) inferInstance hc
      (x := 0) (y := 1)
    rw [p.source, p.target, toTopToπ₀_toTopVertex, toTopToπ₀_toTopVertex] at h
    exact h
  · intro h
    rw [π₀.mk_eq_mk_iff] at h
    induction h with
    | rel a b e =>
      obtain ⟨e⟩ := e
      have h := joined_toTopVertex_δ e.edge
      rwa [e.src_eq, e.tgt_eq] at h
    | refl a => exact Joined.refl _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable (X) in
/-- The map from the connected components of a simplicial set to the path components of its
realization: the component of a vertex goes to the path component of the point at it. -/
noncomputable def π₀ToZerothHomotopy : π₀ X → ZerothHomotopy |X| :=
  π₀.lift (fun x => ZerothHomotopy.mk (X.toTopVertex x)) fun x₀ x₁ e =>
    Quotient.sound ((joined_toTopVertex_iff x₀ x₁).2 (π₀.sound e))

@[simp]
theorem π₀ToZerothHomotopy_mk (x : X _⦋0⦌) :
    π₀ToZerothHomotopy X (π₀.mk x) = ZerothHomotopy.mk (X.toTopVertex x) := rfl

variable (X) in
/-- The connected components of a simplicial set are the path components of its geometric
realization. -/
theorem π₀ToZerothHomotopy_bijective : Function.Bijective (π₀ToZerothHomotopy X) := by
  constructor
  · intro c c' h
    induction c with | mk x => ?_
    induction c' with | mk y => ?_
    exact (joined_toTopVertex_iff x y).1 (Quotient.exact h)
  · intro c
    induction c with | mk p => ?_
    obtain ⟨x, hx⟩ := exists_joined_toTopVertex p
    exact ⟨π₀.mk x, Quotient.sound hx⟩

/-- The bijections between connected components and path components of the realization are
natural in the simplicial set. -/
theorem zerothHomotopyMap_π₀ToZerothHomotopy (g : X ⟶ Y) (c : π₀ X) :
    (toTop.map g).hom.zerothHomotopyMap (π₀ToZerothHomotopy X c) =
      π₀ToZerothHomotopy Y (mapπ₀ g c) := by
  induction c with | mk x => ?_
  exact congr_arg ZerothHomotopy.mk (toTop_map_toTopVertex g x)

/-- The realization of a map of simplicial sets is a bijection on path components exactly when
the map is a bijection on connected components. -/
theorem bijective_zerothHomotopyMap_toTop_map_iff (g : X ⟶ Y) :
    Function.Bijective (toTop.map g).hom.zerothHomotopyMap ↔ Function.Bijective (mapπ₀ g) := by
  have h : (toTop.map g).hom.zerothHomotopyMap ∘ π₀ToZerothHomotopy X =
      π₀ToZerothHomotopy Y ∘ mapπ₀ g := funext (zerothHomotopyMap_π₀ToZerothHomotopy g)
  rw [← Function.Bijective.of_comp_iff _ (π₀ToZerothHomotopy_bijective X), h,
    Function.Bijective.of_comp_iff' (π₀ToZerothHomotopy_bijective Y)]

/-- The realization of the standard simplex `Δ[n]` is contractible: it is homeomorphic to the
topological simplex, a convex set. -/
theorem contractibleSpace_toTop_stdSimplex (n : ℕ) : ContractibleSpace |(Δ[n] : SSet.{u})| := by
  have : ContractibleSpace (_root_.stdSimplex ℝ (Fin (⦋n⦌.len + 1))) :=
    (convex_stdSimplex ℝ _).contractibleSpace ⟨_, (_root_.stdSimplex.vertex (0 : Fin (n + 1))).2⟩
  exact (SimplexCategory.toTopHomeo.{u} ⦋n⦌).contractibleSpace

end SSet
