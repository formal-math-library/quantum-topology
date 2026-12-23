import Canon.AlgebraicTopology.SimplicialSpace.GeometricRealization
import Canon.Lemmas.Topology.TopCatCoend

/-!
# Classes of points of the geometric realization of a simplicial space

The points of the realization `|X|` of a simplicial space are the classes `|x, v|` of pairs of a
simplex `x ∈ X_q` and a point `v ∈ Δ^q`, where `|θ^* x, v| = |x, θ_* v|`. This file gives the two
facts needed to tell classes apart:

* a function of the pairs that takes the same value on `(θ^* x, v)` and on `(x, θ_* v)` takes
  the same value on two pairs with the same class
  (`CategoryTheory.SimplicialObject.eq_of_geometricRealization_ι_eq`);
* the barycentric coordinates of `θ_* v` are the sums of those of `v` over the fibres of `θ`, so
  that a coordinate of `θ_* v` is non-zero exactly when one of the coordinates of `v` over it is
  (`SimplexCategory.toTop_map_apply`, `SimplexCategory.toTop_map_apply_ne_zero_iff`);
* hence, when the simplices carry labels of their vertices, the set of the labels at the
  vertices with a non-zero coordinate is a function of the class
  (`CategoryTheory.SimplicialObject.vertexLabels_eq_of_geometricRealization_ι_eq`), and so is
  the label at the first vertex with a non-zero coordinate, since the operators are monotone
  (`CategoryTheory.SimplicialObject.firstVertexLabel_eq_of_geometricRealization_ι_eq`).
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

namespace SimplexCategory

/-- The barycentric coordinates of `θ_* v`: the coordinate at `i` is the sum of the coordinates
of `v` at the vertices that `θ` sends to `i`. -/
theorem toTop_map_apply {m n : SimplexCategory} (θ : m ⟶ n) (v : toTop.{u}.obj m)
    (i : Fin (n.len + 1)) :
    (toTop.{u}.map θ v).down.1 i = ∑ j with θ.toOrderHom j = i, v.down.1 j :=
  FunOnFinite.linearMap_apply_apply ℝ ℝ _ _ i

/-- A barycentric coordinate of `θ_* v` is non-zero exactly when `v` has a non-zero coordinate at
a vertex that `θ` sends to it. -/
theorem toTop_map_apply_ne_zero_iff {m n : SimplexCategory} (θ : m ⟶ n) (v : toTop.{u}.obj m)
    (i : Fin (n.len + 1)) :
    (toTop.{u}.map θ v).down.1 i ≠ 0 ↔ ∃ j, θ.toOrderHom j = i ∧ v.down.1 j ≠ 0 := by
  rw [toTop_map_apply, Ne, Finset.sum_eq_zero_iff_of_nonneg fun j _ => v.down.2.1 j]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, exists_prop]

end SimplexCategory

namespace CategoryTheory.SimplicialObject

open SimplexCategory

/-- A function of the pairs `(x, v)`, `x ∈ X_q`, `v ∈ Δ^q`, that takes the same value on
`(θ^* x, v)` and on `(x, θ_* v)` for all `θ`, `x` and `v` takes the same value on two pairs that
have the same class in the realization `|X|`. -/
theorem eq_of_geometricRealization_ι_eq (X : SimplicialObject TopCat.{u}) {S : Sort*}
    (f : (Σ q : SimplexCategory, X.obj (op q) × toTop.{u}.obj q) → S)
    (hf : ∀ {m n : SimplexCategory} (θ : m ⟶ n) (x : X.obj (op n)) (v : toTop.{u}.obj m),
      f ⟨m, (X.map θ.op x, v)⟩ = f ⟨n, (x, toTop.{u}.map θ v)⟩)
    (a b : Σ q : SimplexCategory, X.obj (op q) × toTop.{u}.obj q)
    (h : (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj X) a.1 a.2 :
        geometricRealization.obj X) =
      coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj X) b.1 b.2) :
    f a = f b := by
  have h' := (TopCat.coend_ι_eq_iff ((realizationBifunctor (𝟭 SimplexCategory)).obj X) a b).1 h
  clear h
  induction h' with
  | rel a b r =>
    obtain ⟨θ, y, h1, h2⟩ := r
    obtain ⟨m, pa⟩ := a
    obtain ⟨n, pb⟩ := b
    have e1 : pa = (X.map θ.op y.1, y.2) := h1.symm
    have e2 : pb = (y.1, toTop.{u}.map θ y.2) := h2.symm
    rw [e1, e2]
    exact hf θ y.1 y.2
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- Vertex labels tell classes apart. Let every simplex `x ∈ X_q` carry labels `c x i` of its
`q + 1` vertices, in a way compatible with the simplicial operators: `c (θ^* x) = c x ∘ θ`. Then
the set of the labels of `x` at the vertices where `v` has a non-zero barycentric coordinate
depends only on the class `|x, v|` in the realization. -/
theorem vertexLabels_eq_of_geometricRealization_ι_eq (X : SimplicialObject TopCat.{u})
    {G : Type*} (c : ∀ q : SimplexCategory, X.obj (op q) → Fin (q.len + 1) → G)
    (hc : ∀ {m n : SimplexCategory} (θ : m ⟶ n) (x : X.obj (op n)),
      c m (X.map θ.op x) = c n x ∘ θ.toOrderHom)
    (a b : Σ q : SimplexCategory, X.obj (op q) × toTop.{u}.obj q)
    (h : (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj X) a.1 a.2 :
        geometricRealization.obj X) =
      coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj X) b.1 b.2) :
    {g | ∃ i, a.2.2.down.1 i ≠ 0 ∧ c a.1 a.2.1 i = g} =
      {g | ∃ i, b.2.2.down.1 i ≠ 0 ∧ c b.1 b.2.1 i = g} := by
  refine eq_of_geometricRealization_ι_eq X
    (fun a => {g | ∃ i, a.2.2.down.1 i ≠ 0 ∧ c a.1 a.2.1 i = g}) (fun {m n} θ x v => ?_) a b h
  ext g
  constructor
  · rintro ⟨i, hi, hg⟩
    refine ⟨θ.toOrderHom i, (toTop_map_apply_ne_zero_iff θ v _).2 ⟨i, rfl, hi⟩, ?_⟩
    rw [← hg]
    exact (congrFun (hc θ x) i).symm
  · rintro ⟨i', hi', hg⟩
    obtain ⟨i, rfl, hi⟩ := (toTop_map_apply_ne_zero_iff θ v _).1 hi'
    exact ⟨i, hi, (congrFun (hc θ x) i).trans hg⟩

/-- The first vertex label tells classes apart. Let every simplex `x ∈ X_q` carry labels `c x i`
of its `q + 1` vertices, compatible with the simplicial operators: `c (θ^* x) = c x ∘ θ`. Then
the label of `x` at the first vertex where `v` has a non-zero barycentric coordinate depends
only on the class `|x, v|` in the realization: a monotone map sends the first vertex of the
support of `v` to the first vertex of the support of `θ_* v`. -/
theorem firstVertexLabel_eq_of_geometricRealization_ι_eq (X : SimplicialObject TopCat.{u})
    {G : Type*} (c : ∀ q : SimplexCategory, X.obj (op q) → Fin (q.len + 1) → G)
    (hc : ∀ {m n : SimplexCategory} (θ : m ⟶ n) (x : X.obj (op n)),
      c m (X.map θ.op x) = c n x ∘ θ.toOrderHom)
    (a b : Σ q : SimplexCategory, X.obj (op q) × toTop.{u}.obj q)
    (h : (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj X) a.1 a.2 :
        geometricRealization.obj X) =
      coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj X) b.1 b.2)
    {i : Fin (a.1.len + 1)} {j : Fin (b.1.len + 1)}
    (hi : IsLeast {i | a.2.2.down.1 i ≠ 0} i) (hj : IsLeast {j | b.2.2.down.1 j ≠ 0} j) :
    c a.1 a.2.1 i = c b.1 b.2.1 j := by
  have key := eq_of_geometricRealization_ι_eq X
    (fun a => {g | ∃ i, IsLeast {i | a.2.2.down.1 i ≠ 0} i ∧ c a.1 a.2.1 i = g})
    (fun {m n} θ x v => ?_) a b h
  · have hm : c a.1 a.2.1 i ∈ {g | ∃ i, IsLeast {i | a.2.2.down.1 i ≠ 0} i ∧ c a.1 a.2.1 i = g} :=
      ⟨i, hi, rfl⟩
    rw [key] at hm
    obtain ⟨j', hj', e⟩ := hm
    rw [← e, hj'.unique hj]
  · -- the first vertex of the support of `v` goes to the first vertex of the support of `θ_* v`
    have first : ∀ j, IsLeast {j | v.down.1 j ≠ 0} j →
        IsLeast {i | (toTop.{u}.map θ v).down.1 i ≠ 0} (θ.toOrderHom j) := by
      intro j hj
      refine ⟨(toTop_map_apply_ne_zero_iff θ v _).2 ⟨j, rfl, hj.1⟩, fun i' hi' => ?_⟩
      obtain ⟨j', rfl, hj'⟩ := (toTop_map_apply_ne_zero_iff θ v _).1 hi'
      exact θ.toOrderHom.monotone (hj.2 hj')
    ext g
    constructor
    · rintro ⟨j, hj, hg⟩
      refine ⟨θ.toOrderHom j, first j hj, ?_⟩
      rw [← hg]
      exact (congrFun (hc θ x) j).symm
    · rintro ⟨i', hi', hg⟩
      obtain ⟨j', -, hj'⟩ := (toTop_map_apply_ne_zero_iff θ v _).1 hi'.1
      have hne : (Finset.univ.filter fun j => v.down.1 j ≠ 0).Nonempty :=
        ⟨j', Finset.mem_filter.2 ⟨Finset.mem_univ _, hj'⟩⟩
      have hleast : IsLeast {j | v.down.1 j ≠ 0}
          ((Finset.univ.filter fun j => v.down.1 j ≠ 0).min' hne) := by
        have h0 := Finset.isLeast_min' (Finset.univ.filter fun j => v.down.1 j ≠ 0) hne
        rwa [Finset.coe_filter_univ] at h0
      refine ⟨_, hleast, ?_⟩
      rw [← hg, ← (first _ hleast).unique hi']
      exact congrFun (hc θ x) _

end CategoryTheory.SimplicialObject
