/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.LabelModel
import Canon.Lemmas.SimplicialComplex.Examples
import Canon.Lemmas.SimplicialComplex.OrientedFaces
import Canon.Lemmas.SimplicialComplex.PLHomeomorphic
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# State sums of a finite abelian group on a second triangulation of the 3-sphere

The scalar weights of the pointed category of a finite abelian group `G` vanish unless the
labels of every triangle satisfy the cocycle condition.  On a complex that is a cone from its
least vertex, the labellings that contribute to the state sum are therefore the differences of
the functions on the vertices, and the state sum becomes a sum over these functions.  This is
carried out for the stellar subdivision of the boundary of the 4-simplex on a tetrahedron, a
triangulation of the 3-sphere with six vertices, four of which lie on an odd number of edges:
on it the weights of the edges matter.

* `StateSum.differenceLabel`: the labelling by the differences of a function on the vertices.
* `StateSum.combSum_eq_finsum_differenceLabel`: the state sum of a cone-like complex as a sum
  over the functions on the vertices other than the least one.
* `PreAbstractSimplicialComplex.stellarSphere`, `stellarSphereOrientation`: the subdivided
  3-sphere and its orientation; `isSingularManifold_stellarSphere`,
  `isOrientation_stellarSphere`, `mem_faces_stellarSphere`, `ncard_vertices_stellarSphere`,
  `stellarTet_bijective`, `stellarTet_toFun_mem`: it is an oriented singular 3-manifold with
  the expected faces, six vertices and eight tetrahedra, four of them positive.
* `StateSum.combSum_stellarSphere`: for a character `κ` of `G` with values `±1` in the weights
  of the tetrahedra and a character `δ` with values `±1` as the weight of the edges, the state
  sum of the subdivided 3-sphere is `|G| ^ 2 * (∑ g, κ g * δ g) ^ 3`.
-/

namespace StateSum

open PreAbstractSimplicialComplex

section Difference

variable {G : Type*} [AddCommGroup G] {k : Type*} [Field k] {V : Type*} [LinearOrder V]
  {K : PreAbstractSimplicialComplex V}

/-- The labelling of the ordered edges of a complex by the differences of a function on the
vertices. -/
def differenceLabel (K : PreAbstractSimplicialComplex V) (C : V → G) : K.OrdEdge → G :=
  fun e => C e.1.2 - C e.1.1

open Classical in
/-- The label that a labelling puts on the pair `(x, y)`, and zero when this is not an ordered
edge. -/
noncomputable def pairLabel (ℓ : K.OrdEdge → G) (x y : V) : G :=
  if h : x < y ∧ {x, y} ∈ K.faces then ℓ ⟨(x, y), h⟩ else 0

/-- The value of a labelling on an ordered edge is the label of the pair of its endpoints. -/
theorem pairLabel_apply (ℓ : K.OrdEdge → G) (e : K.OrdEdge) : pairLabel ℓ e.1.1 e.1.2 = ℓ e :=
  dif_pos e.2

/-- The pair `(x, x)` has label zero. -/
theorem pairLabel_self (ℓ : K.OrdEdge → G) (x : V) : pairLabel ℓ x x = 0 :=
  dif_neg fun h => lt_irrefl x h.1

/-- A labelling that satisfies the cocycle condition on the triangles through a least vertex
`o`, in a complex where every edge that avoids `o` spans a triangle with `o` that lies in a
tetrahedron, is the labelling by the differences of a function that vanishes at `o`. -/
theorem exists_differenceLabel_eq (o : V) (ho : ∀ e : K.OrdEdge, o ≤ e.1.1)
    (hcone : ∀ e : K.OrdEdge, o < e.1.1 → ∃ σ : K.OrdTetrahedron, σ.1.1 = o ∧
      ((σ.1.2.1 = e.1.1 ∧ σ.1.2.2.1 = e.1.2) ∨ (σ.1.2.1 = e.1.1 ∧ σ.1.2.2.2 = e.1.2) ∨
        (σ.1.2.2.1 = e.1.1 ∧ σ.1.2.2.2 = e.1.2)))
    (ℓ : K.OrdEdge → G)
    (hℓ : ∀ σ : K.OrdTetrahedron, ℓ σ.face3.edge1 = ℓ σ.face3.edge0 + ℓ σ.face3.edge2 ∧
      ℓ σ.face1.edge1 = ℓ σ.face0.edge1 + ℓ σ.face3.edge2 ∧
      ℓ σ.face1.edge1 = ℓ σ.face0.edge0 + ℓ σ.face3.edge1) :
    differenceLabel K (pairLabel ℓ o) = ℓ := by
  funext e
  change pairLabel ℓ o e.1.2 - pairLabel ℓ o e.1.1 = ℓ e
  rcases (ho e).eq_or_lt with h | h
  · rw [h, pairLabel_self, sub_zero, pairLabel_apply]
  · obtain ⟨σ, h0, h1⟩ := hcone e h
    obtain ⟨c1, c2, c3⟩ := hℓ σ
    rw [← pairLabel_apply ℓ, ← pairLabel_apply ℓ σ.face3.edge0,
      ← pairLabel_apply ℓ σ.face3.edge2] at c1
    rw [← pairLabel_apply ℓ, ← pairLabel_apply ℓ σ.face0.edge1,
      ← pairLabel_apply ℓ σ.face3.edge2] at c2
    rw [← pairLabel_apply ℓ, ← pairLabel_apply ℓ σ.face0.edge0,
      ← pairLabel_apply ℓ σ.face3.edge1] at c3
    rw [← pairLabel_apply ℓ e]
    change pairLabel ℓ σ.1.1 σ.1.2.2.1 =
      pairLabel ℓ σ.1.2.1 σ.1.2.2.1 + pairLabel ℓ σ.1.1 σ.1.2.1 at c1
    change pairLabel ℓ σ.1.1 σ.1.2.2.2 =
      pairLabel ℓ σ.1.2.1 σ.1.2.2.2 + pairLabel ℓ σ.1.1 σ.1.2.1 at c2
    change pairLabel ℓ σ.1.1 σ.1.2.2.2 =
      pairLabel ℓ σ.1.2.2.1 σ.1.2.2.2 + pairLabel ℓ σ.1.1 σ.1.2.2.1 at c3
    rw [h0] at c1 c2 c3
    rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy] at c1
      rw [c1, add_sub_cancel_right]
    · rw [hx, hy] at c2
      rw [c2, add_sub_cancel_right]
    · rw [hx, hy] at c3
      rw [c3, add_sub_cancel_right]

/-- On a complex on `Fin (n + 1)` that contains the edges from the vertex `0` to all other
vertices, distinct functions that vanish at `0` have distinct labellings by differences. -/
theorem differenceLabel_cons_injective {n : ℕ} {K : PreAbstractSimplicialComplex (Fin (n + 1))}
    (h : ∀ i : Fin n, {0, i.succ} ∈ K.faces) :
    Function.Injective fun c : Fin n → G => differenceLabel K (Fin.cons 0 c : Fin (n + 1) → G) := by
  intro c c' hc
  funext i
  have h1 := congrFun hc ⟨(0, i.succ), Fin.succ_pos i, h i⟩
  simpa [differenceLabel] using h1

variable (κ : G → k) (gp gn : TetWeights k G Unit)

open Classical in
/-- For the scalar weights of a group with a character `κ`, the weight of a tetrahedron at a
labelling by differences is the product of the values of `κ` at its second and fourth vertex if
it is positive, and at its first and third vertex otherwise. -/
theorem tetScalar_differenceLabel (hκ : ∀ u v, κ (u - v) = κ u * κ v)
    (hgp : ∀ a b c d' e f i0 i1 i2 i3, gp a b c d' e f i0 i1 i2 i3 =
      if f = d' + b ∧ b = c + a ∧ d' + c = e ∧ e + a = f then κ e else 0)
    (hgn : ∀ a b c d' e f i0 i1 i2 i3, gn a b c d' e f i0 i1 i2 i3 =
      if e = d' + c ∧ f = e + a ∧ d' + b = f ∧ c + a = b then κ b else 0)
    (P : Set (Fin 4 → V)) (C : V → G) (s : K.OrdTriangle → Unit) (σ : K.OrdTetrahedron) :
    tetScalar gp gn P (differenceLabel K C) s σ =
      if σ.toFun ∈ P then κ (C σ.1.2.2.2) * κ (C σ.1.2.1)
      else κ (C σ.1.2.2.1) * κ (C σ.1.1) := by
  unfold tetScalar
  split_ifs with h
  · rw [hgp, if_pos, ← hκ]
    · rfl
    · refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [differenceLabel, OrdTetrahedron.face0, OrdTetrahedron.face1,
          OrdTetrahedron.face3, OrdTriangle.edge0, OrdTriangle.edge1, OrdTriangle.edge2] <;> abel
  · rw [hgn, if_pos, ← hκ]
    · rfl
    · refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [differenceLabel, OrdTetrahedron.face0, OrdTetrahedron.face1,
          OrdTetrahedron.face3, OrdTriangle.edge0, OrdTriangle.edge1, OrdTriangle.edge2] <;> abel

open Classical in
/-- A labelling at which the weight of a tetrahedron does not vanish satisfies the cocycle
condition on the three triangles through its first vertex. -/
theorem cocycle_of_tetScalar_ne_zero
    (hgp : ∀ a b c d' e f i0 i1 i2 i3, gp a b c d' e f i0 i1 i2 i3 =
      if f = d' + b ∧ b = c + a ∧ d' + c = e ∧ e + a = f then κ e else 0)
    (hgn : ∀ a b c d' e f i0 i1 i2 i3, gn a b c d' e f i0 i1 i2 i3 =
      if e = d' + c ∧ f = e + a ∧ d' + b = f ∧ c + a = b then κ b else 0)
    {P : Set (Fin 4 → V)} {ℓ : K.OrdEdge → G} {s : K.OrdTriangle → Unit} {σ : K.OrdTetrahedron}
    (h : tetScalar gp gn P ℓ s σ ≠ 0) :
    ℓ σ.face3.edge1 = ℓ σ.face3.edge0 + ℓ σ.face3.edge2 ∧
      ℓ σ.face1.edge1 = ℓ σ.face0.edge1 + ℓ σ.face3.edge2 ∧
      ℓ σ.face1.edge1 = ℓ σ.face0.edge0 + ℓ σ.face3.edge1 := by
  unfold tetScalar at h
  split_ifs at h with hP
  · rw [hgp] at h
    have c := of_not_not fun hc => h (if_neg hc)
    exact ⟨c.2.1, c.2.2.2.symm, c.1⟩
  · rw [hgn] at h
    have c := of_not_not fun hc => h (if_neg hc)
    exact ⟨c.2.2.2.symm, c.2.1, c.2.2.1.symm⟩

open Classical in
/-- **State sums of a group on a cone-like complex.**  On a complex on `Fin (n + 1)` in which
the vertex `0` is joined to every other vertex and every edge that avoids `0` spans with `0` a
triangle of a tetrahedron, the state sum of the scalar weights of a group is a sum over the
functions on the other `n` vertices: only the labellings by differences contribute. -/
theorem combSum_eq_finsum_differenceLabel {n : ℕ} (K : PreAbstractSimplicialComplex (Fin (n + 1)))
    (P : Set (Fin 4 → Fin (n + 1))) (hedge : ∀ i : Fin n, {0, i.succ} ∈ K.faces)
    (hcone : ∀ e : K.OrdEdge, 0 < e.1.1 → ∃ σ : K.OrdTetrahedron, σ.1.1 = 0 ∧
      ((σ.1.2.1 = e.1.1 ∧ σ.1.2.2.1 = e.1.2) ∨ (σ.1.2.1 = e.1.1 ∧ σ.1.2.2.2 = e.1.2) ∨
        (σ.1.2.2.1 = e.1.1 ∧ σ.1.2.2.2 = e.1.2)))
    (d : G → k)
    (hgp : ∀ a b c d' e f i0 i1 i2 i3, gp a b c d' e f i0 i1 i2 i3 =
      if f = d' + b ∧ b = c + a ∧ d' + c = e ∧ e + a = f then κ e else 0)
    (hgn : ∀ a b c d' e f i0 i1 i2 i3, gn a b c d' e f i0 i1 i2 i3 =
      if e = d' + c ∧ f = e + a ∧ d' + b = f ∧ c + a = b then κ b else 0) :
    combSum d gp gn K P = ∑ᶠ c : Fin n → G,
      (∏ᶠ σ, tetScalar gp gn P (differenceLabel K (Fin.cons 0 c : Fin (n + 1) → G))
        (fun _ => ()) σ) *
        ∏ᶠ e, d (differenceLabel K (Fin.cons 0 c : Fin (n + 1) → G) e) := by
  have hfin : Finite K.OrdTetrahedron := finite_ordTetrahedron (Set.toFinite _)
  unfold combSum
  simp only [finsum_unique]
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq _ Set.univ
    (Set.range fun c : Fin n → G => differenceLabel K (Fin.cons 0 c : Fin (n + 1) → G)) ?_,
    finsum_mem_range (differenceLabel_cons_injective hedge)]
  rw [Set.univ_inter]
  refine (Set.inter_eq_right.2 fun ℓ hℓ => ?_).symm
  have h1 : ∏ᶠ σ, tetScalar gp gn P ℓ default σ ≠ 0 := left_ne_zero_of_mul hℓ
  have h2 : ∀ σ, tetScalar gp gn P ℓ default σ ≠ 0 := fun σ h0 =>
    h1 (finprod_eq_zero _ σ h0 (Set.toFinite _))
  have h3 := exists_differenceLabel_eq 0 (fun e => Fin.zero_le _) hcone ℓ
    (fun σ => cocycle_of_tetScalar_ne_zero κ gp gn hgp hgn (h2 σ))
  refine ⟨fun i => pairLabel ℓ 0 i.succ, ?_⟩
  have h4 : (Fin.cons 0 (fun i => pairLabel ℓ 0 i.succ) : Fin (n + 1) → G) = pairLabel ℓ 0 := by
    funext x
    refine Fin.cases ?_ (fun i => ?_) x
    · rw [Fin.cons_zero, pairLabel_self]
    · rw [Fin.cons_succ]
  change differenceLabel K (Fin.cons 0 (fun i => pairLabel ℓ 0 i.succ) : Fin (n + 1) → G) = ℓ
  rw [h4, h3]


/-- A product over the ordered edges of a complex on `Fin m` is a product over the pairs
`x < y` of vertices that span a face, for any decidable description `R` of these pairs. -/
theorem finprod_ordEdge_fin {m : ℕ} {K : PreAbstractSimplicialComplex (Fin m)} {M : Type*}
    [CommMonoid M] (R : Fin m → Fin m → Prop) [DecidableRel R]
    (hR : ∀ x y, x < y → ({x, y} ∈ K.faces ↔ R x y)) (f : Fin m × Fin m → M) :
    ∏ᶠ e : K.OrdEdge, f e.1 =
      ∏ x : Fin m, ∏ y : Fin m, if x < y ∧ R x y then f (x, y) else 1 :=
  calc ∏ᶠ e : K.OrdEdge, f e.1
      = ∏ᶠ (p : Fin m × Fin m) (_ : p.1 < p.2 ∧ {p.1, p.2} ∈ K.faces), f p :=
        finprod_subtype_eq_finprod_cond
          (fun p : Fin m × Fin m => p.1 < p.2 ∧ {p.1, p.2} ∈ K.faces)
    _ = ∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ R p.1 p.2), f p :=
        finprod_cond_eq_prod_of_cond_iff f fun {p} _ => by
          rw [Finset.mem_filter]
          exact ⟨fun h => ⟨Finset.mem_univ _, h.1, (hR _ _ h.1).1 h.2⟩,
            fun h => ⟨h.2.1, (hR _ _ h.2.1).2 h.2.2⟩⟩
    _ = ∏ p : Fin m × Fin m, if p.1 < p.2 ∧ R p.1 p.2 then f p else 1 := Finset.prod_filter _ _
    _ = _ := Fintype.prod_prod_type _

end Difference

end StateSum

namespace PreAbstractSimplicialComplex

section StellarSphere

/-- A second triangulation of the 3-sphere, with six vertices: the stellar subdivision of the
boundary of the 4-simplex on the tetrahedron `{0, 1, 2, 3}`, with new vertex `5`. -/
def stellarSphere : PreAbstractSimplicialComplex (Fin 6) :=
  ((skeleton (Fin 5) 3).map Fin.castSucc).stellarSubdivisionB {0, 1, 2, 3} 5

/-- The orientation of the subdivided 3-sphere induced by the standard orientation of the
boundary of the 4-simplex. -/
def stellarSphereOrientation : Set (Fin 4 → Fin 6) :=
  stellarOrientation ((fun v => Fin.castSucc ∘ v) '' simplexBoundaryOrientation 4) {0, 1, 2, 3} 5

/-- The tetrahedron `{0, 1, 2, 3}` is a face of the boundary of the 4-simplex, with its vertices
renamed in `Fin 6`. -/
theorem mem_faces_map_castSucc_sphere :
    ({0, 1, 2, 3} : Finset (Fin 6)) ∈ ((skeleton (Fin 5) 3).map Fin.castSucc).faces :=
  mem_faces_map_castSucc_skeleton.2 ⟨by decide, by decide, by decide⟩

/-- The point `5` is not a vertex of the boundary of the 4-simplex, with its vertices renamed
in `Fin 6`. -/
theorem notMem_vertices_map_castSucc_sphere :
    (5 : Fin 6) ∉ ((skeleton (Fin 5) 3).map Fin.castSucc).vertices := by
  rw [vertices_map]
  rintro ⟨x, -, hx⟩
  exact Fin.castSucc_ne_last x hx

/-- The subdivided 3-sphere is a singular 3-manifold. -/
theorem isSingularManifold_stellarSphere : stellarSphere.IsSingularManifold :=
  ((isSingularManifold_skeleton (by simp)).map (Fin.castSucc_injective 5)).stellarSubdivisionB
    mem_faces_map_castSucc_sphere notMem_vertices_map_castSucc_sphere

/-- The induced orientation is an orientation of the subdivided 3-sphere. -/
theorem isOrientation_stellarSphere : stellarSphere.IsOrientation stellarSphereOrientation :=
  (isOrientation_skeleton.map (Fin.castSucc_injective 5)).stellarOrientation
    ((isSingularManifold_skeleton (by simp)).map (Fin.castSucc_injective 5))
    mem_faces_map_castSucc_sphere notMem_vertices_map_castSucc_sphere

/-- The faces of the subdivided 3-sphere: the nonempty sets of vertices that contain neither
the subdivided tetrahedron nor the pair of the two apexes. -/
theorem mem_faces_stellarSphere {t : Finset (Fin 6)} :
    t ∈ stellarSphere.faces ↔ t.Nonempty ∧ ¬ {0, 1, 2, 3} ⊆ t ∧ ¬ {4, 5} ⊆ t := by
  change (t ∈ ((skeleton (Fin 5) 3).map Fin.castSucc).faces ∧ ¬ {0, 1, 2, 3} ⊆ t) ∨
    (5 ∈ t ∧ ¬ {0, 1, 2, 3} ⊆ t.erase 5 ∧
      t.erase 5 ∪ {0, 1, 2, 3} ∈ ((skeleton (Fin 5) 3).map Fin.castSucc).faces) ↔ _
  rw [mem_faces_map_castSucc_skeleton, mem_faces_map_castSucc_skeleton]
  revert t
  decide

/-- The subdivided 3-sphere has six vertices. -/
theorem ncard_vertices_stellarSphere : stellarSphere.vertices.ncard = 6 := by
  have h : stellarSphere.vertices = Set.univ := Set.eq_univ_of_forall fun v => by
    change ({v} : Finset (Fin 6)) ∈ stellarSphere.faces
    rw [mem_faces_stellarSphere]
    revert v
    decide
  rw [h, Set.ncard_univ, Nat.card_fin]

/-- The vertices of the eight ordered tetrahedra of the subdivided 3-sphere. -/
def stellarTetVertices : Fin 8 → Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
  ![(1, 2, 3, 4), (1, 2, 3, 5), (0, 2, 3, 4), (0, 2, 3, 5), (0, 1, 3, 4), (0, 1, 3, 5),
    (0, 1, 2, 4), (0, 1, 2, 5)]

/-- Each of the eight quadruples is increasing and spans a face of the subdivided 3-sphere. -/
theorem stellarTetVertices_spec (i : Fin 8) :
    (stellarTetVertices i).1 < (stellarTetVertices i).2.1 ∧
      (stellarTetVertices i).2.1 < (stellarTetVertices i).2.2.1 ∧
      (stellarTetVertices i).2.2.1 < (stellarTetVertices i).2.2.2 ∧
      ({(stellarTetVertices i).1, (stellarTetVertices i).2.1, (stellarTetVertices i).2.2.1,
        (stellarTetVertices i).2.2.2} : Finset (Fin 6)) ∈ stellarSphere.faces := by
  simp only [mem_faces_stellarSphere]
  revert i
  decide

/-- The eight ordered tetrahedra of the subdivided 3-sphere. -/
def stellarTet (i : Fin 8) : stellarSphere.OrdTetrahedron :=
  ⟨stellarTetVertices i, stellarTetVertices_spec i⟩

/-- The subdivided 3-sphere has exactly eight ordered tetrahedra. -/
theorem stellarTet_bijective : Function.Bijective stellarTet := by
  constructor
  · intro i j h
    have key : ∀ i j : Fin 8, stellarTetVertices i = stellarTetVertices j → i = j := by decide
    exact key i j (congrArg Subtype.val h)
  · intro σ
    obtain ⟨⟨a, b, c, d⟩, hab, hbc, hcd, hf⟩ := σ
    rw [mem_faces_stellarSphere] at hf
    have key : ∀ a b c d : Fin 6, a < b → b < c → c < d →
        (¬ ({0, 1, 2, 3} : Finset (Fin 6)) ⊆ {a, b, c, d} ∧
          ¬ ({4, 5} : Finset (Fin 6)) ⊆ {a, b, c, d}) →
        ∃ i : Fin 8, stellarTetVertices i = (a, b, c, d) := by
      decide
    obtain ⟨i, hi⟩ := key a b c d hab hbc hcd hf.2
    exact ⟨i, Subtype.ext hi⟩

open Equiv in
/-- An ordering of a tetrahedron of the boundary of the 4-simplex other than the subdivided one
keeps its sign in the subdivided 3-sphere. -/
theorem castSucc_comp_mem_stellarSphereOrientation (v : Fin 4 → Fin 5)
    (h : ¬ ({0, 1, 2, 3} : Finset (Fin 6)) ⊆ Finset.univ.image (Fin.castSucc ∘ v)) :
    Fin.castSucc ∘ v ∈ stellarSphereOrientation ↔ v ∈ simplexBoundaryOrientation 4 := by
  constructor
  · rintro (⟨⟨v', hv', e⟩, -⟩ | ⟨v', -, i, -, -, e⟩)
    · rwa [← (Fin.castSucc_injective 5).comp_left e]
    · have h1 := congrFun e i
      rw [Function.update_self] at h1
      exact absurd h1 (Fin.castSucc_ne_last (v i))
  · exact fun hv => Or.inl ⟨⟨v, hv, rfl⟩, h⟩

open Equiv in
/-- Replacing one entry of an even ordering of the subdivided tetrahedron by the new vertex
gives a positive ordering of the subdivided 3-sphere. -/
theorem update_mem_stellarSphereOrientation (π : Perm (Fin 4)) (hπ : Perm.sign π = 1)
    (i : Fin 4) :
    Function.update (fun j => (π j).castSucc.castSucc) i (5 : Fin 6) ∈
      stellarSphereOrientation := by
  refine Or.inr ⟨fun j => (π j).castSucc.castSucc, ⟨fun j => (π j).castSucc, ?_, rfl⟩, i, ?_, ?_,
    rfl⟩
  · have h1 := comp_perm_mem_simplexBoundaryOrientation (n := 4)
      (v := (Fin.last 4).succAbove) Fin.succAbove_right_injective π
    rw [succAbove_mem_simplexBoundaryOrientation] at h1
    have h2 : (Fin.last 4).succAbove ∘ π = fun j => (π j).castSucc := by
      funext j
      rw [Function.comp_apply, Fin.succAbove_last]
    rw [← h2, h1]
    exact iff_of_true (by decide) hπ
  · intro x hx
    have key : ∀ x ∈ ({0, 1, 2, 3} : Finset (Fin 6)), ∃ y : Fin 4, y.castSucc.castSucc = x := by
      decide
    obtain ⟨y, rfl⟩ := key x hx
    exact Finset.mem_image.2 ⟨π.symm y, Finset.mem_univ _, by rw [Equiv.apply_symm_apply]⟩
  · have key : ∀ y : Fin 4, y.castSucc.castSucc ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := by decide
    exact key _

open Equiv in
/-- The ordered tetrahedra `(1, 2, 3, 4)`, `(0, 2, 3, 5)`, `(0, 1, 3, 4)` and `(0, 1, 2, 5)` of
the subdivided 3-sphere are positive, the other four are negative. -/
theorem stellarTet_toFun_mem (i : Fin 8) :
    (stellarTet i).toFun ∈ stellarSphereOrientation ↔ i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 7 := by
  have hlow : ∀ m : Fin 4, ¬ ({0, 1, 2, 3} : Finset (Fin 6)) ⊆
      Finset.univ.image (Fin.castSucc ∘ (m.castSucc : Fin 5).succAbove) := by
    decide
  have hlow' : ∀ m : Fin 4, Fin.castSucc ∘ (m.castSucc : Fin 5).succAbove ∈
      stellarSphereOrientation ↔ Even (m : ℕ) := fun m => by
    rw [castSucc_comp_mem_stellarSphereOrientation _ (hlow m),
      succAbove_mem_simplexBoundaryOrientation]
    rfl
  have hneg : ∀ (σ : stellarSphere.OrdTetrahedron),
      σ.toFun ∘ swap 0 1 ∈ stellarSphereOrientation → σ.toFun ∉ stellarSphereOrientation :=
    fun σ h => (isOrientation_stellarSphere.comp_swap_mem_iff σ.toFun_injective
      (by rw [σ.image_toFun]; exact σ.verts_mem) (by decide : (0 : Fin 4) ≠ 1)).1 h
  have e0 : (stellarTet 0).toFun = Fin.castSucc ∘ ((0 : Fin 4).castSucc : Fin 5).succAbove := by
    funext j
    fin_cases j <;> rfl
  have e2 : (stellarTet 2).toFun = Fin.castSucc ∘ ((1 : Fin 4).castSucc : Fin 5).succAbove := by
    funext j
    fin_cases j <;> rfl
  have e4 : (stellarTet 4).toFun = Fin.castSucc ∘ ((2 : Fin 4).castSucc : Fin 5).succAbove := by
    funext j
    fin_cases j <;> rfl
  have e6 : (stellarTet 6).toFun = Fin.castSucc ∘ ((3 : Fin 4).castSucc : Fin 5).succAbove := by
    funext j
    fin_cases j <;> rfl
  have h0 : (stellarTet 0).toFun ∈ stellarSphereOrientation := by
    rw [e0, hlow']
    decide
  have h2 : (stellarTet 2).toFun ∉ stellarSphereOrientation := by
    rw [e2, hlow']
    decide
  have h4 : (stellarTet 4).toFun ∈ stellarSphereOrientation := by
    rw [e4, hlow']
    decide
  have h6 : (stellarTet 6).toFun ∉ stellarSphereOrientation := by
    rw [e6, hlow']
    decide
  have h7 : (stellarTet 7).toFun ∈ stellarSphereOrientation := by
    have e : (stellarTet 7).toFun =
        Function.update (fun j => ((1 : Perm (Fin 4)) j).castSucc.castSucc) 3 (5 : Fin 6) := by
      funext j
      fin_cases j <;> rfl
    rw [e]
    exact update_mem_stellarSphereOrientation 1 (by decide) 3
  have h3 : (stellarTet 3).toFun ∈ stellarSphereOrientation := by
    have e : (stellarTet 3).toFun =
        Function.update (fun j => ((swap 1 2 * swap 2 3 : Perm (Fin 4)) j).castSucc.castSucc) 3
          (5 : Fin 6) := by
      funext j
      fin_cases j <;> rfl
    rw [e]
    exact update_mem_stellarSphereOrientation _ (by decide) 3
  have h1 : (stellarTet 1).toFun ∉ stellarSphereOrientation := by
    refine hneg _ ?_
    have e : (stellarTet 1).toFun ∘ swap 0 1 =
        Function.update (fun j => ((swap 0 2 * swap 2 3 : Perm (Fin 4)) j).castSucc.castSucc) 3
          (5 : Fin 6) := by
      funext j
      fin_cases j <;> rfl
    rw [e]
    exact update_mem_stellarSphereOrientation _ (by decide) 3
  have h5 : (stellarTet 5).toFun ∉ stellarSphereOrientation := by
    refine hneg _ ?_
    have e : (stellarTet 5).toFun ∘ swap 0 1 =
        Function.update (fun j => ((swap 0 1 * swap 2 3 : Perm (Fin 4)) j).castSucc.castSucc) 3
          (5 : Fin 6) := by
      funext j
      fin_cases j <;> rfl
    rw [e]
    exact update_mem_stellarSphereOrientation _ (by decide) 3
  fin_cases i
  · exact iff_of_true h0 (by decide)
  · exact iff_of_false h1 (by decide)
  · exact iff_of_false h2 (by decide)
  · exact iff_of_true h3 (by decide)
  · exact iff_of_true h4 (by decide)
  · exact iff_of_false h5 (by decide)
  · exact iff_of_false h6 (by decide)
  · exact iff_of_true h7 (by decide)

end StellarSphere

end PreAbstractSimplicialComplex

namespace StateSum

open PreAbstractSimplicialComplex

section StellarSphere

variable {G : Type*} [AddCommGroup G] {k : Type*} [Field k]

open Classical in
/-- The product of the weights of the eight tetrahedra of the subdivided 3-sphere at a labelling
by differences. -/
theorem finprod_tetScalar_stellarSphere (κ : G → k) (gp gn : TetWeights k G Unit)
    (hκ : ∀ u v, κ (u - v) = κ u * κ v)
    (hgp : ∀ a b c d' e f i0 i1 i2 i3, gp a b c d' e f i0 i1 i2 i3 =
      if f = d' + b ∧ b = c + a ∧ d' + c = e ∧ e + a = f then κ e else 0)
    (hgn : ∀ a b c d' e f i0 i1 i2 i3, gn a b c d' e f i0 i1 i2 i3 =
      if e = d' + c ∧ f = e + a ∧ d' + b = f ∧ c + a = b then κ b else 0)
    (C : Fin 6 → G) (s : stellarSphere.OrdTriangle → Unit) :
    ∏ᶠ σ, tetScalar gp gn stellarSphereOrientation (differenceLabel stellarSphere C) s σ =
      κ (C 4) * κ (C 2) * (κ (C 3) * κ (C 1)) * (κ (C 3) * κ (C 0)) * (κ (C 5) * κ (C 2)) *
        (κ (C 4) * κ (C 1)) * (κ (C 3) * κ (C 0)) * (κ (C 2) * κ (C 0)) *
        (κ (C 5) * κ (C 1)) := by
  rw [← finprod_comp stellarTet stellarTet_bijective, finprod_eq_prod_of_fintype,
    Fin.prod_univ_eight]
  simp only [tetScalar_differenceLabel κ gp gn hκ hgp hgn]
  rw [if_pos ((stellarTet_toFun_mem 0).2 (by decide)),
    if_neg (fun h => absurd ((stellarTet_toFun_mem 1).1 h) (by decide)),
    if_neg (fun h => absurd ((stellarTet_toFun_mem 2).1 h) (by decide)),
    if_pos ((stellarTet_toFun_mem 3).2 (by decide)),
    if_pos ((stellarTet_toFun_mem 4).2 (by decide)),
    if_neg (fun h => absurd ((stellarTet_toFun_mem 5).1 h) (by decide)),
    if_neg (fun h => absurd ((stellarTet_toFun_mem 6).1 h) (by decide)),
    if_pos ((stellarTet_toFun_mem 7).2 (by decide))]
  rfl

/-- The product over the fourteen edges of the subdivided 3-sphere of a function of the
endpoints. -/
theorem finprod_ordEdge_stellarSphere {M : Type*} [CommMonoid M] (f : Fin 6 × Fin 6 → M) :
    ∏ᶠ e : stellarSphere.OrdEdge, f e.1 =
      f (0, 1) * f (0, 2) * f (0, 3) * f (0, 4) * f (0, 5) * f (1, 2) * f (1, 3) * f (1, 4) *
        f (1, 5) * f (2, 3) * f (2, 4) * f (2, 5) * f (3, 4) * f (3, 5) := by
  have hR : ∀ x y : Fin 6, x < y →
      (({x, y} : Finset (Fin 6)) ∈ stellarSphere.faces ↔ ¬ (x = 4 ∧ y = 5)) := by
    simp only [mem_faces_stellarSphere]
    decide
  rw [finprod_ordEdge_fin (fun x y : Fin 6 => ¬ (x = 4 ∧ y = 5)) hR]
  simp [Fin.prod_univ_succ, mul_assoc]

open Classical in
/-- **The state sum of a finite abelian group on a second triangulation of the 3-sphere.**  For
the scalar weights of a finite abelian group `G` with a character `κ` with values `±1`, and
edge weights given by a second such character `δ`, the state sum of the subdivided 3-sphere is
`|G| ^ 2 * (∑ g, κ g * δ g) ^ 3`.  The labellings that contribute are the differences of the
functions on the vertices that vanish at one vertex; the vertices of the subdivided tetrahedron
lie on an odd number of edges, and each of them contributes the factor `κ * δ`. -/
theorem combSum_stellarSphere [Finite G] (κ δ : G → k) (hκ : ∀ u v, κ (u + v) = κ u * κ v)
    (hκ2 : ∀ u, κ u * κ u = 1) (hδ : ∀ u v, δ (u + v) = δ u * δ v) (hδ2 : ∀ u, δ u * δ u = 1)
    (gp gn : TetWeights k G Unit)
    (hgp : ∀ a b c d' e f i0 i1 i2 i3, gp a b c d' e f i0 i1 i2 i3 =
      if f = d' + b ∧ b = c + a ∧ d' + c = e ∧ e + a = f then κ e else 0)
    (hgn : ∀ a b c d' e f i0 i1 i2 i3, gn a b c d' e f i0 i1 i2 i3 =
      if e = d' + c ∧ f = e + a ∧ d' + b = f ∧ c + a = b then κ b else 0) :
    combSum δ gp gn stellarSphere stellarSphereOrientation =
      (Nat.card G : k) ^ 2 * (∑ᶠ g, κ g * δ g) ^ 3 := by
  have := Fintype.ofFinite G
  have hsub : ∀ χ : G → k, (∀ u v, χ (u + v) = χ u * χ v) → (∀ u, χ u * χ u = 1) →
      ∀ u v, χ (u - v) = χ u * χ v := fun χ h1 h2 u v =>
    calc χ (u - v) = χ (u - v) * (χ v * χ v) := by rw [h2, mul_one]
      _ = χ (u - v + v) * χ v := by rw [h1, mul_assoc]
      _ = χ u * χ v := by rw [sub_add_cancel]
  have hzero : ∀ χ : G → k, (∀ u v, χ (u + v) = χ u * χ v) → (∀ u, χ u * χ u = 1) → χ 0 = 1 :=
    fun χ h1 h2 => by rw [← h2 0, ← h1, add_zero]
  have hedge : ∀ i : Fin 5, ({0, i.succ} : Finset (Fin 6)) ∈ stellarSphere.faces := by
    simp only [mem_faces_stellarSphere]
    decide
  have hcone : ∀ e : stellarSphere.OrdEdge, 0 < e.1.1 →
      ∃ σ : stellarSphere.OrdTetrahedron, σ.1.1 = 0 ∧
        ((σ.1.2.1 = e.1.1 ∧ σ.1.2.2.1 = e.1.2) ∨ (σ.1.2.1 = e.1.1 ∧ σ.1.2.2.2 = e.1.2) ∨
          (σ.1.2.2.1 = e.1.1 ∧ σ.1.2.2.2 = e.1.2)) := by
    rintro ⟨⟨x, y⟩, hxy, hf⟩ hx
    rw [mem_faces_stellarSphere] at hf
    have key : ∀ x y : Fin 6, x < y → (¬ ({0, 1, 2, 3} : Finset (Fin 6)) ⊆ {x, y} ∧
        ¬ ({4, 5} : Finset (Fin 6)) ⊆ {x, y}) → 0 < x →
        ∃ i : Fin 8, (stellarTetVertices i).1 = 0 ∧
          (((stellarTetVertices i).2.1 = x ∧ (stellarTetVertices i).2.2.1 = y) ∨
            ((stellarTetVertices i).2.1 = x ∧ (stellarTetVertices i).2.2.2 = y) ∨
            ((stellarTetVertices i).2.2.1 = x ∧ (stellarTetVertices i).2.2.2 = y)) := by
      decide
    obtain ⟨i, hi⟩ := key x y hxy hf.2 hx
    exact ⟨stellarTet i, hi⟩
  rw [combSum_eq_finsum_differenceLabel κ gp gn stellarSphere stellarSphereOrientation hedge hcone
    δ hgp hgn]
  have hval : ∀ c : Fin 5 → G,
      (∏ᶠ σ, tetScalar gp gn stellarSphereOrientation
          (differenceLabel stellarSphere (Fin.cons 0 c : Fin 6 → G)) (fun _ => ()) σ) *
        ∏ᶠ e, δ (differenceLabel stellarSphere (Fin.cons 0 c : Fin 6 → G) e) =
      ∏ i : Fin 5, if (i : ℕ) < 3 then κ (c i) * δ (c i) else 1 := by
    intro c
    have he : ∏ᶠ e, δ (differenceLabel stellarSphere (Fin.cons 0 c : Fin 6 → G) e) = _ :=
      finprod_ordEdge_stellarSphere
        (fun p => δ ((Fin.cons 0 c : Fin 6 → G) p.2 - (Fin.cons 0 c : Fin 6 → G) p.1))
    rw [finprod_tetScalar_stellarSphere κ gp gn (hsub κ hκ hκ2) hgp hgn, he]
    simp only [hsub δ hδ hδ2]
    have e0 : (Fin.cons 0 c : Fin 6 → G) 0 = 0 := rfl
    have e1 : (Fin.cons 0 c : Fin 6 → G) 1 = c 0 := rfl
    have e2 : (Fin.cons 0 c : Fin 6 → G) 2 = c 1 := rfl
    have e3 : (Fin.cons 0 c : Fin 6 → G) 3 = c 2 := rfl
    have e4 : (Fin.cons 0 c : Fin 6 → G) 4 = c 3 := rfl
    have e5 : (Fin.cons 0 c : Fin 6 → G) 5 = c 4 := rfl
    rw [e0, e1, e2, e3, e4, e5, hzero κ hκ hκ2, hzero δ hδ hδ2, Fin.prod_univ_five]
    have a0 := hκ2 (c 0)
    have a1 := hκ2 (c 1)
    have a2 := hκ2 (c 2)
    have a3 := hκ2 (c 3)
    have a4 := hκ2 (c 4)
    have b0 := hδ2 (c 0)
    have b1 := hδ2 (c 1)
    have b2 := hδ2 (c 2)
    have b3 := hδ2 (c 3)
    have b4 := hδ2 (c 4)
    generalize κ (c 0) = x0 at *
    generalize κ (c 1) = x1 at *
    generalize κ (c 2) = x2 at *
    generalize κ (c 3) = x3 at *
    generalize κ (c 4) = x4 at *
    generalize δ (c 0) = y0 at *
    generalize δ (c 1) = y1 at *
    generalize δ (c 2) = y2 at *
    generalize δ (c 3) = y3 at *
    generalize δ (c 4) = y4 at *
    have r : (if ((0 : Fin 5) : ℕ) < 3 then x0 * y0 else 1) *
        (if ((1 : Fin 5) : ℕ) < 3 then x1 * y1 else 1) *
        (if ((2 : Fin 5) : ℕ) < 3 then x2 * y2 else 1) *
        (if ((3 : Fin 5) : ℕ) < 3 then x3 * y3 else 1) *
        (if ((4 : Fin 5) : ℕ) < 3 then x4 * y4 else (1 : k)) = x0 * y0 * (x1 * y1) * (x2 * y2) := by
      simp
    rw [r]
    calc _ = x0 * y0 * (x1 * y1) * (x2 * y2) * ((x0 * x0) * (x1 * x1) * (x2 * x2) * (x3 * x3) *
          (x4 * x4) * (y0 * y0) ^ 2 * (y1 * y1) ^ 2 * (y2 * y2) ^ 2 * (y3 * y3) ^ 2 *
          (y4 * y4) ^ 2) := by ring
      _ = _ := by rw [a0, a1, a2, a3, a4, b0, b1, b2, b3, b4]; ring
  simp only [hval]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Fintype.prod_sum (fun (i : Fin 5) (g : G) => if (i : ℕ) < 3 then κ g * δ g else 1),
    Fin.prod_univ_five, Nat.card_eq_fintype_card]
  simp [Finset.card_univ]
  ring

end StellarSphere

end StateSum
