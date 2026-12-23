import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Word
import Canon.QuantumTeichmuller.OrderedTriangulation

/-!
# Oriented singular three-manifolds as glued tetrahedra

The tetrahedra of an oriented singular three-manifold with ordered simplices are glued along their
common triangles.  This is a closed ordered triangulation, whose faces and edges are the triangles
and edges of the complex.

## Main results

In the namespace `Published3.Links.GluedManifold`:

* `triangulation`: the glued tetrahedra of an oriented singular three-manifold.
* `faceEquiv`, `edgeEquiv`: the faces and the edges of this triangulation.
-/

open Canon TuraevViro

universe u

noncomputable section

namespace Published3.Links.GluedManifold

variable {V : Type u} [DecidableEq V] [Fintype V] (T : OrientedSingularManifold V)

/-- The tetrahedra, by numbers. -/
def tet : Fin (Fintype.card (T.Simplex 3)) ≃ T.Simplex 3 :=
  (Fintype.equivFin (T.Simplex 3)).symm

/-- The sides of the tetrahedra are the sides of the triangles. -/
def side : Fin (Fintype.card (T.Simplex 3)) × Fin 4 ≃ T.Simplex 2 × Bool :=
  ((tet T).prodCongr (Equiv.refl _)).trans
    (Equiv.ofBijective _ (Canon.ChainMail.side_bijective T))

/-- The sign of a side of a tetrahedron says which side of its triangle it is. -/
lemma side_snd_eq_true_iff (s : Fin (Fintype.card (T.Simplex 3)) × Fin 4) :
    (side T s).2 = true ↔ (-1) ^ (s.2 : ℕ) * T.sign (tet T s.1) = 1 := by
  rw [mul_comm]
  exact decide_eq_true_iff

/-- **The glued tetrahedra** of an oriented singular three-manifold: two sides of tetrahedra are
glued when they are the two sides of a triangle. -/
abbrev triangulation : QuantumTeichmuller.OrderedTriangulation where
  Tet := Fin (Fintype.card (T.Simplex 3))
  sign t := T.sign (tet T t)
  partner s := (side T).symm ((side T s).1, !(side T s).2)
  partner_involutive s := by simp
  sign_partner s _ := by
    have h := side_snd_eq_true_iff T s
    have h' := side_snd_eq_true_iff T ((side T).symm ((side T s).1, !(side T s).2))
    rw [Equiv.apply_symm_apply] at h'
    generalize (-1) ^ (s.2 : ℕ) * T.sign (tet T s.1) = x at h ⊢
    generalize (-1) ^ (((side T).symm ((side T s).1, !(side T s).2)).2 : ℕ) *
      T.sign (tet T ((side T).symm ((side T s).1, !(side T s).2)).1) = y at h' ⊢
    rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
      simp_all

/-- The glued side is the other side of the same triangle. -/
lemma side_partner (s : (triangulation T).Tet × Fin 4) :
    side T ((triangulation T).partner s) = ((side T s).1, !(side T s).2) :=
  (side T).apply_symm_apply _

/-- Every side is glued to another one. -/
theorem isClosed_triangulation : (triangulation T).IsClosed := fun s h => by
  have h' := congrArg (fun s => (side T s).2) h
  rw [side_partner] at h'
  exact Bool.not_ne_self _ h'

/-- **The faces** of the glued tetrahedra are the triangles. -/
def faceEquiv : (triangulation T).Face ≃ T.Simplex 2 where
  toFun := Quot.lift (fun s => (side T s).1) (by
    rintro s _ rfl
    rw [side_partner])
  invFun f := Quot.mk _ ((side T).symm (f, true))
  left_inv := by
    rintro ⟨s⟩
    obtain ⟨⟨f, b⟩, rfl⟩ := (side T).symm.surjective s
    change Quot.mk _ ((side T).symm ((side T ((side T).symm (f, b))).1, true)) = _
    rw [Equiv.apply_symm_apply]
    cases b
    · refine Quot.sound ((side T).injective ((side_partner T _).trans ?_))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    · rfl
  right_inv f := by
    change (side T ((side T).symm (f, true))).1 = f
    rw [Equiv.apply_symm_apply]

/-- The edge of the complex at an edge of a tetrahedron. -/
def edgeOf (x : (triangulation T).Tet × TetEdge) : T.Simplex 1 :=
  (tet T x.1).restrict (x.2.1.orderEmbOfFin x.2.2) (x.2.1.orderEmbOfFin x.2.2).strictMono

/-- The vertices of this edge. -/
lemma vertices_edgeOf (x : (triangulation T).Tet × TetEdge) :
    (edgeOf T x).vertices = x.2.1.image (tet T x.1).1 := by
  change Finset.univ.image ((tet T x.1).1 ∘ x.2.1.orderEmbOfFin x.2.2) = _
  rw [← Finset.image_image, Finset.image_orderEmbOfFin_univ]

/-- Glued edges of tetrahedra are the same edge of the complex. -/
lemma edgeOf_eq_of_edgeStep {x y : (triangulation T).Tet × TetEdge}
    (h : (triangulation T).EdgeStep x y) : edgeOf T x = edgeOf T y := by
  obtain ⟨i, j, k, -, hy, hx1, hy1⟩ := h
  have hf (l : Fin 3) : (tet T y.1).1 (((triangulation T).partner (x.1, i)).2.succAbove l) =
      (tet T x.1).1 (i.succAbove l) := by
    rw [hy]
    exact congrArg (fun q => q.1.1 l) (side_partner T (x.1, i))
  refine OrderedSimplicialComplex.Simplex.eq_of_vertices_eq ?_
  rw [vertices_edgeOf, vertices_edgeOf, hx1, hy1]
  simp only [Finset.image_insert, Finset.image_singleton, hf]

/-- Three vertices of a tetrahedron are those of one of its faces. -/
lemma exists_vertices_face (σ : T.Simplex 3) {b : Finset V} (hb : b ⊆ σ.vertices)
    (hc : b.card = 3) : ∃ i, (σ.face i).vertices = b := by
  have h : (σ.vertices \ b).card = 1 := by
    rw [Finset.card_sdiff_of_subset hb, σ.card_vertices, hc]
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h
  have hv' := Finset.mem_sdiff.1 (hv ▸ Finset.mem_singleton_self v)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv'.1
  refine ⟨i, ?_⟩
  rw [OrderedSimplicialComplex.Simplex.vertices_face, ← Finset.sdiff_singleton_eq_erase, ← hv,
    Finset.sdiff_sdiff_eq_self hb]

/-- Two vertices of a tetrahedron are those of one of its edges. -/
lemma exists_vertices_edgeOf (σ : T.Simplex 3) {a : Finset V} (ha : a ⊆ σ.vertices)
    (hc : a.card = 2) : ∃ x, tet T x.1 = σ ∧ (edgeOf T x).vertices = a := by
  have h : (Finset.univ.filter fun i => σ.1 i ∈ a).image σ.1 = a := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi, hv⟩ => hv ▸ hi, fun hv => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (ha hv)
    exact ⟨i, hv, rfl⟩
  have hc' : (Finset.univ.filter fun i => σ.1 i ∈ a).card = 2 := by
    rw [← Finset.card_image_of_injective _ σ.injective, h, hc]
  refine ⟨((tet T).symm σ, ⟨_, hc'⟩), Equiv.apply_symm_apply _ _, ?_⟩
  rw [vertices_edgeOf, Equiv.apply_symm_apply, h]

/-- Edges of two tetrahedra that are the same edge of the complex are glued, when the tetrahedra
have a further vertex in common. -/
lemma mk_eq_mk_of_mem {x y : (triangulation T).Tet × TetEdge} (h : edgeOf T x = edgeOf T y) {v : V}
    (hv : v ∉ (edgeOf T x).vertices) (hx : v ∈ (tet T x.1).vertices)
    (hy : v ∈ (tet T y.1).vertices) :
    (Quot.mk _ x : (triangulation T).Edge) = Quot.mk _ y := by
  have hi (x : (triangulation T).Tet × TetEdge) := Finset.image_injective (tet T x.1).injective
  have hxy : x.2.1.image (tet T x.1).1 = y.2.1.image (tet T y.1).1 := by
    rw [← vertices_edgeOf, ← vertices_edgeOf, h]
  by_cases ht : x.1 = y.1
  · refine congrArg _ (Prod.ext ht (Subtype.ext (hi x (hxy.trans ?_))))
    rw [ht]
  have hsub (x : (triangulation T).Tet × TetEdge) (hx : v ∈ (tet T x.1).vertices) :
      insert v (edgeOf T x).vertices ⊆ (tet T x.1).vertices := by
    refine Finset.insert_subset hx ?_
    rw [vertices_edgeOf]
    exact Finset.image_subset_image (Finset.subset_univ _)
  have hc : (insert v (edgeOf T x).vertices).card = 3 := by
    rw [Finset.card_insert_of_notMem hv, OrderedSimplicialComplex.Simplex.card_vertices]
  obtain ⟨i, hx'⟩ := exists_vertices_face T _ (hsub x hx) hc
  obtain ⟨i', hy'⟩ := exists_vertices_face T _ (hsub y hy) (h ▸ hc)
  have hf : (tet T x.1).face i = (tet T y.1).face i' :=
    OrderedSimplicialComplex.Simplex.eq_of_vertices_eq (by rw [hx', hy', h])
  have hp : (triangulation T).partner (x.1, i) = (y.1, i') := by
    refine (side T).injective ((side_partner T _).trans (Prod.ext hf ?_))
    refine (Bool.eq_not.2 fun h' => ht ?_).symm
    exact (Prod.mk.inj
      ((side T).injective (a₁ := (x.1, i)) (a₂ := (y.1, i')) (Prod.ext hf h'.symm))).1
  have hi' : i ∉ x.2.1 := fun h => by
    have h' := Finset.mem_insert_of_mem (b := v)
      (vertices_edgeOf T x ▸ Finset.mem_image_of_mem (tet T x.1).1 h)
    rw [← hx', OrderedSimplicialComplex.Simplex.vertices_face] at h'
    exact Finset.notMem_erase _ _ h'
  obtain ⟨p, q, hpq, hx2⟩ := Finset.card_eq_two.1 x.2.2
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (x := p) (y := i) (by rintro rfl; simp [hx2] at hi')
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (x := q) (y := i) (by rintro rfl; simp [hx2] at hi')
  refine Quot.sound ⟨i, j, k, isClosed_triangulation T _, by rw [hp], hx2, hi y ?_⟩
  rw [← hxy, hx2, hp]
  have hf' (l : Fin 3) : (tet T x.1).1 (i.succAbove l) = (tet T y.1).1 (i'.succAbove l) :=
    congrArg (fun f => f.1 l) hf
  simp only [Finset.image_insert, Finset.image_singleton, hf']

/-- Two adjacent vertices of the link of an edge span a tetrahedron with this edge. -/
lemma exists_edgeOf_eq {a : T.Simplex 1}
    {v u : SimplicialComplex.linkVertices T.toAbstractSimplicialComplex a.vertices}
    (h : (SimplicialComplex.linkGraph T.toAbstractSimplicialComplex a.vertices).Adj v u) :
    ∃ x, edgeOf T x = a ∧ v.1 ∈ (tet T x.1).vertices ∧ u.1 ∈ (tet T x.1).vertices := by
  obtain ⟨hne, h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
  have hb : insert v.1 (insert u.1 a.vertices) ∈ T.faces :=
    h.elim id fun h => Finset.insert_comm v.1 u.1 a.vertices ▸ h
  obtain ⟨σ, hσ⟩ := OrderedSimplicialComplex.exists_simplex (n := 3)
    (K := T.toOrderedSimplicialComplex) hb (by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem u.2.1, a.card_vertices]
      rw [Finset.mem_insert, not_or]
      exact ⟨fun h => hne (Subtype.ext h), v.2.1⟩)
  obtain ⟨x, rfl, hx⟩ := exists_vertices_edgeOf T σ (a := a.vertices) (by
    rw [hσ]
    exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)) a.card_vertices
  exact ⟨x, OrderedSimplicialComplex.Simplex.eq_of_vertices_eq hx, by simp [hσ], by simp [hσ]⟩

/-- The edges of tetrahedra that are one edge of the complex are all glued, since the tetrahedra
go round this edge. -/
lemma mk_eq_mk {x y : (triangulation T).Tet × TetEdge} (h : edgeOf T x = edgeOf T y) :
    (Quot.mk _ x : (triangulation T).Edge) = Quot.mk _ y := by
  obtain ⟨a, ha⟩ : ∃ a, edgeOf T x = a := ⟨_, rfl⟩
  have key (v w : SimplicialComplex.linkVertices T.toAbstractSimplicialComplex a.vertices)
      (p : (SimplicialComplex.linkGraph T.toAbstractSimplicialComplex a.vertices).Walk v w) :
      ∀ x y : (triangulation T).Tet × TetEdge, edgeOf T x = a → edgeOf T y = a →
        v.1 ∈ (tet T x.1).vertices → w.1 ∈ (tet T y.1).vertices →
          (Quot.mk _ x : (triangulation T).Edge) = Quot.mk _ y := by
    induction p with
    | @nil v => exact fun x y hx hy => mk_eq_mk_of_mem T (hx.trans hy.symm) (hx ▸ v.2.1)
    | @cons v u w hvu p ih =>
      intro x y hx hy hv hw
      obtain ⟨z, hz, hvz, huz⟩ := exists_edgeOf_eq T hvu
      exact (mk_eq_mk_of_mem T (hx.trans hz.symm) (hx ▸ v.2.1) hv hvz).trans (ih z y hz hy huz hw)
  have hlink {x : (triangulation T).Tet × TetEdge} (hx : edgeOf T x = a) :
      ∃ v : SimplicialComplex.linkVertices T.toAbstractSimplicialComplex a.vertices,
        v.1 ∈ (tet T x.1).vertices := by
    obtain ⟨v, hv, hv'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := a.vertices) (t := (tet T x.1).vertices)
      (by simp [OrderedSimplicialComplex.Simplex.card_vertices])
    refine ⟨⟨v, hv', (T.isRelLowerSet_faces (tet T x.1).2.2).2
      (Finset.insert_subset hv ?_) (Finset.insert_nonempty _ _)⟩, hv⟩
    rw [← hx, vertices_edgeOf]
    exact Finset.image_subset_image (Finset.subset_univ _)
  obtain ⟨v, hv⟩ := hlink ha
  obtain ⟨w, hw⟩ := hlink (h ▸ ha)
  obtain ⟨p⟩ := (T.isSingularManifold.edge_link_connected a.vertices a.2.2
    a.card_vertices).preconnected v w
  exact key v w p x y ha (h ▸ ha) hv hw

/-- Every edge of the complex is an edge of a tetrahedron. -/
lemma edgeOf_surjective : Function.Surjective (edgeOf T) := fun a => by
  obtain ⟨v⟩ := (T.isSingularManifold.edge_link_connected a.vertices a.2.2 a.card_vertices).nonempty
  obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero
    (T.isSingularManifold.edge_link_degree a.vertices a.2.2 a.card_vertices v ▸ two_ne_zero)
  obtain ⟨x, hx, -⟩ := exists_edgeOf_eq T hu
  exact ⟨x, hx⟩

/-- **The edges** of the glued tetrahedra are those of the complex. -/
def edgeEquiv : (triangulation T).Edge ≃ T.Simplex 1 :=
  Equiv.ofBijective (Quot.lift (edgeOf T) fun _ _ => edgeOf_eq_of_edgeStep T)
    ⟨by rintro ⟨x⟩ ⟨y⟩ h; exact mk_eq_mk T h, fun a => by
      obtain ⟨x, hx⟩ := edgeOf_surjective T a
      exact ⟨Quot.mk _ x, hx⟩⟩

end Published3.Links.GluedManifold

end
