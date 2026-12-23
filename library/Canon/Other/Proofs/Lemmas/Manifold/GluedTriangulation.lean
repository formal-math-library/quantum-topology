import Canon.Other.Proofs.Manifold.GluedTriangulation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Faces and edges of gluings of tetrahedra

Every face of the glued complex consists of two faces of tetrahedra, and each edge lies on the
faces as often as on the tetrahedra. The glued space is compact.
-/

namespace Canon

open Finset

namespace TetrahedralGluing

variable (T : TetrahedralGluing)

/-- The edges of two glued faces agree, up to the order in which they are listed. -/
theorem exists_faceEdge_partner (f : T.Tetrahedron × Fin 4) :
    ∃ π : Equiv.Perm (Fin 3), ∀ l, T.faceEdge f l = T.faceEdge (T.partner f) (π l) := by
  let e : {x // x ≠ f.2} ≃ {x // x ≠ (T.partner f).2} :=
    (T.vertexMap f).subtypeEquiv fun x =>
      not_congr ⟨fun h => h ▸ T.vertexMap_opposite f,
        fun h => (T.vertexMap f).injective (h.trans (T.vertexMap_opposite f).symm)⟩
  let π := ((finSuccAboveEquiv f.2).trans e).trans (finSuccAboveEquiv (T.partner f).2).symm
  have key : ∀ l, (T.partner f).2.succAbove (π l) = T.vertexMap f (f.2.succAbove l) := fun l =>
    congrArg Subtype.val
      ((finSuccAboveEquiv (T.partner f).2).apply_symm_apply (e (finSuccAboveEquiv f.2 l)))
  have pairs : ∀ (π : Equiv.Perm (Fin 3)) (l : Fin 3),
      s(π (l.succAbove 0), π (l.succAbove 1)) = s((π l).succAbove 0, (π l).succAbove 1) := by
    decide
  refine ⟨π, fun l => Quot.sound ⟨f.2, ?_, rfl, ?_⟩⟩
  · exact fun h => (Sym2.mem_iff.mp h).elim (fun h => Fin.succAbove_ne _ _ h.symm)
      fun h => Fin.succAbove_ne _ _ h.symm
  · simp only [Sym2.map_mk, ← key]
    exact (congrArg (Sym2.map (T.partner f).2.succAbove) (pairs π l)).symm

/-- A corner is truncated exactly when its vertex is ideal. -/
theorem isIdeal_vertex_iff (t : T.Tetrahedron) (v : Fin 4) :
    (T.vertex t v).IsIdeal ↔ T.IsIdealCorner t v := by
  refine ⟨fun ⟨t', v', h, hi⟩ => ?_, fun h => ⟨t, v, rfl, h⟩⟩
  have key : ∀ a b, Relation.EqvGen T.VertexRel a b →
      (T.IsIdealCorner a.1 a.2 ↔ T.IsIdealCorner b.1 b.2) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨i, hi, rfl⟩ := hab
      exact T.isIdealCorner_glue (a.1, i) a.2 (Ne.symm hi)
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  exact (key _ _ (Quot.eqvGen_exact h)).mp hi

theorem face_eq_iff (f g : T.Tetrahedron × Fin 4) :
    T.face f = T.face g ↔ g = f ∨ g = T.partner f := by
  constructor
  · have key : ∀ a b, Relation.EqvGen (fun x y => y = T.partner x) a b →
        b = a ∨ b = T.partner a := by
      intro a b h
      induction h with
      | rel a b h => exact Or.inr h
      | refl a => exact Or.inl rfl
      | symm a b _ ih =>
        rcases ih with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (T.partner_partner a).symm
      | trans a b c _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | rfl <;> rcases ih₂ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (T.partner_partner a)
    exact fun h => key f g (Quot.eqvGen_exact h)
  · rintro (rfl | rfl)
    · rfl
    · exact Quot.sound rfl

/-- A function on the faces of the tetrahedra which descends to the glued complex has as product
the square of the product over the faces of the complex. -/
theorem prod_face_sq {M : Type*} [CommMonoid M] (F : T.Face → M) :
    (∏ f, F f) * ∏ f, F f = ∏ p : T.Tetrahedron × Fin 4, F (T.face p) := by
  classical
  rw [← Finset.prod_mul_distrib,
    ← Finset.prod_fiberwise univ T.face fun p => F (T.face p)]
  refine Finset.prod_congr rfl fun f _ => ?_
  obtain ⟨a, rfl⟩ : ∃ a, T.face a = f := Quot.exists_rep f
  have hs : univ.filter (fun p => T.face p = T.face a) = {a, T.partner a} := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    exact eq_comm.trans (T.face_eq_iff a p)
  rw [hs, Finset.prod_pair (T.partner_ne a).symm,
    show T.face (T.partner a) = T.face a from
      ((T.face_eq_iff a _).mpr (Or.inr rfl)).symm]

/-- The edges of a face of the glued complex, with multiplicity. -/
def faceEdges : T.Face → Multiset T.Edge :=
  Quot.lift (fun f => (univ : Finset (Fin 3)).val.map (T.faceEdge f)) fun f g h => by
    obtain ⟨π, hπ⟩ := T.exists_faceEdge_partner f
    subst h
    rw [show T.faceEdge f = T.faceEdge (T.partner f) ∘ π from funext hπ, ← Multiset.map_map,
      Multiset.map_univ_val_equiv]

/-- The six edges of a tetrahedron, with multiplicity. -/
def tetrahedronEdges (t : T.Tetrahedron) : Multiset T.Edge :=
  {T.edge t 0 1, T.edge t 0 2, T.edge t 1 2, T.edge t 2 3, T.edge t 1 3, T.edge t 0 3}

theorem faceEdge_zero (t : T.Tetrahedron) :
    T.faceEdge (t, 0) 0 = T.edge t 2 3 ∧ T.faceEdge (t, 0) 1 = T.edge t 1 3 ∧
      T.faceEdge (t, 0) 2 = T.edge t 1 2 :=
  ⟨rfl, rfl, rfl⟩

theorem faceEdge_one (t : T.Tetrahedron) :
    T.faceEdge (t, 1) 0 = T.edge t 2 3 ∧ T.faceEdge (t, 1) 1 = T.edge t 0 3 ∧
      T.faceEdge (t, 1) 2 = T.edge t 0 2 :=
  ⟨rfl, rfl, rfl⟩

theorem faceEdge_two (t : T.Tetrahedron) :
    T.faceEdge (t, 2) 0 = T.edge t 1 3 ∧ T.faceEdge (t, 2) 1 = T.edge t 0 3 ∧
      T.faceEdge (t, 2) 2 = T.edge t 0 1 :=
  ⟨rfl, rfl, rfl⟩

theorem faceEdge_three (t : T.Tetrahedron) :
    T.faceEdge (t, 3) 0 = T.edge t 1 2 ∧ T.faceEdge (t, 3) 1 = T.edge t 0 2 ∧
      T.faceEdge (t, 3) 2 = T.edge t 0 1 :=
  ⟨rfl, rfl, rfl⟩

/-- Each edge lies on the faces of the complex as often as on the tetrahedra. -/
theorem sum_faceEdges : ∑ f, T.faceEdges f = ∑ t, T.tetrahedronEdges t := by
  classical
  have h : (∑ f, T.faceEdges f) + ∑ f, T.faceEdges f =
      ∑ p : T.Tetrahedron × Fin 4, T.faceEdges (T.face p) :=
    T.prod_face_sq (M := Multiplicative (Multiset T.Edge))
      fun f => Multiplicative.ofAdd (T.faceEdges f)
  have h' : ∀ t : T.Tetrahedron, ∑ i : Fin 4, T.faceEdges (T.face (t, i)) =
      T.tetrahedronEdges t + T.tetrahedronEdges t := fun t => by
    rw [Fin.sum_univ_four]
    ext e
    simp [face, faceEdges, tetrahedronEdges, Fin.univ_val_map, List.ofFn_succ, List.count_cons,
      List.count_nil, faceEdge_zero,
      faceEdge_one, faceEdge_two, faceEdge_three, Multiset.count_cons, Multiset.count_singleton,
      @eq_comm _ e]
    omega
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun t _ => h' t, Finset.sum_add_distrib] at h
  ext e
  have := congrArg (Multiset.count e) h
  simp only [Multiset.count_add] at this
  omega

/-- Gluing of points is symmetric. -/
theorem pointRel_symm {p q : T.TruncatedPieces} (h : T.PointRel p q) : T.PointRel q p := by
  obtain ⟨i, h0, h1, h2⟩ := h
  have hf : T.partner (p.1.1, i) = (q.1.1, (T.partner (p.1.1, i)).2) := Prod.ext h1.symm rfl
  refine ⟨(T.partner (p.1.1, i)).2, ?_, ?_, fun v => ?_⟩
  · rw [← T.vertexMap_opposite (p.1.1, i), h2, h0]
  · rw [← hf, T.partner_partner]
  · rw [← hf, T.vertexMap_partner, ← h2, Equiv.apply_symm_apply]

/-- The glued space is compact. -/
theorem compactSpace_gluedSpace : CompactSpace T.GluedSpace := by
  have : CompactSpace (Σ _ : T.Tetrahedron, stdSimplex ℝ (Fin 4)) := by
    have : CompactSpace (stdSimplex ℝ (Fin 4)) :=
      isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin 4))
    infer_instance
  have hc : IsClosed {p : Σ _ : T.Tetrahedron, stdSimplex ℝ (Fin 4) |
      ∀ v, T.IsIdealCorner p.1 v → (p.2 : Fin 4 → ℝ) v ≤ 2 / 3} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun v => isClosed_sigma_iff.mpr fun t => ?_
    by_cases hv : T.IsIdealCorner t v
    · simpa [hv] using isClosed_le (f := fun x : stdSimplex ℝ (Fin 4) => (x : Fin 4 → ℝ) v)
        ((continuous_apply v).comp continuous_subtype_val) (continuous_const (y := (2 / 3 : ℝ)))
    · simp [hv]
  have : CompactSpace T.TruncatedPieces := isCompact_iff_compactSpace.mp hc.isCompact
  exact Quot.compactSpace

end TetrahedralGluing

namespace GluedTriangulation

variable {M : Type*} [TopologicalSpace M] (T : GluedTriangulation M)

/-- The truncation triangles of a triangulation make up the boundary. -/
theorem image_truncationTriangles :
    T.homeomorph '' T.truncationTriangles = manifoldBoundary 3 M :=
  T.boundaryHomeomorph.2.2

end GluedTriangulation

end Canon
