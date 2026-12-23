import Canon.Lemmas.ThreeDIndex.EdgeEnds
import Canon.Lemmas.ThreeDIndex.EdgeLift
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.Induced
import Canon.Published3.CombinatorialMap.NormalMulticurve
import Canon.Lemmas.Links3.CombinatorialMap.UnionOfTori
import Canon.Published3.ThreeDIndex.CuspMap

/-!
# The combinatorial map of the cusps

The normal multicurves on the combinatorial map of the cusps are the normal multicurves on the
truncation triangles, its components are the cusps, and it is a union of tori exactly when the
triangulation has torus cusps.
-/

open TuraevViro Equiv

namespace Published3.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The number of arcs at each corner, indexed by the vertices. -/
noncomputable def cornerArcs (arcs : T.Tet × alternatingGroup (Fin 4) → List Bool) (t : T.Tet)
    (a c : Fin 4) : List Bool :=
  if h : a ≠ c then arcs ((cuspCorner T).symm ⟨(t, a, c), h⟩) else []

theorem cornerArcs_apply (arcs : T.Tet × alternatingGroup (Fin 4) → List Bool)
    (x : T.Tet × alternatingGroup (Fin 4)) : cornerArcs arcs x.1 (x.2.1 0) (x.2.1 1) = arcs x := by
  have h : x.2.1 0 ≠ x.2.1 1 := x.2.1.injective.ne (by decide)
  rw [cornerArcs, dif_pos h]
  congr 1
  exact (Equiv.symm_apply_eq _).2 rfl

theorem cornerArcs_of (A : T.Tet → Fin 4 → Fin 4 → List Bool) (hA : ∀ t a, A t a a = []) :
    cornerArcs (fun x => A x.1 (x.2.1 0) (x.2.1 1)) = A := by
  funext t a c
  by_cases h : a = c
  · subst h
    exact (dif_neg (not_not.2 rfl)).trans (hA t a).symm
  · obtain ⟨π, hπ, rfl, rfl⟩ := TuraevViro.GluedTetrahedra.exists_even_ordering a c h
    exact cornerArcs_apply _ (t, ⟨π, Perm.mem_alternatingGroup.2 hπ⟩)

theorem dual_rot_cuspMap (hT : T.IsOrientedIdeal) :
    (cuspMap hT).dual.rot = (cuspTurn T).symm := by
  show (cuspFlip hT * cuspTurn T)⁻¹ * cuspFlip hT = _
  rw [mul_inv_rev, inv_mul_cancel_right]
  rfl

theorem sideCrossings_cuspMap (hT : T.IsOrientedIdeal)
    (arcs : T.Tet × alternatingGroup (Fin 4) → List Bool) (x : T.Tet × alternatingGroup (Fin 4)) :
    TuraevViro.GluedTetrahedra.sideCrossings (cornerArcs arcs) x.1
      (x.2.1 * (swap 1 2 * swap 2 3)) =
    (CombinatorialMap.sideCrossings (cuspMap hT) arcs x).reverse := by
  have h1 := cornerArcs_apply arcs x
  have h2 := cornerArcs_apply arcs ((cuspTurn T).symm x)
  have h3 : ((cuspTurn T).symm x).2.1 0 = x.2.1 0 := congrArg x.2.1 (by decide)
  have h4 : ((cuspTurn T).symm x).2.1 1 = x.2.1 3 := congrArg x.2.1 (by decide)
  rw [h3, h4] at h2
  rw [CombinatorialMap.sideCrossings, dual_rot_cuspMap, List.reverse_append, List.reverse_reverse,
    ← List.map_reverse, ← h1, ← h2]
  rfl

theorem mul_swap_mul (g ρ : Perm (Fin 4)) : g * ρ * swap 1 3 * (swap 1 2 * swap 2 3) =
    g * (ρ * (swap 1 2 * swap 2 3)) * swap 2 3 := by
  have h : swap 1 3 * (swap 1 2 * swap 2 3) = swap 1 2 * swap 2 3 * swap (2 : Fin 4) 3 := by decide
  rw [mul_assoc, h]
  simp only [mul_assoc]

/-- The normal multicurves on the combinatorial map of the cusps are those of the library on the
truncation triangles. -/
noncomputable def normalMulticurveEquiv (hT : T.IsOrientedIdeal) :
    CombinatorialMap.NormalMulticurve (cuspMap hT) ≃ T.NormalMulticurve where
  toFun γ :=
    { arcs := cornerArcs γ.arcs
      arcs_self := fun _ _ => dif_neg (not_not.2 rfl)
      arcs_ideal := fun t a _ h => absurd (hT.1 t a) h
      sign_perm := hT.2
      glue := fun f π hπ h1 => by
        let x : T.Tet × alternatingGroup (Fin 4) := ((T.side (f, false)).1,
          ⟨π * (swap 1 2 * swap 2 3)⁻¹, by
            rw [Perm.mem_alternatingGroup, Perm.sign_mul, hπ]; decide⟩)
        have hx : x.2.1 * (swap 1 2 * swap 2 3) = π := inv_mul_cancel_right _ _
        have h2 : x.2.1 2 = (T.side (f, false)).2 := (congrArg π (by decide)).trans h1
        have h3 : cuspFlip hT x = ((T.side (f, true)).1, ⟨T.perm f * x.2.1 * swap 1 3, by
            rw [Perm.mem_alternatingGroup, Perm.sign_mul, Perm.sign_mul, hT.2,
              Perm.mem_alternatingGroup.1 x.2.2, Perm.sign_swap (by decide)]
            rfl⟩) := by
          refine Prod.ext ?_ (Subtype.ext ?_)
          · show (T.neighbourSide _ (x.2.1 2)).1 = _
            rw [h2, T.neighbourSide_side_false]
          · show T.gluingPerm _ (x.2.1 2) * _ * _ = _
            rw [h2, T.gluingPerm_side_false]
        have h4 := sideCrossings_cuspMap hT γ.arcs x
        have h5 := sideCrossings_cuspMap hT γ.arcs (cuspFlip hT x)
        rw [show CombinatorialMap.sideCrossings (cuspMap hT) γ.arcs (cuspFlip hT x) = _ from
          γ.glue x, h3] at h5
        rw [hx] at h4
        have h6 := mul_swap_mul (T.perm f) x.2.1
        rw [hx] at h6
        rw [h4, List.reverse_reverse, ← h6]
        exact h5.trans (by rw [← List.map_reverse, List.reverse_reverse]) }
  invFun δ :=
    { arcs := fun x => δ.arcs x.1 (x.2.1 0) (x.2.1 1)
      glue := fun x => by
        have hA := cornerArcs_of δ.arcs δ.arcs_self
        have h4 := sideCrossings_cuspMap hT (fun x => δ.arcs x.1 (x.2.1 0) (x.2.1 1)) x
        have h5 := sideCrossings_cuspMap hT (fun x => δ.arcs x.1 (x.2.1 0) (x.2.1 1))
          (cuspFlip hT x)
        rw [hA] at h4 h5
        have h6 := δ.sideCrossings_neighbourSide x.1 (x.2.1 * (swap 1 2 * swap 2 3)) (by
          rw [Perm.sign_mul, Perm.mem_alternatingGroup.1 x.2.2]; decide)
        have h7 : (x.2.1 * (swap 1 2 * swap 2 3) : Perm (Fin 4)) 1 = x.2.1 2 :=
          congrArg x.2.1 (by decide)
        rw [h7, ← mul_swap_mul, h4] at h6
        refine List.reverse_injective ((h5.symm.trans h6).trans ?_)
        rw [TuraevViro.GluedTetrahedra.opposed, List.map_reverse, List.map_reverse] }
  left_inv γ := CombinatorialMap.NormalMulticurve.ext (funext (cornerArcs_apply γ.arcs))
  right_inv δ := TuraevViro.GluedTetrahedra.NormalMulticurve.ext (cornerArcs_of δ.arcs δ.arcs_self)

/-- The map of the cusps is a triangulation: all its faces are triangles. -/
theorem isTrivalent_dual_cuspMap (hT : T.IsOrientedIdeal) : (cuspMap hT).dual.IsTrivalent := by
  intro x
  rw [dual_rot_cuspMap]
  constructor
  · rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, Equiv.symm_apply_eq]
    refine Prod.ext rfl (Subtype.ext ?_)
    show x.2.1 = x.2.1 * (swap 1 2 * swap 2 3) * (swap 1 2 * swap 2 3) * (swap 1 2 * swap 2 3)
    rw [mul_assoc, mul_assoc]
    exact (mul_one x.2.1).symm.trans (congrArg (x.2.1 * ·) (by decide))
  · rw [Ne, Equiv.symm_apply_eq]
    intro h
    have h1 : x.2.1 1 = x.2.1 2 := congrArg (fun y => y.2.1 1) h
    exact absurd (x.2.1.injective h1) (by decide)

/-- Two sides of truncation triangles lie on one component of the surface when they lie on one
cusp. -/
theorem component_cuspMap_eq_iff (hT : T.IsOrientedIdeal) (x y : T.Tet × alternatingGroup (Fin 4)) :
    (cuspMap hT).component x = (cuspMap hT).component y ↔
      T.cuspAt x.1 (x.2.1 0) = T.cuspAt y.1 (y.2.1 0) := by
  have hflip (x : T.Tet × alternatingGroup (Fin 4)) :
      T.cuspAt (cuspFlip hT x).1 ((cuspFlip hT x).2.1 0) = T.cuspAt x.1 (x.2.1 0) :=
    T.cuspAt_neighbourSide (x.2.1.injective.ne (by decide))
  constructor
  · exact CombinatorialMapB.eq_of_component_eq (M := cuspMap hT)
      (fun x => T.cuspAt x.1 (x.2.1 0)) (fun x => hflip (cuspTurn T x)) hflip
  · let g : T.Cusp → (cuspMap hT).Component := Quot.lift
      (fun z => (cuspMap hT).component (Function.surjInv (cuspMap hT).face_surjective z)) <| by
      rintro ⟨t, a⟩ z ⟨f, rfl, ha, rfl⟩
      obtain ⟨π, hπ, rfl, h1⟩ := TuraevViro.GluedTetrahedra.exists_even_ordering a _ ha
      let x : T.Tet × alternatingGroup (Fin 4) := ((T.side (f, false)).1,
        ⟨π * (swap 1 2 * swap 2 3)⁻¹, by rw [Perm.mem_alternatingGroup, Perm.sign_mul, hπ]; decide⟩)
      have h2 : x.2.1 2 = (T.side (f, false)).2 := (congrArg π (by decide)).trans h1
      refine (CombinatorialMapB.component_eq_of_face_eq (y := x)
        (Function.surjInv_eq (cuspMap hT).face_surjective _)).trans
        (((cuspMap hT).component_flip x).symm.trans
          (CombinatorialMapB.component_eq_of_face_eq ?_))
      rw [Function.surjInv_eq (cuspMap hT).face_surjective]
      refine Prod.ext ?_ ?_
      · show (T.neighbourSide _ (x.2.1 2)).1 = _
        rw [h2, T.neighbourSide_side_false]
      · show T.gluingPerm _ (x.2.1 2) _ = _
        rw [h2, T.gluingPerm_side_false]
        rfl
    have hg (x : T.Tet × alternatingGroup (Fin 4)) :
        g (T.cuspAt x.1 (x.2.1 0)) = (cuspMap hT).component x :=
      CombinatorialMapB.component_eq_of_face_eq (Function.surjInv_eq (cuspMap hT).face_surjective _)
    intro h
    rw [← hg, ← hg, h]

open Classical in
/-- The component of a side has the vertices and the truncation triangles of its cusp. -/
theorem ncard_component_cuspMap (hT : T.IsOrientedIdeal) (x : T.Tet × alternatingGroup (Fin 4)) :
    ((cuspMap hT).vert '' {d | (cuspMap hT).component d = (cuspMap hT).component x}).ncard =
      Finset.card {v : T.CuspVertex | TuraevViro.GluedTetrahedra.CuspVertex.cusp T v =
        T.cuspAt x.1 (x.2.1 0)} ∧
    ((cuspMap hT).face '' {d | (cuspMap hT).component d = (cuspMap hT).component x}).ncard =
      Finset.card {z : T.Tet × Fin 4 | T.cuspAt z.1 z.2 = T.cuspAt x.1 (x.2.1 0)} := by
  simp only [component_cuspMap_eq_iff, ← Set.ncard_coe_finset]
  constructor <;> congr 1 <;> ext v <;>
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
  · refine ⟨?_, fun hv => ?_⟩
    · rintro ⟨d, hd, rfl⟩
      exact hd
    · obtain ⟨d, rfl⟩ := (cuspMap hT).vert_surjective v
      exact ⟨d, hv, rfl⟩
  · refine ⟨?_, fun hv => ?_⟩
    · rintro ⟨d, hd, rfl⟩
      exact hd
    · obtain ⟨d, rfl⟩ := (cuspMap hT).face_surjective v
      exact ⟨d, hv, rfl⟩

/-- An oriented ideal triangulation has torus cusps when the surface of its cusp triangulation is a
union of tori. -/
theorem isTorusCusped_iff :
    T.IsTorusCusped ↔ ∃ hT : T.IsOrientedIdeal, CombinatorialMap.IsUnionOfTori (cuspMap hT) := by
  refine ⟨fun h => ⟨h.1, ?_⟩, fun ⟨hT, h⟩ => ⟨hT, fun c => ?_⟩⟩
  · rw [CombinatorialMap.isUnionOfTori_iff_of_triangles _ (isTrivalent_dual_cuspMap h.1)]
    intro c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    have h1 := h.2 (T.cuspAt x.1 (x.2.1 0))
    rw [← (ncard_component_cuspMap h.1 x).1, ← (ncard_component_cuspMap h.1 x).2] at h1
    exact h1
  · rw [CombinatorialMap.isUnionOfTori_iff_of_triangles _ (isTrivalent_dual_cuspMap hT)] at h
    obtain ⟨z, rfl⟩ := Quot.exists_rep c
    obtain ⟨x, rfl⟩ := (cuspMap hT).face_surjective z
    have h1 := h ((cuspMap hT).component x)
    rw [(ncard_component_cuspMap hT x).1, (ncard_component_cuspMap hT x).2] at h1
    exact h1

/-- The edge at a vertex of the cusp triangulation is the one used in the proofs about the 3D
index. -/
theorem cuspVertexEdge_eq (v : T.CuspVertex) :
    cuspVertexEdge v = TuraevViro.GluedTetrahedra.CuspVertex.edge T v :=
  rfl

/-- Every edge of an oriented ideal triangulation ends at exactly two vertices of the cusp
triangulation. -/
theorem ncard_cuspVertexEdge (hT : T.IsOrientedIdeal) (e : T.Edge) :
    {v : T.CuspVertex | cuspVertexEdge v = e}.ncard = 2 := by
  classical
  obtain ⟨v, rfl⟩ := TuraevViro.GluedTetrahedra.CuspVertex.edge_surjective e
  have h := TuraevViro.GluedTetrahedra.CuspVertex.filter_edge v
  rw [← Finset.card_pair (TuraevViro.GluedTetrahedra.CuspVertex.opposite_ne hT v).symm, ← h,
    ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
  rfl

end Published3.GluedTetrahedra
