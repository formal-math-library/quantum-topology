/-
The index sum depends only on the peripheral class of an essential multicurve.
-/
import Canon.Lemmas.ThreeDIndex.Homology.CuspDarts
import Canon.Lemmas.ThreeDIndex.LatticeSum

/-!
# Homology invariance of the index sum

Two multicurves of one class have signed corner numbers that differ by weights `u` of the
vertices and `κ` of the triangles of the cusps.  Their turning numbers then differ by the row of
the edge weights that sum `u` over the two ends and by a constant in every tetrahedron, so the
summands differ by the power `2 ∑ u + ∑ κ` of `-q^(1/2)`, which is zero for essential multicurves.
-/

noncomputable section

open Finset Equiv HahnSeries

namespace TuraevViro.GluedTetrahedra

open ThreeDIndex

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The ordering with the first two vertices and the last two exchanged. -/
theorem filter_leadingEdge : ∀ π : Perm (Fin 4), Perm.sign π = 1 →
    ({σ | Perm.sign σ = 1 ∧ leadingEdge σ = leadingEdge π} : Finset (Perm (Fin 4))) =
      {π, π * (swap 0 1 * swap 2 3)} := by
  decide +kernel

/-- The even orderings with a given type of first edge start once at every vertex. -/
theorem card_filter_start : ∀ (j : Fin 3) (a : Fin 4),
    #{π : Perm (Fin 4) | (Perm.sign π = 1 ∧ (leadingEdge π).parameterIndex = j) ∧ π 0 = a} = 1 := by
  decide +kernel

/-- Every edge of a tetrahedron is the first edge of an even ordering. -/
theorem exists_leadingEdge_eq : ∀ x : TetEdge, ∃ π : Perm (Fin 4),
    Perm.sign π = 1 ∧ leadingEdge π = x := by
  decide +kernel

open Classical in
/-- Corner numbers made of vertex and triangle weights turn, in every tetrahedron, like the row of
the edge weights and a constant. -/
theorem sum_cornerWeight_eq (h : T.IsOrientedIdeal) (u : T.CuspVertex → ℤ)
    (κ : T.Tet × Fin 4 → ℤ) (t : T.Tet) (j : Fin 3) :
    ∑ π : Perm (Fin 4) with Perm.sign π = 1 ∧ (leadingEdge π).parameterIndex = j,
        (T.vertexWeight u t (π 0) (π 1) + κ (t, π 0)) =
      ∑ e, (∑ v with CuspVertex.edge T v = e, u v) * (T.edgeCount e t j : ℤ) +
        ∑ a, κ (t, a) := by
  rw [sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [sum_mul_edgeCount_eq_sum_tetEdge, ← sum_fiberwise_of_maps_to
      (s := ({π | Perm.sign π = 1 ∧ (leadingEdge π).parameterIndex = j} : Finset (Perm (Fin 4))))
      (g := leadingEdge) (t := ({s | s.parameterIndex = j} : Finset TetEdge))
      (fun π hπ => by simpa using (mem_filter.1 hπ).2.2)]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨π, hπ, rfl⟩ := exists_leadingEdge_eq x
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [filter_filter, filter_congr (q := fun σ => Perm.sign σ = 1 ∧ leadingEdge σ = leadingEdge π)
      fun σ _ => ⟨fun e => ⟨e.1.1, e.2⟩, fun e => ⟨⟨e.1, e.2 ▸ hx⟩, e.2⟩⟩]
    have hne : π 0 ≠ π 1 := π.injective.ne (by decide)
    have hedge : T.edge t (leadingEdge π) =
        CuspVertex.edge T (T.vertexAt ⟨(t, π 0, π 1), hne⟩) := by
      rw [CuspVertex.edge_vertexAt]
      rfl
    rw [hedge, CuspVertex.filter_edge, sum_pair (CuspVertex.opposite_ne h _).symm,
      filter_leadingEdge π hπ, sum_pair]
    · simp only [vertexWeight, Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
        show swap (2 : Fin 4) 3 1 = 1 by decide, swap_apply_left, swap_apply_right, dif_pos hne,
        dif_pos hne.symm]
      rfl
    · intro e
      have h0 := congrArg (fun σ : Perm (Fin 4) => σ 0) e
      simp [Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide, hne] at h0
  · rw [← sum_fiberwise_of_maps_to (g := fun π : Perm (Fin 4) => π 0) (t := univ)
      fun _ _ => mem_univ _]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_congr rfl (g := fun _ => κ (t, a)) fun π hπ => by rw [(mem_filter.1 hπ).2],
      sum_const, filter_filter, card_filter_start, one_smul]

open Classical in
/-- A row of turning numbers changes by the row of the edge weights and a constant in every
tetrahedron when the corner numbers change by vertex and triangle weights. -/
theorem turningNumber_eq_add (h : T.IsOrientedIdeal) (γ γ' : T.NormalMulticurve)
    (u : T.CuspVertex → ℤ) (κ : T.Tet × Fin 4 → ℤ)
    (hturn : ∀ s : T.Wedge, γ'.cornerTurning s.1 (s.2.1 0) (s.2.1 1) =
      γ.cornerTurning s.1 (s.2.1 0) (s.2.1 1) + u (T.vertexAt (Wedge.corner T s)) +
        κ (s.1, s.2.1 0)) (t : T.Tet) (j : Fin 3) :
    γ'.turningNumber t j = γ.turningNumber t j +
      ∑ e, (∑ v with CuspVertex.edge T v = e, u v) * (T.edgeCount e t j : ℤ) +
        ∑ a, κ (t, a) := by
  rw [add_assoc, ← sum_cornerWeight_eq h u κ, NormalMulticurve.turningNumber,
    NormalMulticurve.turningNumber, ← sum_add_distrib]
  refine sum_congr rfl fun π hπ => ?_
  have h' := hturn (t, ⟨π, (mem_filter.1 hπ).2.1⟩)
  rw [vertexWeight, dif_pos (π.injective.ne (by decide : (0 : Fin 4) ≠ 1)), ← add_assoc]
  exact h'

open Classical in
/-- Essential multicurves of one class have summands that correspond by a shift of the edge
weights. -/
theorem IsTorusCusped.exists_indexSummand_eq (hT : T.IsTorusCusped) {γ γ' : T.NormalMulticurve}
    (hγ : γ.IsEssential) (hγ' : γ'.IsEssential) (hx : γ.homologyClass = γ'.homologyClass) :
    ∃ K : T.Edge → ℤ, ∀ k,
      T.indexSummand γ'.turningNumber k = T.indexSummand γ.turningNumber (k + K) := by
  have hmem := QuotientAddGroup.eq.1 hx
  rw [AddSubgroup.mem_addSubgroupOf] at hmem
  obtain ⟨u, hu⟩ := hmem
  -- what is left after the vertex weights is constant around a triangle
  let z : T.Wedge → ℤ := fun s => γ'.cornerTurning s.1 (s.2.1 0) (s.2.1 1) -
    γ.cornerTurning s.1 (s.2.1 0) (s.2.1 1) - u (T.vertexAt (Wedge.corner T s))
  have hz : ∀ s : T.Wedge, z (turnWedge s) = z (turnWedge (turnWedge s)) := fun s => by
    have h' := congrFun (congrFun (congrFun hu s.1) (s.2.1 0)) (s.2.1 1)
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply] at h'
    rw [sideFlux_eq _ _ _ s.2.2, sideFlux_eq _ _ _ s.2.2, sideFlux_eq _ _ _ s.2.2, vertexWeight,
      vertexWeight, dif_pos (s.2.1.injective.ne (by decide : (0 : Fin 4) ≠ 2)),
      dif_pos (s.2.1.injective.ne (by decide : (0 : Fin 4) ≠ 3))] at h'
    simp only [z, turnWedge, Equiv.coe_fn_mk, Wedge.corner, Perm.mul_apply, turnCycle_zero,
      turnCycle_one, turnCycle_two]
    linarith
  have hzz : ∀ s : T.Wedge, z (turnWedge s) = z s := fun s => by
    have h3 := (cuspDarts hT.1).next_three s
    change turnWedge (turnWedge (turnWedge s)) = s at h3
    have h' := hz (turnWedge s)
    rw [h3] at h'
    exact (hz s).trans h'
  let κ : T.Tet × Fin 4 → ℤ := fun x =>
    z (Function.surjInv (cuspDarts hT.1).tri_surjective x)
  have hκ : ∀ s : T.Wedge, κ (s.1, s.2.1 0) = z s := fun s => by
    rcases (cuspDarts hT.1).eq_of_tri_eq s (Function.surjInv (cuspDarts hT.1).tri_surjective
      ((cuspDarts hT.1).tri s)) (Function.surjInv_eq _ _).symm with e | e | e <;>
        change z (Function.surjInv _ ((cuspDarts hT.1).tri s)) = _ <;> rw [e]
    · exact hzz s
    · exact (hzz _).trans (hzz s)
  have hturn : ∀ s : T.Wedge, γ'.cornerTurning s.1 (s.2.1 0) (s.2.1 1) =
      γ.cornerTurning s.1 (s.2.1 0) (s.2.1 1) + u (T.vertexAt (Wedge.corner T s)) +
        κ (s.1, s.2.1 0) := fun s => by
    rw [hκ]
    simp only [z]
    ring
  have hbal : 2 * ∑ v, u v + ∑ x, κ x = 0 :=
    DartSurface.two_mul_sum_add_sum_eq_zero hT.isFlat_cuspDarts
      (A := γ.toCurves hT.1) (B := γ'.toCurves hT.1)
      (hγ.isEssential_toCurves hT.1) (hγ'.isEssential_toCurves hT.1) u κ fun s => by
        rw [NormalMulticurve.turn_toCurves, NormalMulticurve.turn_toCurves, hturn]
        rfl
  refine ⟨fun e => ∑ v with CuspVertex.edge T v = e, u v, fun k => ?_⟩
  set K : T.Edge → ℤ := fun e => ∑ v with CuspVertex.edge T v = e, u v
  have hrow : ∀ t j, T.weightedRow k γ'.turningNumber t j =
      T.weightedRow (k + K) γ.turningNumber t j + ∑ a, κ (t, a) := fun t j => by
    simp only [weightedRow, turningNumber_eq_add hT.1 γ γ' u κ hturn t j, Pi.add_apply, add_mul,
      sum_add_distrib, K]
    ring
  simp only [indexSummand, hrow, symmetricIndex_add, prod_mul_distrib, prod_negVarPow]
  rw [← mul_assoc, ← negVarPow_add]
  congr 2
  have hK : ∑ e, K e = ∑ v, u v := sum_fiberwise _ _ _
  rw [sum_neg_distrib, ← Fintype.sum_prod_type' (fun t a => κ (t, a))]
  simp only [Pi.add_apply, sum_add_distrib, hK, Prod.mk.eta]
  linarith

/-- Rows whose summands correspond by a shift of the edge weights have the same index sums. -/
theorem IsIndexSum.of_shift {ω ω' : T.Tet → Fin 3 → ℤ} {K : T.Edge → ℤ}
    (hK : ∀ k, T.indexSummand ω' k = T.indexSummand ω (k + K)) {I : LaurentSeries ℤ}
    (hI : T.IsIndexSum ω I) : T.IsIndexSum ω' I := by
  intro r hr
  set c : (T.Edge → ℤ) ⧸ T.cuspLattice := QuotientAddGroup.mk K
  obtain ⟨s, hs, hsum⟩ := hI (fun x => r (x - c) + K) fun x => by
    rw [QuotientAddGroup.mk_add, hr, sub_add_cancel]
  refine ⟨SummableFamily.Equiv (Equiv.subRight c) s, fun x => ?_, by
    rw [SummableFamily.hsum_equiv, hsum]⟩
  rw [SummableFamily.Equiv_toFun, Equiv.subRight_symm_apply, hs, add_sub_cancel_right, hK]

/-- **Homology invariance:** essential multicurves of one class have the same index sums. -/
theorem IsTorusCusped.isIndexSum_of_homologyClass_eq (hT : T.IsTorusCusped)
    {γ γ' : T.NormalMulticurve} (hγ : γ.IsEssential) (hγ' : γ'.IsEssential)
    (hx : γ.homologyClass = γ'.homologyClass) {I : LaurentSeries ℤ}
    (hI : T.IsIndexSum γ.turningNumber I) : T.IsIndexSum γ'.turningNumber I :=
  let ⟨_, hK⟩ := hT.exists_indexSummand_eq hγ hγ' hx
  hI.of_shift hK

end TuraevViro.GluedTetrahedra

end
