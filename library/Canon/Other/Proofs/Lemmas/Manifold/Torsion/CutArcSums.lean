import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoresTorsion
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CutRealComplex

/-!
# Arcs between the circles of a cut

The sum of the coefficients at the vertices of a circle vanishes on the boundaries of the edges of
the circles, and these sums determine a chain of vertices up to boundaries. So a cycle of the
cells off the circles, completed by edges of the circles, has as boundary the sums of its boundary
over the circles at the points of the circles.

## Main definitions

* `Canon.EulerSpider.CircleCut.circleSum`: the sum of a chain over the vertices of a circle.

## Main results

* `Canon.EulerSpider.CircleCut.circleSum_d_joinChain`
-/

noncomputable section

open Set Topology
open Canon.BasedChainComplex (joinChain subIncl)

namespace Canon.EulerSpider.CircleCut

open CellularChainComplex (realAugmentation)

variable {X : Type} [TopologicalSpace X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] [T2Space X] {x : X} {s : EulerSpider X x} {m : ℕ}
  {δ : Fin m → C(Circle, X)} (C : s.CircleCut δ)

open Classical in
/-- The sum of a chain of the vertices of the circles over those of one circle. -/
def circleSum (k : Fin m) : (Fin (C.circlePart.rank 0) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ v ∈ Finset.univ.filter fun v : Fin (C.circlePart.rank 0) =>
    cellCenter 0 (C.complex.order 0 ((C.split 0).symm (.inl v))) ∈ range (δ k), LinearMap.proj v

open Classical in
theorem circleSum_apply (k : Fin m) (v : Fin (C.circlePart.rank 0) → ℝ) :
    C.circleSum k v = ∑ i ∈ Finset.univ.filter fun i : Fin (C.circlePart.rank 0) =>
      cellCenter 0 (C.complex.order 0 ((C.split 0).symm (.inl i))) ∈ range (δ k), v i := by
  classical
  exact LinearMap.sum_apply ..

open Classical in
/-- The sum over a circle of the boundary of a chain of the other cells, by the incidence numbers
of the cells. -/
theorem circleSum_d_joinChain [Fintype (Cell X 0)] (k : Fin m)
    (z : (C.restPart.baseChange realAugmentation).Chains 1) :
    C.circleSum k (fun v => C.complex.realComplex.d 0 (joinChain (C := C.complex.realComplex)
        (A := C.circlePart.baseChange realAugmentation)
        (B := C.restPart.baseChange realAugmentation) C.split 1 (0, z))
      ((C.split 0).symm (.inl v))) =
    ∑ p ∈ Finset.univ.filter fun p : Cell X 0 => cellCenter 0 p ∈ range (δ k),
      ∑ t : Fin (C.restPart.rank 1),
        (cellIncidence (C.complex.order 1 ((C.split 1).symm (.inr t))) p : ℝ) * z t := by
  rw [circleSum_apply]
  refine Finset.sum_bij (fun v _ => C.complex.order 0 ((C.split 0).symm (.inl v)))
    (fun v hv => by simpa using hv) (fun v _ v' _ h => by simpa using h) (fun p hp => ?_)
    fun v _ => ?_
  · have hl : (C.split 0 ((C.complex.order 0).symm p)).isLeft := by
      rw [C.isLeft_split_iff, Equiv.apply_symm_apply, openCell_zero_eq]
      exact ⟨k, Set.singleton_subset_iff.2 (Finset.mem_filter.1 hp).2⟩
    obtain ⟨v, hv⟩ := Sum.isLeft_iff.1 hl
    have hvp : C.complex.order 0 ((C.split 0).symm (.inl v)) = p := by
      rw [← hv, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [hvp]; exact (Finset.mem_filter.1 hp).2⟩, hvp⟩
  refine (C.complex.realComplex_d_apply 0 _ _).trans ?_
  refine ((C.split 1).symm.sum_comp _).symm.trans ((Fintype.sum_sum_type _).trans ?_)
  simp only [C.orientation_eq, Units.val_one, one_mul]
  refine Eq.trans (congrArg₂ (· + ·) (Finset.sum_eq_zero fun e _ => ?_)
    (Finset.sum_congr rfl fun t _ => ?_)) (zero_add _)
  · refine mul_eq_zero_of_right _ ?_
    show Sum.elim _ _ (C.split 1 ((C.split 1).symm (.inl e))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  · refine congrArg _ ?_
    show Sum.elim _ _ (C.split 1 ((C.split 1).symm (.inr t))) = _
    rw [Equiv.apply_symm_apply]
    rfl

variable (hdisj : Pairwise fun k l => Disjoint (range (δ k)) (range (δ l)))
include hdisj

/-- The point of a circle is on no other. -/
theorem circleSum_point (k l : Fin m) :
    C.circleSum k (Pi.single (C.point l) (1 : ℝ) :
      Fin (C.circlePart.rank 0) → ℝ) = if k = l then 1 else 0 := by
  classical
  rw [circleSum_apply]
  refine (Finset.sum_pi_single' (C.point l) (1 : ℝ) _).trans ?_
  by_cases h : k = l
  · rw [if_pos h, if_pos]
    simpa [h] using C.point_mem l
  · rw [if_neg h, if_neg]
    simpa using fun h' => Set.disjoint_left.1 (hdisj h) h' (C.point_mem l)

/-- The two ends of an edge of the circles are on the same circle. -/
theorem circleSum_d (k : Fin m) (w : (C.circlePart.baseChange realAugmentation).Chains 1) :
    C.circleSum k ((C.circlePart.baseChange realAugmentation).d 0 w) = 0 := by
  classical
  suffices h : ∀ e : Fin (C.circlePart.rank 1),
      ∑ v ∈ Finset.univ.filter (fun v : Fin (C.circlePart.rank 0) =>
        cellCenter 0 (C.complex.order 0 ((C.split 0).symm (.inl v))) ∈ range (δ k)),
        realAugmentation (C.circlePart.differential 0 v e) = 0 by
    refine (C.circleSum_apply k _).trans ?_
    simp only [BasedChainComplex.d, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_comm.trans (Finset.sum_eq_zero fun e _ => ?_)
    exact (Finset.sum_mul _ _ _).symm.trans (mul_eq_zero_of_left (h e) _)
  intro e
  obtain ⟨k₀, a, b, -, -, -, hta, hhb⟩ := C.exists_times e
  obtain ⟨htl, -⟩ := C.isGlued_tail e
  obtain ⟨w, hw⟩ := exists_cellMap_cubeEnd_eq
    (C.complex.order 1 ((C.split 1).symm (.inl e))) (C.direction e)
  have hl : (C.split 0 ((C.complex.order 0).symm w)).isLeft := by
    rw [C.isLeft_split_iff, Equiv.apply_symm_apply]
    refine ⟨k₀, ?_⟩
    rw [openCell_zero_eq, Set.singleton_subset_iff, ← hw, ← hhb]
    exact mem_range_self _
  obtain ⟨hd, hhd⟩ := Sum.isLeft_iff.1 hl
  have hw' : C.complex.order 0 ((C.split 0).symm (.inl hd)) = w := by
    rw [← hhd, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have hhead : cellMap 1 (C.complex.order 1 ((C.split 1).symm (.inl e)))
      (cubeEnd (C.direction e)) =
        cellCenter 0 (C.complex.order 0 ((C.split 0).symm (.inl hd))) := by rw [hw', hw]
  have hsame : cellCenter 0 (C.complex.order 0 ((C.split 0).symm (.inl hd))) ∈ range (δ k) ↔
      cellCenter 0 (C.complex.order 0 ((C.split 0).symm (.inl (C.tail e)))) ∈ range (δ k) := by
    rw [← hhead, ← hhb, ← hta]
    rcases eq_or_ne k k₀ with rfl | hne
    · exact iff_of_true (mem_range_self _) (mem_range_self _)
    · exact iff_of_false
        (fun h => Set.disjoint_left.1 (hdisj hne) h (mem_range_self _))
        fun h => Set.disjoint_left.1 (hdisj hne) h (mem_range_self _)
  have hentry : ∀ v : Fin (C.circlePart.rank 0),
      realAugmentation (C.circlePart.differential 0 v e) =
      ((C.direction e : ℤ) : ℝ) *
        ((if hd = v then 1 else 0) - if C.tail e = v then 1 else 0) := fun v => by
    have h := congrFun (congrFun (C.submatrix_differential 0) (.inl v)) (.inl e)
    rw [Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply] at h
    rw [← h, CellularChainComplex.differential_zero_apply C.complex s C.center_eq hhead htl,
      C.orientation_eq, C.orientation_eq, one_mul, one_mul]
    rw [map_zsmul, map_sub, zsmul_eq_mul]
    congr 2 <;> split_ifs <;> simp_all
  simp only [hentry, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_filter,
    Finset.mem_univ, true_and, if_congr hsame rfl rfl, sub_self, mul_zero]

end Canon.EulerSpider.CircleCut

end
