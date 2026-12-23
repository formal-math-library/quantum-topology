import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ForestPairing
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaDegree
import Canon.Other.Proofs.Lemmas.FiniteType.Trivalent.Units

/-!
# The part of degree zero of `ι_n` on one circle

The map `ι_n` sends
every diagram of `n` chords on one circle to `(-1)^n 2^n n!` in degree zero. A series on one circle
whose coefficients in degree `n` add up to an invertible scalar has an invertible value in
`A(∅)/D_{>n}`.
-/

noncomputable section

namespace Canon.FiniteType

open LeggedGraph

variable {R : Type} [CommRing R]

namespace LMO

variable [Algebra ℚ R] {n : ℕ}

omit [Algebra ℚ R] in
/-- The sum of the coefficients respects the four-term relations. -/
theorem satisfiesFourTerm_one {X : Skeleton} {d : ℕ} :
    SatisfiesFourTerm (fun _ : ChordDiagram X d => (1 : R)) := fun T => by simp

/-- Every diagram of `n` chords on one circle goes to `(-1)^n 2^n n!` times the empty graph. -/
theorem iotaChord_self (x : FramedChordSpace R (Skeleton.circles 1) n) :
    iotaChord R n 1 n x = algebraMap R (TrivalentSpace R) ((-2) ^ n * n.factorial *
      FramedChordSpace.lift (fun _ => (1 : R)) satisfiesFourTerm_one x) := by
  induction x using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [iotaChord_ofDiagram, FramedChordSpace.lift_ofDiagram, mul_one, ← prod_neg_two_mul_add,
      iotaDiagram, circleForests]
    set D := w.toJacobiDiagram
    have hm : D.numPoints (.inl 0) = 2 * n := by
      have h := two_mul_degree_circles D
      rw [w.degree_toJacobiDiagram, Fintype.card_fin, Fin.sum_univ_one] at h
      have : D.numVertices = 0 := rfl
      omega
    have : IsEmpty (Fin D.numVertices) := Fin.isEmpty'
    let e : Fin (2 * n) ≃ Σ i : Fin 1, Fin (D.numPoints (.inl i)) :=
      (finCongr hm.symm).trans (Equiv.uniqueSigma fun i : Fin 1 => Fin (D.numPoints (.inl i))).symm
    have hfam : familyCls R (fun i : Fin 1 => Fin (D.numPoints (.inl i)))
        (fun i => forest R n (D.numPoints (.inl i))) = mapLegsCls R e (forest R n (2 * n)) := by
      rw [familyCls_succ, forest_cast (R := R) hm.symm, ← mapLegsCls_trans]
      show mapLegsCls R _ (unionCls R _ (mapLegsCls R _ (cls R emptyLegged))) = _
      rw [← mapLegsCls_refl (mapLegsCls R (finCongr hm.symm) (forest R n (2 * n))),
        unionCls_mapLegsCls, mapLegsCls_trans, unionCls_emptyLegged, mapLegsCls_trans,
        mapLegsCls_trans]
      simp only [mapLegsCls_trans]
      congr 2
      exact Equiv.ext fun x => rfl
    rw [hfam, show e = e.symm.symm from rfl, ← pairCls_mapLegsCls_left, mapLegsCls_cls,
      pairCls_cls_forest_two_mul, map_smul, Algebra.algebraMap_eq_smul_one]
    rfl
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy, mul_add]
  | smul r x hx =>
    rw [map_smul, hx, map_smul, smul_eq_mul, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_smul]
    congr 1
    ring

/-- Fewer than `n` chords on one circle go to zero. -/
theorem iotaChord_eq_zero {d : ℕ} (h : d < n) (x : FramedChordSpace R (Skeleton.circles 1) d) :
    iotaChord R n 1 d x = 0 := by
  induction x using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [iotaChord_ofDiagram, iotaDiagram, circleForests, familyCls_succ]
    have h2 := two_mul_degree_circles w.toJacobiDiagram
    rw [w.degree_toJacobiDiagram, Fintype.card_fin, Fin.sum_univ_one] at h2
    simp [forest_eq_zero (R := R) (show w.toJacobiDiagram.numPoints (.inl 0) < 2 * n by omega)]
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | smul r x hx => simp [map_smul, hx]

/-- A series on one circle whose coefficients of the diagrams with `n` chords add up to an
invertible scalar has an invertible value. -/
theorem isUnit_iotaSeries (J : ∀ d, FramedChordSpace R (Skeleton.circles 1) d)
    (hJ : IsUnit (FramedChordSpace.lift (fun _ => (1 : R)) satisfiesFourTerm_one (J n))) :
    IsUnit (iotaSeries n J) := by
  rw [iotaSeries]
  refine TruncatedTrivalentAlgebra.isUnit_mk (r := (-2) ^ n * n.factorial *
    FramedChordSpace.lift (fun _ => (1 : R)) satisfiesFourTerm_one (J n)) ?_ ?_
  · refine IsUnit.mul ?_ hJ
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_neg, ← map_pow, ← map_natCast (algebraMap ℚ R),
      ← map_mul]
    refine (IsUnit.mk0 _ ?_).map _
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.2 n.factorial_ne_zero)
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 (show n < n + n * 1 + 1 by omega)),
      iotaChord_self, add_sub_cancel_left]
    refine sum_mem fun d hd => ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hd) with h | h
    · rw [iotaChord_eq_zero h]; exact zero_mem _
    · exact iotaChord_mem_degreeGTIdeal (by omega) _

end LMO

end Canon.FiniteType
