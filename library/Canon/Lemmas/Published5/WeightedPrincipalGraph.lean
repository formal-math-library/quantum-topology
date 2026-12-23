import Canon.Lemmas.LambdaLattice.Weighted
import Canon.Lemmas.LambdaLattice.PrincipalGraph
import Canon.Lemmas.TensorTower.Minimal
import Canon.Subfactor.StronglyAmenable

/-!
# The principal graph of the weighted tensor lattice

The graph of new projections of a sequence of algebras depends on the Jones projections through the
ideals they generate only. In the weighted tensor lattice these are the ideals of the tensor lattice
of modulus `2`, so the two lattices have one principal graph: two vertices joined by two edges. Its
norm is `2`, while the modulus `(t (1 - t)) ^ (- 1 / 2)` exceeds `2` for `t ≠ 1 / 2`. So a standard
λ-lattice of commuting squares without a trace may have finite depth and a modulus larger than the
norm of its principal graph.

## Main results

* `Published5.LatticeGraph.graphNorm_projectionGraph_congr`: equal ideals give equal norms.
* `Published5.LatticeGraph.projectionIdeal_weighted`: the ideals of the weighted tensor lattice.
* `Published5.LatticeGraph.graphNorm_weighted`: its principal graph has norm `2`.
-/

open Module LambdaLattice Subfactor TensorTower CommutingSquareLattice

namespace Published5.LatticeGraph

section Congr

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- The graph of new projections of a sequence of algebras `A` with given ideals `I k`. -/
private noncomputable def graphOf (A : ℕ → StarSubalgebra ℂ B) (I : ℕ → Submodule ℂ B)
    (h : IsMinimalProjection (A 0) 1 ∧ (1 : B) ∉ I 0) :
    PointedGraph (Σ k : ℕ, Quot fun p q : {p : B // IsMinimalProjection (A k) p ∧ p ∉ I k} =>
      ProjectionEquiv (A k) p.1 q.1) where
  adj v w :=
    if w.1 = v.1 + 1 then finrank ℂ (projectionCorner A w.1 v.2.out.1 w.2.out.1)
    else if v.1 = w.1 + 1 then finrank ℂ (projectionCorner A v.1 w.2.out.1 v.2.out.1)
    else 0
  adj_comm v w := by
    split_ifs <;> first | rfl | omega
  base := ⟨0, Quot.mk _ ⟨1, h⟩⟩

private theorem graphNorm_graphOf_congr {A : ℕ → StarSubalgebra ℂ B} {I I' : ℕ → Submodule ℂ B}
    (hI : I = I') (h : IsMinimalProjection (A 0) 1 ∧ (1 : B) ∉ I 0)
    (h' : IsMinimalProjection (A 0) 1 ∧ (1 : B) ∉ I' 0) :
    (graphOf A I h).graphNorm = (graphOf A I' h').graphNorm := by
  subst hI
  rfl

/-- Two sequences of projections that generate the same ideals of the algebras `A k` give graphs of
new projections of the same norm. -/
theorem graphNorm_projectionGraph_congr {A : ℕ → StarSubalgebra ℂ B} {e e' : ℕ → B}
    (hI : projectionIdeal A e = projectionIdeal A e')
    (h : IsMinimalProjection (A 0) 1 ∧ (1 : B) ∉ projectionIdeal A e 0)
    (h' : IsMinimalProjection (A 0) 1 ∧ (1 : B) ∉ projectionIdeal A e' 0) :
    (projectionGraph A e h).graphNorm = (projectionGraph A e' h').graphNorm :=
  graphNorm_graphOf_congr hI h h'

end Congr

variable {t : ℝ} (ht : 0 < t) (ht' : t < 1)

/-- The weighted Jones projections generate the ideals of the Jones projections. -/
theorem projectionIdeal_weighted :
    projectionIdeal (fun k => (weighted t ht ht').alg 0 k) (weighted t ht ht').e =
      projectionIdeal (fun k => (tensorLattice 2).alg 0 k) (tensorLattice 2).e := by
  funext k
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have h0 : k - 1 = 0 := by omega
    have h1 : (weighted t ht ht').e (k - 1) = (tensorLattice 2).e (k - 1) := by
      rw [h0, (weighted t ht ht').e_zero, (tensorLattice 2).e_zero]
    unfold projectionIdeal
    rw [h1]
    rfl
  · obtain ⟨a, rfl⟩ : ∃ a, k = a + 2 := ⟨k - 2, by omega⟩
    have hw : (weighted t ht ht').e (a + 2 - 1) =
        wroot t a * (tensorLattice 2).e (a + 2 - 1) * wroot t a := by
      show wjones t (a + 1) = wroot t a * jones 2 (a + 1) * wroot t a
      rw [wjones_succ, jones_of_pos (by omega : 1 ≤ a + 1)]
      rfl
    have ha : ({a} : Finset ℕ) ⊆ Finset.Ico 0 (a + 2) :=
      Finset.singleton_subset_iff.2 (Finset.mem_Ico.2 ⟨Nat.zero_le a, by omega⟩)
    have hr : wroot t a ∈ interval 2 0 (a + 2) := loc_mono ha (wroot_mem_loc t a)
    have hr' : wrootInv t a ∈ interval 2 0 (a + 2) := loc_mono ha (wrootInv_mem_loc t a)
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      refine ⟨x * wroot t a, mul_mem hx hr, wroot t a * y, mul_mem hr hy, ?_⟩
      rw [hw]
      simp only [mul_assoc]
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      refine ⟨x * wrootInv t a, mul_mem hx hr', wrootInv t a * y, mul_mem hr' hy, ?_⟩
      rw [hw]
      have h1 : x * wrootInv t a * (wroot t a * (tensorLattice 2).e (a + 2 - 1) * wroot t a) *
          (wrootInv t a * y) = x * (wrootInv t a * wroot t a) * (tensorLattice 2).e (a + 2 - 1) *
            (wroot t a * wrootInv t a) * y := by
        simp only [mul_assoc]
      rw [h1, wrootInv_mul_wroot ht ht', wroot_mul_wrootInv ht ht', mul_one, mul_one]

/-- The tensor lattice of modulus `2` has finite depth: it has one vertex of each of the depths `0`
and `1`. -/
theorem hasFiniteDepth_tensorLattice_two : (tensorLattice 2).HasFiniteDepth := by
  have hlt : ∀ v : (tensorLattice 2).PrincipalVertex, v.1 < 2 := by
    rintro ⟨k, q⟩
    by_contra hk
    induction q using Quot.ind with
    | _ p =>
      have hk' : ¬ k < 2 := hk
      exact p.2.2 ((span_interval_mul_jones_pred_mul 0 k (by omega)).ge p.2.1.1)
  refine Finite.of_injective (fun v => (⟨v.1, hlt v⟩ : Fin 2)) ?_
  rintro ⟨k, q⟩ ⟨l, q'⟩ h
  obtain rfl : k = l := congrArg Fin.val h
  refine congrArg (Sigma.mk k) ?_
  induction q using Quot.ind with
  | _ p =>
    induction q' using Quot.ind with
    | _ p' =>
      exact Quot.sound (exists_star_mul_self_eq p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2
        p'.2.1.1 p'.2.1.2.1 p'.2.1.2.2.1 p'.2.1.2.2.2)

/-- The principal graph of the weighted tensor lattice has norm `2`. -/
theorem graphNorm_weighted
    (h : IsMinimalProjection ((weighted t ht ht').alg 0 0) 1 ∧ (1 : TensorTower 2) ∉
      projectionIdeal (fun k => (weighted t ht ht').alg 0 k) (weighted t ht ht').e 0) :
    (projectionGraph (fun k => (weighted t ht ht').alg 0 k) (weighted t ht ht').e h).graphNorm =
      2 := by
  refine (graphNorm_projectionGraph_congr (projectionIdeal_weighted ht ht') h
    (tensorLattice 2).isMinimalProjection_one).trans ?_
  refine ((tensorLattice 2).graphNorm_principalGraph_of_hasFiniteDepth
    hasFiniteDepth_tensorLattice_two).trans ?_
  show ENNReal.ofReal ((2 : ℕ) : ℝ) = 2
  rw [ENNReal.ofReal_natCast]
  rfl

end Published5.LatticeGraph
