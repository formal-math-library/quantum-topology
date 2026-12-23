/-
A null Y-clasper beside a circle of the 3-sphere whose surgery changes the manifold.
-/
import Canon.Clasper.NullMove
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.StatementNotions.NullType.TwistedFar

/-!
# Surgery on a null Y-clasper which is not trivial

The Y-clasper with twisted leaves in the complement of a distant circle is null for this circle:
its leaves lie in a convex slab which misses the circle.  Surgery on it turns the pair of the
3-sphere and the circle into a knot of an integral homology sphere which is not simply connected.

## Main results

* `StatementNotions.NullType.isNullClasper_twistedFarY`: the clasper is null for the circle.
* `StatementNotions.NullType.isNullSurgeryResult_empty`: surgery on no clasper.
* `StatementNotions.NullType.exists_isNullSurgeryResult_twistedFarY`: surgery on the clasper.
-/

open Clasper Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.NullType

/-- The Y-clasper with twisted leaves is null for the far circle. -/
theorem isNullClasper_twistedFarY : twistedFarY.IsNullClasper farKnot.toSphere := by
  refine ⟨(GraphClasper.isAllowable_iff_of_isConnected isYGraph_twistedFarY.2.2.2).2
    ⟨rfl, Nat.one_pos⟩, Nat.one_pos, fun ends twist χ hA l L h0 h1 =>
      linkingHomology_eq_one_of_twistedFarY (l := l) h0 fun t => ?_⟩
  have hn : ‖(3 / 4 : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ = 3 / 4 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
    simp
  rw [hA.2.2.1 l, h1]
  refine mem_image_of_mem _ ⟨⟨rfl, ?_, fun k => ?_⟩, ?_⟩
  · rw [hn]; norm_num
  · refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, norm_slotDir, hn]
    norm_num
  · show 1 / 2 ≤ _
    rw [hn]; norm_num

/-- Surgery on no clasper gives the pair back. -/
theorem isNullSurgeryResult_empty {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1}
    (G : Fin m → GraphClasper o K.carrier) : IsNullSurgeryResult K G ∅ o K := by
  have : IsEmpty (Σ i : (∅ : Finset (Fin m)), Fin (G i).numEdges × Bool) :=
    ⟨fun x => (Finset.notMem_empty _ x.1.2).elim⟩
  refine ⟨fun _ => ∅, fun _ _ q => K 0 q.1, id, fun _ q => K 0 q.1, K,
    fun i hi => (Finset.notMem_empty i hi).elim, by simp,
    ⟨⟨inferInstance, isEmptyElim, isEmptyElim, isEmptyElim⟩, contMDiffOn_id, injOn_id _,
      fun p _ => o.preservesAt_id p, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, ?_,
      isEmptyElim⟩, fun _ => rfl, Knot.Link.IsotopicB.refl _⟩
  simp [GraphClasper.tubeCores]

/-- **Surgery on a null Y-clasper which changes the manifold.**  Surgery on the Y-clasper with
twisted leaves turns the pair of the 3-sphere and the far circle into a knot of an integral
homology sphere which is not simply connected. -/
theorem exists_isNullSurgeryResult_twistedFarY :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (K' : Knot.Link (𝓡 3) N.carrier 1),
      IsNullSurgeryResult farKnot.toSphere (fun _ : Fin 1 => twistedFarY) Finset.univ
        N.orientation K' ∧
      Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier ∧ ¬ SimplyConnectedSpace N.carrier := by
  obtain ⟨N, K', U, κ, f, ν, htube, hKU, hfκ, hK', hN, hN'⟩ := exists_isFramedSurgery_twistedFarY
  let e' : (Σ _ : (Finset.univ : Finset (Fin 1)), Fin 3 × Bool) ≃ Fin 3 × Bool :=
    { toFun := fun x => x.2
      invFun := fun x => ⟨⟨0, Finset.mem_univ _⟩, x⟩
      left_inv := fun x => by obtain ⟨⟨i, hi⟩, x⟩ := x; obtain rfl := Subsingleton.elim i 0; rfl
      right_inv := fun _ => rfl }
  refine ⟨N, K', ⟨fun _ => U, fun _ => κ, f, _, K', fun i _ => ⟨htube, hKU⟩, ?_,
    hfκ.reindex e', hK', Knot.Link.IsotopicB.refl _⟩, hN, hN'⟩
  intro a _ b _ hab
  exact (hab (Subsingleton.elim a b)).elim

end StatementNotions.NullType
