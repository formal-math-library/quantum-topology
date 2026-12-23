import Canon.Lemmas.SharedLemmas.Switch.FiniteClusterType.ChamberDescent
import Canon.Lemmas.SharedLemmas.Switch.FiniteClusterType.CounterpartDatum
import Canon.Lemmas.Cluster.FiniteType.ReachAcyclic

/-!
# Making a vertex a source relative to an acyclic dominant part

Mutations inside a part act on the row of an index outside it as on one row attached to the
principal submatrix of the part. With the frames of the part this gives mutations that make the
index a source relative to the part, and hence, for a matrix all of whose acyclic parts are dominant
throughout its class, an acyclic matrix in the class.

## Main declarations

* `SharedLemmas.ClusterType.exists_mutateList_nonneg`: the mutations that make an index a source.
* `SharedLemmas.ClusterType.exists_reach_isFiniteTypeCartan`: a matrix all of whose acyclic parts are
  dominant throughout its class reaches one with a Cartan counterpart of finite type.
-/

open Cluster Cluster.FiniteType QuantumGroup

namespace SharedLemmas.ClusterType

variable {ι : Type*} [DecidableEq ι] {d : ι → ℤ} {B : Matrix ι ι ℤ}

/-- Mutations inside the image of `f` restrict to the attached row of an index outside that
image. -/
theorem mutateList_restrict {κ : Type*} [DecidableEq κ] (f : κ ↪ ι) {v : ι} (hv : ∀ j, f j ≠ v)
    (B : Matrix ι ι ℤ) (ks : List κ) :
    ((Quiv.mutateList B (ks.map f)).submatrix f f,
        fun j => Quiv.mutateList B (ks.map f) v (f j)) =
      ks.foldl rowStep (B.submatrix f f, fun j => B v (f j)) := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih =>
    have h : rowStep (B.submatrix f f, fun j => B v (f j)) k =
        ((matrixMutation id B (f k)).submatrix f f,
          fun j => matrixMutation id B (f k) v (f j)) := by
      refine Prod.ext (Quiv.submatrix_matrixMutation f B k).symm (funext fun j => ?_)
      change (rowStep (B.submatrix f f, fun j => B v (f j)) k).2 j =
        matrixMutation id B (f k) v (f j)
      by_cases hjk : j = k
      · subst hjk
        rw [matrixMutation_of_eq id B (f j) v (f j) (Or.inr rfl)]
        simp [rowStep]
      · rw [matrixMutation_of_ne id B (f k) v (f j) (fun e => hv k e.symm)
          (fun e => hjk (f.injective e))]
        simp [rowStep, hjk]
    rw [List.foldl_cons, h]
    exact ih (matrixMutation id B (f k))

omit [DecidableEq ι] in
/-- An acyclic part has an injective rank into the natural numbers that goes down along the
arrows. -/
theorem exists_rank_decreasing {T : Finset ι} (hT : AcyclicOn B T) :
    ∃ r : T → ℕ, Function.Injective r ∧ ∀ i j : T, 0 < B i j → r j < r i := by
  obtain ⟨r, hr⟩ := hT
  let f : T → ℤ ×ₗ Fin (Fintype.card T) := fun i => toLex (-r i, Fintype.equivFin T i)
  let _ : LinearOrder T := LinearOrder.lift' f fun i j h =>
    (Fintype.equivFin T).injective (Prod.ext_iff.1 (toLex.injective h)).2
  let e := Fintype.orderIsoFinOfCardEq T rfl
  refine ⟨fun i => e.symm i, Fin.val_injective.comp e.symm.injective, fun i j h => ?_⟩
  exact Fin.lt_def.1 (e.symm.lt_iff_lt.2
    (Prod.Lex.toLex_lt_toLex.2 (Or.inl (neg_lt_neg (hr i i.2 j j.2 h)))))

/-- Relative to an acyclic dominant part, some mutations inside the part make an index outside it
a source. -/
theorem exists_mutateList_nonneg (hB : Symmetrizes d B) {T : Finset ι} {v : ι} (hv : v ∉ T)
    (hac : AcyclicOn B T) (hdom : DominantOn B T) :
    ∃ ks : List ι, (∀ k ∈ ks, k ∈ T) ∧ ∀ j ∈ T, 0 ≤ Quiv.mutateList B ks v j := by
  obtain ⟨r, hrinj, hr⟩ := exists_rank_decreasing hac
  have hBT : Symmetrizes (fun i : T => d i) (B.submatrix (fun i : T => (i : ι)) fun i => i) :=
    ⟨fun i => hB.1 i, fun i j => hB.2 i j⟩
  have hfin : (counterpartDatum hBT).IsFiniteType := by
    refine isFiniteType_of_posDef _ (posDef_of_dominant hBT ?_)
    obtain ⟨z, hz, hlt⟩ := hdom
    refine ⟨fun i => z i, fun i => hz i, fun i _ => ?_⟩
    simp only [Matrix.submatrix_apply]
    exact lt_of_eq_of_lt (Finset.sum_coe_sort T fun j => |(B i j : ℝ)| * z j) (hlt i i.2)
  let f : T ↪ ι := Function.Embedding.subtype _
  obtain ⟨ks, hks⟩ := exists_foldl_rowStep_nonneg hfin hrinj (B.submatrix f f) (fun j => B v (f j))
    (frame_single hrinj (fun i j => by
      rw [counterpartDatum_d, counterpartDatum_d]
      simp only [Matrix.neg_apply, mul_neg, neg_neg]
      exact (neg_eq_iff_eq_neg.2 (hB.2 i j)))
      (fun i j hij => by
        rw [Matrix.neg_apply, abs_neg]
        exact cartanCounterpart_of_ne _ hij)
      fun i j hij => hr i j (by simpa [f] using hij))
  refine ⟨ks.map f, fun k hk => ?_, fun j hj => ?_⟩
  · obtain ⟨k', -, rfl⟩ := List.mem_map.1 hk
    exact k'.2
  · rw [← mutateList_restrict f fun i (e : f i = v) => hv (e ▸ i.2)] at hks
    exact hks ⟨j, hj⟩

/-- A skew-symmetrizable matrix all of whose acyclic parts are dominant throughout its class
reaches a matrix with a Cartan counterpart of finite type. -/
theorem exists_reach_isFiniteTypeCartan [Fintype ι] (hB : Symmetrizes d B) (hher : Hereditary B) :
    ∃ B', Quiv.Reach B B' ∧ B'.cartanCounterpart.IsFiniteTypeCartan := by
  obtain ⟨B', hr, -, hdom⟩ := exists_reach_acyclicOn_univ hB hher fun B' hr T v hv hac hdom => by
    obtain ⟨ks, rfl⟩ := hr.exists_list
    exact exists_mutateList_nonneg (hB.mutateList ks) hv hac hdom
  obtain ⟨ks, rfl⟩ := hr.exists_list
  exact ⟨_, hr, isFiniteTypeCartan_of_dominant (hB.mutateList ks) hdom⟩

end SharedLemmas.ClusterType
