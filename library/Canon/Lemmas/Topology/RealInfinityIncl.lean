import Canon.Geometry.Manifold.Instances.Grassmannian.StableTopology.RealInfinityVectorSpace
import Canon.Lemmas.ComplementaryLemmas.LoopColimit.CompactStage

/-!
# The coordinate subspaces of `ℝ^∞`

The inclusion `RealInfty.incl k` of `ℝᵏ` in `ℝ^∞` is continuous, preserves the standard forms and
has the `k`-th stage as its range; a compact subset of `ℝ^∞` lies in one of the stages.

## Main statements

* `RealInfty.isSeqUnion_incl`: `ℝ^∞` is the increasing union of the spaces `ℝᵏ`.
* `RealInfinity.exists_subset_stage_of_isCompact`
-/

open Matrix Topology
open scoped RealInfinity

noncomputable section

namespace RealInfty

/-- The coordinates of a tuple extended by zeros. -/
theorem incl_apply_eq_dite (k : ℕ) (x : Fin k → ℝ) (i : ℕ) :
    incl k x i = if h : i < k then x ⟨i, h⟩ else 0 := by
  split_ifs with h
  · exact Finsupp.extendByZero_apply k x ⟨i, h⟩
  · exact Finsupp.extendByZero_apply_of_le k x (not_lt.1 h)

/-- Extension by zeros is injective. -/
theorem injective_incl (k : ℕ) : Function.Injective (incl k) := fun x y h => by
  ext i
  have h' := congrArg (fun z : RealInfty => z i) h
  simpa [incl_apply_eq_dite] using h'

variable {k : ℕ} (v w : Fin k → ℝ)

theorem incl_apply_val (i : Fin k) : incl k v i = v i :=
  Finsupp.extendByZero_apply k v i

theorem incl_apply_eq_zero {i : ℕ} (h : k ≤ i) : incl k v i = 0 :=
  Finsupp.extendByZero_apply_of_le k v h

theorem incl_mem_stage : (incl k v : RealInfinity) ∈ RealInfinity.stage k :=
  fun _ h => incl_apply_eq_zero v h

theorem incl_eq_of_mem_stage {x : RealInfinity} (hx : x ∈ RealInfinity.stage k) :
    incl k (fun i => x i) = x :=
  RealInfinity.ext' fun i => by
    by_cases h : i < k
    · exact incl_apply_val (fun i => x i) ⟨i, h⟩
    · exact (incl_apply_eq_zero _ (not_lt.1 h)).trans (hx i (not_lt.1 h)).symm

@[fun_prop]
theorem continuous_inclusion (k : ℕ) : Continuous (incl k) :=
  continuous_iSup_rng (i := k) continuous_coinduced_rng

theorem form_incl_incl : RealInfinity.form (incl k v) (incl k w) = v ⬝ᵥ w := by
  rw [RealInfinity.form_eq_sum_range (incl_mem_stage v), Finset.sum_range, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [incl_apply_val, incl_apply_val]

/-- `ℝ^∞` is the increasing union of the spaces `ℝᵏ`. -/
theorem isSeqUnion_incl : IsSeqUnion (X := RealInfinity) (fun k => Fin k → ℝ) fun k => incl k where
  injective := injective_incl
  exists_comp k := ⟨fun v i => incl k v i, continuous_pi fun i => by
      by_cases h : (i : ℕ) < k
      · exact (continuous_apply (⟨i, h⟩ : Fin k)).congr fun v => (incl_apply_val v ⟨i, h⟩).symm
      · exact continuous_const.congr fun v => (incl_apply_eq_zero v (not_lt.1 h)).symm,
    funext fun v => incl_eq_of_mem_stage (RealInfinity.stage_mono k.le_succ (incl_mem_stage v))⟩
  exists_eq x := (RealInfinity.exists_mem_stage x).imp fun _ h => ⟨_, incl_eq_of_mem_stage h⟩
  isOpen_iff _ := isOpen_iSup_iff.trans (forall_congr' fun _ => isOpen_coinduced)

end RealInfty

theorem RealInfinity.continuous_coord (i : ℕ) : Continuous fun x : RealInfinity => x i :=
  continuous_of_forall_stage fun k => continuous_stage_apply k i

/-- A compact subset of `ℝ^∞` lies in one of the stages. -/
theorem RealInfinity.exists_subset_stage_of_isCompact {K : Set RealInfinity} (hK : IsCompact K) :
    ∃ k, K ⊆ stage k := by
  have := isCompact_iff_compactSpace.1 hK
  obtain ⟨k, hk⟩ := ComplementaryLemmas.exists_range_subset RealInfty.isSeqUnion_incl
    (continuous_subtype_val (p := (· ∈ K)))
  refine ⟨k, fun x hx => ?_⟩
  obtain ⟨v, rfl⟩ : ∃ v, (RealInfty.incl k v : RealInfinity) = x := hk ⟨⟨x, hx⟩, rfl⟩
  exact RealInfty.incl_mem_stage v
