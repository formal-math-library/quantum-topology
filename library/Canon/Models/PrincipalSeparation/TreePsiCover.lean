import Canon.Models.PrincipalSeparation.TreePsiSpace
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Int.Order.Units
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.ZMultiples

namespace TreePsi

open Set Filter Topology Bundle Space

/-- A branch read as a sequence of sign functions on the nodes: the `k`-th function at the node
`s` is `-1` exactly when the letter of `x` at the code of `(k, s)` is `true`. -/
def signs (x : ℕ → Bool) (k : ℕ) (s : List Bool) : ℤˣ :=
  if x (Nat.pair k (Encodable.encode s)) then -1 else 1

/-- Every sequence of sign functions on the nodes is read from some branch. -/
theorem signs_surjective : Function.Surjective signs := by
  intro ψ
  refine ⟨fun m ↦ match (Encodable.decode (Nat.unpair m).2 : Option (List Bool)) with
    | some s => decide (ψ (Nat.unpair m).1 s = -1)
    | none => false, ?_⟩
  funext k s
  simp only [signs, Nat.unpair_pair, Encodable.encodek]
  rcases Int.units_eq_one_or (ψ k s) with h | h <;> simp [h]

/-- The twist along the branch `x` at the node `s`: with `(k, m)` the unpairing of the length of
`s`, the `k`-th sign function read from `x`, times `(-1) ^ m`. -/
def twist (x : ℕ → Bool) (s : List Bool) : ℤˣ :=
  signs x (Nat.unpair s.length).1 s * (-1) ^ (Nat.unpair s.length).2

/-- At the prefix of length `Nat.pair k m`, the twist is the `k`-th sign function times
`(-1) ^ m`. -/
theorem twist_pre_pair (x : ℕ → Bool) (k m : ℕ) :
    twist x (pre x (Nat.pair k m)) = signs x k (pre x (Nat.pair k m)) * (-1) ^ m := by
  simp only [twist, length_pre, Nat.unpair_pair]

/-- The charts: `none` over the nodes, `some x` over the basic neighbourhood of the branch `x`. -/
def baseSetOf : Option (ℕ → Bool) → Set Space
  | none => range node
  | some x => nbhd x 0

/-- The sign of each chart against a common reference: `1` for the chart of the nodes and at
branches, `twist x s` for the chart of `x` at the node `s`. -/
def tau : Option (ℕ → Bool) → Space → ℤˣ
  | none, _ => 1
  | some _, branch _ => 1
  | some x, node s => twist x s

/-- Two distinct charts overlap only at nodes. -/
theorem exists_node_of_ne {i j : Option (ℕ → Bool)} (hij : i ≠ j) {b : Space}
    (hi : b ∈ baseSetOf i) (hj : b ∈ baseSetOf j) : ∃ s, b = node s := by
  cases b with
  | node s => exact ⟨s, rfl⟩
  | branch y =>
    exfalso
    cases i with
    | none => obtain ⟨s, hs⟩ := hi; cases hs
    | some x =>
      cases j with
      | none => obtain ⟨s, hs⟩ := hj; cases hs
      | some x' =>
        have h1 := branch_mem_nbhd_iff.1 hi
        have h2 := branch_mem_nbhd_iff.1 hj
        exact hij (by rw [← h1, ← h2])

/-- The double cover, as a fibre bundle with fibre `ℤˣ`: coordinate changes are
multiplication by `tau i b * tau j b`. -/
def core : FiberBundleCore (Option (ℕ → Bool)) Space ℤˣ where
  baseSet := baseSetOf
  isOpen_baseSet i := by
    cases i with
    | none => exact isOpen_range_node
    | some x => exact isOpen_nbhd x 0
  indexAt
    | node _ => none
    | branch x => some x
  mem_baseSet_at b := by
    cases b with
    | node s => exact ⟨s, rfl⟩
    | branch x => exact mem_insert _ _
  coordChange i j b v := tau i b * tau j b * v
  coordChange_self i b _ v := by
    simp only [Int.units_mul_self, one_mul]
  continuousOn_coordChange i j q hq := by
    by_cases hij : i = j
    · subst hij
      refine (continuous_snd.congr fun r ↦ ?_).continuousWithinAt
      simp only [Int.units_mul_self, one_mul]
    · obtain ⟨s, hs⟩ := exists_node_of_ne hij hq.1.1 hq.1.2
      have h2 : IsOpen ({q} : Set (Space × ℤˣ)) := by
        rw [← Prod.mk.eta (p := q), ← singleton_prod_singleton, hs]
        exact (isOpen_node s).prod (isOpen_discrete _)
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, (isOpen_singleton_iff_nhds_eq_pure q).1 h2]
      exact tendsto_pure_nhds _ _
  coordChange_comp i j k b _ v := by
    calc tau j b * tau k b * (tau i b * tau j b * v)
        = (tau j b * tau j b) * (tau i b * tau k b * v) := by
          ac_rfl
      _ = tau i b * tau k b * v := by rw [Int.units_mul_self, one_mul]

/-- `ℤˣ` acting on the right of the total space of `core` by multiplication in the fibre. -/
@[reducible] def action : MulAction ℤˣᵐᵒᵖ core.TotalSpace where
  smul g q := ⟨q.1, (show ℤˣ from q.2) * g.unop⟩
  one_smul q := congrArg (TotalSpace.mk q.1) (mul_one (show ℤˣ from q.2))
  mul_smul g h q :=
    congrArg (TotalSpace.mk q.1) (mul_assoc (show ℤˣ from q.2) h.unop g.unop).symm

section Action

attribute [local instance] action

/-- The charts of `core` are equivariant. -/
theorem localTriv_smul (i : Option (ℕ → Bool)) (q : core.TotalSpace) (g : ℤˣᵐᵒᵖ) :
    (core.localTriv i (g • q)).2 = (core.localTriv i q).2 * g.unop :=
  (mul_assoc _ (show ℤˣ from q.2) g.unop).symm

/-- The action on the total space of `core` is continuous. -/
theorem continuousSMul : ContinuousSMul ℤˣᵐᵒᵖ core.TotalSpace :=
  ⟨continuous_prod_of_discrete_left.2 fun g ↦
    continuous_iff_continuousAt.2 fun q ↦ (FiberBundle.continuousAt_totalSpace ℤˣ _).2
      ⟨(FiberBundle.continuous_proj ℤˣ core.Fiber).continuousAt, by
        have hq := FiberBundle.mem_trivializationAt_proj_source (F := ℤˣ) (x := q)
        exact ContinuousAt.congr (((continuous_snd.continuousAt).comp
          ((trivializationAt ℤˣ core.Fiber q.proj).continuousOn.continuousAt
            ((trivializationAt ℤˣ core.Fiber q.proj).open_source.mem_nhds hq))).mul
              continuousAt_const)
          (Filter.Eventually.of_forall fun r ↦ (localTriv_smul _ r g).symm)⟩⟩

/-- A point of the total space is the translate of the point with coordinate `1` over the same
base point. -/
theorem smul_mk_one (b : Space) (u : ℤˣ) :
    (MulOpposite.op u • (⟨b, (1 : ℤˣ)⟩ : core.TotalSpace)) = ⟨b, u⟩ :=
  congrArg (TotalSpace.mk b) (one_mul u)

end Action

/-- Read back at the node `s`, the point with coordinate `1` in the chart of the branch `x` has
coordinate `twist x s` in the chart of the nodes. -/
theorem localTriv_symm_node (x : ℕ → Bool) (s : List Bool) :
    (core.localTriv (some x)).toOpenPartialHomeomorph.symm (node s, 1) =
      (⟨node s, twist x s⟩ : core.TotalSpace) := by
  rw [FiberBundleCore.localTriv_symm_apply]
  simp [core, tau]

end TreePsi
