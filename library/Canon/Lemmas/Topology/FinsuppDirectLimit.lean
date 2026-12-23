/-
The direct limit topology on the finitely supported real sequences is a vector space topology.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The direct limit topology on the finitely supported real sequences

The real vector space `ℕ →₀ ℝ` of the finitely supported real sequences is the union of the
chain of the coordinate subspaces `ℝᵏ`, the images of the linear maps

`Finsupp.lmapDomain ℝ ℝ Fin.val ∘ₗ (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin k)).symm`,

which extend a `k`-tuple by zeros.  The direct limit topology of this chain is the finest
topology on `ℕ →₀ ℝ` for which all these maps are continuous.  This file shows that it makes
`ℕ →₀ ℝ` a topological vector space.

## Main results

* `Finsupp.extendByZero_apply`, `Finsupp.extendByZero_apply_of_le`: the coordinates of the
  extension of a tuple by zeros.
* `Finsupp.isTopologicalAddGroup_iSup_coinduced`, `Finsupp.continuousSMul_iSup_coinduced`:
  addition and scalar multiplication are continuous for the direct limit topology.

## Implementation notes

The proof is that of Lemma 5.5 of Milnor–Stasheff, *Characteristic classes*.  An open set `U` that
contains `0` contains a box `{x | |xᵢ| ≤ εᵢ for all i}` with positive sides: the sides are chosen
one after the other, the part of the box in `ℝᵐ` being compact, so that it can be thickened in the
next coordinate inside the open set `U ∩ ℝᵐ⁺¹`.  Hence the open boxes form a basis of the
neighbourhoods of `0`, and the continuity of the operations at `0` is read off from the sides of
the boxes; translations and homotheties are continuous because they are so on every `ℝᵏ`.
-/

namespace Finsupp

open Topology Filter Set

/-- The first `k` coordinates of the extension of a `k`-tuple by zeros are those of the tuple. -/
theorem extendByZero_apply (k : ℕ) (x : Fin k → ℝ) (i : Fin k) :
    (lmapDomain ℝ ℝ Fin.val ∘ₗ (linearEquivFunOnFinite ℝ ℝ (Fin k)).symm.toLinearMap) x i =
      x i := by
  change ((equivFunOnFinite.symm x).mapDomain Fin.val) (i : ℕ) = x i
  rw [mapDomain_apply Fin.val_injective]
  rfl

/-- The coordinates from the `k`-th on of the extension of a `k`-tuple by zeros vanish. -/
theorem extendByZero_apply_of_le (k : ℕ) (x : Fin k → ℝ) {i : ℕ} (h : k ≤ i) :
    (lmapDomain ℝ ℝ Fin.val ∘ₗ (linearEquivFunOnFinite ℝ ℝ (Fin k)).symm.toLinearMap) x i =
      0 := by
  change ((equivFunOnFinite.symm x).mapDomain Fin.val) i = 0
  refine mapDomain_of_notMem_range _ _ ?_
  rintro ⟨j, rfl⟩
  exact absurd j.isLt (not_lt.2 h)

namespace DirectLimit

/-- The extension of a `k`-tuple by zeros. -/
private noncomputable abbrev ι (k : ℕ) : (Fin k → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) :=
  lmapDomain ℝ ℝ Fin.val ∘ₗ (linearEquivFunOnFinite ℝ ℝ (Fin k)).symm.toLinearMap

/-- The direct limit topology of the chain of the coordinate subspaces. -/
private noncomputable abbrev τ : TopologicalSpace (ℕ →₀ ℝ) :=
  ⨆ k, TopologicalSpace.coinduced (ι k) inferInstance

attribute [local instance] τ

/-- A set of finitely supported sequences is open in the direct limit topology if and only if its
preimage in every coordinate subspace is open. -/
private theorem isOpen_iff {U : Set (ℕ →₀ ℝ)} : IsOpen U ↔ ∀ k, IsOpen (ι k ⁻¹' U) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

/-- A map out of the finitely supported sequences is continuous for the direct limit topology if and
only if its restriction to every coordinate subspace is continuous. -/
private theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {f : (ℕ →₀ ℝ) → Y} :
    Continuous f ↔ ∀ k, Continuous (f ∘ ι k) := by
  simp only [continuous_iSup_dom, continuous_coinduced_dom]

/-- The extension of `k`-tuples by zeros is continuous for the direct limit topology. -/
private theorem continuous_ι (k : ℕ) : Continuous (ι k) :=
  continuous_iff.1 continuous_id k

/-- Every coordinate of the extension of a `k`-tuple by zeros depends continuously on the tuple. -/
private theorem continuous_ι_apply (k i : ℕ) : Continuous fun y : Fin k → ℝ => ι k y i :=
  ((lapply i : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ) ∘ₗ ι k).continuous_of_finiteDimensional

/-- A finitely supported sequence that vanishes from the index `k` on is the extension by zeros of
the tuple of its first `k` coordinates. -/
private theorem ι_eq {k : ℕ} {x : ℕ →₀ ℝ} (hx : ∀ i, k ≤ i → x i = 0) :
    ι k (fun i => x i) = x := by
  ext i
  by_cases hi : i < k
  · exact extendByZero_apply k _ ⟨i, hi⟩
  · rw [extendByZero_apply_of_le k _ (not_lt.1 hi), hx i (not_lt.1 hi)]

/-- A finitely supported sequence vanishes from some index on. -/
private theorem exists_forall_le (x : ℕ →₀ ℝ) : ∃ k, ∀ i, k ≤ i → x i = 0 := by
  refine ⟨x.support.sup id + 1, fun i hi => ?_⟩
  by_contra h
  have := Finset.le_sup (f := id) (mem_support_iff.2 h)
  simp only [id] at this
  exact hi.not_gt (Nat.lt_succ_of_le this)

/-- A map into the finitely supported sequences that takes its values in one coordinate subspace
and has continuous coordinates is continuous. -/
private theorem continuous_of_forall_le {Y : Type*} [TopologicalSpace Y] {g : Y → (ℕ →₀ ℝ)}
    (k : ℕ) (hk : ∀ y i, k ≤ i → g y i = 0) (hg : ∀ i, Continuous fun y => g y i) :
    Continuous g := by
  have h : g = ι k ∘ fun y => fun i : Fin k => g y i := funext fun y => (ι_eq (hk y)).symm
  rw [h]
  exact (continuous_ι k).comp (continuous_pi fun i => hg i)

/-- Adding a fixed finitely supported sequence is continuous for the direct limit topology. -/
private theorem continuous_const_add (a : ℕ →₀ ℝ) : Continuous fun x : ℕ →₀ ℝ => a + x := by
  refine continuous_iff.2 fun k => ?_
  obtain ⟨l, hl⟩ := exists_forall_le a
  refine continuous_of_forall_le (max l k) (fun y i hi => ?_) fun i => ?_
  · change a i + ι k y i = 0
    rw [hl i ((le_max_left l k).trans hi),
      extendByZero_apply_of_le k y ((le_max_right l k).trans hi), add_zero]
  · exact continuous_const.add (continuous_ι_apply k i)

/-- Multiplying the finitely supported sequences by a fixed real number is continuous for the direct
limit topology. -/
private theorem continuous_const_smul (c : ℝ) : Continuous fun x : ℕ →₀ ℝ => c • x := by
  refine continuous_iff.2 fun k => ?_
  have h : (fun x : ℕ →₀ ℝ => c • x) ∘ ι k = ι k ∘ fun y => c • y :=
    funext fun y => ((ι k).map_smul c y).symm
  rw [h]
  exact (continuous_ι k).comp (continuous_id.const_smul c)

/-- The multiples `a • m` of a fixed finitely supported sequence `m` depend continuously on the real
number `a`. -/
private theorem continuous_smul_const (m : ℕ →₀ ℝ) : Continuous fun a : ℝ => a • m := by
  obtain ⟨l, hl⟩ := exists_forall_le m
  refine continuous_of_forall_le l (fun a i hi => ?_) fun i => ?_
  · change a * m i = 0
    rw [hl i hi, mul_zero]
  · exact continuous_id.mul continuous_const

/-- The extension of an `m`-tuple by one zero. -/
private def snocZero (m : ℕ) (y : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  fun i => if h : (i : ℕ) < m then y ⟨i, h⟩ else 0

/-- The extension of `m`-tuples by one zero is continuous. -/
private theorem continuous_snocZero (m : ℕ) : Continuous (snocZero m) :=
  continuous_pi fun i => by
    unfold snocZero
    split_ifs with h
    · exact continuous_apply _
    · exact continuous_const

/-- Extending an `m`-tuple by one zero does not change its extension by zeros. -/
private theorem ι_snocZero (m : ℕ) (y : Fin m → ℝ) : ι (m + 1) (snocZero m y) = ι m y := by
  ext i
  by_cases hi : i < m
  · rw [extendByZero_apply m y ⟨i, hi⟩]
    exact (extendByZero_apply (m + 1) (snocZero m y) ⟨i, Nat.lt_succ_of_le hi.le⟩).trans
        (dif_pos hi)
  · rw [extendByZero_apply_of_le m y (not_lt.1 hi)]
    by_cases hi' : i < m + 1
    · exact (extendByZero_apply (m + 1) (snocZero m y) ⟨i, hi'⟩).trans (dif_neg hi)
    · exact extendByZero_apply_of_le (m + 1) _ (not_lt.1 hi')

/-- One step of the construction of a box in an open set: a closed box in `ℝᵐ` that lies in the
set can be thickened in the next coordinate. -/
private theorem exists_box_step {U : Set (ℕ →₀ ℝ)} (hU : IsOpen U) (m : ℕ) (e : ℕ → ℝ)
    (h : ∀ y : Fin m → ℝ, (∀ i, |y i| ≤ e i) → ι m y ∈ U) :
    ∃ t, 0 < t ∧ ∀ y : Fin (m + 1) → ℝ,
      (∀ i, |y i| ≤ Function.update e m t i) → ι (m + 1) y ∈ U := by
  let K : Set (Fin m → ℝ) := {y | ∀ i, |y i| ≤ e i}
  have hK : IsCompact K := by
    have hK' : K = Set.pi univ fun i : Fin m => Icc (-e i) (e i) := by
      ext y
      simp only [K, Set.mem_ofPred_eq, Set.mem_pi, mem_univ, forall_true_left, mem_Icc, abs_le]
    rw [hK']
    exact isCompact_univ_pi fun i => isCompact_Icc
  have hsub : snocZero m '' K ⊆ ι (m + 1) ⁻¹' U := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_preimage, ι_snocZero]
    exact h y hy
  obtain ⟨δ, hδ, hδU⟩ := (hK.image (continuous_snocZero m)).exists_thickening_subset_open
    (isOpen_iff.1 hU (m + 1)) hsub
  refine ⟨δ / 2, half_pos hδ, fun y hy => ?_⟩
  refine hδU (Metric.mem_thickening_iff.2
    ⟨snocZero m fun i => y i.castSucc, ⟨_, fun i => ?_, rfl⟩, ?_⟩)
  · have := hy i.castSucc
    rwa [Function.update_of_ne (by simpa using i.isLt.ne)] at this
  · rw [dist_pi_lt_iff hδ]
    intro i
    by_cases hi : (i : ℕ) < m
    · have h1 : snocZero m (fun i => y i.castSucc) i = y i := dif_pos hi
      rw [h1, dist_self]
      exact hδ
    · have h1 : snocZero m (fun i => y i.castSucc) i = 0 := dif_neg hi
      have h2 := hy i
      rw [show (i : ℕ) = m by omega, Function.update_self] at h2
      rw [h1, dist_zero_right, Real.norm_eq_abs]
      linarith

/-- An open set of the direct limit topology that contains `0` contains a box with positive
sides. -/
private theorem exists_box_subset {U : Set (ℕ →₀ ℝ)} (hU : IsOpen U) (h0 : (0 : ℕ →₀ ℝ) ∈ U) :
    ∃ ε : ℕ → ℝ, (∀ i, 0 < ε i) ∧ {x : ℕ →₀ ℝ | ∀ i, |x i| ≤ ε i} ⊆ U := by
  let Q : ℕ → (ℕ → ℝ) → Prop := fun m e =>
    (∀ i, 0 < e i) ∧ ∀ y : Fin m → ℝ, (∀ i, |y i| ≤ e i) → ι m y ∈ U
  have step : ∀ m e, Q m e → ∃ t, 0 < t ∧ Q (m + 1) (Function.update e m t) := fun m e hQ => by
    obtain ⟨t, ht, h⟩ := exists_box_step hU m e hQ.2
    refine ⟨t, ht, fun i => ?_, h⟩
    by_cases hi : i = m
    · rw [hi, Function.update_self]
      exact ht
    · rw [Function.update_of_ne hi]
      exact hQ.1 i
  choose! t ht using step
  let E : ℕ → ℕ → ℝ := fun m => Nat.rec (fun _ => 1) (fun m e => Function.update e m (t m e)) m
  have hES : ∀ m, E (m + 1) = Function.update (E m) m (t m (E m)) := fun m => rfl
  have hQ : ∀ m, Q m (E m) := fun m => by
    induction m with
    | zero =>
      refine ⟨fun i => one_pos, fun y _ => ?_⟩
      have h1 : ι 0 y = 0 := Finsupp.ext fun i => extendByZero_apply_of_le 0 y (Nat.zero_le i)
      rw [h1]
      exact h0
    | succ m ih =>
      rw [hES]
      exact (ht m (E m) ih).2
  have hstab : ∀ m i, i < m → E m i = E (i + 1) i := fun m i hi => by
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · rw [hES, Function.update_of_ne h.ne, ih h]
      · rw [h]
  refine ⟨fun i => E (i + 1) i, fun i => (hQ (i + 1)).1 i, fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := exists_forall_le x
  rw [← ι_eq hm]
  refine (hQ m).2 _ fun i => ?_
  rw [hstab m i i.isLt]
  exact hx i

/-- For positive numbers `ε i`, the box of the finitely supported sequences `x` with `|x i| < ε i`
for all `i` is open in the direct limit topology. -/
private theorem isOpen_box (ε : ℕ → ℝ) (hε : ∀ i, 0 < ε i) :
    IsOpen {x : ℕ →₀ ℝ | ∀ i, |x i| < ε i} := by
  refine isOpen_iff.2 fun k => ?_
  have h : ι k ⁻¹' {x : ℕ →₀ ℝ | ∀ i, |x i| < ε i} =
      ⋂ i : Fin k, {y : Fin k → ℝ | |y i| < ε i} := by
    ext y
    simp only [mem_preimage, Set.mem_ofPred_eq, mem_iInter]
    refine ⟨fun hy i => by simpa only [extendByZero_apply] using hy i, fun hy i => ?_⟩
    by_cases hi : i < k
    · simpa only [extendByZero_apply k y ⟨i, hi⟩] using hy ⟨i, hi⟩
    · rw [extendByZero_apply_of_le k y (not_lt.1 hi), abs_zero]
      exact hε i
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_abs.comp (continuous_apply i)) continuous_const

/-- The boxes with positive sides form a basis of the neighbourhoods of `0`. -/
private theorem hasBasis_nhds_zero :
    (𝓝 (0 : ℕ →₀ ℝ)).HasBasis (fun ε : ℕ → ℝ => ∀ i, 0 < ε i)
      fun ε => {x | ∀ i, |x i| < ε i} := by
  refine ⟨fun s => ⟨fun hs => ?_, fun ⟨ε, hε, hs⟩ => ?_⟩⟩
  · obtain ⟨ε, hε, h⟩ := exists_box_subset isOpen_interior (mem_interior_iff_mem_nhds.2 hs)
    exact ⟨ε, hε, fun x hx => interior_subset (h fun i => (hx i).le)⟩
  · refine mem_of_superset ((isOpen_box ε hε).mem_nhds fun i => ?_) hs
    rw [zero_apply, abs_zero]
    exact hε i

/-- The finitely supported sequences with the direct limit topology form a topological additive
group. -/
private theorem isTopologicalAddGroup : IsTopologicalAddGroup (ℕ →₀ ℝ) := by
  refine IsTopologicalAddGroup.of_comm_of_nhds_zero ?_ ?_ fun x₀ => ?_
  · rw [(hasBasis_nhds_zero.prod hasBasis_nhds_zero).tendsto_iff hasBasis_nhds_zero]
    intro ε hε
    refine ⟨(fun i => ε i / 2, fun i => ε i / 2),
      ⟨fun i => half_pos (hε i), fun i => half_pos (hε i)⟩, fun p hp i => ?_⟩
    calc |(p.1 + p.2) i| ≤ |p.1 i| + |p.2 i| := abs_add_le _ _
      _ < ε i / 2 + ε i / 2 := add_lt_add (hp.1 i) (hp.2 i)
      _ = ε i := add_halves _
  · have h := (continuous_const_smul (-1)).tendsto 0
    simpa only [neg_one_smul, neg_zero] using h
  · let h : (ℕ →₀ ℝ) ≃ₜ (ℕ →₀ ℝ) :=
      { toEquiv := Equiv.addLeft x₀
        continuous_toFun := continuous_const_add x₀
        continuous_invFun := continuous_const_add (-x₀) }
    have := h.map_nhds_eq 0
    change map (fun x => x₀ + x) (𝓝 0) = 𝓝 (x₀ + 0) at this
    rw [add_zero] at this
    exact this.symm

/-- Multiplication of the finitely supported sequences by real numbers is jointly continuous for the
direct limit topology. -/
private theorem continuousSMul : ContinuousSMul ℝ (ℕ →₀ ℝ) := by
  have := isTopologicalAddGroup
  refine ContinuousSMul.of_nhds_zero ?_ (fun m => ?_) fun a => ?_
  · rw [((Metric.nhds_basis_ball (x := (0 : ℝ))).prod hasBasis_nhds_zero).tendsto_iff
      hasBasis_nhds_zero]
    intro ε hε
    refine ⟨(1, ε), ⟨one_pos, hε⟩, fun p hp i => ?_⟩
    have h1 : |p.1| < 1 := by
      have := hp.1
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at this
    calc |(p.1 • p.2) i| = |p.1| * |p.2 i| := by rw [smul_apply, smul_eq_mul, abs_mul]
      _ ≤ 1 * |p.2 i| := mul_le_mul_of_nonneg_right h1.le (abs_nonneg _)
      _ = |p.2 i| := one_mul _
      _ < ε i := hp.2 i
  · have h := (continuous_smul_const m).tendsto 0
    simpa only [zero_smul] using h
  · have h := (continuous_const_smul a).tendsto 0
    simpa only [smul_zero] using h

end DirectLimit

/-- Addition and negation of finitely supported real sequences are continuous for the direct
limit topology of the chain of the coordinate subspaces. -/
theorem isTopologicalAddGroup_iSup_coinduced :
    @IsTopologicalAddGroup (ℕ →₀ ℝ) (⨆ k : ℕ, TopologicalSpace.coinduced
      (lmapDomain ℝ ℝ Fin.val ∘ₗ (linearEquivFunOnFinite ℝ ℝ (Fin k)).symm.toLinearMap)
      inferInstance) _ :=
  DirectLimit.isTopologicalAddGroup

/-- Scalar multiplication of finitely supported real sequences is continuous for the direct limit
topology of the chain of the coordinate subspaces. -/
theorem continuousSMul_iSup_coinduced :
    @ContinuousSMul ℝ (ℕ →₀ ℝ) _ _ (⨆ k : ℕ, TopologicalSpace.coinduced
      (lmapDomain ℝ ℝ Fin.val ∘ₗ (linearEquivFunOnFinite ℝ ℝ (Fin k)).symm.toLinearMap)
      inferInstance) :=
  DirectLimit.continuousSMul

end Finsupp
