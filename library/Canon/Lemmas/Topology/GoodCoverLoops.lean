/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Subpath
import Mathlib.Topology.UnitInterval

/-!
# A compact set that carries the loops of a finitely covered space

Let a space be covered by finitely many simply connected open sets whose pairwise intersections
are path connected or empty.  Base points of the members, and arcs from them to points of the
intersections, form a compact set which carries all loops: a map of the space which is constant on
it kills every loop.

## Main results

* `Topology.exists_isCompact_forall_map_homotopic_refl`: the compact set.
-/

noncomputable section

open Set Topology unitInterval

namespace Topology

variable {X : Type*} [TopologicalSpace X]

/-- Two paths with the same ends inside a simply connected subset are homotopic. -/
theorem homotopic_of_isSimplyConnected {s : Set X} (hs : IsSimplyConnected s) {a b : X}
    (p q : Path a b) (hp : ∀ t, p t ∈ s) (hq : ∀ t, q t ∈ s) : p.Homotopic q := by
  have := hs.simplyConnectedSpace
  have ha : a ∈ s := by simpa using hp 0
  have hb : b ∈ s := by simpa using hp 1
  let lift : ∀ r : Path a b, (∀ t, r t ∈ s) → Path (⟨a, ha⟩ : s) ⟨b, hb⟩ := fun r hr =>
    { toFun := fun t => ⟨r t, hr t⟩
      continuous_toFun := r.continuous.subtype_mk _
      source' := Subtype.ext r.source
      target' := Subtype.ext r.target }
  exact (SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
    ⟨Subtype.val, continuous_subtype_val⟩

/-- **A compact set carrying all loops.**  Let the space `X` be covered by finitely many open
sets, each simply connected or empty, any two of which meet in a path connected set or not at
all.  There is a compact subset `K` such that a map from `X` which is constant on `K` takes every
loop to a null homotopic one. -/
theorem exists_isCompact_forall_map_homotopic_refl {ι : Type*} [Finite ι] (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (hU : ⋃ i, U i = univ)
    (hsc : ∀ i, (U i).Nonempty → IsSimplyConnected (U i))
    (hpc : ∀ i j, (U i ∩ U j).Nonempty → IsPathConnected (U i ∩ U j)) :
    ∃ K : Set X, IsCompact K ∧ ∀ {Y : Type*} [TopologicalSpace Y] (f : C(X, Y)) (y : Y),
      (∀ x ∈ K, f x = y) → ∀ (x : X) (q : Path x x),
        (q.map f.continuous).Homotopic (Path.refl (f x)) := by
  classical
  let J := {i : ι // (U i).Nonempty}
  let B : J → X := fun i => i.2.some
  have hB : ∀ i : J, B i ∈ U i := fun i => i.2.some_mem
  let T := {ij : J × J // (U ij.1.1 ∩ U ij.2.1).Nonempty}
  let P : T → X := fun ij => ij.2.some
  have hP : ∀ ij : T, P ij ∈ U ij.1.1.1 ∧ P ij ∈ U ij.1.2.1 := fun ij => ij.2.some_mem
  -- the arcs from the points of the intersections to the two base points
  have hj₁ : ∀ ij : T, JoinedIn (U ij.1.1.1) (P ij) (B ij.1.1) := fun ij =>
    (hsc _ ij.1.1.2).isPathConnected.joinedIn _ (hP ij).1 _ (hB _)
  have hj₂ : ∀ ij : T, JoinedIn (U ij.1.2.1) (P ij) (B ij.1.2) := fun ij =>
    (hsc _ ij.1.2.2).isPathConnected.joinedIn _ (hP ij).2 _ (hB _)
  refine ⟨range B ∪ ((⋃ ij : T, range (hj₁ ij).somePath) ∪ ⋃ ij : T, range (hj₂ ij).somePath),
    (finite_range B).isCompact.union
      ((isCompact_iUnion fun ij => isCompact_range (hj₁ ij).somePath.continuous).union
        (isCompact_iUnion fun ij => isCompact_range (hj₂ ij).somePath.continuous)),
    fun {Y} _ f y hf x₀ q₀ => ?_⟩
  have hfB : ∀ i : J, f (B i) = y := fun i => hf _ (Or.inl (mem_range_self i))
  -- the image of a path from a point to a base point inside one member
  let φ : ∀ (i : J) {a : X}, Path a (B i) → Path (f a) y := fun i _ r =>
    (r.map f.continuous).cast rfl (hfB i).symm
  have hφ : ∀ (i : J) (a : X) (r s : Path a (B i)),
      (∀ t, r t ∈ U i) → (∀ t, s t ∈ U i) → (φ i r).Homotopic (φ i s) := fun i a r s hr hs => by
    exact ((homotopic_of_isSimplyConnected (hsc _ i.2) r s hr hs).map f)
  -- it does not depend on the member
  have hindep : ∀ (i j : J) (a : X) (r : Path a (B i)) (s : Path a (B j)),
      (∀ t, r t ∈ U i) → (∀ t, s t ∈ U j) → (φ i r).Homotopic (φ j s) := by
    intro i j a r s hr hs
    have hai : a ∈ U i := by simpa using hr 0
    have haj : a ∈ U j := by simpa using hs 0
    let ij : T := ⟨(i, j), a, hai, haj⟩
    have hj : JoinedIn (U i.1 ∩ U j.1) a (P ij) :=
      (hpc _ _ ⟨a, hai, haj⟩).joinedIn _ ⟨hai, haj⟩ _ (hP ij)
    set m := hj.somePath
    set a₁ := (hj₁ ij).somePath
    set a₂ := (hj₂ ij).somePath
    have hfP : f (P ij) = y := by
      refine hf _ (Or.inr (Or.inl (mem_iUnion.2 ⟨ij, 0, ?_⟩)))
      exact (hj₁ ij).somePath.source
    let μ : Path (f a) y := (m.map f.continuous).cast rfl hfP.symm
    have key : ∀ (k : J) (b : Path (P ij) (B k)), (∀ t, f (b t) = y) →
        (φ k (m.trans b)).Homotopic μ := by
      intro k b hb
      have e : φ k (m.trans b) = μ.trans (Path.refl y) := by
        ext t
        simp only [φ, μ, Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
        split_ifs
        · rfl
        · exact hb _
      rw [e]
      exact ⟨Path.Homotopy.transRefl μ⟩
    have h₁ : ∀ t, (m.trans a₁) t ∈ U i := fun t => by
      rw [Path.trans_apply]
      split_ifs
      exacts [(hj.somePath_mem _).1, (hj₁ ij).somePath_mem _]
    have h₂ : ∀ t, (m.trans a₂) t ∈ U j := fun t => by
      rw [Path.trans_apply]
      split_ifs
      exacts [(hj.somePath_mem _).2, (hj₂ ij).somePath_mem _]
    exact ((hφ i a r (m.trans a₁) hr h₁).trans
      (key i a₁ fun t => hf _ (Or.inr (Or.inl (mem_iUnion.2 ⟨ij, t, rfl⟩))))).trans
      (((key j a₂ fun t => hf _ (Or.inr (Or.inr (mem_iUnion.2 ⟨ij, t, rfl⟩)))).symm).trans
        (hφ j a (m.trans a₂) s h₂ hs))
  have hex : ∀ a : X, ∃ i : J, a ∈ U i := fun a => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hU.ge (mem_univ a))
    exact ⟨⟨i, a, hi⟩, hi⟩
  choose idx hidx using hex
  have hto : ∀ a : X, JoinedIn (U (idx a).1) a (B (idx a)) := fun a =>
    (hsc _ (idx a).2).isPathConnected.joinedIn _ (hidx a) _ (hB _)
  let Φ : ∀ a : X, Path (f a) y := fun a => φ (idx a) (hto a).somePath
  -- a path inside a member
  have hseg : ∀ (i : J) (a b : X) (p : Path a b), (∀ t, p t ∈ U i) →
      ((p.map f.continuous).trans (Φ b)).Homotopic (Φ a) := by
    intro i a b p hp
    have hbi : b ∈ U i := by simpa using hp 1
    have hw : JoinedIn (U i.1) b (B i) :=
      (hsc _ i.2).isPathConnected.joinedIn _ hbi _ (hB i)
    set w := hw.somePath
    have hpw : ∀ t, (p.trans w) t ∈ U i := fun t => by
      rw [Path.trans_apply]
      split_ifs
      exacts [hp _, hw.somePath_mem _]
    have e : (p.map f.continuous).trans (φ i w) = φ i (p.trans w) := by
      ext t
      simp only [φ, Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
      split_ifs <;> rfl
    refine (Path.Homotopic.hcomp (Path.Homotopic.refl _)
      (hindep (idx b) i b _ w (hto b).somePath_mem hw.somePath_mem)).trans ?_
    rw [e]
    exact hindep i (idx a) a _ _ hpw (hto a).somePath_mem
  -- the subdivision of the loop
  obtain ⟨τ, hτ0, hτm, ⟨N, hN⟩, hτ⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun i : J => q₀ ⁻¹' U i) (fun i => (ho i).preimage q₀.continuous)
      (fun t _ => mem_iUnion.2 ⟨idx (q₀ t), hidx _⟩)
  have hind : ∀ n, (((q₀.subpath 0 (τ n)).map f.continuous).trans (Φ (q₀ (τ n)))).Homotopic
      (Φ (q₀ 0)) := by
    intro n
    induction n with
    | zero =>
      rw [hτ0]
      have e : (q₀.subpath 0 0).map f.continuous = Path.refl (f (q₀ 0)) := by
        ext t
        simp
      rw [e]
      exact ⟨Path.Homotopy.reflTrans _⟩
    | succ n ih =>
      obtain ⟨i, hi⟩ := hτ n
      have hmem : ∀ t, q₀.subpath (τ n) (τ (n + 1)) t ∈ U i := fun t => by
        have h := mem_range_self (f := q₀.subpath (τ n) (τ (n + 1))) t
        rw [Path.range_subpath_of_le _ _ _ (hτm n.le_succ)] at h
        obtain ⟨s, hs, hst⟩ := h
        rw [← hst]
        exact hi hs
      have hsplit : (((q₀.subpath 0 (τ n)).map f.continuous).trans
          ((q₀.subpath (τ n) (τ (n + 1))).map f.continuous)).Homotopic
          ((q₀.subpath 0 (τ (n + 1))).map f.continuous) := by
        rw [← Path.map_trans]
        exact Path.Homotopic.map ⟨Path.Homotopy.subpathTransSubpath q₀ _ _ _⟩ f
      refine ((Path.Homotopic.hcomp hsplit (Path.Homotopic.refl _)).symm.trans
        ⟨Path.Homotopy.transAssoc _ _ _⟩).trans ?_
      exact (Path.Homotopic.hcomp (Path.Homotopic.refl _) (hseg i _ _ _ hmem)).trans ih
  have h := hind N
  rw [hN N le_rfl] at h
  have main : ∀ {a b : X} (p : Path a b) (ha : a = x₀) (hb : b = x₀),
      ((p.map f.continuous).trans (Φ b)).Homotopic (Φ a) →
      ((p.cast ha.symm hb.symm).map f.continuous).Homotopic (Path.refl (f x₀)) := by
    intro a b p ha hb hh
    cases hb
    cases ha
    have e₁ : ((Φ x₀).trans (Φ x₀).symm).Homotopic (Path.refl _) :=
      Path.Homotopic.symm ⟨Path.Homotopy.reflTransSymm (Φ x₀)⟩
    refine ((Path.Homotopic.symm ⟨Path.Homotopy.transRefl _⟩).trans
      (Path.Homotopic.hcomp (Path.Homotopic.refl _) e₁.symm)).trans ?_
    exact ((Path.Homotopic.symm ⟨Path.Homotopy.transAssoc _ _ _⟩).trans
      (Path.Homotopic.hcomp hh (Path.Homotopic.refl _))).trans e₁
  have h' := main (q₀.subpath 0 1) q₀.source q₀.target h
  convert h' using 1
  ext t
  simp

end Topology
