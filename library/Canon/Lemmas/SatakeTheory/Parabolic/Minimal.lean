import Canon.Lemmas.SatakeTheory.Parabolic.IsParabolic

/-!
# Minimal parabolic subgroups

Let `B` be a Borel subgroup of a connected reductive group and `α` a simple root.  The attractor of
a dominant cocharacter that vanishes on `α`, and on no other simple root, is a parabolic subgroup.
Its Lie algebra is spanned by that of `B` and a root vector of `-α`, and its points do not form a
solvable group.

## Main result

* `SatakeTheory.Parabolic.exists_minimalParabolic`
-/

universe u

open HopfAlgebra RootPairing

namespace SatakeTheory.Parabolic

/-- A dominant cocharacter that vanishes on one simple root only vanishes on no other positive
root. -/
theorem nonneg_and_eq_of_isPos {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {R : RootDatum ι X Y} [Finite ι] [R.IsReduced] {b : R.Base} {i : ι} {l : X →+ ℤ}
    (hl : ∀ j ∈ b.support, 0 ≤ l (R.root j) ∧ (l (R.root j) = 0 ↔ j ∈ ({i} : Set ι))) {j : ι}
    (hj : b.IsPos j) : 0 ≤ l (R.root j) ∧ (l (R.root j) = 0 → j = i) := by
  refine hj.induction_on_add (p := fun j => 0 ≤ l (R.root j) ∧ (l (R.root j) = 0 → j = i))
    (fun j hj => ⟨(hl j hj).1, (hl j hj).2.1⟩) fun m n j h hm hn => ?_
  have hn' := hl n hn
  rw [h, map_add]
  refine ⟨add_nonneg hm.1 hn'.1, fun h0 => ?_⟩
  obtain rfl : m = i := hm.2 (by omega)
  obtain rfl : n = m := hn'.2.1 (by omega)
  have := isAddTorsionFree_weight R
  exact (R.nsmul_notMem_range_root (n := 2) (i := n) ⟨j, by rw [h, two_nsmul]⟩).elim

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- **The minimal parabolic subgroup of a simple root** of a connected reductive group. -/
theorem exists_minimalParabolic (hH : IsReductive k H) (P : BorelTorus k H X) {α : X}
    (hα : α ∈ P.simpleRoots) : ∃ l : X →+ ℤ,
      attractorIdeal (innerAction P.torus) l ≤ P.borel ∧
      ¬ Group.IsSolvable (Points k (H ⧸ attractorIdeal (innerAction P.torus) l) k) ∧
      ∀ ξ ∈ P.weightSpace (-α), ξ ≠ 0 →
        (idealLie k (attractorIdeal (innerAction P.torus) l)).toSubmodule ≤
          P.borelLie ⊔ Submodule.span k {ξ} := by
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq
  rw [F.simpleRoots_eq hb] at hα
  obtain ⟨i, hi, rfl⟩ := hα
  obtain ⟨l, hl⟩ := exists_face b {i}
  let := R.indexNeg
  have hneg (j : ι) : R.root (-j) = -R.root j := by simp
  have h0 : l (R.root i) = 0 := (hl i hi).2.2 rfl
  refine ⟨l, ?_, fun h => ?_, fun ξ hξ hξ0 => ?_⟩
  · rw [hb, attractorIdeal_le_borelIdeal_iff F]
    exact fun j hj => (nonneg_and_eq_of_isPos hl hj).1
  · have hle : pointsOn k (attractorIdeal (innerAction P.torus) l) ≤
        (subgroupPoints (k := k) (R := k) (attractorIdeal (innerAction P.torus) l)).range :=
      (Subgroup.closure_le _).2 fun g hg => exists_subgroupPoints_eq _ hg
    have := Group.isSolvable_of_surjective (MonoidHom.rangeRestrict_surjective
      (subgroupPoints (k := k) (R := k) (attractorIdeal (innerAction P.torus) l)))
    have hmem (m : ι) (hm : 0 ≤ l (R.root m)) :
        F.rootVec m ∈ idealLie k (attractorIdeal (innerAction P.torus) l) :=
      (toSubmodule_idealLie_attractor F l).ge (F.rootVec_mem_torusRootSpan_iff.2 hm)
    obtain ⟨c, hc⟩ := F.exists_base_idealLie_le
      (Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hle)) fun m =>
        (toSubmodule_idealLie_attractor F l).ge (F.torusLie_mem _ m)
    exact (Base.IsPos.neg_iff_not c i).1 ((F.rootVec_mem_borelSubalgebra_iff c).1 (hc (hmem _
      (by rw [hneg, map_neg, h0, neg_zero])))) ((F.rootVec_mem_borelSubalgebra_iff c).1
        (hc (hmem i h0.ge)))
  · rw [toSubmodule_idealLie_attractor F, F.borelLie_eq hb]
    refine sup_le (le_sup_left.trans' le_sup_left) (Submodule.span_le.2 ?_)
    rintro _ ⟨j, hj, rfl⟩
    by_cases hpos : b.IsPos j
    · exact Submodule.mem_sup_left ((F.rootVec_mem_borelSubalgebra_iff b).2 hpos)
    · refine Submodule.mem_sup_right ?_
      have h1 := nonneg_and_eq_of_isPos hl ((Base.IsPos.neg_iff_not b j).2 hpos)
      rw [hneg, map_neg] at h1
      change 0 ≤ l (R.root j) at hj
      rcases F.eigen_cases hξ0 (P.mem_weightSpace_iff_forall_lie.1 hξ) with ⟨h2, -⟩ | ⟨m, hm, h2⟩
      · exact (R.ne_zero i (neg_eq_zero.1 h2)).elim
      · obtain rfl : m = j := R.root.injective (by
          rw [hm, ← h1.2 (by omega), hneg, neg_neg])
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h2
        exact (Submodule.smul_mem_iff _ fun h => hξ0 (by rw [h, zero_smul])).1
          (Submodule.mem_span_singleton_self _)

end SatakeTheory.Parabolic
