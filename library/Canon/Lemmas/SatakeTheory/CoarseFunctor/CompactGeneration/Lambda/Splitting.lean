/-
Subbundles of large degree are direct summands.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Existence
import Mathlib.Data.Int.Interval

/-!
# Splitting off subbundles of large degree

If in a reduced basis the lines of some members have much larger degree than those of the others,
the subbundle that they span is a direct summand: the obstruction lies in the first cohomology of
line bundles of large degree.

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.ReducedBasis.exists_forall_sub_mem_homLattice`: principal parts.
* `SatakeTheory.CoarseFunctor.Lambda.ReducedBasis.exists_projection`: direct summands.
* `SatakeTheory.CoarseFunctor.Lambda.ReducedBasis.exists_diagonal`: an endomorphism with given
  diagonal entries.
-/

open AlgebraicSet Module CurveField

namespace SatakeTheory.CoarseFunctor.Lambda

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  {L : Place k K → Submodule k V}

omit [IsAlgClosed k] [IsCurveField k K] in
/-- At a place every subspace is the image of a regular projection. -/
theorem exists_projection_at (hL : IsLatticeFamily L) (U : Submodule K V) [FiniteDimensional K V]
    (x : Place k K) : ∃ P ∈ homLattice L L x, (∀ v, P v ∈ U) ∧ ∀ v ∈ U, P v = v := by
  obtain ⟨b, hb, hbx⟩ := hL.exists_isAdapted U x
  refine ⟨∑ i, (b.coord (Sum.inl i)).smulRight (b (Sum.inl i)), fun v hv => ?_, fun v => ?_,
    fun v hv => ?_⟩
  · rw [LinearMap.sum_apply]
    refine sum_mem fun i _ => ?_
    rw [hbx] at hv ⊢
    exact smul_mem_basisLattice b (hv _) (self_mem_basisLattice b x _)
  · rw [LinearMap.sum_apply]
    exact sum_mem fun i _ => U.smul_mem _ (hb.inl_mem i)
  · have h : ∑ j, b.repr v (Sum.inr j) • b (Sum.inr j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [(hb v).1 hv, zero_smul]
    conv_rhs => rw [← b.sum_repr v]
    rw [Fintype.sum_sum_type, h, add_zero, LinearMap.sum_apply]
    rfl

namespace ReducedBasis

variable [CharZero k] {ι : Type*} (R : ReducedBasis L ι)

/-- **Principal parts of endomorphisms** whose entries have large degree are those of one
endomorphism. -/
theorem exists_forall_sub_mem_homLattice [Fintype ι] (hL : IsLatticeFamily L) {r : ι → ι → Prop}
    (hr : ∀ i j, r i j → 2 * (genus k K : ℤ) - 2 < R.deg i - R.deg j - degree R.defect)
    {A : Place k K → V →ₗ[K] V} (hA : {x | A x ∉ homLattice L L x}.Finite)
    (hAr : ∀ x i j, ¬ r i j → R.basis.repr (A x (R.basis j)) i = 0) :
    ∃ T : V →ₗ[K] V, (∀ i j, ¬ r i j → R.basis.repr (T (R.basis j)) i = 0) ∧
      ∀ x, A x - T ∈ homLattice L L x := by
  classical
  have h1 : ∀ i j, ∃ c : K, (¬ r i j → c = 0) ∧ (r i j → ∀ x, R.basis.repr (A x (R.basis j)) i - c ∈
      divisorLattice (R.divisor i - (R.divisor j + R.defect)) x) := fun i j => by
    by_cases h : r i j
    · set E := R.divisor i - (R.divisor j + R.defect) with hE
      obtain ⟨c, hc⟩ := exists_forall_sub_mem (D := E)
        (a := fun x => R.basis.repr (A x (R.basis j)) i)
        (by rw [hE, degree_sub, degree_add, sub_add_eq_sub_sub]; exact hr i j h) <| by
          refine ((hL.finite_setOf_ne R.basis).union (hA.union E.hasFiniteSupport)).subset
            fun x hx => ?_
          by_contra hn
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Function.mem_support] at hn
          refine hx ?_
          have h2 := hn.2.1 _ (hn.1 ▸ self_mem_basisLattice R.basis x j)
          rw [hn.1] at h2
          rw [divisorLattice, hn.2.2, neg_zero, ordGE_zero]
          exact h2 i
      exact ⟨c, fun h' => absurd h h', fun _ => hc⟩
    · exact ⟨0, fun _ => rfl, fun h' => absurd h' h⟩
  choose c hc0 hc using h1
  have hT : ∀ i j, R.basis.repr ((∑ i, ∑ j, c i j • R.elementary i j) (R.basis j)) i = c i j :=
    fun i j => by
    have h2 : (∑ i, ∑ j, c i j • R.elementary i j) (R.basis j) = ∑ i, c i j • R.basis i := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, elementary, LinearMap.smulRight_apply,
        Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, ite_smul, one_smul, zero_smul,
        smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [h2, Basis.repr_sum_self]
  refine ⟨∑ i, ∑ j, c i j • R.elementary i j, fun i j h => by rw [hT, hc0 i j h], fun x => ?_⟩
  rw [← R.sum_smul_elementary (A x), ← Finset.sum_sub_distrib]
  refine sum_mem fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine sum_mem fun j _ => ?_
  rw [← sub_smul]
  refine R.smul_elementary_mem i j ?_
  by_cases h : r i j
  · exact hc i j h x
  · rw [hAr x i j h, hc0 i j h, sub_self]
    exact zero_mem _

/-- **A subbundle of much larger degree than the quotient is a direct summand.** -/
theorem exists_projection [Fintype ι] (hL : IsLatticeFamily L) {S : Set ι}
    (hS : ∀ i ∈ S, ∀ j ∉ S, 2 * (genus k K : ℤ) - 2 < R.deg i - R.deg j - degree R.defect) :
    ∃ P : V →ₗ[K] V, (∀ x, P ∈ homLattice L L x) ∧ (∀ i ∈ S, P (R.basis i) = R.basis i) ∧
      ∀ v, P v ∈ Submodule.span K (R.basis '' S) := by
  classical
  have := R.basis.finiteDimensional_of_finite
  set U := Submodule.span K (R.basis '' S) with hU
  have hUS : ∀ i ∈ S, R.basis i ∈ U := fun i hi => Submodule.subset_span ⟨i, hi, rfl⟩
  have hUc : ∀ u, u ∈ U ↔ ∀ i ∉ S, R.basis.repr u i = 0 := fun u => by
    rw [hU, R.basis.mem_span_image]
    exact ⟨fun h i hi => by_contra fun hne => hi (h (Finsupp.mem_support_iff.2 hne)),
      fun h i hi => by_contra fun hne => Finsupp.mem_support_iff.1 hi (h i hne)⟩
  -- the coordinate projection is regular almost everywhere
  let Q : V →ₗ[K] V := R.basis.constr K fun i => if i ∈ S then R.basis i else 0
  have hQ : ∀ j, Q (R.basis j) = if j ∈ S then R.basis j else 0 := fun j => R.basis.constr_basis ..
  have hQU : ∀ v, Q v ∈ U := fun v => by
    rw [← R.basis.sum_repr v, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul, hQ]
    split
    · exact U.smul_mem _ (hUS i ‹_›)
    · rw [smul_zero]
      exact U.zero_mem
  have hQL : {x | Q ∉ homLattice L L x}.Finite := by
    refine (hL.finite_setOf_ne R.basis).subset fun x hx hLx => hx fun v hv => ?_
    rw [hLx] at hv ⊢
    rw [← R.basis.sum_repr v, map_sum]
    refine sum_mem fun l _ => ?_
    rw [map_smul, hQ]
    refine smul_mem_basisLattice _ (hv l) ?_
    split
    · exact self_mem_basisLattice _ _ _
    · exact zero_mem _
  choose P hP hPU hPid using exists_projection_at hL U
  obtain ⟨T, hT, hTL⟩ := R.exists_forall_sub_mem_homLattice hL (r := fun i j => i ∈ S ∧ j ∉ S)
    (fun i j h => hS i h.1 j h.2) (A := fun x => if Q ∈ homLattice L L x then 0 else P x - Q)
    (hQL.subset fun x hx hQx => hx (by rw [if_pos hQx]; exact zero_mem _)) fun x i j hij => by
      split
      · rw [LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
      by_cases hj : j ∈ S
      · rw [LinearMap.sub_apply, hPid x _ (hUS j hj), hQ, if_pos hj, sub_self, map_zero,
          Finsupp.zero_apply]
      · exact (hUc _).1 (U.sub_mem (hPU x _) (hQU _)) i fun hi => hij ⟨hi, hj⟩
  refine ⟨Q + T, fun x => ?_, fun i hi => ?_, fun v => ?_⟩
  · have h1 := hTL x
    split at h1
    · rw [zero_sub, Submodule.neg_mem_iff] at h1
      exact add_mem ‹_› h1
    · have h2 := sub_mem (hP x) h1
      rwa [sub_sub, sub_sub_cancel] at h2
  · rw [LinearMap.add_apply, hQ, if_pos hi, add_eq_left]
    exact R.basis.ext_elem fun l => by rw [hT l i fun h => h.2 hi, map_zero, Finsupp.zero_apply]
  · refine U.add_mem (hQU v) ?_
    rw [← R.basis.sum_repr v, map_sum]
    refine sum_mem fun j _ => ?_
    rw [map_smul]
    exact U.smul_mem _ ((hUc _).2 fun i hi => hT i j fun h => hi h.1)

/-- **An endomorphism with given diagonal entries.** -/
theorem exists_diagonal [Fintype ι] (hL : IsLatticeFamily L) {p : ι → ℤ}
    (hp : ∀ i j, p j < p i → 2 * (genus k K : ℤ) - 2 < R.deg i - R.deg j - degree R.defect) :
    ∃ D : V →ₗ[K] V, (∀ x, D ∈ homLattice L L x) ∧
      ∀ j, D (R.basis j) - p j • R.basis j ∈ Submodule.span K (R.basis '' {i | p j < p i}) := by
  choose P hP hPid hPU using fun u : ℤ => R.exists_projection hL (S := {i | u ≤ p i})
    fun i hi j hj => hp i j (lt_of_lt_of_le (not_le.1 hj) hi)
  obtain ⟨a, ha⟩ : ∃ a, ∀ i, a ≤ p i := (Set.finite_range p).bddBelow.imp fun a h i => h ⟨i, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, ∀ i, p i ≤ b := (Set.finite_range p).bddAbove.imp fun b h i => h ⟨i, rfl⟩
  refine ⟨a • LinearMap.id + ∑ u ∈ Finset.Ioc a b, P u, fun x => ?_, fun j => ?_⟩
  · exact add_mem (zsmul_mem (mem_homLattice.2 fun v hv => hv) a) (sum_mem fun u _ => hP u x)
  · have h1 : ∑ u ∈ Finset.Ioc a b, (if u ≤ p j then R.basis j else 0) = (p j - a) • R.basis j := by
      rw [← Finset.sum_filter, Finset.sum_const, ← natCast_zsmul,
        show {u ∈ Finset.Ioc a b | u ≤ p j} = Finset.Ioc a (p j) by
          ext u
          simp only [Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (hb j)⟩, h.2⟩⟩, Int.card_Ioc,
        Int.toNat_of_nonneg (sub_nonneg.2 (ha j))]
    have h2 : (a • LinearMap.id + ∑ u ∈ Finset.Ioc a b, P u : V →ₗ[K] V) (R.basis j) -
        p j • R.basis j =
          ∑ u ∈ Finset.Ioc a b, (P u (R.basis j) - if u ≤ p j then R.basis j else 0) := by
      rw [Finset.sum_sub_distrib, h1, sub_smul, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.id_apply]
      abel
    rw [h2]
    refine sum_mem fun u _ => ?_
    by_cases h : u ≤ p j
    · rw [if_pos h, hPid u j h, sub_self]
      exact zero_mem _
    · rw [if_neg h, sub_zero]
      have h3 : {i | u ≤ p i} ⊆ {i | p j < p i} := fun i hi => (not_le.1 h).trans_le hi
      exact Submodule.span_mono (Set.image_mono h3) (hPU u _)

end ReducedBasis

end SatakeTheory.CoarseFunctor.Lambda
