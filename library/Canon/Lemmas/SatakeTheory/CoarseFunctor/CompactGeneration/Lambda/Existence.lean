/-
Every vector bundle on a curve has a reduced basis.
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.LineDegree
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.ReducedBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Existence of reduced bases

A line of largest degree in a vector bundle splits off up to a pole at one point, because the lines
of the quotient are not much larger.  So by induction on the rank a vector bundle on a curve has a
reduced basis, with a defect that depends only on the rank and on the genus.

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.exists_forall_sub_mem`: there is no first cohomology in large
  degrees.
* `SatakeTheory.CoarseFunctor.Lambda.exists_reducedBasis`
-/

open AlgebraicSet Module CurveField

namespace SatakeTheory.CoarseFunctor.Lambda

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  [CharZero k] {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  {L : Place k K → Submodule k V}

/-- **Principal parts in large degree** are those of one function. -/
theorem exists_forall_sub_mem {D : Place k K →₀ ℤ} (hD : 2 * (genus k K : ℤ) - 2 < degree D)
    {a : Place k K → K} (ha : {x | a x ∉ divisorLattice D x}.Finite) :
    ∃ c : K, ∀ x, a x - c ∈ divisorLattice D x := by
  have h1 := Descent.finrank_H0_of_lt_degree hD
  have h2 := chi_divisorLattice D
  rw [chi] at h2
  have := (isLatticeFamily_divisorLattice D).isFiniteFamily.2
  have : Subsingleton (H1 (divisorLattice D)) := (finrank_zero_iff (R := k)).1 (by omega)
  have h3 : (Submodule.Quotient.mk ⟨a, ha⟩ : H1 (divisorLattice D)) = 0 := Subsingleton.elim _ _
  obtain ⟨β, hβ, _, ⟨c, rfl⟩, hc⟩ :=
    Submodule.mem_sup.1 (Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 h3))
  refine ⟨c, fun x => ?_⟩
  have h4 : β x + c = a x := congrFun hc x
  rw [← h4, add_sub_cancel_right]
  exact mem_boundedAdeles.1 hβ x

/-- **Lifting a line** of the quotient by a line of larger degree. -/
theorem exists_lift (hL : IsLatticeFamily L) {v : V} {D E E' : Place k K →₀ ℤ}
    (hD : ∀ x (f : K), f • v ∈ L x ↔ f ∈ ordGE x (-D x)) {u : V ⧸ (K ∙ v)}
    (hE : ∀ x, ∀ f ∈ divisorLattice E x, f • u ∈ quotient L (K ∙ v) x) (hle : ∀ x, E' x ≤ E x)
    (hdeg : 2 * (genus k K : ℤ) - 2 < degree D - degree E') :
    ∃ w : V, (K ∙ v).mkQ w = u ∧ ∀ x, ∀ f ∈ divisorLattice E' x, f • w ∈ L x := by
  classical
  obtain ⟨w, rfl⟩ := (K ∙ v).mkQ_surjective u
  -- lifts at the places
  have h1 : ∀ x, ∃ a : K, (∀ f ∈ divisorLattice E' x, f • (w + a • v) ∈ L x) ∧
      ((∀ f ∈ divisorLattice E' x, f • w ∈ L x) → a = 0) := fun x => by
    by_cases h : ∀ f ∈ divisorLattice E' x, f • w ∈ L x
    · exact ⟨0, by simpa using h, fun _ => rfl⟩
    obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
    have hπn : ∀ n : ℤ, π ^ n ∈ ordGE x n := fun n => Or.inr (by rw [ord_zpow, hπ, mul_one])
    obtain ⟨w', hw', hw⟩ := hE x (π ^ (-E x)) (hπn _)
    rw [LinearMap.coe_restrictScalars, ← map_smul, ← sub_eq_zero, ← map_sub] at hw
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 hw)
    refine ⟨π ^ E x * c, fun f hf => ?_, fun h' => absurd h' h⟩
    have h2 : f • (w + (π ^ E x * c) • v) = (f * π ^ E x) • w' := by
      rw [← sub_add_cancel w' (π ^ (-E x) • w), ← hc, smul_add, smul_add, smul_smul, smul_smul,
        smul_smul, mul_assoc f (π ^ E x) (π ^ (-E x)), ← zpow_add₀ hπ0, add_neg_cancel, zpow_zero,
        mul_one, mul_assoc, add_comm]
    rw [h2]
    refine hL.smul_mem ?_ hw'
    rw [← mem_regular, ← ordGE_zero]
    have h3 := mul_mem_ordGE hf (hπn (E x))
    rw [mem_ordGE] at h3 ⊢
    exact h3.imp_right fun h4 => le_trans (by linarith [hle x]) h4
  choose a ha ha0 using h1
  -- they differ from a global one by regular multiples of `v`
  obtain ⟨c, hc⟩ := exists_forall_sub_mem (D := D - E') (by rwa [degree_sub]) (a := a) <| by
    refine ((diag_mem_adeles hL w).union E'.hasFiniteSupport).subset fun x hx => ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Function.mem_support] at hn
    refine hx ?_
    rw [ha0 x fun f hf => hL.smul_mem ?_ hn.1]
    · exact zero_mem _
    · rwa [divisorLattice, hn.2, neg_zero, ordGE_zero, mem_regular] at hf
  refine ⟨w + c • v, ?_, fun x f hf => ?_⟩
  · rw [map_add, map_smul, Submodule.mkQ_apply _ v, (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.mem_span_singleton_self v), smul_zero, add_zero]
  · have h2 := mul_mem_ordGE hf (hc x)
    rw [Finsupp.sub_apply, neg_sub, ← sub_eq_neg_add, sub_sub_cancel_left] at h2
    have h3 := (L x).sub_mem (ha x f hf) ((hD x _).2 h2)
    rwa [mul_smul, ← smul_sub, sub_smul, add_sub_assoc, sub_sub_cancel] at h3

omit [CharZero k] in
/-- The degree of a vector is at most that of its line. -/
theorem degree_le_of_smul_mem [FiniteDimensional K V] (hL : IsLatticeFamily L) {v : V} (hv : v ≠ 0)
    {E : Place k K →₀ ℤ} (h : ∀ x, ∀ f ∈ divisorLattice E x, f • v ∈ L x) :
    degree E ≤ bundleDegree (restrict L (K ∙ v)) := by
  obtain ⟨D, hD, h'⟩ := exists_divisor_restrict hL hv
  rw [hD]
  refine degree_mono fun x => ?_
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  have h1 := ((h' x (π ^ (-E x))).1 (h x _ (Or.inr (by rw [ord_zpow, hπ, mul_one])))).resolve_left
    (zpow_ne_zero _ hπ0)
  rw [ord_zpow, hπ] at h1
  omega

omit [CharZero k] in
/-- The lines of the quotient by a line of largest degree. -/
theorem bundleDegree_quotient_le [FiniteDimensional K V] (hL : IsLatticeFamily L) {v : V}
    (hv : v ≠ 0) (hmax : ∀ w : V, w ≠ 0 →
      bundleDegree (restrict L (K ∙ w)) ≤ bundleDegree (restrict L (K ∙ v)))
    {u : V ⧸ (K ∙ v)} (hu : u ≠ 0) : bundleDegree (restrict (quotient L (K ∙ v)) (K ∙ u)) ≤
      bundleDegree (restrict L (K ∙ v)) + 2 * genus k K := by
  set U := (K ∙ u).comap (K ∙ v).mkQ with hU
  have h1 : finrank K U = 2 := by
    rw [hU, finrank_comap_mkQ, finrank_span_singleton hv, finrank_span_singleton hu]
  have : Nontrivial U := nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨w, hw, h2⟩ := exists_bundleDegree_le (hL.restrict U)
  have h3 := bundleDegree_restrict_quotient hL (K ∙ v) (K ∙ u)
  have h4 : bundleDegree (restrict (restrict L U) (K ∙ w)) =
      bundleDegree (restrict L (K ∙ (w : V))) := by
    have hw' : (w : V) ≠ 0 := fun h => hw (Subtype.ext h)
    rw [bundleDegree, bundleDegree, chi_restrict_restrict hL, finrank_span_singleton hw,
      finrank_span_singleton hw', Submodule.map_span, Set.image_singleton, Submodule.subtype_apply]
  have h5 := hmax w fun h => hw (Subtype.ext h)
  rw [← hU] at h3
  rw [h1, h4] at h2
  push_cast at h2
  omega

omit [CharZero k] in
/-- A line of largest degree. -/
theorem exists_forall_bundleDegree_le [FiniteDimensional K V] [Nontrivial V]
    (hL : IsLatticeFamily L) : ∃ v : V, v ≠ 0 ∧ ∀ w : V, w ≠ 0 →
      bundleDegree (restrict L (K ∙ w)) ≤ bundleDegree (restrict L (K ∙ v)) := by
  obtain ⟨C, hC⟩ := exists_forall_bundleDegree_restrict_le hL
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨_, ⟨v, hv, rfl⟩, h⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ v : V, v ≠ 0 ∧ bundleDegree (restrict L (K ∙ v)) = z)
    ⟨C, by rintro _ ⟨v, -, rfl⟩; exact hC _⟩ ⟨_, v₀, hv₀, rfl⟩
  exact ⟨v, hv, fun w hw => h _ ⟨w, hw, rfl⟩⟩

/-- **Every vector bundle on a curve has a reduced basis.** -/
theorem exists_reducedBasis [FiniteDimensional K V] (hL : IsLatticeFamily L) {n : ℕ}
    (hn : finrank K V = n) : ∃ R : ReducedBasis L (Fin n),
      (∀ x, 0 ≤ R.defect x) ∧ degree R.defect ≤ n * (4 * genus k K) := by
  induction n generalizing V with
  | zero =>
    have := finrank_zero_iff.1 hn
    exact ⟨⟨Basis.empty V, 0, 0, fun i => i.elim0, fun x v hv i => i.elim0⟩, fun x => le_rfl,
      by simp [degree]⟩
  | succ n ih =>
    classical
    have : Nontrivial V := nontrivial_of_finrank_pos (R := K) (by omega)
    obtain ⟨v, hv, hmax⟩ := exists_forall_bundleDegree_le hL
    obtain ⟨D, hD, hDv⟩ := exists_divisor_restrict hL hv
    obtain ⟨R, hR, hdeg⟩ := ih (hL.quotient (K ∙ v)) (by
      have h1 := (K ∙ v).finrank_quotient_add_finrank
      rw [finrank_span_singleton hv] at h1
      omega)
    obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
    obtain ⟨x₀, -⟩ := exists_notMem_ring ht
    set E : Place k K →₀ ℤ := Finsupp.single x₀ (4 * genus k K : ℤ) with hE
    have hE0 : ∀ x, 0 ≤ E x := fun x => by
      rw [hE, Finsupp.single_apply]
      split <;> positivity
    have hEdeg : degree E = 4 * genus k K := Finsupp.sum_single_index rfl
    have h1 : ∀ i, ∃ w : V, (K ∙ v).mkQ w = R.basis i ∧
        ∀ x, ∀ f ∈ divisorLattice (R.divisor i - E) x, f • w ∈ L x := fun i => by
      refine exists_lift hL hDv (R.smul_mem i) (fun x => ?_) ?_
      · rw [Finsupp.sub_apply]
        exact sub_le_self _ (hE0 x)
      · have h2 := degree_le_of_smul_mem (hL.quotient (K ∙ v)) (R.basis.ne_zero i) (R.smul_mem i)
        have h3 := bundleDegree_quotient_le hL hv hmax (R.basis.ne_zero i)
        rw [degree_sub, hEdeg]
        omega
    choose w hw hwL using h1
    have hind : LinearIndependent K (Fin.cons v w : Fin (n + 1) → V) := by
      have h2 : LinearIndependent K ((K ∙ v).mkQ ∘ w) := by
        rw [show ⇑(K ∙ v).mkQ ∘ w = R.basis from funext hw]
        exact R.basis.linearIndependent
      refine linearIndependent_finCons.2 ⟨h2.of_comp _, fun hvw => hv ?_⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hvw
      have h3 : ∑ i, c i • R.basis i = 0 := by
        simp only [← hw, ← map_smul, ← map_sum, hc]
        exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self v)
      have h4 := Fintype.linearIndependent_iff.1 R.basis.linearIndependent c h3
      rw [← hc]
      simp [h4]
    let b : Basis (Fin (n + 1)) K V := basisOfLinearIndependentOfCardEqFinrank hind (by simp [hn])
    have hb0 : b 0 = v := by simp [b]
    have hbs : ∀ i : Fin n, b i.succ = w i := fun i => by simp [b]
    have hrepr : ∀ u (i : Fin n), b.repr u i.succ = R.basis.repr ((K ∙ v).mkQ u) i := fun u i => by
      have h2 : (K ∙ v).mkQ u = ∑ i : Fin n, b.repr u i.succ • R.basis i := by
        conv_lhs => rw [← b.sum_repr u]
        rw [map_sum, Fin.sum_univ_succ, map_smul, hb0, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self v), smul_zero,
          zero_add]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hbs, hw]
      rw [h2, Basis.repr_sum_self]
    have hsucc : ∀ x, ∀ u ∈ L x, ∀ i : Fin n,
        b.repr u i.succ ∈ divisorLattice (R.divisor i + R.defect) x := fun x u hu i => by
      rw [hrepr]
      exact R.repr_mem x _ ⟨u, hu, rfl⟩ i
    refine ⟨⟨b, Fin.cons D fun i => R.divisor i - E, R.defect + E, fun i => ?_, fun x u hu i => ?_⟩,
      fun x => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · rw [hb0, Fin.cons_zero]
        exact fun x f hf => (hDv x f).2 hf
      · rw [hbs, Fin.cons_succ]
        exact hwL i
    · refine Fin.cases ?_ (fun i => ?_) i
      · rw [Fin.cons_zero]
        obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
        have hπn : ∀ n : ℤ, π ^ n ∈ ordGE x n := fun n => Or.inr (by rw [ord_zpow, hπ, mul_one])
        set N : ℤ := R.defect x + E x with hN
        have h2 : π ^ N • u ∈ L x := hL.smul_mem (mem_ring_of_ord_nonneg x (by
          rw [ord_zpow, hπ, mul_one]
          exact add_nonneg (hR x) (hE0 x))) hu
        have h3 : ∀ i : Fin n, π ^ N • b.repr u i.succ • w i ∈ L x := fun i => by
          rw [smul_smul]
          refine hwL i x _ ?_
          have h4 := mul_mem_ordGE (hπn N) (hsucc x u hu i)
          rw [divisorLattice, Finsupp.sub_apply]
          rwa [hN, Finsupp.add_apply, show R.defect x + E x + -(R.divisor i x + R.defect x) =
            -(R.divisor i x - E x) by ring, ← hN] at h4
        have h4 : π ^ N • b.repr u 0 • v ∈ L x := by
          have h5 := b.sum_repr u
          simp only [Fin.sum_univ_succ, hb0, hbs] at h5
          rw [eq_sub_of_add_eq h5, smul_sub, Finset.smul_sum]
          exact (L x).sub_mem h2 (sum_mem fun i _ => h3 i)
        rw [smul_smul, hDv] at h4
        have h5 := mul_mem_ordGE (hπn (-N)) h4
        rw [← mul_assoc, ← zpow_add₀ hπ0, neg_add_cancel, zpow_zero, one_mul, ← neg_add] at h5
        rwa [divisorLattice, Finsupp.add_apply, Finsupp.add_apply, add_comm (D x)]
      · rw [Fin.cons_succ, sub_add_add_cancel]
        exact hsucc x u hu i
    · rw [Finsupp.add_apply]
      exact add_nonneg (hR x) (hE0 x)
    · rw [degree_add, hEdeg]
      push_cast
      linarith

end SatakeTheory.CoarseFunctor.Lambda
