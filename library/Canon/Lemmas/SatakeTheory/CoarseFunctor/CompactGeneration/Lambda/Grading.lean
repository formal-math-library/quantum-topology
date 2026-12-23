/-
Grading elements of vector bundles on a curve with first cohomology after a large twist.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Dirichlet
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Element
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.HomBundle
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.LineSum
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.TraceEstimate

/-!
# Deep bundles have a grading element

Let a vector bundle of degree zero on a curve, with regular multilinear forms, still have first
cohomology after a twist by a divisor of large degree.  Then the degrees of a reduced basis are far
apart, and there is an endomorphism of the bundle that kills the forms, has small integral
eigenvalues and a large trace on the cohomology.  The roots of its adjoint action on the
endomorphisms that kill the forms are at least zero on sections and at most zero on the first
cohomology.

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.exists_grading`
-/

open AlgebraicSet Module CurveField SatakeTheory.CoarseFunctor.Point

namespace SatakeTheory.CoarseFunctor.Lambda

universe v

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]

section Reduced

variable {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  {L : Place k K → Submodule k V} {ι : Type*} [Fintype ι] (R : ReducedBasis L ι)

namespace ReducedBasis

/-- **A twist of a bundle has no first cohomology** if the lines of a reduced basis have large
degree in it. -/
theorem subsingleton_H1_twist [CharZero k] {E : Place k K →₀ ℤ}
    (hE : ∀ i, 2 * (genus k K : ℤ) - 2 < R.deg i + degree E) : Subsingleton (H1 (twist L E)) := by
  refine subsingleton_of_forall_eq 0 fun q => ?_
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.mkQ_surjective _ q
  have h1 : ∀ i, ∃ c : K, ∀ x, R.basis.repr (a x) i - c ∈ divisorLattice (R.divisor i + E) x :=
    fun i => exists_forall_sub_mem (by rw [degree_add]; exact hE i) <| by
      refine ((mem_adeles.1 ha).union (E.hasFiniteSupport.union R.defect.hasFiniteSupport)).subset
        fun x hx => ?_
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Function.mem_support] at hn
      refine hx ?_
      have h2 := R.repr_mem x (a x) (one_smul K (a x) ▸ hn.1 1 (by
        rw [hn.2.1, ordGE_zero]
        exact one_mem x.ring)) i
      rwa [divisorLattice, Finsupp.add_apply, hn.2.2, ← hn.2.1, ← Finsupp.add_apply] at h2
  choose c hc using h1
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_comap.2 (Submodule.mem_sup.2
    ⟨fun x => a x - ∑ i, c i • R.basis i, mem_boundedAdeles.2 fun x f hf => ?_, _, ⟨_, rfl⟩,
      funext fun x => sub_add_cancel _ _⟩))
  rw [← R.basis.sum_repr (a x), ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  rw [← sub_smul, smul_smul]
  refine R.smul_mem i x _ ?_
  have h2 := mul_mem_ordGE hf (hc i x)
  rwa [Finsupp.add_apply, neg_add, add_comm (-_), add_neg_cancel_left] at h2

variable {R} {p : ι → ℤ} {s : ℚ} {Q : ℕ} (h : R.IsScale p s Q)
include h

/-- The weights of a bundle of degree zero have sum zero. -/
theorem IsScale.sum_eq_zero (hL : IsLatticeFamily L) (hdeg : bundleDegree L = 0)
    (hQ : 2 * Fintype.card ι < Q) : ∑ i, p i = 0 := by
  have h1 : (∑ i, R.deg i : ℚ) ≤ 0 := by exact_mod_cast hdeg ▸ R.sum_deg_le hL
  have h2 : (0 : ℚ) ≤ ∑ i, (R.deg i + degree R.defect : ℚ) := by
    exact_mod_cast hdeg ▸ R.bundleDegree_le hL
  have h3 : |∑ i, (R.deg i - p i * s : ℚ)| ≤ Fintype.card ι * (s / Q) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h.abs_sub_le i).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  have h4 : (2 * Fintype.card ι / Q : ℚ) * s < 1 * s := mul_lt_mul_of_pos_right
    ((div_lt_one (by exact_mod_cast hQ.pos)).2 (by exact_mod_cast hQ)) h.pos
  have h5 := mul_le_mul_of_nonneg_left h.defect_le (Nat.cast_nonneg (α := ℚ) (Fintype.card ι))
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, abs_le] at h3
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  have h6 : (2 * Fintype.card ι / Q : ℚ) * s = 2 * (Fintype.card ι * (s / Q)) := by ring
  have h7 : (-1 : ℚ) < ∑ i, (p i : ℚ) := lt_of_mul_lt_mul_right (by linarith) h.pos.le
  have h8 : ∑ i, (p i : ℚ) < 1 := lt_of_mul_lt_mul_right (by linarith) h.pos.le
  have h9 : -1 < ∑ i, p i := by exact_mod_cast h7
  have h10 : ∑ i, p i < 1 := by exact_mod_cast h8
  omega

variable {α : Type*} {a : α → ℕ} (S : StabiliserForms L a)

/-- The endomorphisms of large order that kill the forms are spanned by some of bounded degree. -/
theorem IsScale.comap_orderGE_le_span (hQ : 6 < Q) {m : ℤ}
    (hm : ∀ i j, (m : ℚ) ≤ (p i - p j - 3 / Q) * s) (u : ℤ) :
    (orderGE R.basis p u).comap S.stabiliser.subtype ≤ Submodule.span K
      {X | X ∈ (orderGE R.basis p u).comap S.stabiliser.subtype ∧
        DegreeGE (restrict (homLattice L L) S.stabiliser) m X} := by
  intro X hX
  let c : (V →ₗ[K] V) →ₗ[K] S.stabiliser := S.correct.codRestrict _ S.correct_mem_stabiliser
  have h1 : c X = X := Subtype.ext (S.correct_eq_self X.2)
  rw [← h1, ← R.sum_smul_elementary (X : V →ₗ[K] V), map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_sum]
  refine sum_mem fun j _ => ?_
  rw [map_smul]
  by_cases hij : R.basis.repr (X.1 (R.basis j)) i = 0
  · rw [hij, zero_smul]
    exact zero_mem _
  have h2 : DegreeGE (homLattice L L) (R.deg i - R.deg j - degree R.defect)
      (S.correct (R.elementary i j)) :=
    (R.degreeGE_elementary i j).map fun x X hX => S.correct_mem_homLattice hX
  have h3 := h.le_deg_sub i j
  have h4 : m ≤ R.deg i - R.deg j - degree R.defect := by exact_mod_cast (hm i j).trans h3
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨h.mem_orderGE h2 ?_, ?_⟩)
  · have h5 : (u : ℚ) ≤ p i - p j := by exact_mod_cast mem_orderGE_iff.1 hX i j hij
    have h6 : (6 / Q : ℚ) < 1 := (div_lt_one (by exact_mod_cast hQ.pos)).2 (by exact_mod_cast hQ)
    have h7 : (6 / Q : ℚ) = 3 / Q + 3 / Q := by ring
    push_cast
    exact (mul_lt_mul_of_pos_right (by linarith) h.pos).trans_le h3
  · obtain ⟨D, hD, h5⟩ := h2
    exact ⟨D, h4.trans hD, h5⟩

variable [CharZero k]

/-- **The traces of an element** that multiplies the members of the basis by their weights, on the
bundle and on the endomorphisms that kill the forms. -/
theorem IsScale.exists_eulerTrace (hL : IsLatticeFamily L) (hdeg : bundleDegree L = 0)
    (hS : bundleDegree (restrict (homLattice L L) S.stabiliser) = 0) (hQ : 6 < Q)
    (hQι : 2 * Fintype.card ι < Q) (hs : (genus k K : ℚ) + 2 ≤ s) (hp : ∃ i, p i ≠ 0)
    {T : endomorphisms L} (hT : T.1 - weightMap R.basis p ∈ orderGE R.basis p 1) :
    ∃ (P : ℕ) (τ : ℤ), 0 < P ∧ (∀ i, |p i| ≤ P) ∧ s * P ^ 2 ≤ 2 * τ ∧
      (∀ E (T' : endomorphisms (twist L E)), T'.1 = T.1 → eulerTrace (twist L E) T' = τ) ∧
      ∀ T' : endomorphisms (restrict (homLattice L L) S.stabiliser),
        (∀ X, (T'.1 X : V →ₗ[K] V) = ⁅T.1, (X : V →ₗ[K] V)⁆) →
        ∃ ρ : ℤ, eulerTrace _ T' = ρ ∧ |ρ| ≤ 48 * Fintype.card ι ^ 2 * τ := by
  have := R.basis.finiteDimensional_of_finite
  obtain ⟨i₀, hi₀⟩ := hp
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => (p i).natAbs)
    ⟨i₀, Finset.mem_univ _⟩
  have hP : ∀ i, |p i| ≤ (p j).natAbs := fun i => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hj i (Finset.mem_univ i)
  have hp0 := h.sum_eq_zero hL hdeg hQι
  obtain ⟨τ, hτ, hτs⟩ := exists_eulerTrace_eq_and_le hL hdeg T hT hP hp0 (s := s) (e := 1 / Q)
    fun i => ⟨R.deg i, by
      have := (abs_le.1 (h.abs_sub_le i)).1
      have h1 : (p i - 1 / Q : ℚ) * s = p i * s - s / Q := by ring
      linarith, R.divisor i, le_rfl, R.smul_mem i⟩
  have hP0 : 0 < (p j).natAbs := (Int.natAbs_pos.2 hi₀).trans_le (hj i₀ (Finset.mem_univ _))
  have hτP : s * (p j).natAbs ^ 2 ≤ 2 * τ := by
    have h1 : ((p j).natAbs : ℚ) ^ 2 ≤ ∑ i, (p i : ℚ) ^ 2 := by
      rw [Nat.cast_natAbs, ← Int.cast_pow, sq_abs, Int.cast_pow]
      exact Finset.single_le_sum (f := fun i => (p i : ℚ) ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ j)
    have h2 : (2 * Fintype.card ι / Q : ℚ) * (p j).natAbs ≤ 1 * (p j).natAbs :=
      mul_le_mul_of_nonneg_right ((div_le_one (by exact_mod_cast hQι.pos)).2
        (by exact_mod_cast hQι.le)) (Nat.cast_nonneg _)
    have h3 : ((p j).natAbs : ℚ) ≤ (p j).natAbs ^ 2 := by
      exact_mod_cast Nat.le_self_pow two_ne_zero _
    have h4 : (2 * Fintype.card ι / Q : ℚ) * (p j).natAbs =
        2 * (1 / Q * (p j).natAbs * Fintype.card ι) := by ring
    have h5 := mul_le_mul_of_nonneg_left (show ((p j).natAbs : ℚ) ^ 2 ≤
      2 * (∑ i, (p i : ℚ) ^ 2 - 1 / Q * (p j).natAbs * Fintype.card ι) by linarith) h.pos.le
    linarith
  refine ⟨(p j).natAbs, τ, hP0, hP, hτP, fun E T' hT' => ?_, fun T' hT' => ?_⟩
  · rw [← hτ, ← eulerTrace_twist hL T hT hp0 E]
    exact congrArg _ (Subtype.ext hT')
  set P := (p j).natAbs
  have hpp : ∀ i j, |p i - p j| ≤ (2 * P : ℕ) := fun i j => by
    have h1 := abs_sub (p i) (p j)
    have h2 := hP i
    have h3 := hP j
    omega
  have hs0 := h.pos
  obtain ⟨ρ, hρ, hρm⟩ := exists_eulerTrace_eq_and_abs_le
    ((isLatticeFamily_homLattice hL hL).restrict S.stabiliser) hS T'
    (F := fun u => (orderGE R.basis p u).comap S.stabiliser.subtype)
    (fun u w huw => Submodule.comap_mono (orderGE_anti huw))
    (fun u X hX => by
      have := lie_sub_mem_orderGE hT hX
      rwa [Submodule.subtype_apply, ← hT' X] at this)
    (eq_top_iff.2 fun X _ => mem_orderGE_of_forall_le fun i j => (abs_le.1 (hpp i j)).1)
    ((Submodule.eq_bot_iff _).2 fun X hX => Subtype.ext (eq_zero_of_mem_orderGE
      (fun i j => Int.lt_add_one_iff.2 (abs_le.1 (hpp i j)).2) hX))
    (m := ⌈(2 * P + 1) * s⌉₊) (h.comap_orderGE_le_span S hQ fun i j => by
      have h1 : (-(2 * P) : ℚ) ≤ p i - p j := by exact_mod_cast (abs_le.1 (hpp i j)).1
      have h2 : (3 / Q : ℚ) ≤ 1 := (div_le_one (by exact_mod_cast hQ.pos)).2
        (by exact_mod_cast (by omega : 3 ≤ Q))
      have h3 := mul_le_mul_of_nonneg_right
        (show (-(2 * P + 1) : ℚ) ≤ p i - p j - 3 / Q by linarith) hs0.le
      have h4 := Nat.le_ceil ((2 * P + 1) * s)
      push_cast
      linarith)
  refine ⟨ρ, hρ, ?_⟩
  have h1 : finrank K S.stabiliser ≤ Fintype.card ι ^ 2 := by
    refine (Submodule.finrank_le _).trans_eq ?_
    rw [finrank_linearMap, finrank_eq_card_basis R.basis, sq]
  have h2 := (Nat.ceil_lt_add_one (show 0 ≤ (2 * P + 1) * s by positivity)).le
  have h3 : (1 : ℚ) ≤ P := by exact_mod_cast hP0
  have h4 : (⌈(2 * P + 1) * s⌉₊ + genus k K + 1 : ℚ) ≤ 4 * (P * s) := by
    have := mul_le_mul_of_nonneg_right h3 hs0.le
    linarith
  have h5 : (|ρ| : ℚ) ≤
      3 * (2 * P) * (finrank K S.stabiliser * (⌈(2 * P + 1) * s⌉₊ + genus k K + 1)) := by
    exact_mod_cast hρm
  have h6 : (|ρ| : ℚ) ≤ 48 * Fintype.card ι ^ 2 * τ :=
    calc (|ρ| : ℚ) ≤ 3 * (2 * P) * (Fintype.card ι ^ 2 * (4 * (P * s))) := h5.trans <| by
          have : (finrank K S.stabiliser : ℚ) ≤ Fintype.card ι ^ 2 := by exact_mod_cast h1
          gcongr
      _ = 24 * Fintype.card ι ^ 2 * (s * P ^ 2) := by ring
      _ ≤ 24 * Fintype.card ι ^ 2 * (2 * τ) := by gcongr
      _ = 48 * Fintype.card ι ^ 2 * τ := by ring
  exact_mod_cast h6

end ReducedBasis

end Reduced

variable [CharZero k]

/-- Twice an operator has twice the roots. -/
theorem applyRoots_add_self {M : Type*} [AddCommGroup M] (U : M →+ M) (l : List ℤ) (v : M) :
    applyRoots (U + U) (l.map (2 * ·)) v = applyRoots U l ((2 : ℤ) ^ l.length • v) := by
  induction l generalizing v with
  | nil => simp [applyRoots]
  | cons a l ih =>
    simp only [List.map_cons, applyRoots, ih, List.length_cons, map_zsmul, AddMonoidHom.add_apply]
    congr 1
    module

/-- **Deep bundles have a grading element.** The constant `c₀` depends on the curve, on the rank and
on the numbers of arguments of the forms, and `M` also on `A`. -/
theorem exists_grading {α : Type*} [Fintype α] (a : α → ℕ) (n : ℕ) :
    ∃ c₀ : ℕ, ∀ A : ℕ, ∃ M : ℤ, ∀ {V : Type v} [AddCommGroup V] [Module k V] [Module K V]
      [IsScalarTower k K V] [FiniteDimensional K V] {L : Place k K → Submodule k V}
      (S : StabiliserForms L a) {E : Place k K →₀ ℤ}, IsLatticeFamily L → finrank K V = n →
      bundleDegree L = 0 → bundleDegree (restrict (homLattice L L) S.stabiliser) = 0 →
      M ≤ degree E → ¬ Subsingleton (H1 (twist L E)) →
      ∃ (T : endomorphisms L) (P : ℕ) (τ : ℤ), T.1 ∈ S.stabiliser ∧ 0 < P ∧ A * P ≤ τ ∧
        (∃ l : List ℤ, (∀ z ∈ l, |z| ≤ P) ∧ ∀ v, applyRoots (T.1 : V →+ V) l v = 0) ∧
        (∃ l : List ℤ, (∀ z ∈ l, 0 ≤ z) ∧ ∀ X : V →ₗ[K] V, (∀ x, X ∈ homLattice L L x) →
          applyRoots (commutatorHom T.1) l X = 0) ∧
        (∃ l : List ℤ, (∀ z ∈ l, z ≤ 0) ∧ ∀ Y ∈ S.stabiliser, ∀ U : Set (Place k K),
          ∃ Z ∈ S.stabiliser, (∀ x ∈ U, Z ∈ homLattice L L x) ∧
            ∀ x ∉ U, applyRoots (commutatorHom T.1) l Y - Z ∈ homLattice L L x) ∧
        (∀ E (T' : endomorphisms (twist L E)), T'.1 = T.1 → eulerTrace (twist L E) T' = τ) ∧
        ∀ T' : endomorphisms (restrict (homLattice L L) S.stabiliser),
          (∀ X, (T'.1 X : V →ₗ[K] V) = ⁅T.1, (X : V →ₗ[K] V)⁆) →
            ∃ ρ : ℤ, eulerTrace _ T' = 2 * ρ ∧ |ρ| ≤ c₀ * τ := by
  refine ⟨48 * n ^ 2, fun A => ?_⟩
  set Q := ∑ l, (2 * a l + 4) + 2 * n + 7 with hQ
  obtain ⟨M, hM⟩ := exists_scale (ι := Fin n) (Q := Q) (by omega)
    (4 * n * genus k K * Q + 2 * A + 4 * genus k K + 2)
  refine ⟨M + 2 * genus k K, fun {V} _ _ _ _ _ L S E hL hn hdeg hS hE hH => ?_⟩
  obtain ⟨R, -, hR⟩ := exists_reducedBasis hL hn
  obtain ⟨i, hi⟩ : ∃ i, R.deg i + degree E ≤ 2 * (genus k K : ℤ) - 2 := by
    by_contra! h
    exact hH (R.subsingleton_H1_twist h)
  obtain ⟨s, hs, hs0, p, hp, hps⟩ := hM R.deg ⟨i, by
    have := neg_le_abs (R.deg i)
    omega⟩
  have hQ0 : (0 : ℚ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hn0 : (0 : ℚ) ≤ 4 * n * genus k K * Q := by positivity
  have hA0 : (0 : ℚ) ≤ A := by positivity
  have hg0 : (0 : ℚ) ≤ genus k K := by positivity
  have hQa : ∀ l, 2 * a l + 3 < Q := fun l => by
    have := Finset.single_le_sum (f := fun l => 2 * a l + 4) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ l)
    omega
  have h : R.IsScale p s Q := ⟨hs0, hps, by
    rw [le_div_iff₀ hQ0]
    have h1 : (degree R.defect : ℚ) ≤ n * (4 * genus k K) := by exact_mod_cast hR
    have h2 := mul_le_mul_of_nonneg_right h1 hQ0.le
    linarith⟩
  have hgs : 2 * (genus k K : ℚ) - 2 < (1 - 3 / Q) * s := by
    have h1 : (3 / Q : ℚ) ≤ 1 / 2 := (div_le_div_iff₀ hQ0 two_pos).2
      (by exact_mod_cast (by omega : 3 * 2 ≤ 1 * Q))
    have h2 := mul_le_mul_of_nonneg_right (show (1 / 2 : ℚ) ≤ 1 - 3 / Q by linarith) hs0.le
    linarith
  obtain ⟨T, hTS, hTL, hT⟩ := h.exists_mem_stabiliser S hL hgs hQa
  obtain ⟨P, τ, hP0, hP, hPτ, h1, h2⟩ := h.exists_eulerTrace S hL hdeg hS (by omega)
    (by rw [Fintype.card_fin]; omega) (by linarith) hp (T := ⟨T, hTL⟩) hT
  have h3 : (A * P : ℤ) ≤ τ := by
    have h3 : (P : ℚ) ≤ P ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero _
    have h4 : (A * P : ℚ) ≤ τ := by
      have h5 : (2 * A * P : ℚ) ≤ s * P ^ 2 := by gcongr; linarith
      linarith
    exact_mod_cast h4
  have hTT : commutatorHom (T + T) = commutatorHom T + commutatorHom T :=
    AddMonoidHom.ext fun Y => by
      simp only [commutatorHom, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Ring.lie_def,
        add_mul, mul_add, add_sub_add_comm]
  refine ⟨⟨T, hTL⟩ + ⟨T, hTL⟩, 2 * P, 2 * τ, add_mem hTS hTS, by omega, ?_, ?_, ?_, ?_,
    fun E T' hT' => ?_, fun T' hT' => ?_⟩
  · rw [Nat.cast_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h3 two_pos.le
  · obtain ⟨l, hl, h3⟩ := exists_applyRoots_mem (F := fun u => (level R.basis p u).toAddSubgroup)
      (T := (T : V →+ V)) (fun u v => apply_sub_mem_level hT) (by omega : -(P : ℤ) ≤ P + 1)
    refine ⟨l.map (2 * ·), ?_, fun v => (applyRoots_add_self (T : V →+ V) l v).trans
      (eq_zero_of_mem_level (fun i => Int.lt_add_one_iff.2 (abs_le.1 (hP i)).2)
        (h3 _ (mem_level_of_forall_le fun i => (abs_le.1 (hP i)).1)))⟩
    simpa [abs_mul] using fun z hz => abs_le.2 ⟨(hl z hz).1, Int.lt_add_one_iff.1 (hl z hz).2⟩
  · obtain ⟨l, hl, h3⟩ := h.exists_applyRoots_eq_zero (by omega) hT
    refine ⟨l.map (2 * ·), by simpa using hl, fun X hX => ?_⟩
    change applyRoots (commutatorHom (T + T)) _ X = 0
    rw [hTT, applyRoots_add_self]
    exact h3 _ fun x => zsmul_mem (hX x) _
  · obtain ⟨l, hl, h3⟩ := h.exists_applyRoots_sub_mem S hL hgs hTS hT
    refine ⟨l.map (2 * ·), List.forall_mem_map.2 fun z hz => by have := hl z hz; omega,
      fun Y hY U => ?_⟩
    change ∃ Z ∈ S.stabiliser, _ ∧ ∀ x ∉ U, applyRoots (commutatorHom (T + T)) _ Y - Z ∈ _
    rw [hTT, applyRoots_add_self]
    exact h3 _ (zsmul_mem hY _) U
  · have h4 : T' = ⟨T, endomorphisms_le_endomorphisms_twist E hTL⟩ +
        ⟨T, endomorphisms_le_endomorphisms_twist E hTL⟩ := Subtype.ext hT'
    rw [h4, map_add, h1 E _ rfl]
    push_cast
    ring
  · obtain ⟨ρ, hρ, h4⟩ := h2 ((2⁻¹ : k) • T') fun X => by
      change (2⁻¹ : k) • (T'.1 X : V →ₗ[K] V) = _
      rw [hT', inv_smul_eq_iff₀ two_ne_zero, two_smul]
      exact congrArg (· X.1) hTT
    refine ⟨ρ, ?_, ?_⟩
    · rw [← hρ, map_smul, smul_eq_mul, mul_inv_cancel_left₀ two_ne_zero]
    · rw [Fintype.card_fin] at h4
      push_cast
      linarith [abs_nonneg ρ]

end SatakeTheory.CoarseFunctor.Lambda
