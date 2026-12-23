import Canon.NumberTheory.HabiroRing.Basic
import Canon.Lemmas.HabiroRing.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring

noncomputable section

open HabiroRing Polynomial

namespace HabiroRing.Sanity

/-- The primitive `n`-th root of unity `exp(2πi/n)` as an element of `Z`. -/
def primitiveRoot (n : ℕ) (hn : n ≠ 0) : CommGroup.torsion ℂˣ :=
  ⟨((Complex.isPrimitiveRoot_exp n hn).isUnit hn).unit, show IsOfFinOrder _ from
    isOfFinOrder_iff_pow_eq_one.2
      ⟨n, Nat.pos_of_ne_zero hn, ((Complex.isPrimitiveRoot_exp n hn).isUnit_unit hn).pow_eq_one⟩⟩

private theorem orderOf_primitiveRoot (n : ℕ) (hn : n ≠ 0) : orderOf (primitiveRoot n hn) = n := by
  rw [← Subgroup.orderOf_coe]
  exact ((Complex.isPrimitiveRoot_exp n hn).isUnit_unit hn).eq_orderOf.symm

/-- The root of unity `-1 ∈ Z`. -/
def minusOne : CommGroup.torsion ℂˣ := ⟨-1, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by simp⟩⟩

/-- `(q)_2 = (1 - q)(1 - q²) = 1 - q - q² + q³`. -/
theorem qPochhammer_two : qPochhammer ℤ 2 = 1 - X - X ^ 2 + X ^ 3 := by
  simp [qPochhammer, Finset.prod_range_succ]; ring

/-- `(ζ)_n = 0` when `ζ^k = 1` for some `1 ≤ k ≤ n`. -/
theorem aeval_qPochhammer_eq_zero (z : ℂ) {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) (hz : z ^ k = 1) :
    aeval z (qPochhammer ℤ n) = 0 := by
  rw [qPochhammer, map_prod]
  refine Finset.prod_eq_zero (i := k - 1) (Finset.mem_range.2 (by omega)) ?_
  rw [Nat.sub_add_cancel (m := 1) hk]
  simp [hz]

/-- The Habiro ring is not the zero ring: its component `ℤ[q]/(1 - q) ≅ ℤ` sees `1 ≠ 0`. -/
theorem habiroRing_one_ne_zero : (1 : HabiroRing) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : HabiroRing => f.1 1) h
  simp only [OneMemClass.coe_one, ZeroMemClass.coe_zero, Pi.one_apply, Pi.zero_apply] at h1
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {qPochhammer ℤ 1})),
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h1
  obtain ⟨c, hc⟩ := h1
  have := congrArg (Polynomial.eval 1) hc
  simp [qPochhammer] at this

/-- Degenerate level `0`: the component `ℤ[q]/((q)_0) = ℤ[q]/(1)` is the zero ring. -/
theorem subsingleton_quotient_qPochhammer_zero :
    Subsingleton (ℤ[X] ⧸ Ideal.span {qPochhammer ℤ 0}) := by
  refine subsingleton_of_zero_eq_one (Ideal.Quotient.zero_eq_one_iff.2 ?_)
  rw [Ideal.span_singleton_eq_top]
  simp only [qPochhammer, Finset.range_zero, Finset.prod_empty, isUnit_one]

/-- The residue of `q` modulo `(q)_1 = 1 - q` is `1`. -/
theorem toCyclotomicCompletion_X_apply_one :
    (toCyclotomicCompletion ℤ X : HabiroRing).1 1 = 1 := by
  show Ideal.Quotient.mk _ X = 1
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton']
  exact ⟨-1, by simp only [qPochhammer, Finset.range_one, Finset.prod_singleton, zero_add, pow_one,
    neg_mul, one_mul, neg_sub]⟩

/-- Agreement: on the image of a polynomial `f`, `ev_ζ` is the value `f(ζ)`. -/
theorem evalRootOfUnity_toCyclotomicCompletion (ζ : CommGroup.torsion ℂˣ) (f : ℤ[X]) :
    (evalRootOfUnity ζ (toCyclotomicCompletion ℤ f) : ℂ) = aeval ((ζ : ℂˣ) : ℂ) f := by
  show ((aeval (⟨((ζ : ℂˣ) : ℂ), Algebra.self_mem_adjoin_singleton ℤ _⟩ :
    Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)}) f : Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)}) : ℂ) = _
  rw [aeval_subalgebra_coe]

/-- Concrete value: `ev_{-1}(q) = -1`, computed in `ℤ[q]/((q)_2)`. -/
theorem evalRootOfUnity_minusOne_X :
    (evalRootOfUnity minusOne (toCyclotomicCompletion ℤ X) : ℂ) = -1 := by
  rw [evalRootOfUnity_toCyclotomicCompletion, aeval_X]; simp [minusOne]

/-- `ev_ζ : Ẑ[q] → ℤ[ζ]` is surjective. -/
theorem evalRootOfUnity_surjective (ζ : CommGroup.torsion ℂˣ) :
    Function.Surjective (evalRootOfUnity ζ) := by
  rintro ⟨y, hy⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨f, rfl⟩ := hy
  exact ⟨toCyclotomicCompletion ℤ f, Subtype.ext (evalRootOfUnity_toCyclotomicCompletion ζ f)⟩

/-- Complements of finite sets are open. -/
theorem isOpen_compl_of_finite (s : Set (CommGroup.torsion ℂˣ)) (hs : s.Finite) :
    @IsOpen _ rootsOfUnityTopology sᶜ := fun _ _ =>
  hs.subset fun _ hξ => by simpa using hξ.2

/-- `1` is not adjacent to a primitive sixth root of unity (order `6` is not a prime power). -/
theorem not_adjacent_one_primitiveRoot_six : ¬ Adjacent 1 (primitiveRoot 6 (by norm_num)) := by
  rw [Adjacent, one_mul, orderOf_inv, orderOf_primitiveRoot]
  decide

/-- The singleton `{1}` is not open: infinitely many roots of unity (those of order `2^(k+1)`)
are adjacent to `1`. -/
theorem not_isOpen_singleton_one : ¬ @IsOpen _ rootsOfUnityTopology {1} := by
  intro h
  refine (Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ => primitiveRoot (2 ^ (k + 1)) (by positivity)) ?_ ?_) (h 1 rfl)
  · intro a b hab
    have := congrArg orderOf hab
    simp only [orderOf_primitiveRoot] at this
    exact Nat.succ_injective (Nat.pow_right_injective le_rfl this)
  · intro k
    refine ⟨Or.inr ?_, fun h1 => ?_⟩
    · rw [one_mul, orderOf_inv, orderOf_primitiveRoot]
      exact Nat.prime_two.isPrimePow.pow k.succ_ne_zero
    · have := congrArg orderOf (Set.mem_singleton_iff.1 h1)
      rw [orderOf_primitiveRoot, orderOf_one] at this
      exact absurd this (Nat.one_lt_two_pow k.succ_ne_zero).ne'

/-- A root of unity whose value in `ℂ` is `i` has order `4`. -/
theorem orderOf_eq_four_of_val_eq_I (ζ : CommGroup.torsion ℂˣ)
    (h : ((ζ : ℂˣ) : ℂ) = Complex.I) : orderOf ζ = 4 := by
  rw [← Subgroup.orderOf_coe, ← orderOf_units, h]
  exact Complex.isPrimitiveRoot_I.eq_orderOf.symm

/-- Concrete value `(q)_1` at `q = 2`: `1 - 2 = -1`. The opposite sign convention
`∏ (q^(i+1) - 1)` agrees at even `n` but gives `+1` here.
Catalogue: qt-not-q-n-1-q-1-q-2-1-q-n. -/
theorem qPochhammer_one_eval_two : eval 2 (qPochhammer ℤ 1) = -1 := by
  simp [qPochhammer]

/-- `ev_ζ(q) = i` for the root of unity `ζ = i`: evaluation is at `ζ` itself, not at its
conjugate `ζ⁻¹ = -i` (the convention `q ↦ q⁻¹` agrees at `ζ = ±1` but not at `i`).
Catalogue: qt-con-evaluation-map-ev-at-a-root-of-unity. -/
theorem evalRootOfUnity_X_of_val_eq_I : ∀ ζ : CommGroup.torsion ℂˣ,
    ((ζ : ℂˣ) : ℂ) = Complex.I →
    (evalRootOfUnity ζ (toCyclotomicCompletion ℤ X) : ℂ) = Complex.I := by
  intro ζ h
  rw [evalRootOfUnity_toCyclotomicCompletion, aeval_X, h]

/-- `1` is adjacent to `i`: `1 · i⁻¹` has order `4 = 2²`, a prime power which is not a prime.
Catches ⸢prime order⸣ in place of ⸢prime power order⸣.
Catalogue: qt-def-a-topology-on-the-set-z-of-roots-of-unity. -/
theorem adjacent_one_of_val_eq_I : ∀ ζ : CommGroup.torsion ℂˣ,
    ((ζ : ℂˣ) : ℂ) = Complex.I → Adjacent 1 ζ := by
  intro ζ h
  refine Or.inr ?_
  rw [one_mul, orderOf_inv, orderOf_eq_four_of_val_eq_I ζ h]
  exact (Nat.prime_two.isPrimePow.pow two_ne_zero : IsPrimePow (2 ^ 2))

/-- The residue of `q` modulo `(q)_2 = (1 - q)(1 - q²)` is not `1` (at `q = -1`, `q - 1 = -2`
while `(q)_2` vanishes). A map sending `f` to the constant `f(1)` agrees with the residue map
at levels `0` and `1` but not here.
Catalogue: qt-def-the-completion-q. -/
theorem toCyclotomicCompletion_X_apply_two_ne_one :
    (toCyclotomicCompletion ℤ X : HabiroRing).1 2 ≠ 1 := by
  show Ideal.Quotient.mk _ X ≠ 1
  rw [← map_one (Ideal.Quotient.mk _), Ne, Ideal.Quotient.eq, Ideal.mem_span_singleton']
  rintro ⟨c, hc⟩
  have := congrArg (Polynomial.eval (-1)) hc
  simp [qPochhammer, Finset.prod_range_succ] at this

/-- For a primitive `(n+1)`-th root of unity `ζ ∈ ℂ`,
`X^(n+1) - 1 = ∏_{i ≤ n} (X - ζ^i)`. -/
private theorem X_pow_sub_one_eq_prod_range (n : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (n + 1)) :
    (X ^ (n + 1) - C (1 : ℂ)) = ∏ i ∈ Finset.range (n + 1), (X - C (ζ ^ i)) := by
  have hmonic : (X ^ (n + 1) - C (1 : ℂ)).Monic := monic_X_pow_sub_C 1 n.succ_ne_zero
  have hroots : (X ^ (n + 1) - C (1 : ℂ)).roots
      = Multiset.map (fun i => ζ ^ i * 1) (Multiset.range (n + 1)) :=
    hζ.nthRoots_eq (one_pow (n + 1))
  have hcard : (X ^ (n + 1) - C (1 : ℂ)).roots.card = (X ^ (n + 1) - C (1 : ℂ)).natDegree := by
    rw [hroots, Multiset.card_map, Multiset.card_range, natDegree_X_pow_sub_C]
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard
  rw [hroots, Multiset.map_map] at h
  rw [← h]
  simp only [Function.comp_apply, mul_one]
  rfl

/-- For a primitive `(n+1)`-th root of unity `ζ ∈ ℂ`,
`(1 - ζ)(1 - ζ²)⋯(1 - ζⁿ) = n + 1`. -/
private theorem prod_one_sub_pow_eq (n : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (n + 1)) :
    ∏ k ∈ Finset.range n, (1 - ζ ^ (k + 1)) = (n : ℂ) + 1 := by
  have h := X_pow_sub_one_eq_prod_range n ζ hζ
  rw [C_1, ← mul_geom_sum, Finset.prod_range_succ', pow_zero, C_1, mul_comm] at h
  have hne : (X - 1 : ℂ[X]) ≠ 0 := by simpa only [C_1] using X_sub_C_ne_zero (1 : ℂ)
  have h3 := congrArg (Polynomial.eval 1) (mul_right_cancel₀ hne h)
  simp only [eval_geom_sum, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    eval_prod, eval_sub, eval_X, eval_C, Nat.cast_add, Nat.cast_one] at h3
  exact h3.symm

/-- If `P m ∣ P k` whenever `m ≤ k`, then the partial sums of lengths `m ≤ n` of a series
`∑ₖ aₖ Pₖ` agree modulo `P m`. -/
private theorem sum_range_sub_sum_range_mem_span {A : Type*} [CommRing A] (P a : ℕ → A)
    (hP : ∀ m k, m ≤ k → P m ∣ P k) {m n : ℕ} (h : m ≤ n) :
    ∑ k ∈ Finset.range n, a k * P k - ∑ k ∈ Finset.range m, a k * P k ∈ Ideal.span {P m} := by
  rw [← Finset.sum_Ico_eq_sub _ h]
  refine Submodule.sum_mem _ fun k hk => ?_
  rw [Ideal.mem_span_singleton]
  exact Dvd.dvd.mul_left (hP m k (Finset.mem_Ico.1 hk).1) _

/-- At a primitive `(n+1)`-th root of unity `ζ ∈ ℂ` the q-Pochhammer symbol takes the classical
value `(ζ)_n = (1 - ζ)(1 - ζ²)⋯(1 - ζⁿ) = n + 1` (so `(q)_n` does not yet vanish at roots of unity
of order `n + 1`, and the opposite sign convention `∏ (qⁱ - 1)` would give `-(n + 1)` for odd `n`):
a test of `Polynomial.qPochhammer`.
Catalogue: qt-not-q-n-1-q-1-q-2-1-q-n. -/
theorem aeval_qPochhammer_of_isPrimitiveRoot (n : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (n + 1)) :
    aeval ζ (qPochhammer ℤ n) = (n : ℂ) + 1 := by
  rw [qPochhammer, map_prod, ← prod_one_sub_pow_eq n ζ hζ]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_sub, map_one, map_pow, aeval_X]

/-- The canonical map `R[q] → R̂[q]` is injective, a polynomial divisible by every `(q)_n` being
zero, so that `R[q]` is a subring of its cyclotomic completion: a test of
`Polynomial.toCyclotomicCompletion`.
Catalogue: qt-def-the-completion-q. -/
theorem toCyclotomicCompletion_injective (R : Type*) [CommRing R] :
    Function.Injective (toCyclotomicCompletion R) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hf0
  have : Nontrivial R := by
    by_contra hR
    rw [not_nontrivial_iff_subsingleton] at hR
    exact hf0 (Subsingleton.elim _ _)
  have h1 : Ideal.Quotient.mk (Ideal.span {qPochhammer R (f.natDegree + 1)}) f = 0 :=
    congrArg (fun g : CyclotomicCompletion R => g.1 (f.natDegree + 1)) hf
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, qPochhammer,
    Finset.prod_range_succ] at h1
  have h2 : (X ^ (f.natDegree + 1) - C (1 : R)) ∣ f := by
    have h3 : (X ^ (f.natDegree + 1) - C (1 : R)) ∣ 1 - X ^ (f.natDegree + 1) :=
      ⟨-1, by rw [C_1]; ring⟩
    exact h3.trans ((dvd_mul_left _ _).trans h1)
  refine (monic_X_pow_sub_C (1 : R) (Nat.succ_ne_zero _)).not_dvd_of_natDegree_lt hf0 ?_ h2
  rw [natDegree_X_pow_sub_C]
  exact Nat.lt_succ_self _

/-- Kontsevich's series `F(q) = ∑ₙ (q)ₙ` is an element of the Habiro ring, and its value at the
root of unity `i` is `F(i) = 1 + (1 - i) + (1 - i)(1 - i²) + (1 - i)(1 - i²)(1 - i³) = 8 - 3i`,
read off from its component of level `4 = ord i`: a test of `HabiroRing.evalRootOfUnity`.
Catalogue: qt-con-evaluation-map-ev-at-a-root-of-unity. -/
theorem evalRootOfUnity_kontsevich_of_val_eq_I :
    ∃ F : HabiroRing,
      (∀ n, F.1 n = (toCyclotomicCompletion ℤ (∑ k ∈ Finset.range n, qPochhammer ℤ k)).1 n) ∧
      ∀ ζ : CommGroup.torsion ℂˣ, ((ζ : ℂˣ) : ℂ) = Complex.I →
        (evalRootOfUnity ζ F : ℂ) = 8 - 3 * Complex.I := by
  refine ⟨⟨fun n => Ideal.Quotient.mk (Ideal.span {qPochhammer ℤ n})
    (∑ k ∈ Finset.range n, qPochhammer ℤ k), fun m n h => ?_⟩, fun n => rfl, fun ζ hζ => ?_⟩
  · rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
    simpa only [one_mul] using sum_range_sub_sum_range_mem_span (qPochhammer ℤ) (fun _ => 1)
      (fun m k hmk => Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.2 hmk)) h
  ·
    have h4 : orderOf (ζ : ℂˣ) = 4 := by
      rw [← orderOf_units, hζ]
      exact Complex.isPrimitiveRoot_I.eq_orderOf.symm
    unfold evalRootOfUnity
    rw [RingHom.comp_apply, RingHom.comp_apply, Subring.subtype_apply, Pi.evalRingHom_apply,
      Ideal.Quotient.lift_mk]
    refine (aeval_subalgebra_coe _ _ _).trans ?_
    rw [h4]
    simp only [qPochhammer, Finset.sum_range_succ, Finset.prod_range_succ, Finset.sum_range_zero,
      Finset.prod_range_zero, map_add, map_mul, map_sub, map_one, map_zero, map_pow, aeval_X, hζ]
    linear_combination (-4 + 2 * Complex.I ^ 2 + Complex.I ^ 3 - Complex.I ^ 4) * Complex.I_sq

/-- A family of residues is compatible, i.e. lies in the subring, exactly when it is the limit of
the partial sums of a series `∑ₖ aₖ (q)ₖ` with polynomial coefficients `aₖ ∈ R[q]`, in the sense
that its `n`-th component is the residue of the `n`-th partial sum: a test of
`Polynomial.cyclotomicCompletionSubring`.
Catalogue: qt-def-the-completion-q. -/
theorem mem_cyclotomicCompletionSubring_iff_exists_series (R : Type*) [CommRing R]
    (f : ∀ n : ℕ, R[X] ⧸ Ideal.span {qPochhammer R n}) :
    f ∈ cyclotomicCompletionSubring R ↔
      ∃ a : ℕ → R[X], ∀ n, f n =
        (toCyclotomicCompletion R (∑ k ∈ Finset.range n, a k * qPochhammer R k)).1 n := by
  constructor
  · intro hf
    have h0 : f 0 = Ideal.Quotient.mk _ 0 := by
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f 0)
      rw [← hp, Ideal.Quotient.eq, Ideal.mem_span_singleton, qPochhammer, Finset.range_zero,
        Finset.prod_empty]
      exact one_dvd _
    obtain ⟨g, hg0, hg⟩ : ∃ g : ℕ → R[X], g 0 = 0 ∧
        ∀ n, Ideal.Quotient.mk (Ideal.span {qPochhammer R n}) (g n) = f n := by
      choose g hg using fun n => Ideal.Quotient.mk_surjective (f n)
      refine ⟨fun n => if n = 0 then 0 else g n, if_pos rfl, fun n => ?_⟩
      dsimp only
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [if_pos rfl, h0]
      · rw [if_neg hn.ne', hg]
    have hdvd : ∀ n, qPochhammer R n ∣ g (n + 1) - g n := by
      intro n
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, hg n, ← hf n (n + 1) n.le_succ,
        ← hg (n + 1), Ideal.Quotient.factor_mk]
    choose a ha using hdvd
    refine ⟨a, fun n => ?_⟩
    have hsum : ∀ n, ∑ k ∈ Finset.range n, a k * qPochhammer R k = g n := by
      intro n
      induction n with
      | zero => rw [Finset.range_zero, Finset.sum_empty, hg0]
      | succ n ih => rw [Finset.sum_range_succ, ih, mul_comm, ← ha n]; ring
    rw [hsum]
    exact (hg n).symm
  · rintro ⟨a, ha⟩ m n h
    rw [ha n, ha m]
    show Ideal.Quotient.factor _ (Ideal.Quotient.mk (Ideal.span {qPochhammer R n})
        (∑ k ∈ Finset.range n, a k * qPochhammer R k)) =
      Ideal.Quotient.mk (Ideal.span {qPochhammer R m}) (∑ k ∈ Finset.range m, a k * qPochhammer R k)
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
    exact sum_range_sub_sum_range_mem_span (qPochhammer R) a (fun m k hmk =>
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.2 hmk)) h

/-- `q` is invertible in the cyclotomic completion `R̂[q]` (for `R = ℤ`, in the Habiro ring), its
inverse being the series `q⁻¹ = ∑ₙ qⁿ (q)ₙ`, although `q` is not invertible in `R[q]` for `R ≠ 0`:
a test of `Polynomial.CyclotomicCompletion`.
Catalogue: qt-def-the-completion-q. -/
theorem exists_inverse_toCyclotomicCompletion_X (R : Type*) [CommRing R] :
    ∃ u : CyclotomicCompletion R,
      (∀ n, u.1 n =
        (toCyclotomicCompletion R (∑ k ∈ Finset.range n, X ^ k * qPochhammer R k)).1 n) ∧
      toCyclotomicCompletion R X * u = 1 := by
  have key : ∀ n : ℕ, (X : R[X]) * ∑ k ∈ Finset.range n, X ^ k * qPochhammer R k
      = 1 - qPochhammer R n := by
    intro n
    induction n with
    | zero => rw [Finset.range_zero, Finset.sum_empty, mul_zero, qPochhammer, Finset.range_zero,
        Finset.prod_empty, sub_self]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, qPochhammer, qPochhammer, Finset.prod_range_succ]
      ring
  refine ⟨⟨fun n => Ideal.Quotient.mk (Ideal.span {qPochhammer R n})
    (∑ k ∈ Finset.range n, X ^ k * qPochhammer R k), fun m n h => ?_⟩, fun n => rfl,
    Subtype.ext (funext fun n => ?_)⟩
  · rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
    exact sum_range_sub_sum_range_mem_span (qPochhammer R) (fun k => X ^ k) (fun m k hmk =>
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.2 hmk)) h
  · show Ideal.Quotient.mk (Ideal.span {qPochhammer R n}) X *
      Ideal.Quotient.mk (Ideal.span {qPochhammer R n})
        (∑ k ∈ Finset.range n, X ^ k * qPochhammer R k) = 1
    rw [← map_mul, key, ← map_one (Ideal.Quotient.mk (Ideal.span {qPochhammer R n})),
      Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨-1, by ring⟩

/-- The partial sums of Kontsevich's series `∑ₙ (q)ₙ` converge in the Habiro ring, i.e. their
residues form a compatible family, whereas those of `∑ₙ (1 - q)ⁿ`, in which `(q)ₙ` is replaced by
`(1 - q)ⁿ`, do not (they are compatible modulo `(1 - q)ⁿ` but not modulo `(q)ₙ`, `(1 - q)²` not
being divisible by `(q)_2`).
Catalogue: qt-def-the-completion-q. -/
theorem kontsevich_mem_one_sub_pow_not_mem_cyclotomicCompletionSubring :
    (fun n => (toCyclotomicCompletion ℤ (∑ k ∈ Finset.range n, qPochhammer ℤ k)).1 n) ∈
        cyclotomicCompletionSubring ℤ ∧
    (fun n => (toCyclotomicCompletion ℤ (∑ k ∈ Finset.range n, (1 - X) ^ k)).1 n) ∉
        cyclotomicCompletionSubring ℤ := by
  constructor
  · intro m n h
    show Ideal.Quotient.factor _ (Ideal.Quotient.mk (Ideal.span {qPochhammer ℤ n})
        (∑ k ∈ Finset.range n, qPochhammer ℤ k)) =
      Ideal.Quotient.mk (Ideal.span {qPochhammer ℤ m}) (∑ k ∈ Finset.range m, qPochhammer ℤ k)
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
    simpa only [one_mul] using sum_range_sub_sum_range_mem_span (qPochhammer ℤ) (fun _ => 1)
      (fun m k hmk => Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.2 hmk)) h
  · intro h
    have h23 : Ideal.Quotient.factor _ (Ideal.Quotient.mk (Ideal.span {qPochhammer ℤ 3})
        (∑ k ∈ Finset.range 3, (1 - X) ^ k)) =
      Ideal.Quotient.mk (Ideal.span {qPochhammer ℤ 2}) (∑ k ∈ Finset.range 2, (1 - X) ^ k) :=
      h 2 3 (Nat.le_succ 2)
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton,
      Finset.sum_range_succ_sub_sum] at h23
    obtain ⟨c, hc⟩ := h23
    have h1 := congrArg (Polynomial.eval (-1)) hc
    rw [qPochhammer, Finset.prod_range_succ, Finset.prod_range_one] at h1
    simp only [zero_add, pow_one, eval_pow, eval_sub, eval_one, eval_X, eval_mul] at h1
    rw [show (1 - (-1 : ℤ) ^ (1 + 1)) = 0 by norm_num, mul_zero, zero_mul] at h1
    exact absurd h1 (by norm_num)

end HabiroRing.Sanity

end

open Polynomial HabiroRing

attribute [local simp] Polynomial.qPochhammer
attribute [local simp] Polynomial.toCyclotomicCompletion

namespace HabiroRing.Sanity

/-- The integer `2` is not invertible in the Habiro ring: the residue at level `1` followed by
`q ↦ 1` is a ring homomorphism onto `ℤ`, where `2` is not a unit. Over the rationals it would be
one. -/
theorem not_isUnit_two : ¬ IsUnit (2 : HabiroRing) := by
  intro h
  have h0 : ∀ a ∈ Ideal.span {qPochhammer ℤ 1}, (evalRingHom (1 : ℤ)) a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [qPochhammer]
  have h2 := h.map ((Ideal.Quotient.lift (Ideal.span {qPochhammer ℤ 1}) (evalRingHom (1 : ℤ)) h0).comp
    ((Pi.evalRingHom (fun n => ℤ[X] ⧸ Ideal.span {qPochhammer ℤ n}) 1).comp (Subring.subtype _)))
  rw [map_ofNat] at h2
  rcases Int.isUnit_iff.1 h2 with h3 | h3 <;> omega

/-- The value at a root of unity does not depend on the level from which it is read: if
`ζ ^ m = 1` with `1 ≤ m ≤ n`, then `q ↦ ζ` factors through the quotients at levels `m` and `n`, and
the two factored substitutions agree on the components of every element of the Habiro ring. In the
full product `∏ₙ ℤ[q]/((q)_n)` the components are unrelated and this fails. -/
theorem aeval_component_eq_of_le (ζ : ℂ) (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n)
    (hζ : ζ ^ m = 1) :
    ∃ (gm : ℤ[X] ⧸ Ideal.span {qPochhammer ℤ m} →+* ℂ)
      (gn : ℤ[X] ⧸ Ideal.span {qPochhammer ℤ n} →+* ℂ),
      (∀ p : ℤ[X], gm (Ideal.Quotient.mk _ p) = aeval ζ p) ∧
      (∀ p : ℤ[X], gn (Ideal.Quotient.mk _ p) = aeval ζ p) ∧
      ∀ f : HabiroRing, gn (f.component n) = gm (f.component m) := by
  have h0 : ∀ k, m ≤ k → ∀ a ∈ Ideal.span {qPochhammer ℤ k},
      (aeval ζ : ℤ[X] →ₐ[ℤ] ℂ).toRingHom a = 0 := by
    intro k hk a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul,
      aeval_qPochhammer_eq_zero _ hm hk hζ, mul_zero]
  refine ⟨Ideal.Quotient.lift _ _ (h0 m le_rfl), Ideal.Quotient.lift _ _ (h0 n hmn),
    fun p => Ideal.Quotient.lift_mk _ _ _, fun p => Ideal.Quotient.lift_mk _ _ _, fun f => ?_⟩
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f.component n)
  have hfm : f.component m = Ideal.Quotient.mk _ p := by
    show f.1 m = _
    rw [← f.2 m n hmn]
    show Ideal.Quotient.factor _ (f.component n) = _
    rw [← hp, Ideal.Quotient.factor_mk]
  rw [hfm, ← hp]
  exact (Ideal.Quotient.lift_mk _ _ _).trans (Ideal.Quotient.lift_mk _ _ _).symm

/-- The value `f(ζ)` can be read off from the component of `f` at any level `n ≥ ord ζ`: the
substitution `q ↦ ζ` factors through `ℤ[q]/((q)_n)`, and applied to the `n`-th component of an
element of the Habiro ring it returns `ev_ζ`. -/
theorem evalRootOfUnity_eq_of_le (ζ : CommGroup.torsion ℂˣ) (n : ℕ)
    (hn : orderOf (ζ : ℂˣ) ≤ n) :
    ∃ g : ℤ[X] ⧸ Ideal.span {qPochhammer ℤ n} →+* ℂ,
      (∀ p : ℤ[X], g (Ideal.Quotient.mk _ p) = aeval ((ζ : ℂˣ) : ℂ) p) ∧
      ∀ f : HabiroRing, g (f.1 n) = (evalRootOfUnity ζ f : ℂ) := by
  have hpos : 0 < orderOf (ζ : ℂˣ) := (ζ.2 : IsOfFinOrder (ζ : ℂˣ)).orderOf_pos
  have hz : ((ζ : ℂˣ) : ℂ) ^ orderOf (ζ : ℂˣ) = 1 := by
    rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]; rfl
  have h0 : ∀ a ∈ Ideal.span {qPochhammer ℤ n},
      (aeval ((ζ : ℂˣ) : ℂ) : ℤ[X] →ₐ[ℤ] ℂ).toRingHom a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul,
      aeval_qPochhammer_eq_zero _ hpos hn hz, mul_zero]
  refine ⟨Ideal.Quotient.lift _ _ h0, fun p => Ideal.Quotient.lift_mk _ _ _, fun f => ?_⟩
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f.1 n)
  have hm : f.1 (orderOf (ζ : ℂˣ)) = Ideal.Quotient.mk _ p := by
    rw [← f.2 _ n hn, ← hp, Ideal.Quotient.factor_mk]
  have h1 : evalRootOfUnity ζ f = evalRootOfUnity ζ (toCyclotomicCompletion ℤ p) := by
    unfold evalRootOfUnity
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
    exact congrArg _ hm
  rw [h1, evalRootOfUnity_toCyclotomicCompletion, ← hp]
  exact Ideal.Quotient.lift_mk _ _ _

/-- Link. The ring `HabiroRing` is the ring `HabiroRingB`, the same subring of the product of the
rings `ℤ[q]/((q)_n)`, and under this identification `ev_ζ` is the evaluation `HabiroRingB.eval` at
the complex number `ζ`. -/
theorem evalRootOfUnity_eq_eval (f : HabiroRing) (ζ : CommGroup.torsion ℂˣ)
    (hζ : IsOfFinOrder (((ζ : ℂˣ) : ℂ))) :
    (evalRootOfUnity ζ f : ℂ) = HabiroRingB.eval (((ζ : ℂˣ) : ℂ)) hζ
      (RingEquiv.subringCongr (rfl : cyclotomicCompletionSubring ℤ = HabiroRingB) f) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f.1 (orderOf (ζ : ℂˣ)))
  have h1 : evalRootOfUnity ζ f = evalRootOfUnity ζ (toCyclotomicCompletion ℤ p) := by
    unfold evalRootOfUnity
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
    exact congrArg _ hp.symm
  rw [h1, evalRootOfUnity_toCyclotomicCompletion]
  exact (HabiroRingB.eval_eq_aeval hζ (n := orderOf (ζ : ℂˣ)) orderOf_units.le hp.symm).symm

/-- Link. The underlying complex number of a root of unity has finite order, so the link
`evalRootOfUnity_eq_eval` applies to every root of unity. -/
theorem isOfFinOrder_coe (ζ : CommGroup.torsion ℂˣ) : IsOfFinOrder (((ζ : ℂˣ) : ℂ)) := by
  rw [← orderOf_pos_iff, orderOf_units]
  exact (ζ.2 : IsOfFinOrder (ζ : ℂˣ)).orderOf_pos

end HabiroRing.Sanity
