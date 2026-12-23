import Canon.Lemmas.SharedLemmasB.Proofs.CartanDatum
import Canon.Lemmas.RootSystem.LatticeMem
import Canon.Lemmas.RootSystem.LeastSymmetrizer
import Canon.Lemmas.RootSystem.RootLengthRatio
import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Geometry
import Canon.Other.Proofs.QuantumGroup.ModularityCondition
import Canon.RootSystem.SawinModular
import Mathlib.Algebra.Group.Subgroup.Finsupp

/-!
# The modularity condition on the order of a root of unity

The proofs state the condition in the basis of fundamental weights: every weight in `(l/2) Λ_r^∨` is
a translation of the affine Weyl group, a combination of the multiples `l'_i α_i` of the simple
roots. Sawin's condition is an equality of lattices in the real span of the simple roots. They are
the same condition: the translations are the lattice on the right of Sawin's, and that always lies
in the one on the left.

## Main results

* `Published3.Links.ModularOrder.isSimple_toOther_iff`: simple data.
* `Published3.Links.ModularOrder.isModularOrder_iff`: the modularity condition.
-/

open QuantumGroup
open scoped Pointwise

namespace Published3.Links.ModularOrder

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- A datum is simple in the proofs, up to the scale of the symmetrisers, exactly when it is of
finite type and indecomposable. -/
theorem isSimple_toOther_iff : C.toOther.IsSimple ↔ C.IsFiniteType ∧ C.IsIndecomposable := by
  classical
  constructor
  · rintro ⟨hf, hne, hs⟩
    refine ⟨SharedLemmasB.isFiniteType_of_toOther hf, hne, fun S hS h => ?_⟩
    by_contra hne'
    obtain ⟨i, hi, j, hj, hij⟩ := hs S (by simpa using hS) (by simpa using hne')
    exact hij (h i (by simpa using hi) j (by simpa using hj))
  · rintro ⟨hC, hI⟩
    refine ⟨C.isFiniteType_toOther hC, hI.1, fun s hs hne => ?_⟩
    by_contra! h
    have hu := hI.2 s.toFinite.toFinset (by simpa using hs) fun i hi j hj => by
      simpa using h i (by simpa using hi) j (by simpa using hj)
    exact hne (by simpa using congrArg (fun t : Finset I => (t : Set I)) hu)

/-- The numbers `l'` agree. -/
theorem reducedOrder_eq (l : ℕ) :
    Canon.CartanDatum.reducedOrder l = CartanDatum.reducedOrder l := by
  rw [Canon.CartanDatum.reducedOrder, CartanDatum.reducedOrder]
  split_ifs with h
  · rw [Nat.coprime_iff_gcd_eq_one.1 (Nat.coprime_two_right.2 h), Nat.div_one]
  · rw [Nat.gcd_eq_right (Nat.not_odd_iff_even.1 h).two_dvd]

/-- The number `l'` is an integral multiple of `l / 2`. -/
theorem exists_mul_eq_two_mul_reducedOrder (l : ℕ) :
    ∃ f : ℕ, 2 * CartanDatum.reducedOrder l = f * l := by
  rw [CartanDatum.reducedOrder]
  split_ifs with h
  · exact ⟨2, rfl⟩
  · exact ⟨1, by rw [Nat.mul_div_cancel' (Nat.not_odd_iff_even.1 h).two_dvd, one_mul]⟩

/-- The symmetrisers of a simple datum: the least one is their greatest common divisor `g`, and each
is `g` or `r g` for the ratio `r ≤ 3` of the root lengths. -/
theorem d_eq_or_eq (hC : C.toOther.IsSimple) :
    ⨅ k, C.d k = C.toOther.symmetriserGcd ∧ C.rootLengthRatio ≤ 3 ∧
      ∀ i, C.d i = C.toOther.symmetriserGcd ∨
        C.d i = C.rootLengthRatio * C.toOther.symmetriserGcd := by
  have hne : Nonempty I := hC.2.1
  have hg := C.toOther.symmetriserGcd_pos
  have hdvd : ∀ i, C.toOther.symmetriserGcd ∣ C.d i := C.toOther.symmetriserGcd_dvd
  have h2 : ∀ i, C.d i = C.toOther.symmetriserGcd ∨
    C.d i = C.toOther.lacingNumber * C.toOther.symmetriserGcd := hC.d_eq_or_eq
  have hle : ∀ i, C.toOther.symmetriserGcd ≤ C.d i := fun i => Nat.le_of_dvd (C.d_pos i) (hdvd i)
  obtain ⟨k, hk⟩ : ∃ k, C.d k = C.toOther.symmetriserGcd := by
    by_contra! hne'
    have h1 := fun k => (h2 k).resolve_left (hne' k)
    obtain ⟨i⟩ := hne
    refine hne' i (Nat.dvd_antisymm (Finset.dvd_gcd fun j _ => ?_) (hdvd i))
    rw [CartanDatum.toOther_d, h1 i, h1 j]
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max C.d
  have hr := (isSimple_toOther_iff.1 hC).2.rootLengthRatio_eq_div hi₀ fun j => hk ▸ hle j
  rw [hk] at hr
  refine ⟨hk ▸ C.iInf_d_eq fun j => hk ▸ hle j, ?_⟩
  rcases h2 i₀ with h | h
  · rw [hr, h, Nat.div_self hg]
    exact ⟨by norm_num, fun i => Or.inl (le_antisymm (h ▸ hi₀ i) (hle i))⟩
  · rw [hr, h, Nat.mul_div_cancel _ hg]
    exact ⟨hC.lacingNumber_le_three, h2⟩

/-- The multiples of the simple roots that generate the translations: `l' / (d_i / g)` when the
ratio of the root lengths divides `l'`, and `l'` otherwise. -/
theorem translationMultiple_eq (hC : C.toOther.IsSimple) (l : ℕ) (i : I) :
    if C.rootLengthRatio ∣ CartanDatum.reducedOrder l then
      C.toOther.translationMultiple l i * C.d i =
        CartanDatum.reducedOrder l * C.toOther.symmetriserGcd
    else C.toOther.translationMultiple l i = CartanDatum.reducedOrder l := by
  have hne : Nonempty I := hC.2.1
  have hg := C.toOther.symmetriserGcd_pos
  obtain ⟨-, h3, h⟩ := d_eq_or_eq hC
  rw [Canon.CartanDatum.translationMultiple, reducedOrder_eq, CartanDatum.toOther_d]
  rcases h i with h | h
  · rw [h, Nat.div_self hg, Nat.gcd_one_right, Nat.div_one]
    split_ifs <;> rfl
  · rw [h, Nat.mul_div_cancel _ hg]
    split_ifs with hr
    · rw [Nat.gcd_eq_right hr, ← mul_assoc, Nat.div_mul_cancel hr]
    · have h0 := (isSimple_toOther_iff.1 hC).2.rootLengthRatio_pos
      have h1 : C.rootLengthRatio ≠ 1 := fun h1 => hr (h1 ▸ one_dvd _)
      have hp : C.rootLengthRatio.Prime := by
        rcases (by omega : C.rootLengthRatio = 2 ∨ C.rootLengthRatio = 3) with q | q <;> rw [q]
        exacts [Nat.prime_two, Nat.prime_three]
      rw [((hp.coprime_iff_not_dvd).2 hr).symm, Nat.div_one]

variable [DecidableEq I]

/-- The coroot lattice: the vectors whose `i`-th coefficient is a multiple of `g / d i`. -/
theorem mem_realCorootLattice_iff (hC : C.toOther.IsSimple) (x : I → ℝ) :
    x ∈ C.realCorootLattice ↔
      ∃ n : I → ℤ, ∀ i, x i = n i * ((C.toOther.symmetriserGcd : ℝ) / C.d i) := by
  have h : C.realCoroot = fun β : I → ℤ =>
      (2 * (C.toOther.symmetriserGcd : ℝ) / (C.rootNorm β : ℝ)) • fun i => (β i : ℝ) :=
    funext fun β => by
      rw [CartanDatum.realCoroot, C.normalizedForm_intCast_self, div_div_eq_mul_div,
        (d_eq_or_eq hC).1]
  rw [CartanDatum.realCorootLattice, h, C.mem_closure_scaled_roots_iff]
  simp only [mul_div_mul_left _ _ (two_ne_zero' ℝ), Classical.skolem]

/-- The lattice on the right of the condition is that of the translations. -/
theorem mem_smul_iff (hC : C.toOther.IsSimple) (l : ℕ) (x : I → ℝ) :
    x ∈ (if C.rootLengthRatio ∣ CartanDatum.reducedOrder l then
        (CartanDatum.reducedOrder l : ℝ) • (C.realCorootLattice : Set (I → ℝ))
      else (CartanDatum.reducedOrder l : ℝ) • (C.realRootLattice : Set (I → ℝ))) ↔
      ∃ n : I → ℤ, ∀ i, x i = n i * C.toOther.translationMultiple l i := by
  have ht := translationMultiple_eq hC l
  have hd : ∀ i, (C.d i : ℝ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (C.d_pos i).ne'
  split_ifs at ht ⊢ with hr
  · have ht' : ∀ i, (C.toOther.translationMultiple l i : ℝ) =
        CartanDatum.reducedOrder l * ((C.toOther.symmetriserGcd : ℝ) / C.d i) := fun i => by
      rw [mul_div_assoc', eq_div_iff (hd i)]
      exact_mod_cast ht i
    simp only [Set.mem_smul_set, SetLike.mem_coe, mem_realCorootLattice_iff hC, ht']
    constructor
    · rintro ⟨y, ⟨n, hn⟩, rfl⟩
      exact ⟨n, fun i => by rw [Pi.smul_apply, smul_eq_mul, hn, mul_left_comm]⟩
    · rintro ⟨n, hn⟩
      exact ⟨fun i => n i * ((C.toOther.symmetriserGcd : ℝ) / C.d i), ⟨n, fun i => rfl⟩,
        funext fun i => by rw [Pi.smul_apply, smul_eq_mul, hn, mul_left_comm]⟩
  · simp only [Set.mem_smul_set, SetLike.mem_coe, CartanDatum.realRootLattice,
      C.mem_closure_intCast_roots_iff, Classical.skolem, ht]
    constructor
    · rintro ⟨y, ⟨n, hn⟩, rfl⟩
      exact ⟨n, fun i => by rw [Pi.smul_apply, smul_eq_mul, hn, mul_comm]⟩
    · rintro ⟨n, hn⟩
      exact ⟨fun i => n i, ⟨n, fun i => rfl⟩,
        funext fun i => by rw [Pi.smul_apply, smul_eq_mul, hn, mul_comm]⟩

omit [DecidableEq I] in
/-- Membership in the translations of the affine Weyl group, in coefficients. -/
theorem mem_affineTranslations_iff (l : ℕ) (t : I → ℤ) : t ∈ C.toOther.affineTranslations l ↔
    ∃ n : I → ℤ, ∀ j, t j = ∑ i, C.cartan j i * (n i * C.toOther.translationMultiple l i) := by
  rw [Canon.CartanDatum.affineTranslations, AddSubgroup.mem_closure_range_iff_of_fintype]
  refine exists_congr fun n => funext_iff.trans (forall_congr' fun j => Eq.congr_right ?_)
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Canon.CartanDatum.weightLattice]
  ring

/-- **The modularity condition.** An order is modular in the proofs exactly when the datum is of
finite type and indecomposable and the order satisfies Sawin's condition. -/
theorem isModularOrder_iff (l : ℕ) : C.toOther.IsModularOrder l ↔
    (C.IsFiniteType ∧ C.IsIndecomposable) ∧ C.IsSawinModular l := by
  rw [← isSimple_toOther_iff]
  refine and_congr_right fun hC => ?_
  have hdet : C.cartan.det ≠ 0 := (C.index_pos (isSimple_toOther_iff.1 hC).1).ne'
  have hd : ∀ i, (C.d i : ℝ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have hS : ∀ x : I → ℝ, x ∈ ((l : ℝ) / 2) • (C.realCorootLattice : Set (I → ℝ)) ↔
      ∃ c : I → ℤ, ∀ i, x i = (l : ℝ) / 2 * (c i * ((C.toOther.symmetriserGcd : ℝ) / C.d i)) :=
    fun x => by
      simp only [Set.mem_smul_set, SetLike.mem_coe, mem_realCorootLattice_iff hC]
      constructor
      · rintro ⟨y, ⟨n, hn⟩, rfl⟩
        exact ⟨n, fun i => by rw [Pi.smul_apply, smul_eq_mul, hn]⟩
      · rintro ⟨n, hn⟩
        exact ⟨fun i => n i * ((C.toOther.symmetriserGcd : ℝ) / C.d i), ⟨n, fun i => rfl⟩,
          funext fun i => by rw [Pi.smul_apply, smul_eq_mul, hn]⟩
  obtain ⟨f, hf⟩ := exists_mul_eq_two_mul_reducedOrder l
  have hdvd : ∀ i, CartanDatum.reducedOrder l * C.toOther.symmetriserGcd ∣
      C.toOther.translationMultiple l i * C.d i := fun i => by
    have h := translationMultiple_eq hC l i
    split_ifs at h
    · exact h ▸ dvd_rfl
    · exact h ▸ mul_dvd_mul_left _ (C.toOther.symmetriserGcd_dvd i)
  have hΛ : ∀ x : I → ℝ, x ∈ (C.realWeightLattice : Set (I → ℝ)) ↔
      ∃ t : I → ℤ, ∀ j, ∑ i, (C.cartan j i : ℝ) * x i = t j := fun x => by
    rw [SetLike.mem_coe, C.mem_realWeightLattice_iff hdet, Classical.skolem]
  have hsum : ∀ c t : I → ℤ, (∀ j, (t j : ℚ) = (l : ℚ) / 2 * ∑ i, (c i : ℚ) *
      ((C.toOther.symmetriserGcd : ℚ) * C.toOther.a j i / C.toOther.d i)) ↔
        ∀ j, ∑ i, (C.cartan j i : ℝ) *
          ((l : ℝ) / 2 * (c i * ((C.toOther.symmetriserGcd : ℝ) / C.d i))) = t j := fun c t => by
    refine forall_congr' fun j => ?_
    rw [← Rat.cast_inj (α := ℝ), eq_comm]
    push_cast
    rw [Finset.mul_sum]
    refine Eq.congr_left (Finset.sum_congr rfl fun i _ => ?_)
    rw [CartanDatum.toOther_a, CartanDatum.toOther_d]
    ring
  rw [CartanDatum.IsSawinModular, Set.ext_iff]
  constructor
  · intro h x
    rw [Set.mem_inter_iff, hS, hΛ, mem_smul_iff hC]
    constructor
    · rintro ⟨⟨c, hc⟩, t, ht⟩
      obtain ⟨n, hn⟩ := (mem_affineTranslations_iff l t).1
        (h t ⟨c, (hsum c t).2 fun j => by rw [← ht]; simp only [hc]⟩)
      refine ⟨n, congrFun (C.eq_of_coroot_eq hdet fun j => ?_)⟩
      rw [ht, hn]
      push_cast
      rfl
    · rintro ⟨n, hn⟩
      refine ⟨?_, fun j => ∑ i, C.cartan j i * (n i * C.toOther.translationMultiple l i),
        fun j => by simp [hn]⟩
      choose k hk using hdvd
      refine ⟨fun i => n i * (f * k i), fun i => ?_⟩
      have hk' : (C.toOther.translationMultiple l i : ℝ) * C.d i =
        CartanDatum.reducedOrder l * C.toOther.symmetriserGcd * k i := by exact_mod_cast hk i
      have hf' : 2 * (CartanDatum.reducedOrder l : ℝ) = f * l := by exact_mod_cast hf
      rw [hn, eq_comm, ← mul_left_inj' (hd i), mul_assoc (n i : ℝ), hk']
      push_cast
      have := hd i
      field_simp
      linear_combination (-(n i : ℝ) * k i * C.toOther.symmetriserGcd) * hf'
  · rintro h t ⟨c, hc⟩
    have hx := (h fun i => (l : ℝ) / 2 * (c i * ((C.toOther.symmetriserGcd : ℝ) / C.d i))).1
      ⟨(hS _).2 ⟨c, fun i => rfl⟩, (hΛ _).2 ⟨t, (hsum c t).1 hc⟩⟩
    obtain ⟨n, hn⟩ := (mem_smul_iff hC l _).1 hx
    refine (mem_affineTranslations_iff l t).2 ⟨n, fun j => ?_⟩
    have hj := (hsum c t).1 hc j
    simp only [hn] at hj
    exact_mod_cast hj.symm

end Published3.Links.ModularOrder
