/-
Every pair of members of the canonical basis of `f` gives a member of the canonical basis of `U̇`.
-/
import Canon.Lemmas.QuantumGroup.LowestHighest.Agreement

/-!
# Existence and uniqueness of the members of the canonical basis of `U̇`

Two members `b` and `b''` of the canonical basis of `f` and a weight `ζ` determine exactly one
element `b ♦ b''` of `U̇ 1_ζ`: the bar-invariant element of the integral form that sends `1 ⊗ 1` to
a vector congruent to `b ⊗ b''` modulo `q`.  It is `b⁺ b''⁻ 1_ζ` corrected, from the higher pairs to
the lower ones, by bar-invariant multiples of the products of lower pairs.

## Main definitions and results

* `QuantumGroup.LowestHighest.lowerForm`: the bar-invariant combinations of the tensors of lower
  pairs.
* `QuantumGroup.LowestHighest.exists_toTensor_sub_mem_of_pair`,
  `QuantumGroup.LowestHighest.eq_of_toTensor_sub_mem`: existence and uniqueness.
* `QuantumGroup.LowestHighest.existsUnique_isCanonicalElement`: Lusztig's theorem, in the tensor
  products of a lowest and a highest weight module.
-/

open scoped TensorProduct Pointwise RatFunc

namespace QuantumGroup

namespace LowestHighest

open _root_.Crystal (regularAtZero evalZero IsOrthonormalAtZero)
open LusztigAlgebraB Udot Udot.TensorRep

/-- A rational function whose expansion has integral coefficients is congruent modulo `q` to a
bar-invariant Laurent polynomial over the integers. -/
theorem exists_int_laurent_bar_invariant {a : RatFunc ℚ} (ha : a ∈ integerExpansion) :
    ∃ z ∈ laurentSubalgebra ℤ ℚ, ratFuncBar z = z ∧ ∃ y ∈ regularAtZero, a - z = RatFunc.X * y := by
  obtain ⟨z, hz, hbar, y, hy, h1⟩ := _root_.Crystal.exists_laurent_bar_invariant a
  refine ⟨z, mem_laurentSubalgebra_int_of_ratFuncBar_eq hz hbar fun t ht => ?_, hbar, y, hy, h1⟩
  obtain ⟨m, hm⟩ := ha t
  refine ⟨m, ?_⟩
  obtain ⟨p, hp⟩ := exists_ofPowerSeries_eq_of_mem_regularAtZero hy
  have h2 : z = a - RatFunc.X * y := by rw [← h1, sub_sub_cancel]
  have h3 : (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (RatFunc.X * y)).coeff t = 0 := by
    rw [map_mul, hp, RatFunc.coe_X, HahnSeries.coeff_single_mul, one_mul,
      HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨n, hn⟩
    have h4 : (n : ℤ) = t - 1 := hn
    omega
  rw [h2, map_sub, HahnSeries.coeff_sub, h3, sub_zero, hm]

variable {I : Type*} (C : CartanDatum I)

/-- The tensors `b ⊗ b'` span the combinations of tensors of elements of the integral form with
coefficients that have integral expansions. -/
theorem expansionLattice_le :
    expansionLattice C ≤ Submodule.span integerExpansion (Set.range (pairTensor C)) := by
  have hB : ∀ x ∈ integralForm C,
      x ∈ Submodule.span integerExpansion (LusztigAlgebraB.canonicalBasis C) := fun x hx => by
    have hx' : x ∈ Subalgebra.toSubmodule (integralForm C) := hx
    rw [← (isCanonicalBasisUpToSign_canonicalBasis C).2.1] at hx'
    clear hx
    induction hx' using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx =>
      exact Submodule.smul_mem _
        (⟨_, mem_integerExpansion_of_mem_laurentSubalgebra c.2⟩ : integerExpansion) hx
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  refine TensorProduct.tmul_mem_of_mem_span (fun b hb b' hb' => ?_) (hB x hx) (hB y hy)
  exact Submodule.subset_span ⟨(⟨b, hb⟩, ⟨b', hb'⟩), rfl⟩

variable {X : Type*} [AddCommGroup X] (α : I → X) (h : I → X →+ ℤ) (lam : X)
  (hα : ∀ i j, h i (α j) = C.cartan i j)

/-- `b⁺ b'⁻ (1 ⊗ 1)` is `b ⊗ b'` plus a combination of the tensors of lower pairs whose coefficients
have integral expansions. -/
theorem toTensor_fromTensor_pairTensor_sub_mem (r : BasisPair C) :
    toTensor C α h hα lam (fromTensor C α h lam (pairTensor C r)) - pairTensor C r ∈
      Submodule.span integerExpansion (pairTensor C '' {s | IsBelow C s r}) := by
  classical
  have hB : ∀ b : LusztigAlgebraB.canonicalBasis C, (b : LusztigAlgebraB C) ∈ integralForm C :=
    fun b => (canonicalBasis_subset_signedBasis C b.2).2.1
  have h1 := toTensor_fromTensor_sub_mem C α h lam hα (mem_weightSpace_degreeOf C r.1)
    (mem_weightSpace_degreeOf C r.2)
  have h2 := expansionLattice_le C (sub_mem
    (toTensor_fromTensor_mem_expansionLattice C α h lam hα (hB r.1) (hB r.2))
    (Submodule.subset_span ⟨_, hB r.1, _, hB r.2, rfl⟩))
  obtain ⟨c, hc, h3⟩ := Submodule.exists_linearCombination_eq_of_mem_span (K := RatFunc ℚ) h2
  have h4 : ∀ s ∈ c.support, IsBelow C s r := fun s hs => by
    by_contra h0
    obtain ⟨φ, h5, h6⟩ := exists_pairCoordinate C s
    have h7 := h5 c
    rw [h3, h6 r h0 _ h1] at h7
    exact Finsupp.mem_support_iff.1 hs h7.symm
  rw [pairTensor, ← h3, Finsupp.linearCombination_apply]
  refine sum_mem fun s hs => ?_
  obtain ⟨y, hy⟩ := hc s
  rw [← hy]
  exact Submodule.smul_mem _ y (Submodule.subset_span ⟨s, h4 s hs, rfl⟩)

/-- The combinations, with coefficients that have integral expansions, of the tensors of the pairs
whose height is at least `k` less than that of a pair `p` above them. -/
noncomputable def deepLattice (p : BasisPair C) (k : ℕ) :
    Submodule integerExpansion (LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :=
  Submodule.span integerExpansion (pairTensor C ''
    {s | IsBelow C s p ∧ (degreeOf C s.1).degree + k ≤ (degreeOf C p.1).degree})

/-- The combinations of the tensors of the pairs below `p` with bar-invariant coefficients in
`ℤ[q, q⁻¹]`. -/
noncomputable def lowerForm (p : BasisPair C) :
    AddSubgroup (LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :=
  AddSubgroup.closure {t | ∃ s, IsBelow C s p ∧ ∃ z ∈ laurentSubalgebra ℤ ℚ,
    ratFuncBar z = z ∧ t = z • pairTensor C s}

/-- A combination of tensors of lower pairs is corrected modulo `q` by a bar-invariant one, up to
tensors of pairs that are lower still. -/
theorem exists_mem_lowerForm {p : BasisPair C} {k : ℕ}
    {d : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C} (hd : d ∈ deepLattice C p k) :
    ∃ w ∈ lowerForm C p, ∃ d' ∈ deepLattice C p (k + 1),
      d + toTensor C α h hα lam (fromTensor C α h lam w) - d' ∈
        (RatFunc.X : RatFunc ℚ) • limitLattice C := by
  unfold deepLattice at hd
  induction hd using Submodule.closure_induction with
  | zero =>
    refine ⟨0, zero_mem _, 0, zero_mem _, ?_⟩
    rw [map_zero, map_zero, add_zero, sub_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    obtain ⟨w, hw, d, hd, h1⟩ := hx
    obtain ⟨w', hw', d', hd', h2⟩ := hy
    refine ⟨w + w', add_mem hw hw', d + d', add_mem hd hd', ?_⟩
    rw [map_add, map_add, add_add_add_comm, add_sub_add_comm]
    exact add_mem h1 h2
  | smul_mem a s hs =>
    obtain ⟨s, ⟨hs, hk⟩, rfl⟩ := hs
    by_cases hk' : (degreeOf C s.1).degree + (k + 1) ≤ (degreeOf C p.1).degree
    · refine ⟨0, zero_mem _, a • pairTensor C s,
        Submodule.smul_mem _ a (Submodule.subset_span ⟨s, ⟨hs, hk'⟩, rfl⟩), ?_⟩
      rw [map_zero, map_zero, add_zero, sub_self]
      exact zero_mem _
    · obtain ⟨z, hz, hbar, y, hy, h1⟩ := exists_int_laurent_bar_invariant a.2
      have h2 : toTensor C α h hα lam (fromTensor C α h lam (pairTensor C s)) - pairTensor C s ∈
          deepLattice C p (k + 1) := by
        refine Submodule.span_mono (Set.image_mono fun r hr => ?_)
          (toTensor_fromTensor_pairTensor_sub_mem C α h lam hα s)
        have h3 : IsBelow C r s := hr
        have h4 := h3.degree_lt
        exact ⟨h3.trans hs, by omega⟩
      refine ⟨-z • pairTensor C s, AddSubgroup.subset_closure
        ⟨s, hs, -z, neg_mem hz, by rw [map_neg, hbar], rfl⟩, _, Submodule.smul_mem _
          (⟨-z, neg_mem (mem_integerExpansion_of_mem_laurentSubalgebra hz)⟩ : integerExpansion) h2,
        ?_⟩
      have h3 : (a : RatFunc ℚ) • pairTensor C s +
          toTensor C α h hα lam (fromTensor C α h lam (-z • pairTensor C s)) -
          -z • (toTensor C α h hα lam (fromTensor C α h lam (pairTensor C s)) - pairTensor C s) =
          (RatFunc.X : RatFunc ℚ) • y • pairTensor C s := by
        rw [map_smul, map_smul, smul_sub, smul_smul, ← h1, sub_smul, neg_smul, neg_smul]
        abel
      exact (congrArg (· ∈ (RatFunc.X : RatFunc ℚ) • limitLattice C) h3).mpr
        (Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.smul_mem _ (⟨y, hy⟩ : regularAtZero)
          (Submodule.subset_span ⟨s, rfl⟩)))

/-- For every pair `p` there is a bar-invariant combination `w` of tensors of lower pairs over
`ℤ[q, q⁻¹]` such that the element attached to `b ⊗ b' + w` sends `1 ⊗ 1` to `b ⊗ b'` modulo `q`. -/
theorem exists_mem_lowerForm_toTensor_sub_mem (p : BasisPair C) :
    ∃ w ∈ lowerForm C p,
      toTensor C α h hα lam (fromTensor C α h lam (pairTensor C p + w)) - pairTensor C p ∈
        (RatFunc.X : RatFunc ℚ) • limitLattice C := by
  have key : ∀ k : ℕ, ∃ w ∈ lowerForm C p, ∃ d ∈ deepLattice C p k,
      toTensor C α h hα lam (fromTensor C α h lam (pairTensor C p + w)) - pairTensor C p - d ∈
        (RatFunc.X : RatFunc ℚ) • limitLattice C := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, zero_mem _, _, Submodule.span_mono (Set.image_mono fun r hr => ?_)
        (toTensor_fromTensor_pairTensor_sub_mem C α h lam hα p), ?_⟩
      · have h1 : IsBelow C r p := hr
        exact ⟨h1, h1.degree_lt.le⟩
      · rw [add_zero, sub_self]
        exact zero_mem _
    | succ k ih =>
      obtain ⟨w, hw, d, hd, h1⟩ := ih
      obtain ⟨w', hw', d', hd', h2⟩ := exists_mem_lowerForm C α h lam hα hd
      refine ⟨w + w', add_mem hw hw', d', hd', ?_⟩
      have h3 := add_mem h1 h2
      have h4 : toTensor C α h hα lam (fromTensor C α h lam (pairTensor C p + w)) - pairTensor C p -
          d + (d + toTensor C α h hα lam (fromTensor C α h lam w') - d') =
          toTensor C α h hα lam (fromTensor C α h lam (pairTensor C p + (w + w'))) -
            pairTensor C p - d' := by
        rw [← add_assoc, map_add _ _ w', map_add _ _ (fromTensor C α h lam w')]
        abel
      rwa [h4] at h3
  obtain ⟨w, hw, d, hd, h1⟩ := key ((degreeOf C p.1).degree + 1)
  refine ⟨w, hw, ?_⟩
  have h2 : d = 0 := by
    have h3 : {s | IsBelow C s p ∧ (degreeOf C s.1).degree + ((degreeOf C p.1).degree + 1) ≤
        (degreeOf C p.1).degree} = ∅ := Set.eq_empty_of_forall_notMem fun s hs => by
      have := hs.2
      omega
    rwa [deepLattice, h3, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hd
  rwa [h2, sub_zero] at h1

/-- The tensors to which an element of the integral form from `lam` to `mu` is attached. -/
noncomputable def homTensors (mu : X) : Submodule (laurentSubalgebra ℤ ℚ)
    (LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) where
  carrier := {t | ∃ u : AUdot.Hom C α h lam mu, u.1.1 = fromTensor C α h lam t}
  zero_mem' := ⟨0, (map_zero _).symm⟩
  add_mem' := by
    rintro x y ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u + v, ?_⟩
    rw [map_add, ← hu, ← hv]
    rfl
  smul_mem' := by
    rintro c x ⟨u, hu⟩
    obtain ⟨r, hr⟩ := KLRAlgebra.laurentEquiv.surjective c
    refine ⟨r • u, ?_⟩
    have e : c • x = (c : RatFunc ℚ) • x := rfl
    rw [e, map_smul, ← hu, ← hr, ← AUdot.laurentEval_eq_laurentEquiv]
    rfl

/-- The products `b⁺ b'⁻ 1_lam` lie in the integral form. -/
theorem pairTensor_mem_homTensors {mu : X} {p : BasisPair C}
    (hp : lam + Finsupp.linearCombination ℕ α (degreeOf C p.1) =
      mu + Finsupp.linearCombination ℕ α (degreeOf C p.2)) :
    pairTensor C p ∈ homTensors C α h lam mu := by
  have hB : ∀ b : LusztigAlgebraB.canonicalBasis C, (b : LusztigAlgebraB C) ∈ integralForm C :=
    fun b => (canonicalBasis_subset_signedBasis C b.2).2.1
  refine TensorProduct.tmul_mem_of_mem_span ?_
    (mem_span_divMonomial C (hB p.1) (mem_weightSpace_degreeOf C p.1))
    (mem_span_divMonomial C (hB p.2) (mem_weightSpace_degreeOf C p.2))
  rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
  have h1 : lam + wtDiv α (sortedDiv w w') = mu := by
    have h2 := wtDiv_sortedDiv_add α w w'
    rw [hw, hw'] at h2
    rw [← h2, ← add_assoc] at hp
    exact add_right_cancel hp
  refine ⟨AUdot.divWord C α h (sortedDiv w w') lam mu h1, ?_⟩
  rw [fromTensor_mk_tmul_mk, ← mkFrom_divWordFree_sortedDiv]
  rfl

/-- The bar-invariant combinations of lower tensors belong to elements of the integral form that are
fixed by the bar involution. -/
theorem mem_homTensors_and_barFrom_eq {mu : X} {p : BasisPair C}
    (hp : lam + Finsupp.linearCombination ℕ α (degreeOf C p.1) =
      mu + Finsupp.linearCombination ℕ α (degreeOf C p.2))
    {w : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C} (hw : w ∈ lowerForm C p) :
    w ∈ homTensors C α h lam mu ∧
      barFrom C α h lam (fromTensor C α h lam w) = fromTensor C α h lam w := by
  unfold lowerForm at hw
  induction hw using AddSubgroup.closure_induction with
  | mem w hw =>
    obtain ⟨s, ⟨κ, -, h1, h2⟩, z, hz, hbar, rfl⟩ := hw
    constructor
    · refine Submodule.smul_mem _ (⟨z, hz⟩ : laurentSubalgebra ℤ ℚ)
        (pairTensor_mem_homTensors C α h lam ?_)
      rw [← h1, ← h2, map_add, map_add, ← add_assoc, ← add_assoc] at hp
      exact add_right_cancel hp
    · have h3 := barFrom_fromTensor_linearCombination C α h lam (Finsupp.single s z)
      rwa [Finsupp.mapRange_single, hbar, Finsupp.linearCombination_single] at h3
  | zero => exact ⟨zero_mem _, by rw [map_zero, map_zero]⟩
  | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, by rw [map_add, map_add, hx.2, hy.2]⟩
  | neg x _ hx => exact ⟨neg_mem hx.1, by rw [map_neg, map_neg, hx.2]⟩

/-- **Existence of the members of the canonical basis of `U̇`.** -/
theorem exists_toTensor_sub_mem_of_pair {mu : X} {p : BasisPair C}
    (hp : lam + Finsupp.linearCombination ℕ α (degreeOf C p.1) =
      mu + Finsupp.linearCombination ℕ α (degreeOf C p.2)) :
    ∃ u : AUdot.Hom C α h lam mu, barFrom C α h lam u.1.1 = u.1.1 ∧
      toTensor C α h hα lam u.1.1 - pairTensor C p ∈ (RatFunc.X : RatFunc ℚ) • limitLattice C := by
  obtain ⟨w, hw, h1⟩ := exists_mem_lowerForm_toTensor_sub_mem C α h lam hα p
  obtain ⟨h2, h3⟩ := mem_homTensors_and_barFrom_eq C α h lam hp hw
  obtain ⟨u, hu⟩ := add_mem (pairTensor_mem_homTensors C α h lam hp) h2
  refine ⟨u, ?_, hu ▸ h1⟩
  have h4 := barFrom_fromTensor_linearCombination C α h lam (Finsupp.single p 1)
  rw [Finsupp.mapRange_single, map_one, Finsupp.linearCombination_single, one_smul] at h4
  rw [hu, map_add, map_add, h3, h4]

/-- **Uniqueness of the members of the canonical basis of `U̇`.** -/
theorem eq_of_toTensor_sub_mem {mu : X} {u u' : AUdot.Hom C α h lam mu}
    (hu : barFrom C α h lam u.1.1 = u.1.1) (hu' : barFrom C α h lam u'.1.1 = u'.1.1)
    (ht : toTensor C α h hα lam u.1.1 - toTensor C α h hα lam u'.1.1 ∈
      (RatFunc.X : RatFunc ℚ) • limitLattice C) : u = u' := by
  obtain ⟨c, hc, h1⟩ := exists_fromTensor_eq C α h lam (u - u')
  have h2 : (u - u').1.1 = u.1.1 - u'.1.1 := rfl
  rw [h2] at h1
  have h3 : barFrom C α h lam (fromTensor C α h lam
      (Finsupp.linearCombination (RatFunc ℚ) (pairTensor C) c)) =
      fromTensor C α h lam (Finsupp.linearCombination (RatFunc ℚ) (pairTensor C) c) := by
    rw [h1, map_sub, hu, hu']
  have h4 : c = 0 := by
    by_contra hne
    obtain ⟨r, hr⟩ := Finsupp.support_nonempty_iff.2 hne
    obtain ⟨p, hp, -, hmax⟩ := exists_maximal C hr
    refine Finsupp.mem_support_iff.1 hp (coeff_eq_of_forall_not_isBelow C α h lam hα (e := 0) hc
      (ratFuncBar_coeff_eq C α h lam hα h3) (fun _ => zero_mem _) (fun _ => map_zero _) ?_ hmax)
    rwa [h1, map_zero, sub_zero, map_sub]
  rw [h4, map_zero, map_zero] at h1
  exact Subtype.ext (Subtype.ext (sub_eq_zero.1 h1.symm))

/-- **Lusztig's theorem on the canonical basis of `U̇`**: for two members `b` and `b'` of the
canonical basis of `f`, of weights `ν` and `ν'`, and for weights `lam` and `mu` with
`mu - lam = ν - ν'`, exactly one element of the integral form from `lam` to `mu` sends every vector
`ξ ⊗ η` to the member of the canonical basis of the tensor product attached to `b` and `b'`. -/
theorem existsUnique_isCanonicalElement {mu : X} {ν ν' : I →₀ ℕ} {b b' : LusztigAlgebraB C}
    (hb : b ∈ LusztigAlgebraB.canonicalBasis C) (hb' : b' ∈ LusztigAlgebraB.canonicalBasis C)
    (hν : b ∈ LusztigAlgebraB.weightSpace C ν) (hν' : b' ∈ LusztigAlgebraB.weightSpace C ν')
    (hmu : lam + Finsupp.linearCombination ℕ α ν = mu + Finsupp.linearCombination ℕ α ν') :
    ∃! u : AUdot.Hom C α h lam mu, ∀ n n' : I → ℕ, (∀ i, h i lam = (n' i : ℤ) - n i) →
      IsCanonicalElement C n n' b b' (onVac C n n' h α hα lam u.1.1) := by
  have e := eq_of_mem_weightSpace C (ne_zero_of_mem_canonicalBasis C hb)
    (mem_weightSpace_degreeOf C ⟨b, hb⟩) hν
  have e' := eq_of_mem_weightSpace C (ne_zero_of_mem_canonicalBasis C hb')
    (mem_weightSpace_degreeOf C ⟨b', hb'⟩) hν'
  subst e e'
  obtain ⟨u, hu, ht⟩ := exists_toTensor_sub_mem_of_pair C α h lam hα (p := (⟨b, hb⟩, ⟨b', hb'⟩)) hmu
  refine ⟨u, fun n n' hn => isCanonicalElement_onVac C n n' α h hα hu hb hb' ht hn, fun v hv => ?_⟩
  have h1 := sub_mem (toTensor_sub_mem_of_forall C α h lam hα (p := (⟨b, hb⟩, ⟨b', hb'⟩)) hv) ht
  rw [sub_sub_sub_cancel_right] at h1
  exact eq_of_toTensor_sub_mem C α h lam hα
    (barFrom_eq_of_forall C α h lam hα fun n n' hn => (hv n n' hn).bar_eq) hu h1

end LowestHighest

end QuantumGroup
