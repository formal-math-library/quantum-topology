/-
The dimension of the small quantum group with `K_i ^ ℓ = 1`.
-/
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Canon.QuantumGroup.ReducedLusztigForm
import Canon.Lemmas.QuantumGroup.SmallFrobenius.SmallBasis

/-!
# The dimension of the small quantum group

At primitive `ℓ`-th roots of unity `ζ_i` the products `x_a K_μ y_b` with exponents below `ℓ` and
`0 ≤ μ_i < ℓ` give a basis of the small quantum group in the quantum group with `K_i ^ ℓ = 1`
(`CartanDatum.finrank_reducedSmallQuantumGroup_eq_pow`).  Independence comes from the coordinate
functionals, which kill the kernel of the quotient map since the `K_i ^ ℓ` are central, and from
the independence of the characters of `(ℤ/ℓ)^I`.
-/

noncomputable section

namespace QuantumGroup

section Generic

variable {A U : Type*} [CommRing A] [Ring U] [Algebra A U]

/-- Induction over the products of members of two submodules and of a span between them. -/
theorem prop_of_mem_mul_span_mul {P : U → Prop} {M N : Submodule A U} {S : Set U} (h0 : P 0)
    (hadd : ∀ x y, x ∈ M * Submodule.span A S * N → y ∈ M * Submodule.span A S * N →
      P x → P y → P (x + y))
    (hsmul : ∀ (a : A) x, x ∈ M * Submodule.span A S * N → P x → P (a • x))
    (h : ∀ x ∈ M, ∀ s ∈ S, ∀ y ∈ N, P (x * s * y)) :
    ∀ z ∈ M * Submodule.span A S * N, P z := by
  intro z hz
  suffices P z ∧ z ∈ M * Submodule.span A S * N from this.1
  refine Submodule.mul_induction_on hz (fun uh huh y hy => ⟨?_, Submodule.mul_mem_mul huh hy⟩)
    fun a b ha hb => ⟨hadd a b ha.2 hb.2 ha.1 hb.1, add_mem ha.2 hb.2⟩
  suffices P (uh * y) ∧ uh * y ∈ M * Submodule.span A S * N from this.1
  refine Submodule.mul_induction_on huh
    (fun x hx s hs => ⟨?_, Submodule.mul_mem_mul (Submodule.mul_mem_mul hx hs) hy⟩)
    fun a b ha hb => by rw [add_mul]; exact ⟨hadd _ _ ha.2 hb.2 ha.1 hb.1, add_mem ha.2 hb.2⟩
  suffices P (x * s * y) ∧ x * s * y ∈ M * Submodule.span A S * N from this.1
  induction hs using Submodule.span_induction with
  | zero => rw [mul_zero, zero_mul]; exact ⟨h0, zero_mem _⟩
  | add a b _ _ ha hb =>
    rw [mul_add, add_mul]
    exact ⟨hadd _ _ ha.2 hb.2 ha.1 hb.1, add_mem ha.2 hb.2⟩
  | smul a s _ ha =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact ⟨hsmul a _ ha.2 ha.1, Submodule.smul_mem _ a ha.2⟩
  | mem s hs =>
    exact ⟨h x hx s hs y hy, Submodule.mul_mem_mul
      (Submodule.mul_mem_mul hx (Submodule.subset_span hs)) hy⟩

/-- A member of `S` lies in the product when both outer submodules contain `1`. -/
theorem mem_mul_span_mul {M N : Submodule A U} {S : Set U} (hM : (1 : U) ∈ M) (hN : (1 : U) ∈ N)
    {s : U} (hs : s ∈ S) : s ∈ M * Submodule.span A S * N := by
  have := Submodule.mul_mem_mul (Submodule.mul_mem_mul hM (Submodule.subset_span (R := A) hs)) hN
  rwa [one_mul, mul_one] at this

end Generic

namespace RestrictedUq

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] (ζ : kˣ)

/-- The restricted quantum group is spanned by the images of the integral form. -/
private theorem span_range_ofLusztigForm :
    Submodule.span k (Set.range (ofLusztigForm (RootDatum.rootLattice C) k ζ)) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun z => ?_
  let := specializationAlgebra k ζ
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul b x =>
    have h : (b ⊗ₜ[laurentSubalgebra ℤ ℚ] x : (RestrictedUq (RootDatum.rootLattice C) k ζ)) = b •
        ofLusztigForm (RootDatum.rootLattice C) k ζ x := by
      show _ = b • ((1 : k) ⊗ₜ[laurentSubalgebra ℤ ℚ] x)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  | add a b ha hb => exact Submodule.add_mem _ ha hb

/-- A `K_μ` whose scalars against all simple roots are `1` at `ζ` is central. -/
theorem commute_K_of_zpow_pairing_eq_one {μ : I →₀ ℤ}
    (hμ : ∀ i, ζ ^ (RootDatum.rootLattice C).pairing i μ = 1) (z : (RestrictedUq
        (RootDatum.rootLattice C) k ζ)) : Commute (K (RootDatum.rootLattice C) k ζ μ) z := by
  have hz : z ∈ Submodule.span k (Set.range (ofLusztigForm (RootDatum.rootLattice C) k ζ)) := by
    rw [span_range_ofLusztigForm]; exact Submodule.mem_top
  induction hz using Submodule.span_induction with
  | zero => exact Commute.zero_right _
  | add a b _ _ ha hb => exact ha.add_right hb
  | smul c a _ ha => exact ha.smul_right c
  | mem a ha =>
    obtain ⟨⟨x, hx⟩, rfl⟩ := ha
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨ν, rfl⟩
      · show K (RootDatum.rootLattice C) k ζ μ * E (RootDatum.rootLattice C) k ζ i n = E
            (RootDatum.rootLattice C) k ζ i n * K (RootDatum.rootLattice C) k ζ μ
        rw [K_mul_E, hμ i, Units.val_one, one_pow, one_smul]
      · show K (RootDatum.rootLattice C) k ζ μ * F (RootDatum.rootLattice C) k ζ i n = F
            (RootDatum.rootLattice C) k ζ i n * K (RootDatum.rootLattice C) k ζ μ
        rw [K_mul_F, zpow_neg, hμ i, inv_one, Units.val_one, one_pow, one_smul]
      · show K (RootDatum.rootLattice C) k ζ μ * K (RootDatum.rootLattice C) k ζ ν = K
            (RootDatum.rootLattice C) k ζ ν * K (RootDatum.rootLattice C) k ζ μ
        rw [K_mul_K, K_mul_K, add_comm]
    | algebraMap b =>
      have h : Commute (K (RootDatum.rootLattice C) k ζ μ) (ofLusztigForm (RootDatum.rootLattice C)
          k ζ (b • 1)) := by
        rw [ofLusztigForm_smul, map_one]
        exact (Commute.one_right _).smul_right _
      refine Eq.mpr (congrArg (fun y => Commute (K (RootDatum.rootLattice C) k ζ μ) (ofLusztigForm
          (RootDatum.rootLattice C) k ζ y))
        (Subtype.ext ?_)) h
      exact Algebra.algebraMap_eq_smul_one b
    | add x y hx hy hx' hy' =>
      have := hx'.add_right hy'
      rwa [← map_add] at this
    | mul x y hx hy hx' hy' =>
      have := hx'.mul_right hy'
      rwa [← map_mul] at this

variable [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w)

/-- The coordinate functionals do not see a central `K_μ` of value `1`. -/
theorem coordValue_mul_K {m : I → ℕ} (c c' : Fin w.length → ℕ) {μ : I →₀ ℤ}
    (hμ : ∀ i, ζ ^ (RootDatum.rootLattice C).pairing i μ = 1) (hm : ζ ^ Uq.latticeExponent C m μ =
        1) (z : (RestrictedUq (RootDatum.rootLattice C) k ζ)) :
    coordValue hC ζ hw m c c' (z * K (RootDatum.rootLattice C) k ζ μ) = coordValue hC ζ hw m c c' z
        := by
  have hq := Uq.genericParameter_pow_ne_one
  have hqA := val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ
  have hqA' := val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ
  have hz : z ∈ Submodule.span k (Set.range (ofLusztigForm (RootDatum.rootLattice C) k ζ)) := by
    rw [span_range_ofLusztigForm]; exact Submodule.mem_top
  induction hz using Submodule.span_induction with
  | zero => rw [zero_mul]
  | add a b _ _ ha hb => rw [add_mul, map_add, map_add, ha, hb]
  | smul s a _ ha => rw [smul_mul_assoc, map_smul, map_smul, ha]
  | mem a ha =>
    obtain ⟨⟨x, hx⟩, rfl⟩ := ha
    have hdec := Uq.toSubmodule_lusztigFormOver (genericParameter ℚ) (RootDatum.rootLattice C)
        (laurentSubalgebra ℤ ℚ) hq hqA hqA'
    rw [← Uq.span_cartanFamily (genericParameter ℚ) (RootDatum.rootLattice C) hq hqA hqA'] at hdec
    have hx' := hx
    rw [← Subalgebra.mem_toSubmodule, Uq.lusztigForm, hdec] at hx'
    have hmem : ∀ {u}, u ∈ _ → u ∈ Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) := fun {u} hu =>
      (Subalgebra.mem_toSubmodule _).mp (hdec.symm ▸ hu)
    refine prop_of_mem_mul_span_mul
      (P := fun x => ∀ hx : x ∈ Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
        coordValue hC ζ hw m c c' (ofLusztigForm (RootDatum.rootLattice C) k ζ ⟨x, hx⟩ * K
            (RootDatum.rootLattice C) k ζ μ) =
          coordValue hC ζ hw m c c' (ofLusztigForm (RootDatum.rootLattice C) k ζ ⟨x, hx⟩)) ?_ ?_ ?_
              ?_ x hx' hx
    · intro h
      rw [show (⟨0, h⟩ : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) = 0 from rfl, map_zero,
          zero_mul]
    · intro a b ha hb iha ihb h
      rw [show (⟨a + b, h⟩ : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) = ⟨a, hmem ha⟩ + ⟨b,
          hmem hb⟩ from rfl,
        map_add, add_mul, map_add, map_add, iha (hmem ha), ihb (hmem hb)]
    · intro s a ha iha h
      have h2 := congrArg (fun z => specializationHom k ζ s • z) (iha (hmem ha))
      simp only [← map_smul, ← smul_mul_assoc, ← ofLusztigForm_smul] at h2
      exact h2
    intro u hu t ht y hy h
    have huA : u ∈ Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) := Algebra.adjoin_mono
      (fun _ h' => Or.inl (Or.inr h')) hu
    have hyA : y ∈ Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) := Algebra.adjoin_mono
      (fun _ h' => Or.inl (Or.inl h')) hy
    have htA : t ∈ Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) := by
      exact hmem (mem_mul_span_mul
        ((Subalgebra.mem_toSubmodule _).mpr (Subalgebra.one_mem _))
        ((Subalgebra.mem_toSubmodule _).mpr (Subalgebra.one_mem _)) ht)
    set u' : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) := ⟨u, huA⟩
    set t' : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) := ⟨t, htA⟩
    set y' : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) := ⟨y, hyA⟩
    set K' : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) :=
      ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ, Algebra.subset_adjoin
          (Or.inr ⟨μ, rfl⟩)⟩
    have e1 : ofLusztigForm (RootDatum.rootLattice C) k ζ ⟨u * t * y, h⟩ =
        ofLusztigForm (RootDatum.rootLattice C) k ζ (u' * t' * y') := rfl
    have e2 : ofLusztigForm (RootDatum.rootLattice C) k ζ ⟨u * t * y, h⟩ * K (RootDatum.rootLattice
        C) k ζ μ =
        ofLusztigForm (RootDatum.rootLattice C) k ζ (u' * (t' * K') * y') := by
      have hK : ofLusztigForm (RootDatum.rootLattice C) k ζ K' = K (RootDatum.rootLattice C) k ζ μ
          := rfl
      rw [e1, map_mul, map_mul, map_mul, map_mul, map_mul, hK, mul_assoc _ _ (K
          (RootDatum.rootLattice C) k ζ μ),
        ← (commute_K_of_zpow_pairing_eq_one ζ hμ (ofLusztigForm (RootDatum.rootLattice C) k ζ
            y')).eq]
      simp only [mul_assoc]
    have huI : u ∈ (LusztigAlgebraB.integralForm C).map
        ((Uq.negFormMap hC).restrictScalars (laurentSubalgebra ℤ ℚ)) := by
      rw [Uq.negFormMap, LusztigAlgebraB.map_integralForm_liftOfSerre]
      exact hu
    have hyI : y ∈ (LusztigAlgebraB.integralForm C).map
        ((Uq.posFormMap hC).restrictScalars (laurentSubalgebra ℤ ℚ)) := by
      rw [Uq.posFormMap, LusztigAlgebraB.map_integralForm_liftOfSerre]
      exact hy
    obtain ⟨u₀, hu₀, rfl⟩ := huI
    obtain ⟨y₀, hy₀, rfl⟩ := hyI
    obtain ⟨p, rfl⟩ := ht
    obtain ⟨α, hα⟩ := Uq.pbwCoord_mem_range hC hw hu₀ c
    obtain ⟨β, hβ⟩ := Uq.pbwCoord_mem_range hC hw hy₀ c'
    obtain ⟨γ, hγ⟩ := Uq.latticeCharacter_cartanFamily_mem_range m p
    have v1 : algebraMap _ (RatFunc ℚ) (α * γ * β) = Uq.coordFunctional hC hw m c c'
        ((u' * t' * y' : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) : Uq (RatFunc ℚ)
            (genericParameter ℚ) (RootDatum.rootLattice C)) := by
      show _ = Uq.coordFunctional hC hw m c c'
        (Uq.negFormMap hC u₀ * Uq.cartanHom (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice
            C) _ * Uq.posFormMap hC y₀)
      rw [Uq.coordFunctional_mul, map_mul, map_mul, hα, hβ, hγ]
    have v2 : algebraMap _ (RatFunc ℚ) (α * (γ * ((parameterUnit ^ Uq.latticeExponent C m μ :
        (laurentSubalgebra ℤ ℚ)ˣ) : laurentSubalgebra ℤ ℚ)) * β) =
        Uq.coordFunctional hC hw m c c'
          ((u' * (t' * K') * y' : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) : Uq (RatFunc ℚ)
              (genericParameter ℚ) (RootDatum.rootLattice C)) := by
      have hK : Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ = Uq.cartanHom
          (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) (AddMonoidAlgebra.single μ 1)
              := by simp
      show _ = Uq.coordFunctional hC hw m c c' (Uq.negFormMap hC u₀ *
        (Uq.cartanHom (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) _ * Uq.K (RatFunc
            ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ) * Uq.posFormMap hC y₀)
      rw [hK, ← map_mul, Uq.coordFunctional_mul, map_mul, map_mul, map_mul, map_mul, hα, hβ, hγ,
        Uq.latticeCharacter_single]
      congr 3
      exact coe_unitOfMem_zpow _ _ _ _ _
    rw [e2, e1, coordValue, (exists_coordFunctional hC hw k ζ m c c').choose_spec _ _ v2,
      (exists_coordFunctional hC hw k ζ m c c').choose_spec _ _ v1]
    simp only [map_mul, specializationHom_parameterUnit_zpow, hm, Units.val_one, mul_one]

variable {ℓ : ℕ} (hprim : ∀ i, IsPrimitiveRoot (ζ ^ C.d i) ℓ)

include hprim in
omit [Fintype I] [DecidableEq I] in
/-- The scalars of `K_i ^ ℓ` against the simple roots are `1`. -/
theorem zpow_pairing_smul_eq_one (μ : I →₀ ℤ) (i : I) :
    ζ ^ (RootDatum.rootLattice C).pairing i ((ℓ : ℤ) • μ) = 1 := by
  induction μ using Finsupp.induction_linear with
  | zero => rw [smul_zero, map_zero, zpow_zero]
  | add μ ν hμ hν => rw [smul_add, map_add, zpow_add, hμ, hν, mul_one]
  | single j n =>
    have h : (RootDatum.rootLattice C).pairing i (Finsupp.single j 1) = (C.d j : ℤ) * C.cartan j i
        := by
      rw [← (RootDatum.rootLattice C).pairing_root j i, LatticeDatum.rootLattice_root]
    rw [Finsupp.smul_single, ← mul_one ((ℓ : ℤ) • n), ← smul_eq_mul ((ℓ : ℤ) • n),
      ← Finsupp.smul_single, map_zsmul, h, smul_eq_mul, smul_eq_mul]
    rw [show (ℓ : ℤ) * n * ((C.d j : ℤ) * C.cartan j i) =
      ((C.d j : ℤ) * ℓ) * (n * C.cartan j i) by ring, zpow_mul,
      zpow_mul ζ (C.d j : ℤ) ℓ, zpow_natCast ζ (C.d j), zpow_natCast (ζ ^ C.d j) ℓ,
      (hprim j).pow_eq_one, one_zpow]

include hprim in
omit [DecidableEq I] in
/-- The value of `K_i ^ ℓ` at every weight is `1`. -/
theorem zpow_latticeExponent_smul_eq_one (m : I → ℕ) (μ : I →₀ ℤ) :
    ζ ^ Uq.latticeExponent C m ((ℓ : ℤ) • μ) = 1 := by
  classical
  rw [Uq.latticeExponent_apply]
  have key : ∀ (s : Finset I), ζ ^ (∑ i ∈ s, (C.d i : ℤ) * m i * ((ℓ : ℤ) • μ) i) = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, zpow_zero]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, zpow_add, ih, mul_one, Finsupp.smul_apply, smul_eq_mul,
        show (C.d i : ℤ) * m i * ((ℓ : ℤ) * μ i) = (C.d i : ℤ) * ℓ * (m i * μ i) by ring,
        zpow_mul, zpow_mul ζ (C.d i : ℤ) ℓ, zpow_natCast ζ (C.d i), zpow_natCast (ζ ^ C.d i) ℓ,
        (hprim i).pow_eq_one, one_zpow]
  exact key Finset.univ

/-- The linear functionals on the restricted quantum group that do not see the `K_μ` for `μ` in
`ℓ` times the root lattice. -/
def invariantDual (ℓ : ℕ) : Submodule k (Module.Dual k (RestrictedUq (RootDatum.rootLattice C) k
    ζ)) where
  carrier := {f | ∀ (μ : I →₀ ℤ) (x : (RestrictedUq (RootDatum.rootLattice C) k ζ)), f (x * K
      (RootDatum.rootLattice C) k ζ ((ℓ : ℤ) • μ)) = f x}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {f g} hf hg μ x => by
    rw [LinearMap.add_apply, LinearMap.add_apply, hf μ x, hg μ x]
  smul_mem' := fun a f hf μ x => by rw [LinearMap.smul_apply, LinearMap.smul_apply, hf μ x]

/-- Multiplication on the right by `z`, as a linear map. -/
def rightTranslation (z : (RestrictedUq (RootDatum.rootLattice C) k ζ)) : (RestrictedUq
    (RootDatum.rootLattice C) k ζ) →ₗ[k] (RestrictedUq (RootDatum.rootLattice C) k ζ) where
  toFun x := x * z
  map_add' x y := add_mul x y z
  map_smul' a x := smul_mul_assoc a x z

include hprim in
omit [Fintype I] [DecidableEq I] in
/-- The invariant functionals are stable under right translations. -/
theorem comp_rightTranslation_mem_invariantDual (z : (RestrictedUq (RootDatum.rootLattice C) k ζ))
    {f : Module.Dual k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hf : f ∈ invariantDual ζ ℓ) :
    f ∘ₗ rightTranslation ζ z ∈ invariantDual ζ ℓ := fun μ x => by
  show f (x * K (RootDatum.rootLattice C) k ζ ((ℓ : ℤ) • μ) * z) = f (x * z)
  rw [mul_assoc,
    (commute_K_of_zpow_pairing_eq_one ζ (zpow_pairing_smul_eq_one ζ hprim μ) z).eq, ← mul_assoc,
    hf]

/-- Right translation of the invariant functionals. -/
def translateDual : (RestrictedUq (RootDatum.rootLattice C) k ζ) →ₐ[k] Module.End k (invariantDual
    (C := C) ζ ℓ) :=
  AlgHom.ofLinearMap
    { toFun := fun z =>
        { toFun := fun f =>
            ⟨f.1 ∘ₗ rightTranslation ζ z, comp_rightTranslation_mem_invariantDual ζ hprim z f.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_add' := fun a b => LinearMap.ext fun f => Subtype.ext <| LinearMap.ext fun x => by
        show f.1 (x * (a + b)) = f.1 (x * a) + f.1 (x * b)
        rw [mul_add, map_add]
      map_smul' := fun c b => LinearMap.ext fun f => Subtype.ext <| LinearMap.ext fun x => by
        show f.1 (x * (c • b)) = c • f.1 (x * b)
        rw [mul_smul_comm, map_smul] }
    (LinearMap.ext fun f => Subtype.ext <| LinearMap.ext fun x => by
      show f.1 (x * 1) = f.1 x
      rw [mul_one])
    (fun a b => LinearMap.ext fun f => Subtype.ext <| LinearMap.ext fun x => by
      show f.1 (x * (a * b)) = f.1 (x * a * b)
      rw [mul_assoc])

include hprim in
/-- The coordinate functionals are invariant. -/
theorem coordValue_mem_invariantDual (m : I → ℕ) (c c' : Fin w.length → ℕ) :
    (coordValue hC ζ hw m c c' : Module.Dual k (RestrictedUq (RootDatum.rootLattice C) k ζ)) ∈
        invariantDual ζ ℓ :=
  fun μ x => coordValue_mul_K ζ hC hw c c' (zpow_pairing_smul_eq_one ζ hprim μ)
    (zpow_latticeExponent_smul_eq_one ζ hprim m μ) x

end RestrictedUq

namespace CartanDatum

open RestrictedUq

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type*} [Field k]
  (ζ : kˣ) {ℓ : ℕ} (hprim : ∀ i, IsPrimitiveRoot (ζ ^ C.d i) ℓ) (hodd : Odd ℓ) (hl : 1 < ℓ)
  (hml : ∀ i j, i ≠ j → (-C.cartan i j).toNat < ℓ) (hC : C.IsFiniteType)

/-- The quotient map to the quantum group with `K_i ^ ℓ = 1`, on the restricted quantum group of
the root lattice. -/
def toReduced (ℓ : ℕ) : (RestrictedUq (RootDatum.rootLattice C) k ζ) →ₐ[k]
    C.reducedLusztigQuantumGroup k ζ ℓ :=
  reducedLusztigQuantumGroup.mk C k ζ ℓ

omit [Fintype I] [DecidableEq I] in
/-- The quotient map sends every `K_μ` with `μ` a multiple of `ℓ` to `1`. -/
theorem toReduced_K_smul (μ : I →₀ ℤ) :
    C.toReduced ζ ℓ (K (RootDatum.rootLattice C) k ζ ((ℓ : ℤ) • μ)) = 1 := by
  have hadd : ∀ μ ν, C.toReduced ζ ℓ (K (RootDatum.rootLattice C) k ζ (μ + ν)) =
      C.toReduced ζ ℓ (K (RootDatum.rootLattice C) k ζ μ) * C.toReduced ζ ℓ (K
          (RootDatum.rootLattice C) k ζ ν) := fun μ ν => by
    rw [← K_mul_K, map_mul]
  have h0 : C.toReduced ζ ℓ (K (RootDatum.rootLattice C) k ζ 0) = 1 := by rw [K_zero, map_one]
  have hpow : ∀ (μ : I →₀ ℤ) (n : ℕ),
      C.toReduced ζ ℓ (K (RootDatum.rootLattice C) k ζ ((n : ℤ) • μ)) = C.toReduced ζ ℓ (K
          (RootDatum.rootLattice C) k ζ μ) ^ n := by
    intro μ n
    induction n with
    | zero => rw [Nat.cast_zero, zero_smul, h0, pow_zero]
    | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, hadd, ih, pow_succ]
  induction μ using Finsupp.induction_linear with
  | zero => rw [smul_zero, h0]
  | add μ ν hμ hν => rw [smul_add, hadd, hμ, hν, mul_one]
  | single i n =>
    have h1 : C.toReduced ζ ℓ (K (RootDatum.rootLattice C) k ζ ((ℓ : ℤ) • Finsupp.single i 1)) = 1
        := by
      rw [hpow]
      have h := RingQuot.mkAlgHom_rel k
        (TorusPowRel.pow_eq_one (C := C) (R := k) (ζ := ζ) (p := ℓ) i)
      rw [map_pow, map_one] at h
      refine Eq.trans ?_ h
      congr 1
    have hs : (ℓ : ℤ) • Finsupp.single i n = n • ((ℓ : ℤ) • Finsupp.single i (1 : ℤ)) := by
      rw [Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single]
      congr 1
      simp [mul_comm]
    rw [hs]
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · rw [hpow, h1, one_pow]
    · have h := hadd (-(m : ℤ) • ((ℓ : ℤ) • Finsupp.single i (1 : ℤ)))
        ((m : ℤ) • ((ℓ : ℤ) • Finsupp.single i (1 : ℤ)))
      rw [neg_smul, neg_add_cancel, h0, hpow, h1, one_pow, mul_one] at h
      rw [neg_smul]
      exact h.symm

include hprim hC in
/-- Elements with the same image have the same coordinates. -/
theorem coordValue_eq_of_toReduced_eq {w : List I} (hw : C.IsLongestWord w) {z z' : (RestrictedUq
    (RootDatum.rootLattice C) k ζ)}
    (h : C.toReduced ζ ℓ z = C.toReduced ζ ℓ z') (m : I → ℕ) (c c' : Fin w.length → ℕ) :
    coordValue hC ζ hw m c c' z = coordValue hC ζ hw m c c' z' := by
  have hrel : ∀ ⦃x y : C.lusztigQuantumGroup k ζ⦄, TorusPowRel C k ζ ℓ x y →
      translateDual ζ hprim x = translateDual ζ hprim y := by
    rintro _ _ ⟨i⟩
    refine LinearMap.ext fun f => Subtype.ext <| LinearMap.ext fun x => ?_
    have hK : (lusztigQuantumGroup.K C k ζ i ^ ℓ : (RestrictedUq (RootDatum.rootLattice C) k ζ)) =
        K (RootDatum.rootLattice C) k ζ ((ℓ : ℤ) • Finsupp.single i 1) := by
      have : ∀ n : ℕ, K (RootDatum.rootLattice C) k ζ (Finsupp.single i 1) ^ n =
          K (RootDatum.rootLattice C) k ζ ((n : ℤ) • Finsupp.single i 1) := by
        intro n
        induction n with
        | zero => rw [pow_zero, Nat.cast_zero, zero_smul, K_zero]
        | succ n ih => rw [pow_succ, ih, K_mul_K, Nat.cast_succ, add_smul, one_smul]
      rw [← this]
      simp only [lusztigQuantumGroup.K, rootLatticeDatum, LatticeDatum.rootLattice_root]
      rfl
    refine Eq.trans (congrArg (fun a : (RestrictedUq (RootDatum.rootLattice C) k ζ) => f.1 (x * a))
        hK) ((f.2 _ x).trans ?_)
    show f.1 x = f.1 (x * 1)
    rw [mul_one]
  have h2 : translateDual ζ hprim z = translateDual ζ hprim z' :=
    ((RingQuot.liftAlgHom_mkAlgHom_apply (S := k) _ hrel z).symm.trans
      (congrArg (RingQuot.liftAlgHom k ⟨(translateDual ζ hprim :
        C.lusztigQuantumGroup k ζ →ₐ[k] _), hrel⟩) h)).trans
      (RingQuot.liftAlgHom_mkAlgHom_apply (S := k) _ hrel z')
  have h3 := LinearMap.congr_fun (congrArg Subtype.val (LinearMap.congr_fun h2
    ⟨_, coordValue_mem_invariantDual ζ hC hw hprim m c c'⟩)) 1
  change coordValue hC ζ hw m c c' (1 * z) = coordValue hC ζ hw m c c' (1 * z') at h3
  rwa [one_mul, one_mul] at h3

include hprim hodd hl in
omit [Fintype I] [DecidableEq I] in
/-- The small quantum group is the image of `U_ζ`. -/
theorem smallQuantumGroup_eq_range_ofUq :
    C.smallQuantumGroup k ζ =
      (ofUq (RootDatum.rootLattice C) k ζ (RestrictedUq.val_sub_inv_ne_zero ζ hprim hodd hl)).range
          := by
  rw [RestrictedUq.range_ofUq]
  refine le_antisymm (Algebra.adjoin_mono ?_) (Algebra.adjoin_le ?_)
  · rintro x (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact Or.inl (Or.inl ⟨i, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  · rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
    · refine K_mem_of_single_mem C k ζ (C.smallQuantumGroup k ζ)
        (fun i => Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, ?_⟩)))
        (fun i => Algebra.subset_adjoin (Or.inr ⟨i, ?_⟩)) μ
      · simp only [lusztigQuantumGroup.K, rootLatticeDatum, LatticeDatum.rootLattice_root]
        rfl
      · simp only [lusztigQuantumGroup.Kinv, rootLatticeDatum, LatticeDatum.rootLattice_root]
        rfl

include hprim hodd hl hml hC in
/-- **The dimension of the small quantum group with `K_i ^ ℓ = 1`**, in terms of the length of a
longest word. -/
theorem finrank_reducedSmallQuantumGroup_eq_pow {w : List I} (hw : C.IsLongestWord w) :
    FiniteDimensional k (C.reducedSmallQuantumGroup k ζ ℓ) ∧
      Module.finrank k (C.reducedSmallQuantumGroup k ζ ℓ) =
        ℓ ^ (Fintype.card I + 2 * w.length) := by
  classical
  let μ : (I → Fin ℓ) → (I →₀ ℤ) := fun m => Finsupp.equivFunOnFinite.symm fun i => ((m i : ℕ) : ℤ)
  let mono : (Fin w.length → Fin ℓ) × (I →₀ ℤ) × (Fin w.length → Fin ℓ) → (RestrictedUq
      (RootDatum.rootLattice C) k ζ) := fun p =>
    negMonomial hC ζ hw (fun r => p.1 r) * K (RootDatum.rootLattice C) k ζ p.2.1 * posMonomial hC ζ
        hw fun r => p.2.2 r
  let v : (Fin w.length → Fin ℓ) × (I → Fin ℓ) × (Fin w.length → Fin ℓ) →
      C.reducedLusztigQuantumGroup k ζ ℓ := fun p =>
    C.toReduced ζ ℓ (mono (p.1, μ p.2.1, p.2.2))
  have hli : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let z : (RestrictedUq (RootDatum.rootLattice C) k ζ) := ∑ p : (Fin w.length → Fin ℓ) × (I → Fin
        ℓ) × (Fin w.length → Fin ℓ),
      g p • mono (p.1, μ p.2.1, p.2.2)
    have hz : C.toReduced ζ ℓ z = C.toReduced ζ ℓ 0 := by
      simp only [z, map_sum, map_smul, map_zero]
      exact hg
    rintro ⟨a, m₀, b⟩
    let χ : (I → Fin ℓ) → (Multiplicative (I → ℕ) →* k) := fun m =>
      { toFun := fun m' => ((ζ ^ Uq.latticeExponent C m'.toAdd (μ m) : kˣ) : k)
        map_one' := by
          rw [toAdd_one, Uq.latticeExponent_apply]
          simp
        map_mul' := fun x y => by
          rw [toAdd_mul, ← Units.val_mul, ← zpow_add, Uq.latticeExponent_apply,
            Uq.latticeExponent_apply, Uq.latticeExponent_apply, ← Finset.sum_add_distrib]
          congr 2
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Pi.add_apply]
          push_cast
          ring }
    have hχ : Function.Injective χ := by
      intro m m' h
      funext i
      have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd (Pi.single i 1))
      simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Uq.latticeExponent_apply] at h1
      have hval : ∀ n : I → Fin ℓ,
          ζ ^ (∑ j, (C.d j : ℤ) * ((Pi.single i 1 : I → ℕ) j : ℕ) * μ n j) =
            (ζ ^ C.d i) ^ (n i : ℕ) := by
        intro n
        rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
          (fun h => absurd (Finset.mem_univ i) h)]
        simp [μ, zpow_mul]
      rw [hval, hval] at h1
      exact Fin.ext ((hprim i).pow_inj (m i).2 (m' i).2 (Units.ext h1))
    have hchar := (Fintype.linearIndependent_iff.mp ((linearIndependent_monoidHom
      (Multiplicative (I → ℕ)) k).comp χ hχ)) (fun m => g (a, m, b))
    refine hchar ?_ m₀
    funext m'
    have h := coordValue_eq_of_toReduced_eq C ζ hprim hC hw hz m'.toAdd (fun r => a r) fun r => b r
    rw [map_zero, map_sum] at h
    simp only [map_smul, mono, coordValue_monomial] at h
    rw [Finset.sum_apply, Pi.zero_apply]
    rw [Fintype.sum_prod_type] at h
    rw [Finset.sum_eq_single a (fun a' _ hne => Finset.sum_eq_zero fun p _ => by
        rw [if_neg fun h' => hne (funext fun r => Fin.ext (congrFun h'.1 r)), smul_zero])
      (fun h' => absurd (Finset.mem_univ a) h'), Fintype.sum_prod_type] at h
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) h
    rw [Finset.sum_eq_single b (fun b' _ hne => by
        rw [if_neg fun h' => hne (funext fun r => Fin.ext (congrFun h'.2 r)), smul_zero])
      (fun h' => absurd (Finset.mem_univ b) h'), if_pos ⟨rfl, rfl⟩]
    rfl
  have hspan : Subalgebra.toSubmodule (C.reducedSmallQuantumGroup k ζ ℓ) =
      Submodule.span k (Set.range v) := by
    have hmap : Subalgebra.toSubmodule (C.reducedSmallQuantumGroup k ζ ℓ) =
        (Subalgebra.toSubmodule (ofUq (RootDatum.rootLattice C) k ζ
          (RestrictedUq.val_sub_inv_ne_zero ζ hprim hodd hl)).range).map
            (C.toReduced ζ ℓ).toLinearMap := by
      rw [← smallQuantumGroup_eq_range_ofUq C ζ hprim hodd hl, reducedSmallQuantumGroup,
        Subalgebra.map_toSubmodule]
      rfl
    rw [hmap, range_ofUq_eq_span hC ζ hw hprim hodd hl hml, Submodule.map_span, ← Set.range_comp]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨⟨a, ν, b⟩, rfl⟩
      let m : I → Fin ℓ := fun i => ⟨(ν i % ℓ).toNat, by
        have h1 := Int.emod_lt_of_pos (ν i) (show (0 : ℤ) < ℓ by omega)
        have h2 := Int.emod_nonneg (ν i) (show (ℓ : ℤ) ≠ 0 by omega)
        omega⟩
      let ρ : I →₀ ℤ := Finsupp.equivFunOnFinite.symm fun i => ν i / ℓ
      have hν : ν = (ℓ : ℤ) • ρ + μ m := by
        ext i
        have h2 := Int.emod_nonneg (ν i) (show (ℓ : ℤ) ≠ 0 by omega)
        simp only [μ, m, ρ, Finsupp.add_apply, Finsupp.smul_apply,
          Finsupp.coe_equivFunOnFinite_symm, smul_eq_mul, Int.toNat_of_nonneg h2]
        exact (Int.mul_ediv_add_emod (ν i) ℓ).symm
      refine Submodule.subset_span ⟨(a, m, b), ?_⟩
      simp only [v, mono, Function.comp_apply, AlgHom.toLinearMap_apply, map_mul]
      rw [hν, ← K_mul_K, map_mul, toReduced_K_smul, one_mul]
    · rintro _ ⟨⟨a, m, b⟩, rfl⟩
      exact ⟨(a, μ m, b), rfl⟩
  have : FiniteDimensional k (Submodule.span k (Set.range v)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range v)
  let e := (Subalgebra.toSubmoduleEquiv (C.reducedSmallQuantumGroup k ζ ℓ)).symm.trans
    (LinearEquiv.ofEq _ _ hspan)
  refine ⟨e.symm.finiteDimensional, ?_⟩
  rw [e.finrank_eq, finrank_span_eq_card hli]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  ring

end CartanDatum

end QuantumGroup

end
