import Canon.NumberTheory.NumberField.ClassGroup.Units
import Canon.NumberTheory.NumberField.Minkowski
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

open scoped NumberField
open NumberField NumberField.Units Computability

namespace ClassGroupUnitsSanity

/-- `ℚ` has unit rank `0`: it has exactly one infinite place. -/
theorem rank_rat : rank ℚ = 0 := by
  rw [Units.rank, Fintype.card_unique]

/-- The class group of `𝓞 ℚ` is trivial. -/
theorem subsingleton_classGroup_rat : Subsingleton (ClassGroup (𝓞 ℚ)) := by
  have h := Rat.classNumber_eq
  rw [classNumber] at h
  exact Fintype.card_le_one_iff_subsingleton.mp h.le

/-- The code of `ℚ`: degree `1`, with `e_1 e_1 = e_1`. -/
abbrev ratCode : NumberFieldCode := ⟨1, fun _ _ _ => 1⟩

/-- Every unit of `𝓞 K` has a fixed power `u^N`, `N > 0`, in `K_{m,1}`: take
`N = 2 ∏_{p ∣ m} #(𝓞 K / p^{m(p)})ˣ` (the `2` makes `u^N` positive at every real place). -/
theorem exists_pow_mem_unitsCongrOne {K : Type*} [Field K] [NumberField K] (m : Modulus K) :
    ∃ N : ℕ, 0 < N ∧ ∀ u : (𝓞 K)ˣ, Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u ^ N ∈
      m.unitsCongrOne := by
  have hfin : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      Finite (𝓞 K ⧸ v.asIdeal ^ m.finite v) := fun v =>
    Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero _ v.ne_bot)
  let c : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ := fun v =>
    Nat.card (𝓞 K ⧸ v.asIdeal ^ m.finite v)ˣ
  have hc : ∀ v, 0 < c v := fun v => by
    have := hfin v
    exact Nat.card_pos
  refine ⟨2 * ∏ v ∈ m.finite.support, c v, Nat.mul_pos two_pos (Finset.prod_pos fun v _ => hc v),
    fun u => ⟨fun v hv => ?_, ?_⟩⟩
  · obtain ⟨k, hk⟩ : c v ∣ 2 * ∏ v ∈ m.finite.support, c v :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finsupp.mem_support_iff.mpr hv.ne')) _
    have h1 : Units.map (Ideal.Quotient.mk (v.asIdeal ^ m.finite v)).toMonoidHom (u ^ c v) = 1 :=
      by rw [map_pow]; exact pow_card_eq_one'
    have h2 : ((u : 𝓞 K) ^ (2 * ∏ v ∈ m.finite.support, c v) - 1) ∈ v.asIdeal ^ m.finite v := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero, hk, pow_mul]
      have := congrArg (fun x : (𝓞 K ⧸ v.asIdeal ^ m.finite v)ˣ =>
        ((x ^ k : (𝓞 K ⧸ v.asIdeal ^ m.finite v)ˣ) : 𝓞 K ⧸ v.asIdeal ^ m.finite v)) h1
      simpa using this
    have := (v.intValuation_le_pow_iff_mem _ _).mpr h2
    rw [← v.valuation_of_algebraMap (K := K)] at this
    simpa using this
  · intro w hw _
    rw [Units.val_pow_eq_pow_val, map_pow]
    refine Even.pow_pos (even_two_mul _) ?_
    simp

open scoped Classical in
/-- The lattice `ℓ(U_{m,1})` whose covolume is `reg(m)`. -/
noncomputable abbrev unitsCongrOneLattice {K : Type*} [Field K] [NumberField K]
    (m : Modulus K) : Submodule ℤ (dirichletUnitTheorem.logSpace K) :=
  (Subgroup.toAddSubgroup (m.unitsCongrOne.comap
    (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)))).toIntSubmodule.map
      (logEmbedding K).toIntLinearMap

open scoped Classical in
/-- `ℓ(U_{m,1}) ⊆ ℓ(U)`. -/
theorem unitsCongrOneLattice_le {K : Type*} [Field K] [NumberField K] (m : Modulus K) :
    unitsCongrOneLattice m ≤ unitLattice K :=
  Submodule.map_mono le_top

open scoped Classical in
/-- `ℓ(U_{m,1})` is discrete, as a subgroup of the discrete `ℓ(U)`. -/
instance instDiscreteTopologyUnitsCongrOneLattice {K : Type*} [Field K] [NumberField K]
    (m : Modulus K) : DiscreteTopology (unitsCongrOneLattice m) :=
  DiscreteTopology.of_continuous_injective
    (f := Submodule.inclusion (unitsCongrOneLattice_le m))
    (continuous_induced_rng.mpr continuous_subtype_val) (Submodule.inclusion_injective _)

open scoped Classical in
/-- `ℓ(U_{m,1})` is a full lattice: it contains `N • ℓ(U)` (`exists_pow_mem_unitsCongrOne`). -/
instance instIsZLatticeUnitsCongrOneLattice {K : Type*} [Field K] [NumberField K]
    (m : Modulus K) : IsZLattice ℝ (unitsCongrOneLattice m) where
  span_top := by
    obtain ⟨N, hN, hu⟩ := exists_pow_mem_unitsCongrOne m
    refine eq_top_iff.mpr ((dirichletUnitTheorem.unitLattice_span_eq_top K).symm.le.trans
      (Submodule.span_le.mpr ?_))
    rintro _ ⟨x, -, rfl⟩
    have hx : (N : ℝ) • (logEmbedding K x) ∈ unitsCongrOneLattice m := by
      refine ⟨N • x, ?_, ?_⟩
      · change Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) (Additive.toMul (N • x)) ∈
          m.unitsCongrOne
        rw [toMul_nsmul, map_pow]
        exact hu _
      · change logEmbedding K (N • x) = _
        rw [map_nsmul, Nat.cast_smul_eq_nsmul]
    have := Submodule.smul_mem
      (Submodule.span ℝ (unitsCongrOneLattice m : Set (dirichletUnitTheorem.logSpace K)))
      (N : ℝ)⁻¹ (Submodule.subset_span hx)
    rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hN.ne'), one_smul] at this

/-- `h_K = 1` when `𝓞 K` is a principal ideal domain; in particular `h_ℚ = 1`.
Catalogue: nt-def-class-number. -/
theorem classNumber_test :
    (∀ (K : Type) [Field K] [NumberField K], IsPrincipalIdealRing (𝓞 K) → classNumber K = 1) ∧
      classNumber ℚ = 1 :=
  ⟨fun _ _ _ h => classNumber_eq_one_iff.mpr h, Rat.classNumber_eq⟩

/-- `U_ℚ = ℤ^× = {±1}`.
Catalogue: nt-not-unit-group-of-a-number-field. -/
theorem units_rat (u : (𝓞 ℚ)ˣ) : ((u : 𝓞 ℚ) : ℚ) = 1 ∨ ((u : 𝓞 ℚ) : ℚ) = -1 :=
  Rat.RingOfIntegers.isUnit_iff.mp u.isUnit

/-- `Reg(ℚ) = 1` (unit rank `0`, the empty determinant), and the regulator of every family of
`0` units of `ℚ` is `1`.
Catalogue: nt-def-regulator-of-a-number-field. -/
theorem regulator_test :
    regulator ℚ = 1 ∧ ∀ u : Fin (rank ℚ) → (𝓞 ℚ)ˣ, regOfFamily u = 1 := by
  have : IsEmpty (Fin (rank ℚ)) := by rw [rank_rat]; infer_instance
  have h : regulator ℚ = 1 := by
    have hdet : ∀ {n : Type} {_ : Fintype n} {_ : DecidableEq n}, IsEmpty n →
        ∀ A : Matrix n n ℝ, A.det = 1 := fun _ _ => Matrix.det_isEmpty
    rw [regulator_eq_det', hdet ⟨fun w => w.2 (Subsingleton.elim _ _)⟩, abs_one]
  refine ⟨h, fun u => ?_⟩
  rw [Subsingleton.elim u (fundSystem ℚ), ← regulator_eq_regOfFamily_fundSystem, h]

/-- Agreement: Mathlib's `fundSystem K` is a fundamental system of units.
Catalogue: nt-def-fundamental-system-of-units. -/
theorem isFundamentalSystem_fundSystem (K : Type*) [Field K] [NumberField K] :
    IsFundamentalSystem (fundSystem K) :=
  fun x => exist_unique_eq_mul_prod K x

/-- Degenerate case `t = 0`: for `ℚ` the empty family is a fundamental system, so every unit
(`−1` included) is a root of unity.
Catalogue: nt-def-fundamental-system-of-units. -/
theorem isFundamentalSystem_rat (u : Fin (rank ℚ) → (𝓞 ℚ)ˣ) : IsFundamentalSystem u := by
  have : IsEmpty (Fin (rank ℚ)) := by rw [rank_rat]; infer_instance
  intro x
  obtain ⟨⟨ζ, m⟩, hx, -⟩ := exist_unique_eq_mul_prod ℚ x
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hx
  refine ⟨(ζ, m), by simp [hx], fun ⟨ζ', m'⟩ h => ?_⟩
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h
  exact Prod.ext (Subtype.ext (h.symm.trans hx)) (Subsingleton.elim _ _)

/-- Non-instance: when the unit rank is positive, the family of `1`s is not fundamental.
Catalogue: nt-def-fundamental-system-of-units. -/
theorem not_isFundamentalSystem_one (K : Type*) [Field K] [NumberField K] (hK : 0 < rank K) :
    ¬IsFundamentalSystem (fun _ => (1 : (𝓞 K)ˣ)) := by
  intro h
  let i₀ : Fin (rank K) := ⟨0, hK⟩
  obtain ⟨⟨ζ, m⟩, hx, -⟩ := h (fundSystem K i₀)
  simp only [one_zpow, Finset.prod_const_one, mul_one] at hx
  obtain ⟨_, -, huniq⟩ := exist_unique_eq_mul_prod K (fundSystem K i₀)
  have h1 := huniq (ζ, 0) (by simp [hx])
  have h2 := huniq (1, Pi.single i₀ 1) (by
    dsimp only
    rw [Fintype.prod_eq_single i₀ fun j hj => by simp [hj]]
    simp)
  have := congrArg (fun p => p.2 i₀) (h1.trans h2.symm)
  simp at this

/-- Test (real quadratic fields): when the unit rank is `1` and the only roots of unity are
`±1`, the unit of a fundamental system generates `U_K` modulo `±1`, i.e. is a fundamental unit.
Catalogue: nt-def-fundamental-system-of-units. -/
theorem isFundamentalUnit_of_isFundamentalSystem (K : Type*) [Field K] [NumberField K]
    (h1 : rank K = 1) (htors : ∀ ζ ∈ torsion K, ζ = 1 ∨ ζ = -1)
    {u : Fin (rank K) → (𝓞 K)ˣ} (hu : IsFundamentalSystem u) :
    IsFundamentalUnit (u ⟨0, by omega⟩) := by
  intro x
  obtain ⟨⟨ζ, m⟩, hx, -⟩ := hu x
  rw [Fintype.prod_eq_single ⟨0, by omega⟩ fun j hj =>
    absurd (Fin.ext (by have := j.2; simp only; omega)) hj] at hx
  refine ⟨m ⟨0, by omega⟩, ?_⟩
  rcases htors ζ ζ.2 with h | h
  · left; rw [hx, h, one_mul]
  · right; rw [hx, h, neg_one_mul]

/-- Characterisation: `unitOfSpanEq hβ h · β = α`, so `α` and `β` differ by this unit.
Catalogue: nt-con-strategy-for-finding-a-system-of-fundamental-units-by-compar. -/
theorem unitOfSpanEq_mul {K : Type*} [Field K] {α β : 𝓞 K} (hβ : β ≠ 0)
    (h : Ideal.span {α} = Ideal.span {β}) :
    (RingOfIntegers.unitOfSpanEq hβ h : 𝓞 K) * β = α := by
  ext
  change ((RingOfIntegers.unitOfSpanEq hβ h : 𝓞 K) : K) * β = α
  rw [RingOfIntegers.coe_unitOfSpanEq,
    div_mul_cancel₀ _ (RingOfIntegers.coe_ne_zero_iff.mpr hβ)]

/-- The strategy's situation: if `Nm(α) = Nm(β) = m ≠ 0`, the unit `α/β` has norm `1`.
Catalogue: nt-con-strategy-for-finding-a-system-of-fundamental-units-by-compar. -/
theorem norm_unitOfSpanEq {K : Type*} [Field K] [NumberField K] {α β : 𝓞 K} (hβ : β ≠ 0)
    (h : Ideal.span {α} = Ideal.span {β}) {m : ℤ} (hm : m ≠ 0)
    (hα : Algebra.norm ℤ α = m) (hβm : Algebra.norm ℤ β = m) :
    Algebra.norm ℤ (RingOfIntegers.unitOfSpanEq hβ h : 𝓞 K) = 1 := by
  have := congrArg (Algebra.norm ℤ) (unitOfSpanEq_mul hβ h)
  rw [map_mul, hα, hβm] at this
  exact (mul_eq_right₀ hm).mp this

/-- In `ℚ`, `(2) = (−2)` and the unit relating them is `2/(−2) = −1`.
Catalogue: nt-con-strategy-for-finding-a-system-of-fundamental-units-by-compar. -/
theorem unitOfSpanEq_rat :
    ((RingOfIntegers.unitOfSpanEq (α := (2 : 𝓞 ℚ)) (β := -2) (neg_ne_zero.mpr two_ne_zero)
      (Ideal.span_singleton_neg 2).symm : 𝓞 ℚ) : ℚ) = -1 := by
  rw [RingOfIntegers.coe_unitOfSpanEq]
  norm_num

/-- For the code of `ℚ`, at every precision `k`, the output consisting of an empty list, the
value `1` and a second empty list is correct: `ratCode.IsClassGroupUnitsOutput ℚ k [] 1 []`.
Catalogue: nt-con-algorithm-computing-the-class-group-regulator-and-fundamenta. -/
theorem isClassGroupUnitsOutput_rat (k : ℕ) : ratCode.IsClassGroupUnitsOutput ℚ k [] 1 [] := by
  have : IsEmpty (Fin (rank ℚ)) := by rw [rank_rat]; infer_instance
  have := subsingleton_classGroup_rat
  refine ⟨Module.Basis.singleton (Fin 1) ℚ, fun (i j l : Fin 1) => ?_, ⟨?_⟩, ?_, fundSystem ℚ,
    isFundamentalSystem_rat _, ?_⟩
  · change (Module.Basis.singleton (Fin 1) ℚ).repr
      (Module.Basis.singleton (Fin 1) ℚ i * Module.Basis.singleton (Fin 1) ℚ j) l = 1
    rw [Module.Basis.singleton_apply, Module.Basis.singleton_apply, mul_one,
      Module.Basis.singleton_repr]
  · exact { toFun := fun _ => 0, invFun := fun _ => 0
            left_inv := fun _ => Subsingleton.elim _ _
            right_inv := fun f => funext fun i => Fin.elim0 i
            map_add' := fun _ _ => (add_zero 0).symm }
  · rw [regulator_test.1]
    simp
  · simpa using rank_rat

/-- Non-instance: for `ℚ` no output claiming the class group `ℤ/2ℤ` is correct.
Catalogue: nt-con-algorithm-computing-the-class-group-regulator-and-fundamenta. -/
theorem not_isClassGroupUnitsOutput_rat_two (k : ℕ) (R : ℚ) (us : List (Fin ratCode.n → ℚ)) :
    ¬ratCode.IsClassGroupUnitsOutput ℚ k [2] R us := by
  rintro ⟨b, -, ⟨e⟩, -⟩
  have := subsingleton_classGroup_rat
  have h01 := e.symm.injective (Subsingleton.elim (e.symm fun _ => 0) (e.symm fun _ => 1))
  have h := congrFun h01 ⟨0, by simp⟩
  change (0 : ZMod 2) = 1 at h
  exact absurd h (by decide)

open scoped Classical in
/-- At the trivial modulus, `K_{1,1} = K^×`, so `reg(1) = Reg(K)`.
Catalogue: nt-def-regulator-of-a-number-field. -/
theorem modulusRegulator_one (K : Type*) [Field K] [NumberField K] :
    (1 : Modulus K).regulator = regulator K := by
  have : (1 : Modulus K).unitsCongrOne = ⊤ :=
    eq_top_iff.mpr fun _ _ => ⟨fun _ hv => absurd hv (lt_irrefl 0),
      fun _ _ hw => absurd hw (Finset.notMem_empty _)⟩
  rw [Modulus.regulator, this, Subgroup.comap_top]
  simp [regulator, unitLattice]

open scoped Classical in
/-- Agreement with `ZLattice.covolume`: at the trivial modulus, `reg(1)` is the covolume of the
whole unit lattice `ℓ(U)`.
Catalogue: nt-def-regulator-of-a-number-field. -/
theorem modulusRegulator_one_eq_covolume (K : Type*) [Field K] [NumberField K] :
    (1 : Modulus K).regulator = ZLattice.covolume (unitLattice K) :=
  modulusRegulator_one K

open scoped Classical in
/-- `reg(m) > 0` for every modulus `m`.
Catalogue: nt-def-regulator-of-a-number-field. -/
theorem modulusRegulator_pos {K : Type*} [Field K] [NumberField K] (m : Modulus K) :
    0 < m.regulator := by
  change 0 < ZLattice.covolume (unitsCongrOneLattice m)
  exact ZLattice.covolume_pos _ _

open scoped Classical in
/-- `reg(m) = [ℓ(U) : ℓ(U_{m,1})] · Reg(K)`.
Catalogue: nt-def-regulator-of-a-number-field. -/
theorem modulusRegulator_div_regulator {K : Type*} [Field K] [NumberField K] (m : Modulus K) :
    m.regulator / regulator K =
      (unitsCongrOneLattice m).toAddSubgroup.relIndex (unitLattice K).toAddSubgroup := by
  change ZLattice.covolume (unitsCongrOneLattice m) / ZLattice.covolume (unitLattice K) = _
  exact ZLattice.covolume_div_covolume_eq_relIndex _ _ (unitsCongrOneLattice_le m)

open scoped Classical in
/-- Over `ℚ` (unit rank `0`) `reg(m) = 1` for every modulus `m`, e.g. `m = 5·∞`.
Catalogue: nt-def-regulator-of-a-number-field. -/
theorem modulusRegulator_rat (m : Modulus ℚ) : m.regulator = 1 := by
  have : Subsingleton (dirichletUnitTheorem.logSpace ℚ) :=
    ⟨fun x y => funext fun w => absurd (Subsingleton.elim _ _) w.2⟩
  change ZLattice.covolume (unitsCongrOneLattice m) = 1
  rw [Subsingleton.elim (unitsCongrOneLattice m) (unitLattice ℚ)]
  exact regulator_test.1

end ClassGroupUnitsSanity
