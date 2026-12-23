/-
Coordinate functionals of the restricted quantum group through the triangular decomposition.
-/
import Canon.Lemmas.QuantumGroup.SmallFrobenius.PBWVector
import Canon.Lemmas.QuantumGroup.IntegralFree.Free
import Canon.Lemmas.RootSystem.CartanDet
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Coordinate functionals

For exponents `c`, `c'` of a longest word and a natural weight `m`, the functional `coordFunctional`
of the generic quantum group reads `x h y` as the `c`-th PBW coordinate of `x ∈ U⁻`, times the
value of `h ∈ U⁰` at `K_i ↦ q_i ^ m_i`, times the `c'`-th coordinate of `y ∈ U⁺`.  It takes the
integral form into `ℤ[q, q⁻¹]`, hence gives a functional of the restricted quantum group
(`RestrictedUq.exists_coordFunctional`).
-/

noncomputable section

namespace QuantumGroup

open TensorProduct

section BaseChange

variable {A : Type*} [CommRing A] {K : Type*} [Field K] [Algebra A K] {U : Type*} [Ring U]
  [Algebra A U] [Algebra K U] [IsScalarTower A K U]

/-- A functional over `K` that is integral on a form gives a functional of every base change of
the form. -/
theorem exists_baseChange_functional (hinj : Function.Injective (algebraMap A K))
    (S : Subalgebra A U) (ψ : U →ₗ[K] K) (h : ∀ x ∈ S, ψ x ∈ (algebraMap A K).range)
    (k : Type*) [CommRing k] [Algebra A k] :
    ∃ Ψ : k ⊗[A] S →ₗ[k] k,
      ∀ (x : S) (a : A), algebraMap A K a = ψ x → Ψ ((1 : k) ⊗ₜ x) = algebraMap A k a := by
  choose g hg using fun x : S => h x x.2
  let gₗ : S →ₗ[A] A :=
    { toFun := g
      map_add' := fun x y => hinj (by rw [map_add, hg, hg, hg, Subalgebra.coe_add, map_add])
      map_smul' := fun a x => hinj (by
        rw [RingHom.id_apply, smul_eq_mul, map_mul, hg, hg, Subalgebra.coe_smul,
          ← IsScalarTower.algebraMap_smul K a (x : U), map_smul, smul_eq_mul]) }
  refine ⟨LinearMap.liftBaseChange k (Algebra.linearMap A k ∘ₗ gₗ), fun x a ha => ?_⟩
  rw [LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply, Algebra.linearMap_apply]
  exact congrArg _ (hinj ((hg x).trans ha.symm))

/-- A functional over `K` is integral on a product of three submodules over `A`, the middle one
a span, when it is integral on the products of their members. -/
theorem map_mem_range_of_mem_mul_span_mul (ψ : U →ₗ[K] K) {M P : Submodule A U} {S : Set U}
    (h : ∀ x ∈ M, ∀ y ∈ S, ∀ z ∈ P, ψ (x * y * z) ∈ (algebraMap A K).range) :
    ∀ z ∈ M * Submodule.span A S * P, ψ z ∈ (algebraMap A K).range := by
  intro z hz
  refine Submodule.mul_induction_on hz (fun uh huh y hy => ?_) fun a b ha hb => by
    rw [map_add]; exact add_mem ha hb
  refine Submodule.mul_induction_on huh (fun u hu s hs => ?_) fun a b ha hb => by
    rw [add_mul, map_add]; exact add_mem ha hb
  induction hs using Submodule.span_induction with
  | zero => rw [mul_zero, zero_mul, map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add, add_mul, map_add]; exact add_mem ha hb
  | smul a s _ ha =>
    rw [mul_smul_comm, smul_mul_assoc, ← IsScalarTower.algebraMap_smul K a, map_smul, smul_eq_mul]
    exact mul_mem ⟨a, rfl⟩ ha
  | mem s hs => exact h u hu s hs y hy

end BaseChange

namespace Uq

open LusztigAlgebraB AddMonoidAlgebra

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The map `θ_i ↦ E_i` from `f` to the generic quantum group. -/
def posFormMap (hC : C.IsFiniteType) :
    LusztigAlgebraB C →ₐ[(RatFunc ℚ)] Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
        :=
  liftOfSerre hC (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) (lift_E_eq_zero_iff
      (RatFunc ℚ) (genericParameter ℚ) _)

/-- The map `θ_i ↦ F_i` from `f` to the generic quantum group. -/
def negFormMap (hC : C.IsFiniteType) :
    LusztigAlgebraB C →ₐ[(RatFunc ℚ)] Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
        :=
  liftOfSerre hC (F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) (lift_F_eq_zero_iff
      (RatFunc ℚ) (genericParameter ℚ) _)

variable (hC : C.IsFiniteType)

/-- `posFormMap` factors through the quantum group at `q⁻¹`. -/
theorem posFormMap_eq : posFormMap hC = (invParameterHom (RatFunc ℚ) (genericParameter ℚ) _).comp
    (toUq hC) := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨a, rfl⟩ := LusztigAlgebraB.mk_surjective (C := C) x
  rw [posFormMap, liftOfSerre_mk, AlgHom.comp_apply, toUq_mk, ← AlgHom.comp_apply]
  congr 1
  apply FreeAlgebra.hom_ext
  funext i
  simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]
  exact (invParameterHom_E ..).symm

/-- `negFormMap` factors through the quantum group at `q⁻¹`. -/
theorem negFormMap_eq : negFormMap hC = (invParameterSwap (RatFunc ℚ) (genericParameter ℚ) _).comp
    (toUq hC) := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨a, rfl⟩ := LusztigAlgebraB.mk_surjective (C := C) x
  rw [negFormMap, liftOfSerre_mk, AlgHom.comp_apply, toUq_mk, ← AlgHom.comp_apply]
  congr 1
  apply FreeAlgebra.hom_ext
  funext i
  simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]
  exact (invParameterSwap_E ..).symm

variable {w : List I} (hw : C.IsLongestWord w)

/-- The `c`-th PBW coordinate on `f`: `x ↦ (x, p_c) / (p_c, p_c)`. -/
def pbwCoord (c : Fin w.length → ℕ) : LusztigAlgebraB C →ₗ[(RatFunc ℚ)] (RatFunc ℚ) :=
  pbwInvNorm C w c • (LusztigAlgebraB.form C).flip (pbwMonomial hC hw c)

/-- The coordinates of the PBW monomials. -/
theorem pbwCoord_pbwMonomial (c c' : Fin w.length → ℕ) :
    pbwCoord hC hw c (pbwMonomial hC hw c') = if c' = c then 1 else 0 := by
  rw [pbwCoord, LinearMap.smul_apply, LinearMap.flip_apply, form_pbwMonomial]
  split_ifs with h
  · subst h
    rw [smul_eq_mul, mul_inv_cancel₀ (pbwInvNorm_ne_zero c')]
  · rw [smul_zero]

/-- The coordinates of an element of the integral form are Laurent polynomials. -/
theorem pbwCoord_mem_range {x : LusztigAlgebraB C} (hx : x ∈ integralForm C)
    (c : Fin w.length → ℕ) :
    pbwCoord hC hw c x ∈ (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)).range := by
  have h := form_div_form_mem_laurentSubalgebra hC hw.1 hx (pbwMonomial_mem hC hw c)
  rw [form_pbwMonomial, if_pos rfl, div_inv_eq_mul] at h
  refine ⟨⟨_, h⟩, ?_⟩
  rw [pbwCoord, LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul]
  exact mul_comm _ _

omit [Fintype I] [DecidableEq I] in
/-- The subalgebra generated by the `K_μ` is the image of the group algebra. -/
theorem range_cartanHom :
    (cartanHom (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)).range =
      Algebra.adjoin (RatFunc ℚ) (Set.range (K (RatFunc ℚ) (genericParameter ℚ)
          (RootDatum.rootLattice C))) := by
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · rintro _ ⟨x, rfl⟩
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | single μ a =>
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, cartanHom_single]
      exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self μ)) _
  · rintro _ ⟨μ, rfl⟩
    exact (AlgHom.mem_range _).mpr ⟨single μ 1, by simp⟩

/-- The exponent `∑ i, d_i m_i μ_i` by which `K_μ` acts at the natural weight `m`. -/
def latticeExponent (C : CartanDatum I) (m : I → ℕ) : (I →₀ ℤ) →+ ℤ :=
  ∑ i, ((C.d i : ℤ) * m i) • Finsupp.applyAddHom i

omit [DecidableEq I] in
/-- The value of the exponent. -/
theorem latticeExponent_apply (m : I → ℕ) (μ : I →₀ ℤ) :
    latticeExponent C m μ = ∑ i, (C.d i : ℤ) * m i * μ i := by
  simp [latticeExponent]

/-- The character `μ ↦ q ^ (∑ i, d_i m_i μ_i)` of the group algebra of the root lattice. -/
def latticeCharacter (C : CartanDatum I) (m : I → ℕ) : AddMonoidAlgebra (RatFunc ℚ) (I →₀ ℤ)
    →ₐ[(RatFunc ℚ)] (RatFunc ℚ) :=
  AddMonoidAlgebra.lift (RatFunc ℚ) (RatFunc ℚ) (I →₀ ℤ)
    { toFun := fun μ => (((genericParameter ℚ) ^ latticeExponent C m μ.toAdd : (RatFunc ℚ)ˣ) :
        (RatFunc ℚ))
      map_one' := by rw [toAdd_one, map_zero, zpow_zero, Units.val_one]
      map_mul' := fun μ ν => by rw [toAdd_mul, map_add, zpow_add, Units.val_mul] }

omit [DecidableEq I] in
/-- The value of the character on a one-term element. -/
theorem latticeCharacter_single (m : I → ℕ) (μ : I →₀ ℤ) :
    latticeCharacter C m (single μ 1) = (((genericParameter ℚ) ^ latticeExponent C m μ : (RatFunc
        ℚ)ˣ) :
        (RatFunc ℚ)) := by
  rw [latticeCharacter, lift_single, one_smul]
  rfl

omit [DecidableEq I] in
/-- The members of the Cartan family have Laurent polynomial values. -/
theorem latticeCharacter_cartanFamily_mem_range (m : I → ℕ)
    (p : ((I →₀ ℤ) ⧸ (KBinomial.rootHom (RootDatum.rootLattice C).root).range) × (I → Bool) ×
      (I → ℕ)) :
    latticeCharacter C m (KBinomial.cartanFamily (RootDatum.rootLattice C).root (fun i =>
        (genericParameter ℚ) ^ C.d i) p) ∈
      (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)).range := by
  have hz : ∀ μ, latticeCharacter C m (single μ 1) ∈ (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc
      ℚ)).range := by
    intro μ
    rw [latticeCharacter_single]
    exact zpow_mem_range_algebraMap (val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ)
      (val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ) _
  have hroot : ∀ (i : I) (s : ℤ), latticeCharacter C m (single (s • (RootDatum.rootLattice C).root
      i) 1) =
      (((genericParameter ℚ) ^ C.d i : (RatFunc ℚ)ˣ) : (RatFunc ℚ)) ^ (s * m i) := by
    intro i s
    rw [latticeCharacter_single, latticeExponent_apply, LatticeDatum.rootLattice_root,
      Finset.sum_eq_single i (fun j _ hj => by simp [Finsupp.single_eq_of_ne hj])
        (fun h => absurd (Finset.mem_univ i) h), Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, ← val_zpow_d_mul]
    congr 2
    ring
  rw [KBinomial.cartanFamily, map_mul, KBinomial.cartanMonomial, map_prod]
  refine Subring.mul_mem _ (hz _) (Subring.prod_mem _ fun i _ => ?_)
  rw [map_mul]
  refine Subring.mul_mem _ ?_ ?_
  · split_ifs
    · exact hz _
    · rw [map_one]; exact one_mem _
  · have h1 := hroot i 1
    have h2 := hroot i (-1)
    rw [one_smul, one_mul] at h1
    rw [neg_smul, one_smul, neg_one_mul] at h2
    rw [map_kBinom, h1, h2, KBinomial.kBinom_zpow_natCast (fun n hn => by
      rw [← pow_mul]
      exact genericParameter_pow_ne_one _ (Nat.mul_ne_zero (C.d_pos i).ne' hn))]
    refine ⟨qBinomial (RestrictedUq.parameterUnit ^ C.d i) (m i) (p.2.2 i), ?_⟩
    rw [map_qBinomial, map_pow, RestrictedUq.parameterUnit, map_unitOfMem]

variable (m : I → ℕ)

/-- The value at the weight `m` of an element of the subalgebra generated by the `K_μ`. -/
def torusValue :
    Algebra.adjoin (RatFunc ℚ) (Set.range (K (RatFunc ℚ) (genericParameter ℚ)
        (RootDatum.rootLattice C))) →ₗ[(RatFunc ℚ)] (RatFunc ℚ) :=
  (latticeCharacter C m).toLinearMap ∘ₗ
    ((AlgEquiv.ofInjective _ (cartanHom_injective (RatFunc ℚ) (genericParameter ℚ)
        (RootDatum.rootLattice C))).trans
      (Subalgebra.equivOfEq _ _ range_cartanHom)).symm.toLinearMap

/-- The `c`-th coordinate of an element of the subalgebra generated by the `E_i`. -/
def posPBWCoord (c : Fin w.length → ℕ) :
    Algebra.adjoin (RatFunc ℚ) (Set.range (E (RatFunc ℚ) (genericParameter ℚ)
        (RootDatum.rootLattice C))) →ₗ[(RatFunc ℚ)] (RatFunc ℚ) :=
  pbwCoord hC hw c ∘ₗ ((AlgEquiv.ofInjective (posFormMap hC) (liftOfSerre_injective hC _ _)).trans
      (Subalgebra.equivOfEq _ _ (range_liftOfSerre hC _ _))).symm.toLinearMap

/-- The `c`-th coordinate of an element of the subalgebra generated by the `F_i`. -/
def negPBWCoord (c : Fin w.length → ℕ) :
    Algebra.adjoin (RatFunc ℚ) (Set.range (F (RatFunc ℚ) (genericParameter ℚ)
        (RootDatum.rootLattice C))) →ₗ[(RatFunc ℚ)] (RatFunc ℚ) :=
  pbwCoord hC hw c ∘ₗ ((AlgEquiv.ofInjective (negFormMap hC) (liftOfSerre_injective hC _ _)).trans
      (Subalgebra.equivOfEq _ _ (range_liftOfSerre hC _ _))).symm.toLinearMap

/-- The functional `x h y ↦ (coordinate c of x) · (value at m of h) · (coordinate c' of y)`. -/
def coordFunctional (c c' : Fin w.length → ℕ) :
    Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →ₗ[(RatFunc ℚ)] (RatFunc ℚ) :=
  LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ) ∘ₗ
    TensorProduct.map (LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ) ∘ₗ
      TensorProduct.map (negPBWCoord hC hw c) (torusValue m)) (posPBWCoord hC hw c') ∘ₗ
    (exists_triangular_equiv (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice
        C)).choose.symm.toLinearMap

/-- The value of the functional on a product from the three parts. -/
theorem coordFunctional_mul {c c' : Fin w.length → ℕ} (x : LusztigAlgebraB C)
    (h : AddMonoidAlgebra (RatFunc ℚ) (I →₀ ℤ)) (y : LusztigAlgebraB C) :
    coordFunctional hC hw m c c' (negFormMap hC x * cartanHom (RatFunc ℚ) (genericParameter ℚ) _ h
        * posFormMap hC y) =
      pbwCoord hC hw c x * latticeCharacter C m h * pbwCoord hC hw c' y := by
  set eN := (AlgEquiv.ofInjective (negFormMap hC) (liftOfSerre_injective hC _ _)).trans
    (Subalgebra.equivOfEq _ _ (range_liftOfSerre hC _ _)) with heN
  set eP := (AlgEquiv.ofInjective (posFormMap hC) (liftOfSerre_injective hC _ _)).trans
    (Subalgebra.equivOfEq _ _ (range_liftOfSerre hC _ _)) with heP
  set eT := (AlgEquiv.ofInjective _ (cartanHom_injective (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice C))).trans
    (Subalgebra.equivOfEq _ _ range_cartanHom) with heT
  have hφ := (exists_triangular_equiv (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice
      C)).choose_spec
    (eN x) (eT h) (eP y)
  have hcoe : negFormMap hC x * cartanHom (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice
      C) h * posFormMap hC y =
      Subtype.val (eN x) * Subtype.val (eT h) * Subtype.val (eP y) := rfl
  rw [coordFunctional, hcoe, ← hφ]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    TensorProduct.map_tmul, LinearMap.mul'_apply]
  simp only [negPBWCoord, posPBWCoord, torusValue, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgHom.toLinearMap_apply, ← heN, ← heP, ← heT, AlgEquiv.symm_apply_apply]

/-- The functional takes the integral form into the Laurent polynomials. -/
theorem coordFunctional_mem_range (c c' : Fin w.length → ℕ) :
    ∀ z ∈ lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      coordFunctional hC hw m c c' z ∈ (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)).range := by
  have : IsScalarTower (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice C)) :=
    isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) _
  have hq := genericParameter_pow_ne_one
  have hqA := val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ
  have hqA' := val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ
  intro z hz
  rw [← Subalgebra.mem_toSubmodule, lusztigForm,
    toSubmodule_lusztigFormOver (genericParameter ℚ) _ (laurentSubalgebra ℤ ℚ) hq hqA hqA',
    ← span_cartanFamily (genericParameter ℚ) _ hq hqA hqA'] at hz
  refine map_mem_range_of_mem_mul_span_mul (coordFunctional hC hw m c c') ?_ z hz
  intro u hu h hh y hy
  rw [Subalgebra.mem_toSubmodule] at hu hy
  replace hy : y ∈ (integralForm C).map
      ((posFormMap hC).restrictScalars (laurentSubalgebra ℤ ℚ)) := by
    rw [posFormMap, map_integralForm_liftOfSerre]
    exact hy
  replace hu : u ∈ (integralForm C).map
      ((negFormMap hC).restrictScalars (laurentSubalgebra ℤ ℚ)) := by
    rw [negFormMap, map_integralForm_liftOfSerre]
    exact hu
  obtain ⟨y, hy, rfl⟩ := hy
  obtain ⟨u, hu, rfl⟩ := hu
  obtain ⟨p, rfl⟩ := hh
  rw [cartanFamily]
  exact (coordFunctional_mul hC hw m u _ y).symm ▸
    mul_mem (mul_mem (pbwCoord_mem_range hC hw hu c) (latticeCharacter_cartanFamily_mem_range m p))
      (pbwCoord_mem_range hC hw hy c')

end Uq

namespace RestrictedUq

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hC : C.IsFiniteType)
  {w : List I} (hw : C.IsLongestWord w) (k : Type*) [CommRing k] (ζ : kˣ)

/-- **The coordinate functionals of the restricted quantum group.** -/
theorem exists_coordFunctional (m : I → ℕ) (c c' : Fin w.length → ℕ) :
    ∃ Ψ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₗ[k] k,
      ∀ (x : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) (a : laurentSubalgebra ℤ ℚ),
        algebraMap _ (RatFunc ℚ) a = Uq.coordFunctional hC hw m c c' x →
          Ψ (ofLusztigForm _ k ζ x) = specializationHom k ζ a := by
  let := specializationAlgebra k ζ
  have : IsScalarTower (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)
      (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) :=
    Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) _
  exact exists_baseChange_functional (fun _ _ h => Subtype.ext h) _ _
    (Uq.coordFunctional_mem_range hC hw m c c') k

end RestrictedUq

end QuantumGroup

end
