import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Conjugation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.PairTerms
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.EvenCartanConjugation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.EvenFamily

/-!
# Twisted weight elements under `K`, the antipode and its inverse

In the conjugations by the factors of a clasp weight elements of `U_√ℏ` get multiplied by `K` of
weights on both sides and carried through the antipode or its inverse. The Cartan part of the
R-matrix acts on them as on those of `U_ℏ`, and the lattices of the even monomials are stable
under these moves up to even `K` and powers of `v`.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Sections 5.12 and 7.11.

## Main definitions

* `Canon.FormalQuantumGroup.rootAntipodeInv`: the inverse of the antipode of `U_√ℏ`.
* `Canon.FormalQuantumGroup.IsTwistStable`: sets of weight elements stable under the moves.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.cartanUnit_inv_conj`: conjugation by `D⁻¹`.
* `Canon.FormalQuantumGroup.IsTwistStable.K_mul_map_mem`, `K_mul_antipode_map_mem`,
  `antipode_map_K_mul_mem`: shifts of plain elements moved to twisted ones.
-/

open scoped LaurentPolynomial TensorProduct
open LaurentPolynomial (T)
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  {γ δ μ : I →₀ ℤ} {x y z : RootPower D.a d 1}

omit [Fintype I] [DecidableEq I] in
/-- The halves of a weight element have its weight. -/
theorem IsRootWeight.exists_halves (hx : IsRootWeight D d γ x) :
    ∃ a b : FormalQuantumGroup D.a d, IsRootWeight D d γ (rootLeg D.a d 0 a) ∧
      IsRootWeight D d γ (rootLeg D.a d 0 b) ∧
      x = rootLeg D.a d 0 a + (X : PowerSeries ℂ) • rootLeg D.a d 0 b := by
  have huniq : ∀ a b a' b' : FormalQuantumGroup D.a d,
      rootLeg D.a d 0 a + (X : PowerSeries ℂ) • rootLeg D.a d 0 b =
        rootLeg D.a d 0 a' + (X : PowerSeries ℂ) • rootLeg D.a d 0 b' → a = a' ∧ b = b' :=
    fun a b a' b' e ↦ by
      have e1 := congrArg (evenValue D.a d) e
      have e2 := congrArg (oddValue D.a d) e
      simp only [map_add, evenValue_rootLeg, (values_X_smul _).1, oddValue_rootLeg, smul_zero,
        add_zero] at e1
      simp only [map_add, evenValue_rootLeg, (values_X_smul _).2, oddValue_rootLeg,
        zero_add] at e2
      exact ⟨e1, e2⟩
  refine ⟨evenValue D.a d x, oddValue D.a d x, ?_⟩
  set a := evenValue D.a d x
  set b := oddValue D.a d x
  have hab : x = rootLeg D.a d 0 a + (X : PowerSeries ℂ) • rootLeg D.a d 0 b :=
    (rootLeg_evenValue_add x).symm
  have key : ∀ i, H D.a d i * a - a * H D.a d i = (D.rootLattice.coroot i γ) • a ∧
      H D.a d i * b - b * H D.a d i = (D.rootLattice.coroot i γ) • b := fun i ↦ by
    refine huniq _ _ _ _ ?_
    have e := hx i
    rw [Int.cast_smul_eq_zsmul, hab] at e
    simp only [map_sub, map_mul, map_zsmul, smul_sub, ← smul_add,
      smul_comm (X : PowerSeries ℂ) (D.rootLattice.coroot i γ)]
    rw [← e, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    abel
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, hab⟩ <;>
    rw [Int.cast_smul_eq_zsmul, ← map_mul, ← map_mul, ← map_sub, ← map_zsmul]
  exacts [congrArg _ (key i).1, congrArg _ (key i).2]

/-- `D⁻¹` conjugates a pair of weight elements of `U_√ℏ` by `K` of each weight in the other leg. -/
theorem IsStandardData.cartanUnit_inv_conj (h : IsStandardData D d w)
    (hx : IsRootWeight D d γ x) (hy : IsRootWeight D d δ y) :
    (↑(cartanUnit D d)⁻¹ : RootPower D.a d 2) *
        (rootPlace D.a d (singleLeg (0 : Fin 2)) x * rootPlace D.a d (singleLeg 1) y) *
        (cartanUnit D d : RootPower D.a d 2) =
      rootPlace D.a d (singleLeg (0 : Fin 2)) (x * rootLeg D.a d 0 (K D.a d (-δ))) *
        rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (K D.a d (-γ)) * y) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hx.exists_halves
  obtain ⟨a', b', ha', hb', rfl⟩ := hy.exists_halves
  set u : RootPower D.a d 2 := (↑(cartanUnit D d)⁻¹ : RootPower D.a d 2)
  set v : RootPower D.a d 2 := (cartanUnit D d : RootPower D.a d 2)
  have key : ∀ {p q : FormalQuantumGroup D.a d}, IsRootWeight D d γ (rootLeg D.a d 0 p) →
      IsRootWeight D d δ (rootLeg D.a d 0 q) →
      u * (rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 p) *
          rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 q)) * v =
        rootPlace D.a d (singleLeg (0 : Fin 2))
            (rootLeg D.a d 0 p * rootLeg D.a d 0 (K D.a d (-δ))) *
          rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (K D.a d (-γ)) * rootLeg D.a d 0 q) :=
    fun hp hq ↦ by
      simp only [u, v]
      rw [← map_mul (rootLeg D.a d (0 : Fin 1)), ← map_mul (rootLeg D.a d (0 : Fin 1))]
      exact h.cartanUnit_inv_conj_pair hp hq
  simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
    key ha ha', key ha hb', key hb ha', key hb hb']

/-- Powers of `K` around an element of weight `δ` move to its right at the cost of a power of
`v`. -/
theorem IsRootWeight.K_mul_mul_K (hd : ∀ i, (d i : ℂ) = D.d i) (hy : IsRootWeight D d δ y)
    (α β : I →₀ ℤ) : rootLeg D.a d 0 (K D.a d α) * y * rootLeg D.a d 0 (K D.a d β) =
      parameterHom (T (D.form α δ)) • (y * rootLeg D.a d 0 (K D.a d (α + β))) := by
  rw [hy.K_mul hd, ← parameterHom_T, smul_mul_assoc, mul_assoc, ← map_mul, K_mul_K]

variable (h : IsStandardData D d w)

/-- The inverse of the antipode of `U_√ℏ`: the antipode conjugated by `K` of the sum of the
positive roots. -/
def rootAntipodeInv : RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1 :=
  LinearMap.mulRight (PowerSeries ℂ)
      (rootLeg D.a d 0 (K D.a d (-∑ r : Fin w.length, D.wordRoot w r))) ∘ₗ
    LinearMap.mulLeft (PowerSeries ℂ)
      (rootLeg D.a d 0 (K D.a d (∑ r : Fin w.length, D.wordRoot w r))) ∘ₗ rootAntipode h

/-- The inverse antipode is a right inverse of the antipode. -/
theorem rootAntipode_rootAntipodeInv (z : RootPower D.a d 1) :
    rootAntipode h (rootAntipodeInv h z) = z := by
  simp only [rootAntipodeInv, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, rootAntipode_mul, rootAntipode_K, rootAntipode_rootAntipode,
    mk_balancedSeries, neg_neg, neg_one_smul, one_smul]
  simp only [← mul_assoc, ← map_mul, K_mul_K, add_neg_cancel, K_zero_eq_one, map_one, one_mul]
  rw [mul_assoc, ← map_mul, K_mul_K, add_neg_cancel, K_zero_eq_one, map_one, mul_one]

/-- The inverse antipode is a left inverse of the antipode. -/
theorem rootAntipodeInv_rootAntipode (z : RootPower D.a d 1) :
    rootAntipodeInv h (rootAntipode h z) = z := by
  simp only [rootAntipodeInv, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, rootAntipode_rootAntipode, mk_balancedSeries, neg_neg,
    neg_one_smul, one_smul]
  simp only [← mul_assoc, ← map_mul, K_mul_K, add_neg_cancel, K_zero_eq_one, map_one, one_mul]
  rw [mul_assoc, ← map_mul, K_mul_K, add_neg_cancel, K_zero_eq_one, map_one, mul_one]

/-- The inverse antipode keeps weights. -/
theorem IsRootWeight.rootAntipodeInv (hz : IsRootWeight D d γ z) :
    IsRootWeight D d γ (FormalQuantumGroup.rootAntipodeInv h z) := by
  simpa [FormalQuantumGroup.rootAntipodeInv] using
    ((isRootWeight_rootLeg_K (D := D) (d := d) _).mul (hz.rootAntipode h)).mul
      (isRootWeight_rootLeg_K _)

/-- Sets of weight elements of each weight closed under the powers of `v`, the even `K` and the
antipode twisted by `K` of the weight. -/
structure IsTwistStable (W : (I →₀ ℤ) → Set (RootPower D.a d 1)) : Prop where
  smul_mem : ∀ γ (e : ℤ), ∀ z ∈ W γ, parameterHom (T e) • z ∈ W γ
  isRootWeight : ∀ γ, ∀ z ∈ W γ, IsRootWeight D d γ z
  mul_K_mem : ∀ γ (θ : I →₀ ℤ), ∀ z ∈ W γ, z * rootLeg D.a d 0 (K D.a d (θ + θ)) ∈ W γ
  antipode_mem : ∀ γ, ∀ z ∈ W γ, rootAntipode h z * rootLeg D.a d 0 (K D.a d γ) ∈ W γ

/-- The parts of the integral lattice of the even monomials are stable. -/
theorem isTwistStable_weightSpan : IsTwistStable h
    fun γ ↦ ↑(weightSpan (evenMonomial D d w) (pbwWeight D) γ) where
  smul_mem γ e z hz := Submodule.smul_mem _ (⟨_, _, rfl⟩ : ↥parameterHom.range) hz
  isRootWeight _ _ hz := isRootWeight_of_mem_weightSpan (isRootWeight_evenMonomial h) hz
  mul_K_mem γ θ z hz := by
    simpa using mul_mem_weightSpan_of_gen h.rootLeg_evenMonomial_mul_mem hz
      (h.K_add_self_mem_weightSpan θ)
  antipode_mem γ _ hz := rootAntipode_mul_K_mem_weightSpan h γ hz

/-- The parts of the lattice of the even monomials are stable. -/
theorem isTwistStable_weightLattice : IsTwistStable h
    fun γ ↦ ↑(weightLattice (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) γ) where
  smul_mem γ e z hz := Submodule.smul_mem _ (⟨_, parameterHom_mem _⟩ : rootCyclotomicRing) hz
  isRootWeight _ _ hz := isRootWeight_of_mem_weightLattice (isRootWeight_evenMonomial h) hz
  mul_K_mem γ θ z hz := by
    simpa using mul_mem_weightLattice_of_gen h.smul_rootLeg_evenMonomial_mul_mem hz
      (h.K_add_self_mem_weightLattice θ)
  antipode_mem γ _ hz := rootAntipode_mul_K_mem_weightLattice h γ hz

namespace IsTwistStable

variable {h} {W : (I →₀ ℤ) → Set (RootPower D.a d 1)} (hW : IsTwistStable h W)
include hW

/-- The inverse antipode takes elements twisted by `-γ` and an even `K` to plain ones. -/
theorem antipodeInv_mem (hz : z ∈ W γ) (θ : I →₀ ℤ) :
    rootAntipodeInv h (z * rootLeg D.a d 0 (K D.a d (-γ + (θ + θ)))) ∈ W γ := by
  simp only [rootAntipodeInv, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, rootAntipode_mul, rootAntipode_K]
  rw [← mul_assoc (rootLeg D.a d 0 (K D.a d _)) (rootLeg D.a d 0 (K D.a d _)), ← map_mul, K_mul_K,
    ((hW.isRootWeight γ z hz).rootAntipode h).K_mul_mul_K h.coe_scaling]
  refine hW.smul_mem _ _ _ ?_
  have := hW.mul_K_mem _ (-θ) _ (hW.antipode_mem _ _ hz)
  rw [mul_assoc, ← map_mul, K_mul_K] at this
  rwa [show (∑ r, D.wordRoot w r) + -(-γ + (θ + θ)) + -∑ r, D.wordRoot w r = γ + (-θ + -θ) by
    abel]

/-- `K μ` times the antipode of an element of weight `-μ` is such an element up to the even
`K`. -/
theorem K_mul_antipode_mem (hz : z ∈ W (-μ)) :
    rootLeg D.a d 0 (K D.a d μ) * rootAntipode h z ∈ W (-μ) := by
  have e := ((hW.isRootWeight _ z hz).rootAntipode h).K_mul_mul_K h.coe_scaling μ 0
  rw [K_zero_eq_one, map_one, mul_one, add_zero] at e
  rw [e]
  refine hW.smul_mem _ _ _ ?_
  have := hW.mul_K_mem _ μ _ (hW.antipode_mem _ _ hz)
  rwa [mul_assoc, ← map_mul, K_mul_K, ← add_assoc, neg_add_cancel, zero_add] at this

variable {A : RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1}
  (hA : ∀ γ, ∀ u ∈ W γ, A u ∈ W (γ + μ))
include hA

/-- A shift of plain elements as a map of twisted ones, through `K` on both sides. -/
theorem K_mul_map_mem (hz : z ∈ W γ) :
    rootLeg D.a d 0 (K D.a d (-γ)) *
        A (rootLeg D.a d 0 (K D.a d γ) * (z * rootLeg D.a d 0 (K D.a d (-γ)))) *
      rootLeg D.a d 0 (K D.a d γ) ∈ W (γ + μ) := by
  rw [← mul_assoc _ z, (hW.isRootWeight γ z hz).K_mul_mul_K h.coe_scaling, add_neg_cancel,
    K_zero_eq_one, map_one, mul_one, map_smul, mul_smul_comm, smul_mul_assoc,
    (hW.isRootWeight _ _ (hA γ z hz)).K_mul_mul_K h.coe_scaling, neg_add_cancel, K_zero_eq_one,
    map_one, mul_one]
  exact hW.smul_mem _ _ _ (hW.smul_mem _ _ _ (hA γ z hz))

/-- A shift of plain elements after the inverse antipode, as a map of twisted ones. -/
theorem K_mul_antipode_map_mem (hz : z ∈ W γ) :
    rootLeg D.a d 0 (K D.a d μ) *
        rootAntipode h (A (rootAntipodeInv h (z * rootLeg D.a d 0 (K D.a d (-γ))))) *
      rootLeg D.a d 0 (K D.a d γ) ∈ W (γ + μ) := by
  have hu := hA γ _ (hW.antipodeInv_mem hz 0)
  rw [add_zero, add_zero] at hu
  rw [((hW.isRootWeight _ _ hu).rootAntipode h).K_mul_mul_K h.coe_scaling, add_comm μ γ]
  exact hW.smul_mem _ _ _ (hW.antipode_mem _ _ hu)

/-- A shift of plain elements after the inverse antipode, as a map of plain to twisted ones. -/
theorem antipode_map_K_mul_mem (hz : z ∈ W γ) :
    rootLeg D.a d 0 (K D.a d (-γ)) *
        rootAntipode h (A (rootAntipodeInv h (rootLeg D.a d 0 (K D.a d γ) * z))) *
      rootLeg D.a d 0 (K D.a d μ) ∈ W (γ + μ) := by
  have hu := hA γ _ (hW.antipodeInv_mem hz γ)
  have e : rootLeg D.a d 0 (K D.a d γ) * z =
      parameterHom (T (D.form γ γ)) • (z * rootLeg D.a d 0 (K D.a d (-γ + (γ + γ)))) := by
    have := (hW.isRootWeight γ z hz).K_mul_mul_K h.coe_scaling γ 0
    rw [K_zero_eq_one, map_one, mul_one, add_zero] at this
    rwa [show -γ + (γ + γ) = γ by abel]
  rw [e, map_smul, map_smul, map_smul, mul_smul_comm, smul_mul_assoc,
    ((hW.isRootWeight _ _ hu).rootAntipode h).K_mul_mul_K h.coe_scaling]
  refine hW.smul_mem _ _ _ (hW.smul_mem _ _ _ ?_)
  have := hW.mul_K_mem _ (-γ) _ (hW.antipode_mem _ _ hu)
  rwa [mul_assoc, ← map_mul, K_mul_K, show γ + μ + (-γ + -γ) = -γ + μ by abel] at this

end IsTwistStable

end Canon.FormalQuantumGroup

end
