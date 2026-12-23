import Canon.NumberTheory.NumberField.SUnits.Basic
import Canon.NumberTheory.NumberField.Order.ClassGroup
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.FractionalIdeal.Norm

noncomputable section
open scoped NumberField nonZeroDivisors
open IsDedekindDomain NumberField.InfinitePlace NumberField.mixedEmbedding

namespace NumberField.Place

variable {K : Type*} [Field K] [NumberField K] (S : Set (Place K))

/-- The embedding `ι_S : K_S → K_ℝ × I_S`, `a ↦ (a, 𝒪a)`, into `K_ℝ^× × (fractional ideals)^×`.
See more: lenstra-algorithms-ant-bams, §6, prose, p. 237.
Catalogue: nt-con-the-embedding-s-k-s-k-r-i-s. -/
def sUnitEmbedding : sUnits S →* (mixedSpace K)ˣ × (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  ((Units.map (mixedEmbedding K).toMonoidHom).prod (toPrincipalIdeal (𝓞 K) K)).comp
    (sUnits S).subtype

/-- The group `V_S` of pairs `(a, 𝔞)` with `a ∈ K_ℝ^×`, `𝔞 ∈ I_S` and `N a = 𝔑𝔞`.
See more: lenstra-algorithms-ant-bams, §6, prose, p. 237.
Catalogue: nt-def-the-group-v-s. -/
def vGroup : Subgroup ((mixedSpace K)ˣ × (FractionalIdeal (𝓞 K)⁰ K)ˣ) :=
  (sFractionalIdeals S).comap (MonoidHom.snd _ _) ⊓
    MonoidHom.eqLocus
      ((mixedEmbedding.norm : mixedSpace K →*₀ ℝ).toMonoidHom.comp
        ((Units.coeHom _).comp (MonoidHom.fst _ _)))
      (((Rat.castHom ℝ).toMonoidHom.comp
          (FractionalIdeal.absNorm : FractionalIdeal (𝓞 K)⁰ K →*₀ ℚ).toMonoidHom).comp
        ((Units.coeHom _).comp (MonoidHom.snd _ _)))

open NumberField.Units.dirichletUnitTheorem in
/-- The logarithmic embedding `λ : V_S → ℝ^u × I_S`, `(a, 𝔞) ↦ ((n_w log |a_w|)_{w ≠ w₀}, 𝔞)`.
See more: lenstra-algorithms-ant-bams, §6, prose, p. 240 (proof of Theorem 6.5).
Catalogue: nt-con-logarithmic-embedding. -/
def sLogEmbedding :
    vGroup S →* Multiplicative ({w : InfinitePlace K // w ≠ w₀} → ℝ) × sFractionalIdeals S where
  toFun x := (Multiplicative.ofAdd fun w =>
      (mult w.1 : ℝ) * Real.log (normAtPlace w.1 (x.1.1 : mixedSpace K)),
    ⟨x.1.2, Subgroup.mem_comap.mp (Subgroup.mem_inf.mp x.2).1⟩)
  map_one' := by
    refine Prod.ext ?_ (Subtype.ext rfl)
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
    exact congrArg _ (funext fun w => by simp)
  map_mul' x y := by
    refine Prod.ext ?_ (Subtype.ext rfl)
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
    refine congrArg _ (funext fun w => ?_)
    simp only [Subgroup.coe_mul, Prod.fst_mul, Units.val_mul, map_mul, toAdd_ofAdd,
      Pi.add_apply, Real.log_mul (x.1.1.isUnit.map (normAtPlace w.1)).ne_zero
        (y.1.1.isUnit.map (normAtPlace w.1)).ne_zero, mul_add]

/-- The primes `𝔭` of `𝓞 K` whose place lies in `S`: the index set of `ℤ^{S−S∞}`.
See more: lenstra-algorithms-ant-bams, §5, prose, p. 234 (following Theorem 5.4).
Catalogue: nt-con-s-unit-exact-sequence. -/
def finitePrimes : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ∃ p ∈ S, p.1 = (FinitePlace.mk v).1}

/-- The map `K_S → ℤ^{S−S∞}`, `x ↦ (ord_𝔭 x)_𝔭`, with `ord_𝔭 x = -log v_𝔭(x)`.
See more: lenstra-algorithms-ant-bams, §5, prose, p. 234 (following Theorem 5.4).
Catalogue: nt-con-s-unit-exact-sequence. -/
def sUnitValuation : Additive (sUnits S) →+ (finitePrimes S → ℤ) where
  toFun x v := -WithZero.log (v.1.valuation K ((x.toMul : Kˣ) : K))
  map_zero' := by funext v; simp
  map_add' x y := funext fun v => by
    simp only [toMul_add, Subgroup.coe_mul, Units.val_mul, map_mul, Pi.add_apply,
      WithZero.log_mul ((v.1.valuation K).ne_zero_iff.mpr (x.toMul : Kˣ).ne_zero)
        ((v.1.valuation K).ne_zero_iff.mpr (y.toMul : Kˣ).ne_zero), neg_add]

/-- The map `ℤ^{S−S∞} → Cl 𝒪`, `(m_𝔭)_𝔭 ↦ [∏ 𝔭^{m_𝔭}]`, for `S` with finitely many finite places.
See more: lenstra-algorithms-ant-bams, §5, prose, p. 234 (following Theorem 5.4).
Catalogue: nt-con-s-unit-exact-sequence. -/
def exponentsToClassGroup [Finite (finitePrimes S)] :
    (finitePrimes S → ℤ) →+ Additive (ClassGroup (𝓞 K)) :=
  (Finsupp.liftAddHom fun v : finitePrimes S => zmultiplesHom _ (Additive.ofMul
      (ClassGroup.mk0 ⟨v.1.asIdeal, mem_nonZeroDivisors_of_ne_zero
        (by rw [Ne, Ideal.zero_eq_bot]; exact v.1.ne_bot)⟩))).comp
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (finitePrimes S)).symm.toLinearMap.toAddMonoidHom

variable {S} in
/-- The map `𝒪^* = K_{S∞} → K_S` of the `S`-unit sequence, for `S∞ ⊆ S`.
See more: lenstra-algorithms-ant-bams, §5, prose, p. 234 (following Theorem 5.4).
Catalogue: nt-con-s-unit-exact-sequence. -/
def unitsToSUnits (hS : archimedean K ⊆ S) : sUnits (archimedean K) →* sUnits S :=
  Subgroup.inclusion fun _ hx => mem_sUnits.mpr fun p hp => mem_sUnits.mp hx p fun h => hp (hS h)

variable {S} {ι : Type*} (g : ι → sUnits S)

/-- The relation matrix of a family `g` of `S`-units: `ℤ^ι → ℤ^{S−S∞}`, `m ↦ ord(∏ g_i^{m_i})`.
See more: lenstra-algorithms-ant-bams, §5, prose, p. 234.
Catalogue: nt-con-algorithm-computing-o-and-cl-o-from-generators-of-k-s. -/
def sUnitRelationMap : (ι →₀ ℤ) →+ (finitePrimes S → ℤ) :=
  (sUnitValuation S).comp (Finsupp.linearCombination ℤ fun i => Additive.ofMul (g i)).toAddMonoidHom

/-- The unit group output from generators `g`: the image of the kernel of the relation matrix.
See more: lenstra-algorithms-ant-bams, §5, prose, p. 234.
Catalogue: nt-con-algorithm-computing-o-and-cl-o-from-generators-of-k-s. -/
def unitGroupOfGenerators : AddSubgroup (Additive (sUnits S)) :=
  (sUnitRelationMap g).ker.map (Finsupp.linearCombination ℤ fun i => Additive.ofMul (g i))

/-- The class group output from generators `g`: the cokernel of the relation matrix.
See more: lenstra-algorithms-ant-bams, §5, prose, p. 234.
Catalogue: nt-con-algorithm-computing-o-and-cl-o-from-generators-of-k-s. -/
abbrev classGroupOfGenerators : Type _ := (finitePrimes S → ℤ) ⧸ (sUnitRelationMap g).range

/-- The subgroup `H` of `K_S` generated by the first `n` random draws `ρ 0, …, ρ (n-1)`.
See more: lenstra-algorithms-ant-bams, §5, prose, p. 235.
Catalogue: nt-con-probabilistic-algorithm-for-o-and-cl-o-via-random-s-units. -/
def drawnSubgroup (ρ : ℕ → sUnits S) (n : ℕ) : Subgroup (sUnits S) :=
  Subgroup.closure (ρ '' Set.Iio n)

variable (S) (H : Subgroup (sUnits S))

/-- `φ : H → ℤ^{S−S∞}`, the valuation map restricted to `H`; the algorithm outputs `ker φ`.
See more: lenstra-algorithms-ant-bams, §5, prose, p. 235.
Catalogue: nt-con-probabilistic-algorithm-for-o-and-cl-o-via-random-s-units. -/
def valuationOn : Additive H →+ (finitePrimes S → ℤ) :=
  (sUnitValuation S).comp (MonoidHom.toAdditive H.subtype)

/-- `coker φ`, the conjectured class group output by the probabilistic algorithm.
See more: lenstra-algorithms-ant-bams, §5, prose, p. 235.
Catalogue: nt-con-probabilistic-algorithm-for-o-and-cl-o-via-random-s-units. -/
abbrev conjecturedClassGroup : Type _ := (finitePrimes S → ℤ) ⧸ (valuationOn S H).range

/-- The inclusion `ker φ → 𝒪^* = K_{S∞}`: an `S`-unit with `ord_𝔭 = 0` at the finite `𝔭 ∈ S`.
See more: lenstra-algorithms-ant-bams, §5, prose, p. 235-236.
Catalogue: nt-con-exact-sequence-comparing-conjectured-and-true-unit-group-and. -/
def conjecturedUnitsToUnits : (valuationOn S H).ker →+ Additive (sUnits (archimedean K)) where
  toFun x := Additive.ofMul ⟨(((x.1.toMul : H) : sUnits S) : Kˣ), mem_sUnits.mpr fun p hp => by
    by_cases hpS : p ∈ S
    · obtain ⟨v, hv⟩ := p.2.resolve_left hp
      have h0 := congrFun (AddMonoidHom.mem_ker.mp x.2) ⟨v, p, hpS, hv.symm⟩
      change -WithZero.log (v.valuation K ((((x.1.toMul : H) : sUnits S) : Kˣ) : K)) = 0 at h0
      have h1 : v.valuation K ((((x.1.toMul : H) : sUnits S) : Kˣ) : K) = 1 := by
        rw [← WithZero.exp_log ((v.valuation K).ne_zero_iff.mpr (Units.ne_zero _)),
          neg_eq_zero.mp h0, WithZero.exp_zero]
      have h2 : p.1 ((((x.1.toMul : H) : sUnits S) : Kˣ) : K) = 1 := by
        rw [← hv, NumberField.place_apply, FinitePlace.norm_embedding', h1, map_one,
          NNReal.coe_one]
      rw [normalizedAbs_apply, h2, one_pow]
    · exact mem_sUnits.mp ((x.1.toMul : H) : sUnits S).2 p hpS⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The map `𝒪^* → K_S/H` of the comparison sequence, for `S∞ ⊆ S`.
See more: lenstra-algorithms-ant-bams, §5, prose, p. 235-236.
Catalogue: nt-con-exact-sequence-comparing-conjectured-and-true-unit-group-and. -/
def unitsToQuotient (hS : archimedean K ⊆ S) :
    Additive (sUnits (archimedean K)) →+ Additive (sUnits S) ⧸ H.toAddSubgroup :=
  (QuotientAddGroup.mk' H.toAddSubgroup).comp (MonoidHom.toAdditive (unitsToSUnits hS))

/-- The map `K_S/H → coker φ`, `x ↦ [ord x]`.
See more: lenstra-algorithms-ant-bams, §5, prose, p. 235-236.
Catalogue: nt-con-exact-sequence-comparing-conjectured-and-true-unit-group-and. -/
def quotientToCokernel : Additive (sUnits S) ⧸ H.toAddSubgroup →+ conjecturedClassGroup S H :=
  QuotientAddGroup.map _ _ (sUnitValuation S) fun x hx =>
    AddMonoidHom.mem_range.mpr ⟨Additive.ofMul ⟨x.toMul, hx⟩, rfl⟩

/-- The map `coker φ → Cl 𝒪` induced by the class map, given `classMap ∘ ord = 0` on `K_S`.
See more: lenstra-algorithms-ant-bams, §5, prose, p. 235-236.
Catalogue: nt-con-exact-sequence-comparing-conjectured-and-true-unit-group-and. -/
def cokernelToClassGroup [Finite (finitePrimes S)]
    (h : ∀ x, exponentsToClassGroup S (sUnitValuation S x) = 0) :
    conjecturedClassGroup S H →+ Additive (ClassGroup (𝓞 K)) :=
  QuotientAddGroup.lift _ (exponentsToClassGroup S) fun x hx => by
    obtain ⟨y, rfl⟩ := AddMonoidHom.mem_range.mp hx
    exact AddMonoidHom.mem_ker.mpr (h (MonoidHom.toAdditive H.subtype y))

/-- The projection `Cl 𝒪 → Cl 𝒪 / C_S`, where `C_S` is the range of `exponentsToClassGroup S`,
the subgroup of the class group coming from the finite primes in `S`.
See more: lenstra-algorithms-ant-bams, §5, prose, p. 235-236.
Catalogue: nt-con-exact-sequence-comparing-conjectured-and-true-unit-group-and. -/
def classGroupToQuotient [Finite (finitePrimes S)] : Additive (ClassGroup (𝓞 K)) →+
    Additive (ClassGroup (𝓞 K)) ⧸ (exponentsToClassGroup S).range := QuotientAddGroup.mk' _

end NumberField.Place

end
