/-
The commutators with divided l-th powers of the generators as derivations of the specialised form.
-/
import Canon.Lemmas.QuantumGroup.DCK.RankOneFactor
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationComul
import Canon.QuantumGroup.DeConciniKacDividedPower

/-!
# The derivations `e_i` and `f_i`

At a primitive root of unity of odd order `l` prime to the `d_i` the relations
`IsDividedPowerCommutatorE` and `IsDividedPowerCommutatorF` are the graphs of the derivations
`{E_i ^ l, ·}` and `{F_i ^ l, ·}`, divided by the nonzero value of `[l]_i! / (v - ζ)`.

## Main results

* `Uq.exists_isDividedPowerCommutator_iff`: that statement.
-/

noncomputable section

namespace QuantumGroup

namespace Uq

variable {I : Type*} {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}

/-- Laurent polynomials are regular at a unit. -/
theorem laurent_mem_regularAt (s : laurentSubalgebra k k) :
    (s : RatFunc k) ∈ regularAt k (ζ : k) := by
  refine (Algebra.adjoin_le ?_) s.2
  rintro y (rfl | rfl)
  · exact ((regularAtParameter ζ : (regularAt k (ζ : k))ˣ) : regularAt k (ζ : k)).2
  · exact (((regularAtParameter ζ)⁻¹ : (regularAt k (ζ : k))ˣ) : regularAt k (ζ : k)).2

/-- The class of a Laurent polynomial is its value. -/
theorem mk_laurentElement (s : laurentSubalgebra k k) :
    deConciniKacSpecialization.mk k C ζ
        (deConciniKacSpecialization.laurentElement k C s) =
      evalAt k (ζ : k) ⟨_, laurent_mem_regularAt s⟩ • 1 := by
  rw [← dckLocalMk_inclusion, ← map_one (dckLocalMk k C ζ), ← dckLocalMk_localSMul]
  refine congrArg _ (Subtype.ext ?_)
  rw [coe_localSMul, OneMemClass.coe_one, ← Algebra.algebraMap_eq_smul_one,
    Subalgebra.coe_inclusion]
  rfl

/-- **A divided commutator as a derivation.**  Let `d = (v - ζ) s` with `s` regular and
`s (ζ) ≠ 0`, and let the class of `X` be central.  Then `y` is the class of `[X, x'] / d`, in the
form localised at `ζ`, for some preimage `x'` of `x`, exactly when `y = {X, x} / s (ζ)`. -/
theorem exists_commutator_div_iff {X : dckLocalForm k C ζ}
    (hX : dckLocalMk k C ζ X ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ))
    {d : RatFunc k} {s₀ : regularAt k (ζ : k)} (hd : d = paramSub ζ * (s₀ : RatFunc k))
    (hs₀ : evalAt k (ζ : k) s₀ ≠ 0)
    (x y : deConciniKacSpecialization k C ζ) :
    (∃ (x' z : deConciniKacFormBase k (RootDatum.rootLattice C)) (s : laurentSubalgebra k k),
      deConciniKacSpecialization.mk k C ζ x' = x ∧
      deConciniKacSpecialization.mk k C ζ
          (deConciniKacSpecialization.laurentElement k C s) ≠ 0 ∧
      deConciniKacSpecialization.mk k C ζ z =
          deConciniKacSpecialization.mk k C ζ
            (deConciniKacSpecialization.laurentElement k C s) * y ∧
      (s : RatFunc k) •
          ((X : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) * x'.1 -
            x'.1 * X) = d • z.1) ↔
      y = (evalAt k (ζ : k) s₀)⁻¹ • dckAd X hX x := by
  constructor
  · rintro ⟨x', z, s, rfl, hs, hz, h⟩
    set s' : regularAt k (ζ : k) := ⟨_, laurent_mem_regularAt s⟩ with hs'
    have hne : evalAt k (ζ : k) s' ≠ 0 := fun e => hs (by
      rw [mk_laurentElement, ← hs', e, zero_smul])
    obtain ⟨t, ht, ht'⟩ := exists_regularAt_inv s' hne
    have hsne : (s : RatFunc k) ≠ 0 := fun e => hne (by
      rw [show s' = 0 from Subtype.ext e, map_zero])
    have hcomm : dckPoisson X (Subalgebra.inclusion formBase_le_dckLocalForm x') =
        dckLocalMk k C ζ (localSMul (t * s₀) (Subalgebra.inclusion formBase_le_dckLocalForm z)) := by
      refine dckPoisson_eq ?_
      rw [coe_localSMul, Subalgebra.coe_inclusion, Subalgebra.coe_inclusion, MulMemClass.coe_mul,
        ← inv_smul_smul₀ hsne ((X : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) *
          x'.1 - x'.1 * (X : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))),
        h, smul_smul, smul_smul, ht, hd, mul_left_comm]
    rw [← dckLocalMk_inclusion, dckAd_mk, hcomm, dckLocalMk_localSMul, dckLocalMk_inclusion, hz,
      mk_laurentElement, smul_mul_assoc, one_mul, ← hs', smul_smul, smul_smul, map_mul, ht']
    field_simp
    rw [one_smul]
  · rintro rfl
    obtain ⟨x', hx'⟩ := RingQuot.mkAlgHom_surjective k
      (deConciniKacSpecializationRel k (RootDatum.rootLattice C) ζ) x
    change deConciniKacSpecialization.mk k C ζ x' = x at hx'
    subst hx'
    set x₁ := Subalgebra.inclusion formBase_le_dckLocalForm (S := deConciniKacFormBase k
      (RootDatum.rootLattice C)) (T := dckLocalForm k C ζ) x' with hx₁
    obtain ⟨w, hw, he⟩ := exists_dckPoisson (x := X) (y := x₁)
      (Subalgebra.mem_center_iff.1 hX _).symm
    obtain ⟨t, ht, ht'⟩ := exists_regularAt_inv s₀ hs₀
    obtain ⟨p, hp, hpm⟩ := exists_smul_mem_formBase (localSMul t w).2
    have hpl : algebraMap (Polynomial k) (RatFunc k) p ∈ laurentSubalgebra k k := by
      clear hp hpm
      induction p using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X,
          RatFunc.algebraMap_C]
        exact mul_mem (Subalgebra.algebraMap_mem _ a)
          (pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) n)
    have hev : evalAt k (ζ : k) (⟨_, laurent_mem_regularAt ⟨_, hpl⟩⟩ : regularAt k (ζ : k)) =
        p.eval (ζ : k) := evalAt_algebraMap p
    refine ⟨x', ⟨_, hpm⟩, ⟨_, hpl⟩, rfl, ?_, ?_, ?_⟩
    · intro e
      rw [mk_laurentElement, hev, smul_eq_zero] at e
      rcases e with e | e
      · exact hp e
      · exact one_ne_zero (α := k) (by simpa using congrArg (counitSpec k C ζ) e)
    · rw [mk_laurentElement, hev, smul_mul_assoc, one_mul, ← dckLocalMk_inclusion (C := C) x',
        ← hx₁, dckAd_mk, he, smul_smul, ← ht', ← smul_smul, ← dckLocalMk_localSMul,
        dckLocalMk_apply, dckLocalMkFun_eq (localSMul t w) hp ⟨_, hpm⟩ rfl,
        smul_inv_smul₀ hp]
    · have hs₀ne : (s₀ : RatFunc k) ≠ 0 := fun e => hs₀ (by
        rw [show s₀ = 0 from Subtype.ext e, map_zero])
      rw [← Subalgebra.coe_inclusion formBase_le_dckLocalForm x', ← hx₁, hw, hd]
      simp only [coe_localSMul, ht, smul_smul]
      congr 1
      field_simp

variable [Fintype I] [DecidableEq I] [CharZero k] {l : ℕ} (hC : C.IsFiniteType) (hl : 1 < l)
  (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
include hC hl hodd hd hζ

/-- **`e_i` and `f_i` are derivations.** -/
theorem exists_isDividedPowerCommutator_iff (i : I) :
    ∃ (hE : dckLocalMk k C ζ (localE C ζ i ^ l) ∈ Subalgebra.center k
        (deConciniKacSpecialization k C ζ))
      (hF : dckLocalMk k C ζ (localF C ζ i ^ l) ∈ Subalgebra.center k
        (deConciniKacSpecialization k C ζ)) (c : k), c ≠ 0 ∧
      (∀ x y, deConciniKacSpecialization.IsDividedPowerCommutatorE k C ζ
        i l x y ↔ y = c • dckAd (localE C ζ i ^ l) hE x) ∧
      ∀ x y, deConciniKacSpecialization.IsDividedPowerCommutatorF k C ζ
        i l x y ↔ y = c • dckAd (localF C ζ i ^ l) hF x := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  have hE : dckLocalMk k C ζ (localE C ζ i ^ l) ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ) := by
    rw [Subalgebra.mem_center_iff]
    intro u
    obtain ⟨x, rfl⟩ := specHom_surjective hgood u
    rw [map_pow, dckLocalMk_localE, ← specHom_E hgood, ← map_pow, ← map_mul, ← map_mul,
      E_pow_mul_comm hC hl hodd hd hζ]
  have hF : dckLocalMk k C ζ (localF C ζ i ^ l) ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ) := by
    rw [Subalgebra.mem_center_iff]
    intro u
    obtain ⟨x, rfl⟩ := specHom_surjective hgood u
    rw [map_pow, dckLocalMk_localF, ← specHom_F hgood, ← map_pow, ← map_mul, ← map_mul,
      F_pow_mul_comm hC hl hodd hd hζ]
  obtain ⟨s, hs, hs0⟩ := exists_qFactorial_eq_paramSub_mul hl hd hodd hζ hgood i
  refine ⟨hE, hF, (evalAt k (ζ : k) s)⁻¹, inv_ne_zero hs0, fun x y => ?_, fun x y => ?_⟩
  · exact exists_commutator_div_iff hE hs hs0 x y
  · exact exists_commutator_div_iff hF hs hs0 x y

end Uq

end QuantumGroup

end
