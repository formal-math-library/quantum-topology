import Canon.Other.Proofs.Category.ModularExtension.Stacking
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.ChargeInvariance
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.SixteenFoldBases
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.SixteenFoldUniqueness
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.StackingCharge
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.StackingCongr
import Canon.Other.Proofs.Lemmas.Category.Modular.GaussSum
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The group and the torsor given by stacking

Once stackings of unitary extensions exist, are unitary and are unique up to equivalence, the
central charge makes the classes of unitary extensions of super vector spaces a group of the
sixteenth roots of unity. If moreover any two unitary extensions of `B` differ by a stacking,
this group acts freely and transitively on the classes of `B`: associativity and the unit law
follow from transitivity, the multiplicativity of the charge and the fact that the charge
determines an extension of super vector spaces.
-/

open CategoryTheory MonoidalCategory
open scoped ComplexConjugate

namespace Canon

universe v u v' u'

namespace MinimalModularExtension

section Classes

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- The class of a unitary extension. -/
abbrev unitaryClass (M : {M : MinimalModularExtension B // M.IsUnitaryExtension}) :
    UnitaryMext B :=
  Quotient.mk _ M

end Classes

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [IsFusionCategory ℂ B]

omit [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [IsFusionCategory ℂ B] in
/-- The central charge of an extension with positive dimensions is not zero. -/
theorem multiplicativeCentralCharge_ne_zero (M : MinimalModularExtension B)
    (hM : letI := M.ribbon; HasPositiveDimensions M.carrier) :
    letI := M.ribbon; multiplicativeCentralCharge M.carrier ≠ 0 := by
  let := M.ribbon
  have : Finite (SimpleClass M.carrier) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  obtain ⟨r, hr, he⟩ := hM.exists_sphericalDim_eq
  rw [multiplicativeCentralCharge, he, Complex.ofReal_re]
  exact div_ne_zero (gaussSum_ne_zero M.isModular.isUnit_sMatrix)
    (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hr).ne')

end MinimalModularExtension

section Group

variable {E : Type u'} [Category.{v'} E] [Abelian E] [Linear ℂ E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RigidCategory E] [BraidedCategory E]
  [IsFusionCategory ℂ E]

/-- If every sixteenth root of unity is the central charge of a unitary extension of super vector
spaces, the classes of unitary extensions are the sixteenth roots of unity, and if stackings of
unitary extensions exist and are unitary they form a cyclic group of order sixteen under stacking.
-/
theorem IsSuperVectorCategory.exists_group_unitaryMext (hE : IsSuperVectorCategory E)
    (hex : ∀ θ : ℂ, θ ^ 16 = 1 → ∃ M : MinimalModularExtension E, M.IsUnitaryExtension ∧
      (letI := M.ribbon; multiplicativeCentralCharge M.carrier) = θ)
    (hstack : ∀ M N : {M : MinimalModularExtension E // M.IsUnitaryExtension},
      ∃ P : {M : MinimalModularExtension E // M.IsUnitaryExtension}, M.1.IsStacking N.1 P.1) :
    ∃ inst : Group (UnitaryMext E), letI := inst
      (∀ M N P : {M : MinimalModularExtension E // M.IsUnitaryExtension},
        (MinimalModularExtension.unitaryClass M) * MinimalModularExtension.unitaryClass N =
            MinimalModularExtension.unitaryClass P ↔
          M.1.IsStacking N.1 P.1) ∧
      Nonempty (UnitaryMext E ≃* Multiplicative (ZMod 16)) := by
  classical
  let ξ : {M : MinimalModularExtension E // M.IsUnitaryExtension} → ℂ := fun M =>
    letI := M.1.ribbon
    multiplicativeCentralCharge M.1.carrier
  have h16 : ∀ M, ξ M ^ 16 = 1 := fun M => by
    let := M.1.ribbon
    have : Finite (SimpleClass M.1.carrier) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
    obtain ⟨ψ, hf, -⟩ := hE.exists_fermion
    have := hf.simple
    have hψ1 : ¬ Nonempty (ψ ≅ 𝟙_ E) := fun ⟨e⟩ => Test.not_isFermion_of_iso_unit e hf
    have hfM := M.1.isFermion_incl_obj hf (finrank_endomorphism_simple_eq_one ℂ ψ)
    have := hfM.simple
    change multiplicativeCentralCharge M.1.carrier ^ 16 = 1
    rcases hfM.charge_cases M.2.2 (fun X _ hX => M.1.nonempty_iso_of_centralizes hE ψ hψ1 X hX)
      M.1.isModular.isUnit_sMatrix with ⟨h, -⟩ | ⟨h, -⟩ <;>
      rw [show (16 : ℕ) = 8 * 2 from rfl, pow_mul, h] <;> norm_num
  let φ : {M : MinimalModularExtension E // M.IsUnitaryExtension} → rootsOfUnity 16 ℂ :=
    fun M => rootsOfUnity.mkOfPowEq (ξ M) (h16 M)
  have hφ : ∀ M N, φ M = φ N ↔ ξ M = ξ N := fun M N =>
    ⟨fun h => congrArg (fun z : rootsOfUnity 16 ℂ => ((z : ℂˣ) : ℂ)) h,
      fun h => Subtype.ext (Units.ext h)⟩
  let Φ : UnitaryMext E → rootsOfUnity 16 ℂ := Quotient.lift φ fun M N h =>
    (hφ M N).2 (MinimalModularExtension.IsEquivalent.multiplicativeCentralCharge_eq h M.2.2 N.2.2)
  have hΦ : Function.Bijective Φ := by
    refine ⟨?_, fun z => ?_⟩
    · rintro ⟨M⟩ ⟨N⟩ h
      exact Quotient.sound (hE.isEquivalent_of_charge_eq M.1 N.1 M.2.2 N.2.2 ((hφ M N).1 h))
    · obtain ⟨M, hM, hξ⟩ := hex ((z : ℂˣ) : ℂ) (by
        rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 z.2, Units.val_one])
      exact ⟨Quotient.mk _ ⟨M, hM⟩, Subtype.ext (Units.ext hξ)⟩
  let e : UnitaryMext E ≃ rootsOfUnity 16 ℂ := Equiv.ofBijective Φ hΦ
  refine ⟨e.group, fun M N P => ?_, ?_⟩
  · let := e.group
    have key : (MinimalModularExtension.unitaryClass M) * MinimalModularExtension.unitaryClass N =
        MinimalModularExtension.unitaryClass P ↔
        ξ M * ξ N = ξ P := by
      rw [← e.injective.eq_iff]
      refine Iff.trans (Eq.congr_left (e.apply_symm_apply _)) ?_
      exact ⟨fun h => congrArg (fun z : rootsOfUnity 16 ℂ => ((z : ℂˣ) : ℂ)) h,
        fun h => Subtype.ext (Units.ext h)⟩
    refine key.trans ⟨fun h => ?_,
      fun h => (h.multiplicativeCentralCharge_eq M.2.2 N.2.2 P.2.2).symm⟩
    obtain ⟨P', hP'⟩ := hstack M N
    exact hP'.of_isEquivalent (hE.isEquivalent_of_charge_eq P'.1 P.1 P'.2.2 P.2.2
      ((hP'.multiplicativeCentralCharge_eq M.2.2 N.2.2 P'.2.2).trans h))
  · let _ : Group (UnitaryMext E) := e.group
    exact ⟨(e.mulEquiv).trans (mulEquivOfCyclicCardEq
      (by rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity, Nat.card_congr Multiplicative.toAdd,
        Nat.card_zmod]))⟩

end Group

section Torsor

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [IsFusionCategory ℂ B]
  {E : Type u'} [Category.{v'} E] [Abelian E] [Linear ℂ E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RigidCategory E] [BraidedCategory E]
  [IsFusionCategory ℂ E]

/-- If stackings of unitary extensions of `B` exist, are unitary, are unique up to equivalence
and join any two extensions, then a group structure on the classes for super vector spaces that is
given by stacking acts on those of `B` by stacking, freely and transitively. -/
theorem IsSuperVectorCategory.exists_mulAction_unitaryMext (hE : IsSuperVectorCategory E)
    (hexists : ∀ (M : {M : MinimalModularExtension B // M.IsUnitaryExtension})
      (N : {M : MinimalModularExtension E // M.IsUnitaryExtension}),
      ∃ P : {M : MinimalModularExtension B // M.IsUnitaryExtension}, M.1.IsStacking N.1 P.1)
    (huniq : ∀ (M : {M : MinimalModularExtension B // M.IsUnitaryExtension})
      (N : {M : MinimalModularExtension E // M.IsUnitaryExtension})
      (P P' : {M : MinimalModularExtension B // M.IsUnitaryExtension}),
      M.1.IsStacking N.1 P.1 → M.1.IsStacking N.1 P'.1 → P.1.IsEquivalent P'.1)
    (htrans : ∀ M M' : {M : MinimalModularExtension B // M.IsUnitaryExtension},
      ∃ N : {M : MinimalModularExtension E // M.IsUnitaryExtension}, M.1.IsStacking N.1 M'.1)
    [Group (UnitaryMext E)]
    (hmul : ∀ M N P : {M : MinimalModularExtension E // M.IsUnitaryExtension},
      (MinimalModularExtension.unitaryClass M) * MinimalModularExtension.unitaryClass N =
          MinimalModularExtension.unitaryClass P ↔
        M.1.IsStacking N.1 P.1) :
    ∃ act : MulAction (UnitaryMext E) (UnitaryMext B), letI := act
      (∀ (N : {M : MinimalModularExtension E // M.IsUnitaryExtension})
        (M P : {M : MinimalModularExtension B // M.IsUnitaryExtension}),
        (MinimalModularExtension.unitaryClass N) •
            (MinimalModularExtension.unitaryClass M) = MinimalModularExtension.unitaryClass P ↔
          M.1.IsStacking N.1 P.1) ∧
      ∀ x y : UnitaryMext B, ∃! a : UnitaryMext E, a • x = y := by
  choose S hS using hexists
  -- stackings with a fixed result determine the second factor
  have cancel : ∀ (M P : {M : MinimalModularExtension B // M.IsUnitaryExtension})
      (N N' : {M : MinimalModularExtension E // M.IsUnitaryExtension}),
      M.1.IsStacking N.1 P.1 → M.1.IsStacking N'.1 P.1 → N.1.IsEquivalent N'.1 := by
    intro M P N N' h h'
    refine hE.isEquivalent_of_charge_eq N.1 N'.1 N.2.2 N'.2.2 ?_
    exact mul_left_cancel₀ (M.1.multiplicativeCentralCharge_ne_zero M.2.2)
      ((h.multiplicativeCentralCharge_eq M.2.2 N.2.2 P.2.2).symm.trans
        (h'.multiplicativeCentralCharge_eq M.2.2 N'.2.2 P.2.2))
  let f : UnitaryMext E → UnitaryMext B → UnitaryMext B :=
    Quotient.lift₂ (fun N M => Quotient.mk _ (S M N)) fun N M N' M' hN hM =>
      Quotient.sound (huniq M' N' _ _
        (((hS M N).of_isEquivalent_left M.2.2 M'.2.2 hM).of_isEquivalent_right N.2.2 N'.2.2 hN)
        (hS M' N'))
  have hf : ∀ (N : {M : MinimalModularExtension E // M.IsUnitaryExtension})
      (M P : {M : MinimalModularExtension B // M.IsUnitaryExtension}),
      f (MinimalModularExtension.unitaryClass N) (MinimalModularExtension.unitaryClass M) =
          MinimalModularExtension.unitaryClass P ↔ M.1.IsStacking N.1 P.1 :=
    fun N M P => ⟨fun h => (hS M N).of_isEquivalent (Quotient.exact h),
      fun h => Quotient.sound (huniq M N _ _ (hS M N) h)⟩
  have hcharge : ∀ M N P : {M : MinimalModularExtension E // M.IsUnitaryExtension},
      (MinimalModularExtension.unitaryClass M) * MinimalModularExtension.unitaryClass N =
          MinimalModularExtension.unitaryClass P →
      (letI := P.1.ribbon; multiplicativeCentralCharge P.1.carrier) =
        (letI := M.1.ribbon; multiplicativeCentralCharge M.1.carrier) *
          (letI := N.1.ribbon; multiplicativeCentralCharge N.1.carrier) :=
    fun M N P h => ((hmul M N P).1 h).multiplicativeCentralCharge_eq M.2.2 N.2.2 P.2.2
  let act : MulAction (UnitaryMext E) (UnitaryMext B) :=
    { smul := f
      one_smul := fun x => by
        obtain ⟨N, hN⟩ := Quotient.exists_rep (1 : UnitaryMext E)
        induction x using Quotient.inductionOn with
        | h M =>
          obtain ⟨K, hK⟩ := htrans M M
          have h1 : (letI := N.1.ribbon; multiplicativeCentralCharge N.1.carrier) = 1 :=
            mul_left_cancel₀ (N.1.multiplicativeCentralCharge_ne_zero N.2.2)
              ((hcharge N N N ((congrArg (fun a : UnitaryMext E => a * a) hN).trans
                  ((one_mul _).trans hN.symm))).symm.trans (mul_one _).symm)
          have hKN : K.1.IsEquivalent N.1 := by
            refine hE.isEquivalent_of_charge_eq K.1 N.1 K.2.2 N.2.2 (h1 ▸ ?_)
            exact mul_left_cancel₀ (M.1.multiplicativeCentralCharge_ne_zero M.2.2)
              ((hK.multiplicativeCentralCharge_eq M.2.2 K.2.2 M.2.2).symm.trans (mul_one _).symm)
          change f 1 _ = _
          rw [← hN]
          exact (hf N M M).2 (hK.of_isEquivalent_right K.2.2 N.2.2 hKN)
      mul_smul := fun a b x => by
        induction a using Quotient.inductionOn with
        | h A =>
        induction b using Quotient.inductionOn with
        | h N =>
        induction x using Quotient.inductionOn with
        | h M =>
          obtain ⟨C, hC⟩ := Quotient.exists_rep
            ((MinimalModularExtension.unitaryClass A) * MinimalModularExtension.unitaryClass N)
          obtain ⟨K, hK⟩ := htrans M (S (S M N) A)
          have hKC : K.1.IsEquivalent C.1 := by
            refine hE.isEquivalent_of_charge_eq K.1 C.1 K.2.2 C.2.2 ?_
            refine mul_left_cancel₀ (M.1.multiplicativeCentralCharge_ne_zero M.2.2) ?_
            rw [← hK.multiplicativeCentralCharge_eq M.2.2 K.2.2 (S (S M N) A).2.2,
              (hS (S M N) A).multiplicativeCentralCharge_eq (S M N).2.2 A.2.2 (S (S M N) A).2.2,
              (hS M N).multiplicativeCentralCharge_eq M.2.2 N.2.2 (S M N).2.2,
              hcharge A N C hC.symm]
            ring
          change f (_ * _) _ = f _ (f _ _)
          rw [← hC]
          exact (hf C M _).2 (hK.of_isEquivalent_right K.2.2 C.2.2 hKC) }
  refine ⟨act, hf, fun x y => ?_⟩
  induction x using Quotient.inductionOn with
  | h M =>
  induction y using Quotient.inductionOn with
  | h P =>
    obtain ⟨N, hN⟩ := htrans M P
    refine ⟨Quotient.mk _ N, (hf N M P).2 hN, fun a ha => ?_⟩
    induction a using Quotient.inductionOn with
    | h N' => exact Quotient.sound (cancel M P N' N ((hf N' M P).1 ha) hN)

end Torsor

end Canon
