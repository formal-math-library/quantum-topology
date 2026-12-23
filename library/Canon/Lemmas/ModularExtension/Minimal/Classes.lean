import Canon.Lemmas.ModularExtension.Minimal.Product
import Canon.Lemmas.ModularExtension.Sixteen.CenterInvariant
import Canon.Lemmas.ModularExtension.Sixteen.InvariantTransport
import Canon.Lemmas.ModularExtension.Sixteen.ProductInvariant
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The classes of minimal extensions of super vector spaces

A minimal extension of `sVec` is determined up to equivalence by its braiding invariant, a
sixteenth root of unity, and every root occurs.  Transported along this bijection, the group of
roots of unity makes `TensorCat.MinimalMext SVec.1` an abelian group of order sixteen in which
the class of a relative product is the product of the classes
(`TensorCat.MinimalExtension.exists_commGroup_minimalMext_sVec`).
-/

namespace TensorCat

open CategoryTheory Sixteen

namespace MinimalExtension

variable (E : MinimalExtension SVec.1)

/-- The braiding invariant of a minimal extension of `sVec`, as a sixteenth root of unity. -/
noncomputable def invariantRoot : rootsOfUnity 16 ℂ :=
  rootsOfUnity.mkOfPowEq E.isMinimalExtension.exists_isInvariant.choose
    (E.isMinimalExtension.pow_sixteen_of_isInvariant
      E.isMinimalExtension.exists_isInvariant.choose_spec)

/-- The invariant root is a braiding invariant of the extension. -/
theorem isInvariant_invariantRoot : IsInvariant E.ι ((E.invariantRoot : ℂˣ) : ℂ) :=
  E.isMinimalExtension.exists_isInvariant.choose_spec

variable {E}

/-- A braiding invariant of the extension is the invariant root. -/
theorem invariantRoot_eq {ξ : rootsOfUnity 16 ℂ} (h : IsInvariant E.ι ((ξ : ℂˣ) : ℂ)) :
    E.invariantRoot = ξ :=
  Subtype.ext (Units.ext (E.isMinimalExtension.isInvariant_unique E.isInvariant_invariantRoot h))

/-- Equivalent minimal extensions of `sVec` have the same invariant root. -/
theorem invariantRoot_congr {E' : MinimalExtension SVec.1}
    (h : IsEquivalentExtension E.ι E'.ι) : E.invariantRoot = E'.invariantRoot :=
  (invariantRoot_eq (E.isInvariant_invariantRoot.of_isEquivalentExtension h)).symm

variable (E)

/-- The invariant root as a function of classes separates them and takes every value. -/
theorem bijective_invariantRoot :
    Function.Bijective (Quot.lift (fun E : MinimalExtension SVec.1 => E.invariantRoot)
      fun _ _ => invariantRoot_congr) := by
  constructor
  · intro x y h
    induction x using Quot.ind with | _ E₁ => ?_
    induction y using Quot.ind with | _ E₂ => ?_
    have h' : E₁.invariantRoot = E₂.invariantRoot := h
    exact Quot.sound (HasType.isEquivalentExtension E₁.isMinimalExtension E₂.isMinimalExtension
      (E₁.isMinimalExtension.hasType E₁.isInvariant_invariantRoot)
      (E₂.isMinimalExtension.hasType (h' ▸ E₂.isInvariant_invariantRoot)))
  · intro ζ
    have hζ : ((ζ : ℂˣ) : ℂ) ^ 16 = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity 16 (ζ : ℂˣ)).1 ζ.2, Units.val_one]
    exact ⟨Quot.mk _ ⟨(std ⟨_, hζ⟩).carrier, (std ⟨_, hζ⟩).ι, (std ⟨_, hζ⟩).isMinimalExtension⟩,
      invariantRoot_eq (hasType_std ⟨_, hζ⟩).isInvariant⟩

/-- The invariant root as a bijection from the classes onto the sixteenth roots of unity. -/
noncomputable def classEquiv : MinimalMext SVec.1 ≃ rootsOfUnity 16 ℂ :=
  Equiv.ofBijective _ bijective_invariantRoot

/-- There are sixteen classes of minimal extensions of `sVec`. -/
theorem card_minimalMext_sVec : Nat.card (MinimalMext SVec.1) = 16 := by
  rw [Nat.card_congr classEquiv, Complex.card_rootsOfUnity 16]

/-- **The group of classes.**  An abelian group law on the classes of minimal extensions of
`sVec` sends the classes of two extensions to that of any relative product, has as identity the
class of the Drinfeld centre of `sVec` with its canonical embedding, and is cyclic of order
sixteen. -/
theorem exists_commGroup_minimalMext_sVec :
    ∃ _ : CommGroup (MinimalMext SVec.1),
      (∀ (x y : MinimalMext SVec.1) (E₁ E₂ E₃ : MinimalExtension SVec.1), Quot.mk _ E₁ = x →
        Quot.mk _ E₂ = y → IsRelativeProductOverSVec E₁.ι E₂.ι E₃.ι →
          x * y = Quot.mk _ E₃) ∧
      (∃ (_ : Preadditive (DrinfeldCenter SVec.1)) (_ : Linear ℂ (DrinfeldCenter SVec.1)),
        DrinfeldCenter.IsInherited ℂ SVec.1 ∧
          IsMinimalExtension (DrinfeldCenter.ofBraided SVec.1) ∧
          ∀ E : MinimalExtension SVec.1,
            IsEquivalentExtension (DrinfeldCenter.ofBraided SVec.1) E.ι →
              Quot.mk _ E = (1 : MinimalMext SVec.1)) ∧
      Nonempty (MinimalMext SVec.1 ≃* Multiplicative (ZMod 16)) := by
  let G : CommGroup (MinimalMext SVec.1) := classEquiv.commGroup
  refine ⟨G, ?_, ⟨inferInstance, inferInstance, DrinfeldCenter.isInherited ℂ SVec.1,
    isMinimalExtension_ofBraided_sVec, fun E hE => ?_⟩, ?_⟩
  · rintro _ _ E₁ E₂ E₃ rfl rfl h
    have hd := isRelativeProductOverSVec_iff_isDiagonalCondensation_fermion.1 h
    have h₃ : E₃.invariantRoot = E₁.invariantRoot * E₂.invariantRoot :=
      invariantRoot_eq (hd.isInvariant_mul E₁.isMinimalExtension E₂.isMinimalExtension
        E₃.isMinimalExtension E₁.isInvariant_invariantRoot E₂.isInvariant_invariantRoot)
    exact classEquiv.injective ((map_mul classEquiv.mulEquiv _ _).trans h₃.symm)
  · have h₁ : E.invariantRoot = 1 := invariantRoot_eq
      ((isInvariant_ofBraided_sVec_of_isInherited (DrinfeldCenter.isInherited ℂ SVec.1)
        ).of_isEquivalentExtension hE)
    exact classEquiv.injective (h₁.trans (map_one classEquiv.mulEquiv).symm)
  · exact ⟨(classEquiv.mulEquiv.trans (zmodCyclicMulEquiv (rootsOfUnity.isCyclic ℂ 16)).symm).trans
      (AddEquiv.toMultiplicative
        (ZMod.ringEquivCongr (Complex.card_rootsOfUnity 16)).toAddEquiv)⟩

end MinimalExtension

end TensorCat
