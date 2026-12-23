import Canon.Lemmas.ModularExtension.Sixteen.CenterInvariant
import Canon.Lemmas.ModularExtension.Sixteen.ProductLaws
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The group of the classes of modular extensions of super vector spaces

A modular extension `E` of the category `sVec` of super vector spaces has exactly one braiding
invariant, a sixteenth root of unity `TensorCat.Sixteen.invariant E`.  Two modular extensions
have the same class in `Mext(sVec)` exactly when they have the same invariant, every sixteenth
root of unity is the invariant of a modular extension, and the invariant of a product over
`sVec` is the product of the invariants.  So the invariant is a bijection of `Mext(sVec)` onto
the group of the sixteenth roots of unity, and the group law transported along it is the only
group law on `Mext(sVec)` whose products are the classes of the products over `sVec`.

## Main definitions and results

* `TensorCat.Sixteen.invariant`: the braiding invariant of a modular extension of `sVec`.
* `TensorCat.Sixteen.mk_eq_mk_iff_invariant_eq`: the invariant separates the classes.
* `TensorCat.Sixteen.classEquiv`: the invariant, as a bijection of `Mext(sVec)` onto the
  sixteenth roots of unity.
* `TensorCat.Sixteen.classCommGroup`: the commutative group law on `Mext(sVec)` transported
  along the invariant (a definition, not an instance).
* `TensorCat.Sixteen.mk_mul_mk_eq_of_isProductOverSVec`: for that law the product of two
  classes is the class of any product over `sVec` of their extensions.
* `TensorCat.Sixteen.mk_eq_one_of_isEquivalentExtension_ofBraided`: its identity is the class
  of the extensions equivalent to the Drinfeld centre of `sVec` with its canonical embedding.
* `TensorCat.Sixteen.commGroup_eq_classCommGroup`: it is the only such group law.
-/

namespace TensorCat

namespace Sixteen

open CategoryTheory

/-- The braiding invariant of a modular extension of the category of super vector spaces: the
number `ξ` with `TensorCat.Sixteen.IsInvariant E.ι ξ`, which exists and is unique because the
extension is minimal. -/
noncomputable def invariant (E : ModularExtension SVec.1) : ℂ :=
  E.isMinimalExtension.exists_isInvariant.choose

/-- The invariant of a modular extension of `sVec` is a braiding invariant of it. -/
theorem isInvariant_invariant (E : ModularExtension SVec.1) : IsInvariant E.ι (invariant E) :=
  E.isMinimalExtension.exists_isInvariant.choose_spec

/-- A braiding invariant of a modular extension of `sVec` is its invariant. -/
theorem invariant_eq_of_isInvariant {E : ModularExtension SVec.1} {ξ : ℂ}
    (h : IsInvariant E.ι ξ) : invariant E = ξ :=
  E.isMinimalExtension.isInvariant_unique (isInvariant_invariant E) h

/-- The invariant of a modular extension of `sVec` is a sixteenth root of unity. -/
theorem invariant_pow_sixteen (E : ModularExtension SVec.1) : invariant E ^ 16 = 1 :=
  E.isMinimalExtension.pow_sixteen_of_isInvariant (isInvariant_invariant E)

/-- Modular extensions of `sVec` that are equivalent as extensions have the same invariant. -/
theorem invariant_eq_of_isEquivalentExtension {E₁ E₂ : ModularExtension SVec.1}
    (h : IsEquivalentExtension E₁.ι E₂.ι) : invariant E₁ = invariant E₂ :=
  (invariant_eq_of_isInvariant ((isInvariant_invariant E₁).of_isEquivalentExtension h)).symm

/-- The invariant of the standard modular extension of a sixteenth root of unity `ξ` is
`ξ`. -/
theorem invariant_std (ξ : {ξ : ℂ // ξ ^ 16 = 1}) : invariant (std ξ) = ξ :=
  invariant_eq_of_isInvariant (hasType_std ξ).isInvariant

/-- Two modular extensions of `sVec` have the same class in `Mext(sVec)` exactly when they have
the same invariant. -/
theorem mk_eq_mk_iff_invariant_eq (E₁ E₂ : ModularExtension SVec.1) :
    Mext.mk E₁ = Mext.mk E₂ ↔ invariant E₁ = invariant E₂ :=
  ⟨fun h => (invariant_eq_of_isInvariant ((isInvariant_invariant E₁).of_mk_eq h)).symm,
    fun h => mk_eq_mk_of_isInvariant (isInvariant_invariant E₁) (h ▸ isInvariant_invariant E₂)⟩

/-- Two modular extensions of `sVec` have the same class in `Mext(sVec)` exactly when they are
equivalent as extensions, by a braided equivalence that need not be unitary. -/
theorem mk_eq_mk_iff_isEquivalentExtension (E₁ E₂ : ModularExtension SVec.1) :
    Mext.mk E₁ = Mext.mk E₂ ↔ IsEquivalentExtension E₁.ι E₂.ι :=
  ⟨ModularExtension.isEquivalentExtension_of_mk_eq, fun h =>
    (mk_eq_mk_iff_invariant_eq E₁ E₂).2 (invariant_eq_of_isEquivalentExtension h)⟩

/-- The invariant of a product over `sVec` of two modular extensions of `sVec` is the product
of their invariants. -/
theorem invariant_eq_mul_of_isProductOverSVec {E₁ E₂ E₃ : ModularExtension SVec.1}
    (h : IsProductOverSVec E₁ E₂ E₃) : invariant E₃ = invariant E₁ * invariant E₂ :=
  invariant_eq_of_isInvariant
    (isInvariant_mul_of_isProductOverSVec h (isInvariant_invariant E₁) (isInvariant_invariant E₂))

/-- The invariant of a class of modular extensions of `sVec`, as a sixteenth root of unity. -/
noncomputable def classInvariant : Mext SVec.1 → rootsOfUnity 16 ℂ :=
  Quot.lift (fun E => rootsOfUnity.mkOfPowEq (invariant E) (invariant_pow_sixteen E))
    (fun _ _ h => by
      simp only [invariant_eq_of_isEquivalentExtension h.isEquivalentExtension])

/-- The invariant of the class of a modular extension of `sVec` is its invariant. -/
theorem classInvariant_mk (E : ModularExtension SVec.1) :
    ((classInvariant (Mext.mk E) : ℂˣ) : ℂ) = invariant E :=
  rfl

/-- The invariant is a bijection of `Mext(sVec)` onto the sixteenth roots of unity: it
separates the classes, and the root `ξ` is the invariant of the standard extension of `ξ`. -/
theorem classInvariant_bijective : Function.Bijective classInvariant := by
  constructor
  · intro x y h
    induction x using Quot.ind with | _ E₁ => ?_
    induction y using Quot.ind with | _ E₂ => ?_
    refine (mk_eq_mk_iff_invariant_eq E₁ E₂).2 ?_
    have h' := congrArg (fun ζ : rootsOfUnity 16 ℂ => ((ζ : ℂˣ) : ℂ)) h
    exact h'
  · intro ζ
    have hζ : ((ζ : ℂˣ) : ℂ) ^ 16 = 1 := by
      have h := ζ.2
      rw [mem_rootsOfUnity] at h
      rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
    refine ⟨Mext.mk (std ⟨_, hζ⟩), Subtype.ext (Units.ext ?_)⟩
    rw [classInvariant_mk, invariant_std]

/-- The invariant, as a bijection of `Mext(sVec)` onto the sixteenth roots of unity. -/
noncomputable def classEquiv : Mext SVec.1 ≃ rootsOfUnity 16 ℂ :=
  Equiv.ofBijective classInvariant classInvariant_bijective

/-- The commutative group law on `Mext(sVec)` transported from the group of the sixteenth
roots of unity along the invariant: the product of two classes is the class whose invariant is
the product of their invariants. -/
noncomputable abbrev classCommGroup : CommGroup (Mext SVec.1) :=
  classEquiv.commGroup

/-- The invariant, as an isomorphism of `Mext(sVec)` with the transported group law onto the
group of the sixteenth roots of unity. -/
noncomputable def classMulEquiv :
    letI := classCommGroup
    Mext SVec.1 ≃* rootsOfUnity 16 ℂ :=
  letI := classCommGroup
  classEquiv.mulEquiv

section

attribute [local instance] classCommGroup

/-- The invariant of the class of a modular extension, read through the isomorphism. -/
theorem classMulEquiv_mk (E : ModularExtension SVec.1) :
    ((classMulEquiv (Mext.mk E) : ℂˣ) : ℂ) = invariant E :=
  rfl

/-- For the transported group law, a class is the product of two classes exactly when its
invariant is the product of their invariants. -/
theorem mk_mul_mk_eq_iff (E₁ E₂ E₃ : ModularExtension SVec.1) :
    Mext.mk E₁ * Mext.mk E₂ = Mext.mk E₃ ↔ invariant E₃ = invariant E₁ * invariant E₂ := by
  rw [← classMulEquiv.injective.eq_iff, map_mul, Subtype.ext_iff, Units.ext_iff, eq_comm]
  exact Iff.rfl

/-- For the transported group law, the product of the classes of two modular extensions of
`sVec` is the class of any product of them over `sVec`. -/
theorem mk_mul_mk_eq_of_isProductOverSVec {E₁ E₂ E₃ : ModularExtension SVec.1}
    (h : IsProductOverSVec E₁ E₂ E₃) : Mext.mk E₁ * Mext.mk E₂ = Mext.mk E₃ :=
  (mk_mul_mk_eq_iff E₁ E₂ E₃).2 (invariant_eq_mul_of_isProductOverSVec h)

/-- For the transported group law, the class of `E₃` is the product of the classes of `E₁` and
`E₂` exactly when `E₃` is a product of `E₁` and `E₂` over `sVec`. -/
theorem mk_mul_mk_eq_iff_isProductOverSVec (E₁ E₂ E₃ : ModularExtension SVec.1) :
    Mext.mk E₁ * Mext.mk E₂ = Mext.mk E₃ ↔ IsProductOverSVec E₁ E₂ E₃ := by
  rw [mk_mul_mk_eq_iff]
  exact (isProductOverSVec_iff_of_isInvariant (isInvariant_invariant E₁)
    (isInvariant_invariant E₂) (isInvariant_invariant E₃)).symm

/-- For the transported group law, the class of a modular extension of `sVec` is the identity
exactly when its invariant is `1`. -/
theorem mk_eq_one_iff (E : ModularExtension SVec.1) : Mext.mk E = 1 ↔ invariant E = 1 := by
  rw [← classMulEquiv.injective.eq_iff, map_one, Subtype.ext_iff, Units.ext_iff]
  exact Iff.rfl

/-- For the transported group law, the identity of `Mext(sVec)` is the class of every modular
extension that is equivalent, as an extension, to the Drinfeld centre of `sVec` with its
canonical embedding, for any additive and linear structure of the centre inherited from `sVec`:
the invariant of the centre is `1`. -/
theorem mk_eq_one_of_isEquivalentExtension_ofBraided [Preadditive (DrinfeldCenter SVec.1)]
    [Linear ℂ (DrinfeldCenter SVec.1)] (hZ : DrinfeldCenter.IsInherited ℂ SVec.1)
    (E : ModularExtension SVec.1)
    (h : IsEquivalentExtension (DrinfeldCenter.ofBraided SVec.1) E.ι) : Mext.mk E = 1 :=
  (mk_eq_one_iff E).2 (invariant_eq_of_isInvariant
    ((isInvariant_ofBraided_sVec_of_isInherited hZ).of_isEquivalentExtension h))

/-- For the transported group law, the class of the standard extension of a sixteenth root of
unity `ξ` is the identity exactly when `ξ = 1`. -/
theorem mk_std_eq_one_iff (ξ : {ξ : ℂ // ξ ^ 16 = 1}) : Mext.mk (std ξ) = 1 ↔ ξ.1 = 1 := by
  rw [mk_eq_one_iff, invariant_std]

/-- The class of the standard extension of the product of two sixteenth roots of unity is the
product of the classes of their standard extensions. -/
theorem mk_std_mul_mk_std (ξ₁ ξ₂ ξ₃ : {ξ : ℂ // ξ ^ 16 = 1}) (h : ξ₃.1 = ξ₁.1 * ξ₂.1) :
    Mext.mk (std ξ₁) * Mext.mk (std ξ₂) = Mext.mk (std ξ₃) := by
  rw [mk_mul_mk_eq_iff, invariant_std, invariant_std, invariant_std, h]

/-- The order of the class of a modular extension of `sVec` in the transported group is the
multiplicative order of its invariant. -/
theorem orderOf_mk (E : ModularExtension SVec.1) : orderOf (Mext.mk E) = orderOf (invariant E) := by
  rw [← classMulEquiv.orderOf_eq, ← Subgroup.orderOf_coe, ← orderOf_units]
  rfl

/-- `Mext(sVec)` with the transported group law is cyclic of order sixteen: it is isomorphic
to the group `ℤ/16`. -/
theorem nonempty_mulEquiv_zmod_sixteen : Nonempty (Mext SVec.1 ≃* Multiplicative (ZMod 16)) := by
  have hcard : Nat.card (rootsOfUnity 16 ℂ) = 16 := Complex.card_rootsOfUnity 16
  exact ⟨(classMulEquiv.trans (zmodCyclicMulEquiv (rootsOfUnity.isCyclic ℂ 16)).symm).trans
    (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hcard).toAddEquiv)⟩

open Classical in
/-- The identity does not determine the group law of `Mext(sVec)`.  The group law carried from
the transported one along the transposition of the classes of the standard extensions of `-1`
and of `i` has the same identity, and for it the square of the class of the standard extension
of `-1` is the class of the standard extension of `i`, which is not the identity. -/
theorem exists_commGroup_one_eq_and_mul_ne (ξ : {ξ : ℂ // ξ ^ 16 = 1}) (hξ : ξ.1 = -1) :
    ∃ G : CommGroup (Mext SVec.1), G.one = classCommGroup.one ∧
      G.mul (Mext.mk (std ξ)) (Mext.mk (std ξ)) ≠ G.one := by
  have hI : Complex.I ^ 16 = 1 := by
    rw [show (16 : ℕ) = 4 * 4 from rfl, pow_mul, Complex.I_pow_four, one_pow]
  have h1a : (1 : Mext SVec.1) ≠ Mext.mk (std ξ) := fun h => by
    have h2 := (mk_std_eq_one_iff ξ).1 h.symm
    rw [hξ] at h2
    norm_num at h2
  have h1b : (1 : Mext SVec.1) ≠ Mext.mk (std ⟨Complex.I, hI⟩) := fun h => by
    have h2 : Complex.I = 1 := (mk_std_eq_one_iff ⟨Complex.I, hI⟩).1 h.symm
    have h3 := congrArg Complex.im h2
    rw [Complex.I_im, Complex.one_im] at h3
    exact one_ne_zero h3
  have hbb : Mext.mk (std ⟨Complex.I, hI⟩) * Mext.mk (std ⟨Complex.I, hI⟩) = Mext.mk (std ξ) :=
    mk_std_mul_mk_std _ _ _ (by rw [hξ]; exact Complex.I_mul_I.symm)
  have hone : (Equiv.swap (Mext.mk (std ξ)) (Mext.mk (std ⟨Complex.I, hI⟩))).symm 1 = 1 := by
    rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne h1a h1b]
  refine ⟨(Equiv.swap (Mext.mk (std ξ)) (Mext.mk (std ⟨Complex.I, hI⟩))).commGroup, hone, ?_⟩
  change (Equiv.swap (Mext.mk (std ξ)) (Mext.mk (std ⟨Complex.I, hI⟩))).symm
      (Equiv.swap (Mext.mk (std ξ)) (Mext.mk (std ⟨Complex.I, hI⟩)) (Mext.mk (std ξ)) *
        Equiv.swap (Mext.mk (std ξ)) (Mext.mk (std ⟨Complex.I, hI⟩)) (Mext.mk (std ξ))) ≠
    (Equiv.swap (Mext.mk (std ξ)) (Mext.mk (std ⟨Complex.I, hI⟩))).symm 1
  rw [Equiv.swap_apply_left, hbb, Equiv.symm_swap, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne h1a h1b]
  exact fun h => h1b h.symm

end

/-- The standard extensions of two sixteenth roots of unity have the same class in
`Mext(sVec)` exactly when the roots are equal. -/
theorem mk_std_eq_mk_std_iff (ξ₁ ξ₂ : {ξ : ℂ // ξ ^ 16 = 1}) :
    Mext.mk (std ξ₁) = Mext.mk (std ξ₂) ↔ ξ₁.1 = ξ₂.1 := by
  rw [mk_eq_mk_iff_invariant_eq, invariant_std, invariant_std]

/-- The transported group law is the only commutative group law on `Mext(sVec)` for which the
product of two classes is the class of the products over `sVec` of their extensions: any two
modular extensions of `sVec` have a product over `sVec`. -/
theorem commGroup_eq_classCommGroup [G : CommGroup (Mext SVec.1)]
    (h : ∀ E₁ E₂ E₃ : ModularExtension SVec.1, IsProductOverSVec E₁ E₂ E₃ →
      Mext.mk E₁ * Mext.mk E₂ = Mext.mk E₃) : G = classCommGroup := by
  refine CommGroup.ext ?_
  funext x y
  induction x using Quot.ind with | _ E₁ => ?_
  induction y using Quot.ind with | _ E₂ => ?_
  obtain ⟨E₃, h₃⟩ := exists_isProductOverSVec E₁ E₂
  exact (h E₁ E₂ E₃ h₃).trans
    (letI := classCommGroup; (mk_mul_mk_eq_of_isProductOverSVec h₃).symm)

end Sixteen

end TensorCat
