/-
A non-degenerate braided fusion category with two Picard classes: the lines of `ℤ/3`.
-/
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.TensorCat.Picard.PicardComparison
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Inversion on the lines of `ℤ/3`

Complex vector spaces graded by `ℤ/3`, braided by `c(a, b) = ω^(ab)` for a primitive cube root of
unity `ω`, form a non-degenerate braided fusion category.  Inversion of the group preserves `c`
and gives a braided autoequivalence which is not isomorphic to the identity; so there are two
classes of invertible module categories.

## Main results

* `TensorCat.InversionExample.lines`: the category.
* `TensorCat.InversionExample.exists_picardClasses_ne`: two different Picard classes.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal groupCohomology

namespace TensorCat.InversionExample

/-- The primitive cube root of unity, as a unit. -/
def root : ℂˣ :=
  ((Complex.isPrimitiveRoot_exp 3 (by norm_num)).isUnit (by norm_num)).unit

theorem isPrimitiveRoot_root : IsPrimitiveRoot root 3 :=
  IsPrimitiveRoot.coe_units_iff.1 (Complex.isPrimitiveRoot_exp 3 (by norm_num))

/-- The character `a ↦ ω^a` of `ℤ/3`. -/
def character : AddChar (ZMod 3) ℂˣ :=
  AddChar.zmodChar 3 isPrimitiveRoot_root.pow_eq_one

/-- The braiding `c(a, b) = ω^(ab)`, as an abelian 3-cocycle. -/
def cocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 3)) ℂˣ :=
  mulAbelianCocycles₃.ofBicharacter (fun a b => character (a.toAdd * b.toAdd))
    (fun a b d => by rw [toAdd_mul, add_mul, AddChar.map_add_eq_mul])
    (fun a b d => by rw [toAdd_mul, mul_add, AddChar.map_add_eq_mul])

/-- The pairing `c(g, h) c(h, g)` is non-degenerate. -/
theorem cocycle_nondegenerate (g : Multiplicative (ZMod 3))
    (h : ∀ a, cocycle.1.2 g a * cocycle.1.2 a g = 1) : g = 1 := by
  have e := h (Multiplicative.ofAdd 1)
  change character (g.toAdd * 1) * character (1 * g.toAdd) = 1 at e
  rw [mul_one, one_mul, ← AddChar.map_add_eq_mul, character, AddChar.zmodChar_apply,
    isPrimitiveRoot_root.pow_eq_one_iff_dvd] at e
  clear h
  revert e g
  decide

/-- The category of lines of `ℤ/3`. -/
abbrev lines : FinTensorCat.{0, 0, 1} ℂ :=
  FinTensorCat.vecG ℂ (mulAbelianCocycles₃.toCocycle cocycle)

/-- The braiding of the cocycle. -/
@[implicit_reducible] def linesBraided : BraidedCategory lines.carrier :=
  inferInstanceAs (BraidedCategory (VecG ℂ (mulAbelianCocycles₃.toCocycle cocycle)))

theorem lines_isFusion : IsFusion ℂ lines.carrier :=
  VecG.isFusion

theorem lines_isSemisimple : IsSemisimple lines.carrier :=
  lines_isFusion.toIsMultifusion.toIsSemisimple

attribute [local instance] linesBraided lines_isFusion lines_isSemisimple

theorem lines_hasTrivialMugerCenter : HasTrivialMugerCenter lines.carrier :=
  VecG.hasTrivialMugerCenter cocycle_nondegenerate

/-- Inversion, compatible with the cocycle. -/
def inversion : VecG.AbelianCocycleHom cocycle cocycle where
  toMonoidHom := (MulEquiv.inv (Multiplicative (ZMod 3))).toMonoidHom
  map_cocycle _ _ _ := rfl
  map_braid a b := by
    change character (-a.toAdd * -b.toAdd) = character (a.toAdd * b.toAdd)
    rw [neg_mul_neg]

/-- The functor of inversion. -/
abbrev inversionFunctor : lines.carrier ⥤ lines.carrier :=
  VecG.pushforward inversion.toCocycleHom

/-- The braided autoequivalence of inversion. -/
def inversionAut : BraidedAutGroupoid ℂ lines.carrier :=
  letI : inversionFunctor.Monoidal := VecG.pushforward_monoidal inversion.toCocycleHom
  ⟨⟨LaxMonoidalFunctor.of inversionFunctor, by
    have hs : inversionFunctor.EssSurj := ⟨fun X =>
      (VecG.essImage_pushforward_iff _ X).2 fun i => ⟨(X.deg i)⁻¹, inv_inv _⟩⟩
    have hfaith : inversionFunctor.Faithful := VecG.pushforward_faithful _
    have hf : inversionFunctor.Full := VecG.pushforward_full _ (MulEquiv.inv _).injective
    exact ⟨⟨inferInstanceAs (IsIso (ε inversionFunctor)),
        fun X Y => inferInstanceAs (IsIso (μ inversionFunctor X Y))⟩,
      ⟨VecG.pushforward_additive _, VecG.pushforward_linear _⟩,
      ({} : inversionFunctor.IsEquivalence), fun X Y => VecG.push_braided inversion X Y⟩⟩⟩

/-- Inversion is not isomorphic to the identity. -/
theorem inversionAut_ne_one : toSkeleton inversionAut ≠ toSkeleton (𝟙_ _) := by
  intro h
  obtain ⟨i⟩ := _root_.Quotient.exact h
  let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  have j := (ObjectProperty.ι _).mapIso i.hom.iso
  have f : inversionAut.of.obj.toFunctor ≅
      (𝟙_ (BraidedAutGroupoid ℂ lines.carrier)).of.obj.toFunctor :=
    ⟨j.hom.hom, j.inv.hom, congrArg (fun t => t.hom) j.hom_inv_id,
      congrArg (fun t => t.hom) j.inv_hom_id⟩
  have e : VecG.single ℂ (mulAbelianCocycles₃.toCocycle cocycle) g⁻¹ ≅
      VecG.single ℂ (mulAbelianCocycles₃.toCocycle cocycle) g :=
    f.app (VecG.single ℂ (mulAbelianCocycles₃.toCocycle cocycle) g)
  obtain ⟨i', hj⟩ := VecG.exists_deg_eq_of_iso e PUnit.unit
  exact absurd (show g⁻¹ = g from hj) (by decide)

/-- **Two Picard classes.** -/
theorem exists_picardClasses_ne :
    ∃ (C : FinTensorCat.{0, 0, 1} ℂ) (_ : BraidedCategory C.carrier) (_ : IsSemisimple C.carrier)
      (x y : PicardClasses ℂ C), x ≠ y := by
  refine ⟨lines, linesBraided, lines_isSemisimple, (picardClassesEquiv lines_hasTrivialMugerCenter).symm (toSkeleton inversionAut),
    (picardClassesEquiv lines_hasTrivialMugerCenter).symm (toSkeleton (𝟙_ _)), fun e => ?_⟩
  exact inversionAut_ne_one ((Equiv.injective _) e)

end TensorCat.InversionExample

end
