/-
Inversion on the lines of `ℤ/3` as a functor of crossed categories over the trivial group.
-/
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.TensorCat.GCrossed.SelfExtension
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
import Mathlib.Analysis.Complex.Basic

/-!
# Inversion as a functor of crossed categories

Complex vector spaces graded by `ℤ/3` with the trivial braiding, all in degree `1` over the
trivial group.

* `TensorCat.InversionHom.linesTotal`: this crossed fusion category.
* `TensorCat.InversionHom.inversionHom`: inversion of degrees, an equivalence of it
  (`inversionHom_isEquivalence`) that moves a line (`isEmpty_inversionHom_fixes`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology

namespace TensorCat.InversionHom

/-- The trivial abelian cocycle on `ℤ/3`. -/
def cocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 3)) ℂˣ :=
  mulAbelianCocycles₃.ofBicharacter (fun _ _ => 1) (fun _ _ _ => (one_mul 1).symm)
    (fun _ _ _ => (one_mul 1).symm)

/-- The lines of `ℤ/3`. -/
abbrev Lines : Type 1 := VecG ℂ (mulAbelianCocycles₃.toCocycle cocycle)

instance : IsFusion ℂ Lines := VecG.isFusion

instance : MonoidalPreadditive Lines := IsMultitensor.monoidalPreadditiveB (k := ℂ)

/-- The lines of `ℤ/3`, all in degree `1`, over the trivial group. -/
abbrev linesTotal : BraidedGCrossedFusion.{0, 0, 0, 1} ℂ PUnit.{1} where
  carrier := Lines
  isFusion := inferInstance
  crossed := BraidedGCrossed.overPUnit ℂ Lines

/-- The unit line is not zero. -/
theorem linesUnit_not_isZero : ¬ IsZero (𝟙_ Lines) := fun hz =>
  one_ne_zero ((inferInstance : IsFusion ℂ Lines).unit_end.1 (a₁ := 1) (a₂ := 0)
    (hz.eq_of_src _ _))

/-- Inversion of degrees. -/
def inversion : VecG.AbelianCocycleHom cocycle cocycle where
  toMonoidHom := (MulEquiv.inv (Multiplicative (ZMod 3))).toMonoidHom
  map_cocycle _ _ _ := rfl
  map_braid _ _ := rfl

/-- The functor of inversion. -/
abbrev inversionFunctor : Lines ⥤ Lines :=
  VecG.pushforward inversion.toCocycleHom

theorem inversionFunctor_isEquivalence : inversionFunctor.IsEquivalence :=
  have : inversionFunctor.EssSurj := ⟨fun X =>
    (VecG.essImage_pushforward_iff _ X).2 fun i => ⟨(X.deg i)⁻¹, inv_inv _⟩⟩
  have : inversionFunctor.Faithful := VecG.pushforward_faithful _
  have : inversionFunctor.Full := VecG.pushforward_full _ (MulEquiv.inv _).injective
  {}

instance : inversionFunctor.Monoidal := VecG.pushforward_monoidal inversion.toCocycleHom

instance : inversionFunctor.Braided := VecG.pushforward_braided inversion

/-- Inversion as a functor of crossed categories. -/
def inversionHom : BraidedGCrossed.Hom linesTotal.crossed linesTotal.crossed :=
  have := inversionFunctor_isEquivalence
  BraidedGCrossed.overPUnitHom inversionFunctor
    ⟨VecG.pushforward_additive _, VecG.pushforward_linear _, inferInstance, inferInstance,
      inferInstance⟩

theorem inversionHom_isEquivalence : inversionHom.functor.IsEquivalence :=
  inversionFunctor_isEquivalence

/-- Inversion moves the line of a generator. -/
theorem isEmpty_inversionHom_fixes :
    IsEmpty ((BraidedGCrossed.overPUnitEmb ℂ Lines ⋙
        (linesTotal.crossed.grading.component 1).ι) ⋙ inversionHom.functor ≅
      BraidedGCrossed.overPUnitEmb ℂ Lines ⋙ (linesTotal.crossed.grading.component 1).ι) := by
  refine ⟨fun θ => ?_⟩
  let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  have e : VecG.single ℂ (mulAbelianCocycles₃.toCocycle cocycle) g⁻¹ ≅
      VecG.single ℂ (mulAbelianCocycles₃.toCocycle cocycle) g :=
    θ.app (VecG.single ℂ (mulAbelianCocycles₃.toCocycle cocycle) g)
  obtain ⟨i, hi⟩ := VecG.exists_deg_eq_of_iso e PUnit.unit
  exact absurd (show g⁻¹ = g from hi) (by decide)

end TensorCat.InversionHom

end
