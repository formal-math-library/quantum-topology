import Canon.Other.Proofs.Category.ModularExtension
import Canon.Other.Proofs.Lemmas.Category.Center.UnitaryModel
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddCharacter
import Canon.Other.Proofs.Lemmas.Category.Rigidity.MonoidalFunctorPairing

/-!
# Odd ambients from odd objects of the centre

A super-modular category sits in its Drinfeld centre, which has a unitary modular model with
positive dimensions; an odd simple object of the centre that is self-dual up to the fermion and
not fixed by it so gives an odd ambient, and there is one.

## Main statements

* `Canon.IsSuperModular.nonempty_oddAmbient`
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace Canon

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [RibbonCategory B]

/-- An odd object of the centre of a super-modular category gives an odd ambient. -/
theorem nonempty_oddAmbient_of_center (hB : IsSuperModular B) {f : B} (hf : IsFermion f)
    (hfm : muegerCentre B f)
    (heq : ∀ b : B, Simple b → muegerCentre B b → Nonempty (b ≅ 𝟙_ B) ∨ Nonempty (b ≅ f))
    (x : DrinfeldCenter B) (hx : Simple x)
    (hmon : (β_ x ((DrinfeldCenter.ofBraided B).obj f)).hom ≫
      (β_ ((DrinfeldCenter.ofBraided B).obj f) x).hom = -𝟙 _)
    (hfix : ¬ Nonempty (x ⊗ (DrinfeldCenter.ofBraided B).obj f ≅ x))
    (hdual : Nonempty ((xᘁ : DrinfeldCenter B) ≅ x) ∨
      Nonempty ((xᘁ : DrinfeldCenter B) ≅ x ⊗ (DrinfeldCenter.ofBraided B).obj f)) :
    Nonempty (OddAmbient B) := by
  have := hB.1
  have : IsSpherical B := RibbonCategory.isSpherical
  obtain ⟨U, hU, -⟩ := hB.2.1.exists_isPositiveDefinite
  obtain ⟨P, _, _, _, _, _, _, _, _, _, E, _, _, _, hE, hmod, hpos, hPU⟩ :=
    DrinfeldCenter.exists_unitaryModel hU hB.2.2.1
  have := hmod.toIsFusionCategory
  obtain ⟨UP, hUP, -⟩ := hPU.exists_isPositiveDefinite
  have : (DrinfeldCenter.ofBraided B).Additive := ⟨fun {_ _ _ _} => DrinfeldCenter.hom_ext rfl⟩
  have : (DrinfeldCenter.ofBraided B).Linear ℂ := ⟨fun _ _ => DrinfeldCenter.hom_ext rfl⟩
  let F := (DrinfeldCenter.ofBraided B).obj f
  let _ := mapExactPairing E x (xᘁ : DrinfeldCenter B)
  let d : E.obj (xᘁ : DrinfeldCenter B) ≅ ((E.obj x)ᘁ : P) :=
    rightDualIso inferInstance HasRightDual.exact
  refine ⟨{ carrier := P
            unitary := UP
            isPositiveDefinite := hUP
            hasPositiveDimensions := hpos
            incl := DrinfeldCenter.ofBraided B ⋙ E
            fermion := f
            isFermion_fermion := hf
            muegerCentre_fermion := hfm
            eq_or_of_muegerCentre := heq
            odd := E.obj x
            simple_odd := simple_obj E x
            monodromy_odd := ?_
            not_iso_odd := fun ⟨i⟩ => hfix ⟨E.preimageIso ((Functor.Monoidal.μIso E x F).symm ≪≫ i)⟩
            dual_odd := ?_ }⟩
  · show (β_ (E.obj x) (E.obj F)).hom ≫ (β_ (E.obj F) (E.obj x)).hom = -𝟙 (E.obj x ⊗ E.obj F)
    have h := congrArg E.map hmon
    rw [E.map_comp, Functor.map_braiding E, Functor.map_braiding E, E.map_neg, E.map_id] at h
    rw [← cancel_epi (δ E x F), ← cancel_mono (μ E x F)]
    simpa using h
  · exact hdual.imp (fun ⟨i⟩ => ⟨d.symm ≪≫ E.mapIso i⟩)
      fun ⟨i⟩ => ⟨d.symm ≪≫ E.mapIso i ≪≫ (Functor.Monoidal.μIso E x F).symm⟩

/-- A super-modular category sits in a unitary modular category with an odd simple object that is
self-dual up to the fermion and not fixed by it. -/
theorem IsSuperModular.nonempty_oddAmbient (hB : IsSuperModular B) : Nonempty (OddAmbient B) := by
  obtain ⟨f, hf, hfm, heq⟩ := hB.2.2.2
  have := hB.1
  obtain ⟨x, hx, hmon, hfix, hdual⟩ := hf.exists_odd_selfDual_center hB.2.2.1 hfm heq
  exact nonempty_oddAmbient_of_center hB hf hfm heq x hx hmon hfix hdual

end Canon

end
