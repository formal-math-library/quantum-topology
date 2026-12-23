/-
The vector spaces graded by the group with two elements, as an extension of the vector spaces.
-/
import Canon.Lemmas.GroupCohomology.NormalisedThreeCocycle
import Canon.Lemmas.TensorCat.GradedExtension.CocycleTwist
import Canon.Lemmas.TensorCat.SubcategoryLift
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Lemmas.TensorCat.VecG.Pushforward
import Canon.Lemmas.TensorCat.VecG.CenterLift
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.TensorCat.TC.Vect
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# An extension with a twist that is not trivial

* `TensorCat.SignTwistExample.gradedBy`: the complex vector spaces graded by a finite group, an
  extension of those graded by the trivial group; `extension` is the case of `ℤ/2`.
* `TensorCat.SignTwistExample.sign`: the unital 3-cocycle that is `-1` at three generators only;
  `sign_class_ne_zero`: its class is not zero.
-/

noncomputable section

namespace TensorCat.SignTwistExample

open CategoryTheory MonoidalCategory groupCohomology

/-- The group with two elements. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The vector spaces, as those graded by the trivial group. -/
abbrev base : FinTensorCat.{0, 0, 1} ℂ :=
  FinTensorCat.vecG ℂ (1 : mulCocycles₃ PUnit.{1} ℂˣ)

section OfGroup

variable (G : Type) [Group G] [Finite G]

/-- The inclusion of the objects of degree one. -/
abbrev inclHom : VecG.CocycleHom (1 : mulCocycles₃ PUnit.{1} ℂˣ) (1 : mulCocycles₃ G ℂˣ) :=
  ⟨1, fun _ _ _ => rfl⟩

/-- The grading by the degree. -/
abbrev degrees : Grading G (FinTensorCat.vecG ℂ (1 : mulCocycles₃ G ℂˣ)).carrier :=
  VecG.gradingOfHom (MonoidHom.id G)

/-- The inclusion of the objects of degree one, as a functor of the tensor categories. -/
def push : base.carrier ⥤ (FinTensorCat.vecG ℂ (1 : mulCocycles₃ G ℂˣ)).carrier :=
  VecG.pushforward (inclHom G)

instance : (push G).Monoidal := inferInstanceAs (VecG.pushforward (inclHom G)).Monoidal
instance : (push G).Additive := inferInstanceAs (VecG.pushforward (inclHom G)).Additive
instance : (push G).Linear ℂ := inferInstanceAs ((VecG.pushforward (inclHom G)).Linear ℂ)
instance : (push G).Faithful := inferInstanceAs (VecG.pushforward (inclHom G)).Faithful

theorem push_mem (X : base.carrier) : (degrees G).component 1 ((push G).obj X) := fun _ => rfl

/-- The complex vector spaces graded by a finite group extend those graded by the trivial group. -/
def gradedBy : GradedExtension base G :=
  letI := SubcategoryLift.monoidal ((degrees G).component 1) (push G) (push_mem G)
  haveI := SubcategoryLift.additive ((degrees G).component 1) (push G) (push_mem G)
  haveI := SubcategoryLift.linear (k := ℂ) ((degrees G).component 1) (push G) (push_mem G)
  haveI : (push G).Full := VecG.pushforward_full (inclHom G) fun _ _ _ => rfl
  haveI : (((degrees G).component 1).lift (push G) (push_mem G)).EssSurj := ⟨fun Y => by
    obtain ⟨X, ⟨e⟩⟩ := (VecG.essImage_pushforward_iff (inclHom G) Y.obj).2
      fun i => ⟨1, (Y.property i).symm⟩
    exact ⟨X, ⟨((degrees G).component 1).isoMk e⟩⟩⟩
  haveI : (((degrees G).component 1).lift (push G) (push_mem G)).IsEquivalence := { }
  { total := FinTensorCat.vecG ℂ (1 : mulCocycles₃ G ℂˣ)
    isFusion := VecG.isFusion
    grading := degrees G
    isFaithful := (VecG.gradingOfHom_isFaithful_iff _).2 fun a => ⟨a, rfl⟩
    ι := ((degrees G).component 1).lift (push G) (push_mem G)
    ι_isTensorFunctor := IsTensorFunctor.of_isEquivalence _
    ι_isEquivalence := inferInstance }

end OfGroup

/-- The complex vector spaces graded by `ℤ/2` extend those graded by the trivial group. -/
abbrev extension : GradedExtension base Z2 :=
  gradedBy Z2

/-- `-1` at three generators and `1` elsewhere. -/
def sign (a b c : Z2) : ℂˣ :=
  Units.map (Int.castRingHom ℂ).toMonoidHom
    (if a.toAdd = 1 ∧ b.toAdd = 1 ∧ c.toAdd = 1 then -1 else 1)

theorem isUnitalCocycle_sign : IsUnitalCocycle sign where
  isCocycle := fun a b c d => by
    simp only [sign, ← map_mul]
    refine congrArg _ ?_
    revert a b c d
    decide
  map_one_left g h := by simp [sign]
  map_one_mid g h := by simp [sign]
  map_one_right g h := by simp [sign]

/-- The class of the sign is not zero. -/
theorem sign_class_ne_zero :
    π (unitsModule ℂ Z2) 3 (mkCocycle₃ sign isUnitalCocycle_sign.isCocycle) ≠ 0 := by
  intro h
  have h1 : IsMulCocycle₃B fun _ _ _ : Z2 => (1 : ℂˣ) := fun _ _ _ _ => by simp
  have h0 : π (unitsModule ℂ Z2) 3 (mkCocycle₃ _ h1) = 0 := by
    have e : mkCocycle₃ (k := ℂ) (fun _ _ _ : Z2 => (1 : ℂˣ)) h1 = 0 := by
      refine (ModuleCat.mono_iff_injective (iCocycles (unitsModule ℂ Z2) 3)).1 inferInstance ?_
      funext v
      rw [iCocycles_mkCocycle₃, map_zero]
      rfl
    rw [e, map_zero]
  obtain ⟨ψ, hψ⟩ := (π_mkCocycle₃_eq_iff h1 isUnitalCocycle_sign.isCocycle).1 (h0.trans h.symm)
  let g : Z2 := Multiplicative.ofAdd 1
  have hg : g * g = 1 := by decide
  have a := hψ g g g
  have b := hψ g 1 g
  rw [mul_one, one_mul, (isUnitalCocycle_sign.map_one_mid g g)] at b
  rw [hg] at a
  have hv : sign g g g = -1 := by simp [sign, g]
  rw [hv] at a
  have e1 : ψ g 1 = ψ 1 g := by
    have := b
    simp only [one_mul] at this
    rw [mul_inv_rev] at this
    have h2 : ψ g 1 * ψ g g * ((ψ g g)⁻¹ * (ψ 1 g)⁻¹) = ψ g 1 * (ψ 1 g)⁻¹ := by group
    exact mul_inv_eq_one.1 (h2.symm.trans this.symm)
  have e2 : (-1 : ℂˣ) = 1 := by
    rw [a, e1]
    simp
  exact absurd (congrArg (fun u : ℂˣ => (u : ℂ)) e2) (by norm_num)

end TensorCat.SignTwistExample

end
