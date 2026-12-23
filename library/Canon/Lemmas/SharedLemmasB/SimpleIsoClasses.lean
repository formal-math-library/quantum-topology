import Canon.CategoryTheory.Abelian.LocallyFinite.Socle
import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Canon.Lemmas.Grothendieck.Multiplicity
import Canon.Lemmas.Grothendieck.PrincipalIdealDomain
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.JordanHolder
import Canon.Lemmas.TensorCat.PrimeCyclicProduct

/-!
# Simple objects up to isomorphism and their classes in the Grothendieck ring

Every isomorphism class of objects of a monoidal category has a class in the Grothendieck ring.

## Main results

* `SharedLemmasB.SimpleIsoClasses.image_ringClass`: the isomorphism classes of simple objects go onto
  the classes of simple objects in the ring.
* `SharedLemmasB.SimpleIsoClasses.bijOn_ringClass`: in a multitensor category this is a bijection.
* `SharedLemmasB.SimpleIsoClasses.not_injOn_ringClass`: for finitely generated abelian groups it is
  not, as the classes of all finite groups vanish.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory TensorCat TensorCat.GrothendieckRing

namespace SharedLemmasB.SimpleIsoClasses

section Image

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- The class in the Grothendieck ring of an isomorphism class of objects. -/
noncomputable def ringClass : Quotient (isIsomorphicSetoid C) → GrothendieckRing C :=
  Quotient.lift mk fun _ _ ⟨e⟩ => mk_eq_of_iso e

/-- The classes of simple objects in the Grothendieck ring are those of the isomorphism classes of
simple objects. -/
theorem image_ringClass : ringClass '' simpleIsoClasses C = simpleClasses C := by
  ext x
  constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨X, hX, rfl⟩
  · rintro ⟨X, hX, rfl⟩
    exact ⟨_, ⟨X, hX, rfl⟩, rfl⟩

end Image

section Multitensor

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C]

include k in
/-- In a multitensor category simple objects with the same class in the Grothendieck ring are
isomorphic: the multiplicity of one of them in the other can be read off from the class. -/
theorem nonempty_iso_of_mk_eq {X Y : C} [Simple X] [Simple Y]
    (h : (mk X : GrothendieckRing C) = mk Y) : Nonempty (X ≅ Y) := by
  classical
  let := IsLocallyFinite.toAbelian k C
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  have := fun U : C => preservesFiniteLimits_tensorLeft_of_hasRightDual U
  have := fun U : C => preservesFiniteColimits_tensorLeft_of_hasLeftDual U
  have := fun U : C => preservesFiniteLimits_tensorRight_of_hasLeftDual U
  have := fun U : C => preservesFiniteColimits_tensorRight_of_hasRightDual U
  let φ : C → ℤ := fun Z => if Nonempty (Z ≅ Y) then 1 else 0
  have hφ : ∀ {S T : C}, Simple S → Simple T → (S ≅ T) → φ S = φ T := fun {S T} _ _ e =>
    if_congr ⟨fun ⟨f⟩ => ⟨e.symm ≪≫ f⟩, fun ⟨f⟩ => ⟨e ≪≫ f⟩⟩ rfl rfl
  obtain ⟨m, hm⟩ := exists_addMonoidHom_of_shortExact (compositionWeight φ)
    (fun _ _ ⟨e⟩ => compositionWeight_of_iso e) fun S hS U V => by
      have := comp_preservesFiniteLimits (tensorLeft U) (tensorRight V)
      have := comp_preservesFiniteColimits (tensorLeft U) (tensorRight V)
      exact compositionWeight_shortExact hφ (hS.map_of_exact (tensorLeft U ⋙ tensorRight V))
        ((hasFiniteLength_iff_exists_compositionValue φ _).1 (IsLocallyFinite.hasFiniteLength k _))
  have h₁ : φ X = φ Y := by
    rw [← compositionWeight_eq hφ (.of_simple φ X), ← compositionWeight_eq hφ (.of_simple φ Y),
      ← hm, ← hm, h]
  by_contra hXY
  simp only [φ, if_neg hXY, if_pos (⟨Iso.refl Y⟩ : Nonempty (Y ≅ Y))] at h₁
  exact zero_ne_one h₁

include k in
/-- **In a multitensor category the two sets of classes are in bijection.** -/
theorem bijOn_ringClass :
    Set.BijOn ringClass (simpleIsoClasses C) (simpleClasses C) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Set.mapsTo_iff_image_subset.2 image_ringClass.subset
  · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ h
    exact Quotient.sound (nonempty_iso_of_mk_eq k h)
  · exact image_ringClass.superset

end Multitensor

/-- **For finitely generated abelian groups the ring sees fewer classes**: the cyclic groups of
orders two and three are simple and not isomorphic, and both have the class zero. -/
theorem not_injOn_ringClass :
    ¬ Set.InjOn ringClass (simpleIsoClasses (FGModuleCat.{0} ℤ)) := by
  have hs (p : ℕ) [Fact p.Prime] : Simple (FGModuleCat.of ℤ (ZMod p)) :=
    (FiniteModules.simple_iff_isSimpleModule _).2 (isSimpleModule_int_zmod p)
  have h₀ (p : ℕ) [Fact p.Prime] : mk (FGModuleCat.of ℤ (ZMod p)) = 0 := by
    have h : mk (FGModuleCat.of ℤ (ZMod p)) ∈ simpleClasses (FGModuleCat.{0} ℤ) := ⟨_, hs p, rfl⟩
    rwa [simpleClasses_fgModuleCat_int] at h
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro h
  obtain ⟨e⟩ := Quotient.exact (h ⟨_, hs 2, rfl⟩ ⟨_, hs 3, rfl⟩ ((h₀ 2).trans (h₀ 3).symm))
  have hc := Nat.card_congr (FGModuleCat.isoToLinearEquiv e).toEquiv
  simp at hc

end SharedLemmasB.SimpleIsoClasses
