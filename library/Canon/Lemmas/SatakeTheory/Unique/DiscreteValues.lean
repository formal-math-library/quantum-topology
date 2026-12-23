import Canon.Lemmas.SatakeTheory.Existence.Strata.DiscreteObjects
import Canon.Lemmas.SatakeTheory.Unique.StrataSections

/-!
# Discrete mapping spaces in families with strata

Let a family over the factorisation operad have triangulated fibres with strata.  The mapping spaces
from an object whose universal images are, on the strata, retracts of those of a class to the
objects of another class are discrete, if the classes are rigid.

## Main results

* `SatakeTheory.Stratification.IsRigid.eq_zero`: there are no maps to inverse shifts.
* `SatakeTheory.Stratification.IsRigid.exists_filler_mapSpace`: discrete mapping spaces.
-/

universe v v' u u'

open CategoryTheory Limits Pretriangulated Functor Simplicial SSet InfinityCat LanglandsStatement
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory.Stratification

section

variable {O : Type u} [Category.{v} O] {𝒯 : O → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {S : Stratification 𝒯} {𝒥 𝒩 : ∀ X, ObjectProperty (𝒯 X)}

/-- **There are no maps to inverse shifts** from objects that are retracts on strata. -/
theorem IsRigid.eq_zero (h : S.IsRigid 𝒥 𝒩) {X : O} {F N : 𝒯 X} (hF : S.IsRetractOnStrata 𝒥 F)
    (hN : 𝒩 X N) (φ : F ⟶ N⟦(-1 : ℤ)⟧) : φ = 0 :=
  h.eq_zero_of_strata hF (h.shift N hN) φ (h.eq_zero_of_retract hF hN φ)

variable {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ O} (M : S.Realisation P)

/-- Objects of a fibre are isomorphic if they are so over the identity. -/
theorem Realisation.nonempty_iso {X : O} {A B : 𝒯 X} (i : (M.incl X).obj A ≅ (M.incl X).obj B)
    (hi : P.IsHomLift (𝟙 X) i.hom) : Nonempty (A ≅ B) := by
  have := M.isHomLift (𝟙 A)
  exact ⟨(M.exists_iso_of_isStronglyCocartesian _
    (IsStronglyCocartesian.of_isIso P (𝟙 X) ((M.incl X).map (𝟙 A))) i.hom
      (IsStronglyCocartesian.of_isIso _ _ _)).choose⟩

/-- An object over `X` that belongs to a class of objects of the fibres. -/
def Realisation.IsIn (𝒩 : ∀ X, ObjectProperty (𝒯 X)) (X : O) (x : 𝒳) : Prop :=
  ∃ (A : 𝒯 X) (i : x ≅ (M.incl X).obj A), P.IsHomLift (𝟙 X) i.hom ∧ 𝒩 X A

end

variable {E : SSet.{u}} {q : E ⟶ nerve FactorisationOperad.{u}} [InnerFibration q]
  {hq : IsCoCartesianFibration q}
  {hst : ∀ X : FactorisationOperad.{u}, IsStableCategory (fibreQCat q X).obj}
  {h : HasColourStrata fun {X Y} => fibreTransport hq hst (X := X) (Y := Y)}
  {𝒥 𝒩 : ∀ X, ObjectProperty (StableHomotopy (hst X))}

/-- **Mapping spaces are discrete** from an object whose universal images are retracts on strata to
the objects of a rigid class. -/
theorem IsRigid.exists_filler_mapSpace (hR : h.stratification.IsRigid 𝒥 𝒩)
    {X Y : FactorisationOperad.{u}} {x y : E _⦋0⦌}
    (hX : (indexFunctor q).obj (HomotopyCategory.mk x) = X)
    (hx : ∀ (f : X ⟶ Y) {A} (p : HomotopyCategory.mk x ⟶ (h.realisation.incl Y).obj A),
      (indexFunctor q).IsStronglyCocartesian f p → h.stratification.IsRetractOnStrata 𝒥 A)
    (hy : h.realisation.IsIn 𝒩 Y (HomotopyCategory.mk y)) (n : ℕ)
    (β : (∂Δ[n + 2] : SSet.{u}) ⟶ E.mapSpace x y) :
    ∃ σ : Δ[n + 2] ⟶ E.mapSpace x y, ∂Δ[n + 2].ι ≫ σ = β := by
  obtain ⟨A, i, hi, hA⟩ := hy
  obtain ⟨a, ha⟩ := (isFibreModel_fibreHo (p := q) X).exists_obj_eq (HomotopyCategory.mk x) hX
  obtain ⟨b, hb⟩ := (isFibreModel_fibreHo (p := q) Y).exists_obj_eq (HomotopyCategory.mk y)
    (IsHomLift.domain_eq _ (𝟙 Y) i.hom)
  refine exists_filler_mapSpace_of_negShift hq hst (𝒩 := 𝒩 Y) (fun N hN => hR.shift N hN)
    (fun f N hN φ => hR.eq_zero ?_ hN φ) ?_ ha hb n β
  · have key : ∀ {z} (_ : z = (fibreHo q X).obj a),
        ∃ p : z ⟶ (fibreHo q Y).obj ((fibreTransport hq hst f).obj a),
          (indexFunctor q).IsStronglyCocartesian f p := by
      rintro _ rfl
      exact ⟨_, h.realisation.isStronglyCocartesian f a⟩
    obtain ⟨p, hp⟩ := key ha
    exact hx f p hp
  · have key : ∀ {z} (_ : z = (fibreHo q Y).obj b) (i : z ≅ (fibreHo q Y).obj A)
        (_ : (indexFunctor q).IsHomLift (𝟙 Y) i.hom), Nonempty (b ≅ A) := by
      rintro _ rfl i hi
      exact h.realisation.nonempty_iso i hi
    exact ⟨A, hA, key hb i hi⟩

end SatakeTheory.Stratification
