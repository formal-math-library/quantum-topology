import Canon.Lemmas.SatakeTheory.Existence.Duals.CoproductJoins
import Canon.Lemmas.SatakeTheory.Existence.Duals.FullRigidity

/-!
# Rigidity of coproducts of joins of values

Let the values of a functor of one label belong to a class of objects as in
`SatakeTheory.OneLabelFunctor.isRigid_of_mem` that is closed under small coproducts.  Then coproducts
of joins of values are rigid, and so are the objects that are such coproducts over disjoint labels.

## Main definitions and results

* `SatakeTheory.OneLabelFunctor.HasRigidJoins`: joins of values are rigid within a class.
* `SatakeTheory.OneLabelFunctor.hasRigidJoins_of_mem`: classes with rigid joins.
* `SatakeTheory.OneLabelFunctor.IsCoproductOfJoins`: small coproducts of joins of values.
* `SatakeTheory.OneLabelFunctor.HasRigidJoins.exists_isRigid`: rigid classes with coproducts of joins.
-/

universe t w v₁ u₁ v₂ u₂ v' u'

open CategoryTheory Limits MonoidalCategory Pretriangulated InfinityCat LanglandsStatement
  FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} {h : HasColourStrata T}
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {F : OneLabelFunctor C P} {hP : HasTuples P}
  {M : h.stratification.Realisation P}

variable (F M) in
/-- Small coproducts of joins of values over a tuple. -/
def IsCoproductOfJoins {X : FactorisationOperad.{w}} (J : 𝒯 X) : Prop :=
  ∃ (Λ : Type t) (x : Λ → 𝒳) (i : ∀ l, x l ⟶ (M.incl X).obj J),
    (∀ l, P.IsHomLift (𝟙 X) (i l)) ∧ IsFiberSum P X i ∧
      ∀ l, ∃ (p : ℕ) (V : Fin p → C) (f : steps p ⟶ X), F.IsValueJoin V f (x l)

variable (F M) in
/-- **Joins of values are rigid within a class**: the objects on which maps are determined on joins
of values, and those that are made from joins of values over disjoint labels. -/
structure HasRigidJoins (𝒬 : ObjectProperty 𝒳) : Prop where
  isRigid : h.stratification.IsRigid
    (fun X J => 𝒬 ((M.incl X).obj J) ∧ F.IsCoveredByJoins M J)
    fun X N => 𝒬 ((M.incl X).obj N) ∧ HasStrataIn M (IsMadeFromJoins.{t} F M) N
  isClosedOnStrata : h.stratification.IsClosedOnStrata fun X N =>
    𝒬 ((M.incl X).obj N) ∧ HasStrataIn M (IsMadeFromJoins.{t} F M) N

variable {𝒬 : ObjectProperty 𝒳} (h𝒬 : IsTupleClass P 𝒬) (hF𝒬 : ∀ V, 𝒬 (F.toFunctor.obj V))
  (h𝒬' : IsStrataClass T fun X => 𝒬.inverseImage (M.incl X))

include h𝒬 hF𝒬

section

variable (h𝒬s : ∀ {X : FactorisationOperad.{w}} {Λ : Type t} {B : Λ → 𝒯 X} {c : Cofan B},
  IsColimit c → (∀ l, 𝒬 ((M.incl X).obj (B l))) → 𝒬 ((M.incl X).obj c.pt))

include h𝒬s

/-- Coproducts of joins of values belong to the class. -/
theorem IsCoproductOfJoins.mem {X : FactorisationOperad.{w}} {J : 𝒯 X}
    (hJ : IsCoproductOfJoins.{t} F M J) : 𝒬 ((M.incl X).obj J) := by
  obtain ⟨Λ, x, i, hi, hN, hx⟩ := hJ
  obtain ⟨A, j, ⟨hj⟩, hA⟩ := exists_isColimit_valueJoins hi hN hx
  refine h𝒬s hj fun l => ?_
  obtain ⟨p, V, f, h⟩ := hA l
  exact h.mem h𝒬 hF𝒬

include h𝒬' in
/-- **Coproducts of joins of values are rigid**, and so are the objects that are such coproducts
over disjoint labels. -/
theorem HasRigidJoins.exists_isRigid (hR : HasRigidJoins.{t} F M 𝒬)
    (hT : ∀ {X : FactorisationOperad.{w}} {d : FactorisationColour.{w}} {g : X ⟶ single d},
      IsUnaryMap g → ∀ Λ : Type t, PreservesColimitsOfShape (Discrete Λ) (T g)) :
    ∃ 𝒥 𝒩 : ∀ X, ObjectProperty (𝒯 X), (∀ X, (𝒥 X).IsClosedUnderIsomorphisms) ∧
      h.stratification.IsRigid 𝒥 𝒩 ∧ h.stratification.IsClosedOnStrata 𝒩 ∧
      (∀ {X : FactorisationOperad.{w}} {J : 𝒯 X}, IsCoproductOfJoins.{t} F M J → 𝒥 X J) ∧
      ∀ {X : FactorisationOperad.{w}} {N : 𝒯 X}, (∀ {U : FactorisationOperad.{w}} {r : X ⟶ U},
        IsUnaryMap r → (∃ c, IsSeparateAt U c) → IsCoproductOfJoins.{t} F M ((T r).obj N)) →
          𝒩 X N := by
  refine ⟨_, _, fun X => ⟨fun i hJ => ⟨h𝒬'.of_iso i hJ.1, hJ.2.of_iso i⟩⟩, hR.isRigid,
    hR.isClosedOnStrata, fun hJ => ⟨hJ.mem h𝒬 hF𝒬 h𝒬s, ?_⟩, fun hN =>
      ⟨h𝒬'.of_strata fun r hr hU => (hN hr hU).mem h𝒬 hF𝒬 h𝒬s, hasStrataIn_of_isFiberSum hN⟩⟩
  obtain ⟨Λ, x, i, hi, hN, hx⟩ := hJ
  exact isCoveredByJoins_of_isFiberSum (fun hg => hT hg Λ) hi hN hx

end

variable [∀ X, (𝒬.inverseImage (M.incl X)).IsTriangulated]

include h𝒬' in
/-- **Joins of values are rigid within a class** in which units can be dropped, when there are few
maps from joins of units to its objects. -/
theorem hasRigidJoins_of_mem [RightRigidCategory C] (hs : F.KeepsColimits.{t} hP M)
    {𝒞 : ∀ X, ObjectProperty (𝒯 X)} (h𝒞 : IsCoaisle T 𝒞)
    (h𝒞s : ∀ {X : FactorisationOperad.{w}} {Λ : Type t} {B : Discrete Λ ⥤ 𝒯 X} {c : Cocone B},
      IsColimit c → (∀ l, 𝒞 X (B.obj l)) → 𝒞 X c.pt)
    (h𝒞F : ∀ {d : FactorisationColour.{w}}, d.cluster = ⊥ →
      F.valueJoins M (single d) ≤ 𝒞 (single d))
    (hF : F.KeepsUnitsIn 𝒬 hP) (hF' : F.KeepsUnitsFirst hP)
    (H₀ : ∀ {d : FactorisationColour.{w}}, d.cluster = ⊥ → ∀ {m : ℕ} {f : steps m ⟶ single d}
      {J : 𝒯 (single d)}, F.IsValueJoin (fun _ => 𝟙_ C) f ((M.incl _).obj J) →
        ∀ {N : 𝒯 (single d)}, 𝒬 ((M.incl _).obj N) → 𝒞 _ N → ∀ φ : J ⟶ N⟦(-1 : ℤ)⟧, φ = 0)
    (H₁ : ∀ {c : FactorisationColour.{w}} {m : ℕ} {f : steps m ⟶ single c} {J : 𝒯 (single c)},
      F.IsValueJoin (fun _ => 𝟙_ C) f ((M.incl _).obj J) → ∀ {i j : c.Label}, c.cluster i j →
        i ≠ j → ∀ {G : 𝒯 (single c)}, 𝒬 ((M.incl _).obj G) → 𝒞 _ G →
          IsSupportedOnDiagonal T (X := single c) (a := (0 : Fin 1)) i j G → ∀ φ : J ⟶ G, φ = 0) :
    HasRigidJoins.{t} F M 𝒬 :=
  have h𝒮 := isStratumClass_isMadeFromJoins hs
  ⟨isRigid_of_mem h𝒬 hF𝒬 h𝒬' h𝒮 h𝒞
    (fun {_} hd {_} hN => mem_of_isMadeFromJoins h𝒞 (h𝒞F hd) h𝒞s hN) hF hF' hs.keepsTriangles
      H₀ H₁, isClosedOnStrata_of_mem h𝒬' h𝒮⟩

end SatakeTheory.OneLabelFunctor

end
