import Canon.Lemmas.SatakeTheory.Existence.Duals.SummedJoins
import Canon.Lemmas.SatakeTheory.Existence.FiberSums

/-!
# Coproducts of joins of values

Let a functor of one label have values in a category whose fibres are triangulated categories with
strata.  Coproducts over a tuple are those of the fibre.  So maps out of a coproduct of joins of
values are determined on joins of values, and an object whose restrictions to disjoint labels are
coproducts of joins of values has strata which are made from such joins.

## Main results

* `SatakeTheory.Stratification.Realisation.exists_isColimit_of_isFiberSum`
* `SatakeTheory.OneLabelFunctor.isCoveredByJoins_of_isFiberSum`
* `SatakeTheory.OneLabelFunctor.hasStrataIn_of_isFiberSum`
-/

universe t w v₁ u₁ v₂ u₂ v₃ u₃ v' u'

open CategoryTheory Limits MonoidalCategory Pretriangulated InfinityCat LanglandsStatement
  FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

/-- **Coproducts over an object** are those of its fibre. -/
theorem Stratification.Realisation.exists_isColimit_of_isFiberSum {O : Type u₃} [Category.{v₃} O]
    {𝒯 : O → Type u'} [∀ X, Category.{v'} (𝒯 X)] [∀ X, HasZeroObject (𝒯 X)]
    [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
    [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
    {S : Stratification 𝒯} {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ O} (M : S.Realisation P) {X : O}
    {Λ : Type t} {x : Λ → 𝒳} {N : 𝒯 X} {i : ∀ l, x l ⟶ (M.incl X).obj N}
    (hi : ∀ l, P.IsHomLift (𝟙 X) (i l)) (h : IsFiberSum P X i) :
    ∃ (A : Λ → 𝒯 X) (j : ∀ l, A l ⟶ N), Nonempty (IsColimit (Cofan.mk N j)) ∧
      ∀ l, ∃ a : x l ≅ (M.incl X).obj (A l), P.IsHomLift (𝟙 X) a.hom := by
  have hc {A B D : 𝒳} (f : A ⟶ B) (g : B ⟶ D) (_ : P.IsHomLift (𝟙 X) f)
      (_ : P.IsHomLift (𝟙 X) g) : P.IsHomLift (𝟙 X) (f ≫ g) :=
    Category.comp_id (𝟙 X) ▸ (inferInstance : P.IsHomLift (𝟙 X ≫ 𝟙 X) (f ≫ g))
  choose A a ha using fun l => M.exists_iso (x l) (IsHomLift.domain_eq P (𝟙 X) (i l))
  have ha' l : P.IsHomLift (𝟙 X) (a l).inv := IsHomLift.lift_id_inv P X (a l)
  choose j hj _ using fun l => M.existsUnique_map ((a l).inv ≫ i l) (hc _ _ (ha' l) (hi l))
  have key (s : Cofan A) : ∃! d : N ⟶ s.pt, ∀ l, j l ≫ d = s.inj l := by
    obtain ⟨ψ, ⟨hψ, hiψ⟩, hu⟩ := h (M.obj_incl s.pt)
      (fun l => (a l).hom ≫ (M.incl X).map (s.inj l)) fun l => hc _ _ (ha l) (M.isHomLift _)
    obtain ⟨d, rfl, hd⟩ := M.existsUnique_map ψ hψ
    have e l (d' : N ⟶ s.pt) :
        i l ≫ (M.incl X).map d' = (a l).hom ≫ (M.incl X).map (j l ≫ d') := by
      rw [Functor.map_comp, hj, Category.assoc, Iso.hom_inv_id_assoc]
    refine ⟨d, fun l => ?_, fun d' hd' => hd _ (hu _ ⟨M.isHomLift _, fun l => ?_⟩)⟩
    · refine (M.existsUnique_map _ (M.isHomLift (s.inj l))).unique ?_ rfl
      exact (cancel_epi (a l).hom).1 ((e l d).symm.trans (hiψ l))
    · rw [e, hd']
  choose d hd hu using key
  exact ⟨A, j, ⟨Cofan.IsColimit.mk _ d hd hu⟩, fun l => ⟨a l, ha l⟩⟩

namespace OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {F : OneLabelFunctor C P}
  {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} {h : HasColourStrata T}
  {M : h.stratification.Realisation P} {X : FactorisationOperad.{w}}

/-- A coproduct of joins of values, in the fibre. -/
theorem exists_isColimit_valueJoins {Λ : Type t} {x : Λ → 𝒳} {N : 𝒯 X}
    {i : ∀ l, x l ⟶ (M.incl X).obj N} (hi : ∀ l, P.IsHomLift (𝟙 X) (i l)) (hN : IsFiberSum P X i)
    (hx : ∀ l, ∃ (p : ℕ) (V : Fin p → C) (f : steps p ⟶ X), F.IsValueJoin V f (x l)) :
    ∃ (A : Λ → 𝒯 X) (j : ∀ l, A l ⟶ N), Nonempty (IsColimit (Cofan.mk N j)) ∧
      ∀ l, F.valueJoins M X (A l) := by
  obtain ⟨A, j, hj, ha⟩ := M.exists_isColimit_of_isFiberSum hi hN
  refine ⟨A, j, hj, fun l => ?_⟩
  obtain ⟨p, V, f, hJ⟩ := hx l
  obtain ⟨a, ha⟩ := ha l
  exact ⟨p, V, f, hJ.of_iso ha⟩

/-- **Maps out of a coproduct of joins of values** are determined on joins of values. -/
theorem isCoveredByJoins_of_isFiberSum {Λ : Type t}
    (hT : ∀ {d : FactorisationColour.{w}} {g : X ⟶ single d}, IsUnaryMap g →
      PreservesColimitsOfShape (Discrete Λ) (T g)) {x : Λ → 𝒳} {N : 𝒯 X}
    {i : ∀ l, x l ⟶ (M.incl X).obj N} (hi : ∀ l, P.IsHomLift (𝟙 X) (i l)) (hN : IsFiberSum P X i)
    (hx : ∀ l, ∃ (p : ℕ) (V : Fin p → C) (f : steps p ⟶ X), F.IsValueJoin V f (x l)) :
    F.IsCoveredByJoins M N := by
  obtain ⟨A, j, ⟨hj⟩, hA⟩ := exists_isColimit_valueJoins hi hN hx
  refine isCoveredByJoins_of_isColimit hT hj fun ⟨l⟩ => ?_
  obtain ⟨p, V, f, hJ⟩ := hA l
  exact hJ.isCoveredByJoins

/-- **Objects that are coproducts of joins of values over disjoint labels** have strata which are
made from joins of values. -/
theorem hasStrataIn_of_isFiberSum {N : 𝒯 X}
    (hN : ∀ {U : FactorisationOperad.{w}} {r : X ⟶ U}, IsUnaryMap r → (∃ c, IsSeparateAt U c) →
      ∃ (Λ : Type t) (x : Λ → 𝒳) (i : ∀ l, x l ⟶ (M.incl U).obj ((T r).obj N)),
        (∀ l, P.IsHomLift (𝟙 U) (i l)) ∧ IsFiberSum P U i ∧
          ∀ l, ∃ (p : ℕ) (V : Fin p → C) (f : steps p ⟶ U), F.IsValueJoin V f (x l)) :
    HasStrataIn M (IsMadeFromJoins.{t} F M) N := fun hr hU => by
  obtain ⟨Λ, x, i, hi, hN, hx⟩ := hN hr hU
  obtain ⟨A, j, ⟨hj⟩, hA⟩ := exists_isColimit_valueJoins hi hN hx
  exact isMadeFromJoins_incl_iff.2 (.sum hj fun ⟨l⟩ => .of (hA l))

end OneLabelFunctor

end SatakeTheory

end
