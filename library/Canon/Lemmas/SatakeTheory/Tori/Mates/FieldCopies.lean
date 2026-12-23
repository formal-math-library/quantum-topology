import Canon.Lemmas.SatakeTheory.CrystalMaps.FieldSums
import Canon.Lemmas.SatakeTheory.Tori.Orbit.CoproductTransposes

/-!
# Objects in degree zero over a field are sums of copies of the unit

## Main results

* `SatakeTheory.exists_isColimit_copies`
-/

universe w

noncomputable section

open CategoryTheory Category Limits Pretriangulated LanglandsTheory

open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

namespace SatakeTheory

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
  [HasCoproducts.{w} C] {O : C} {K : Type*} [Field K] {ρ : K →+* End O}
  (hρ : Function.Bijective ρ) (hc : factorsFiniteSums.{w} C O)
  (hgen : ∀ X : C, (∀ (n : ℤ) (f : O⟦n⟧ ⟶ X), f = 0) → IsZero X)
  (hO : ∀ a b : ℤ, a ≠ b → ∀ f : O⟦a⟧ ⟶ O⟦b⟧, f = 0)

include hρ hc hgen hO

/-- **An object without arrows from other shifts of the generator** is a coproduct of its copies. -/
theorem exists_isColimit_copies [LocallySmall.{w} C] {V : C}
    (hV : ∀ n : ℤ, n ≠ 0 → Subsingleton (O⟦n⟧ ⟶ V)) :
    ∃ (B : Type w) (i : B → (O ⟶ V)), Nonempty (IsColimit (Cofan.mk V i)) := by
  let : ∀ n : ℤ, Module K (O⟦n⟧ ⟶ V) := fun n => scalarModule ρ n V
  let b := fun n : ℤ => Module.Free.chooseBasis K (O⟦n⟧ ⟶ V)
  have : ∀ n, Small.{w} (Module.Free.ChooseBasisIndex K (O⟦n⟧ ⟶ V)) := fun n =>
    small_of_injective (b n).injective
  obtain ⟨h⟩ := nonempty_isColimit_of_basis hρ hc hgen hO fun n => (b n).reindex (equivShrink _)
  have h₀ (j : Σ n : ℤ, Shrink.{w} (Module.Free.ChooseBasisIndex K (O⟦n⟧ ⟶ V))) : j.1 = 0 := by
    by_contra hj
    have := hV _ hj
    exact (b j.1).ne_zero ((equivShrink _).symm j.2) (Subsingleton.elim _ _)
  exact ⟨_, _, nonempty_isColimit_cofan_of_iso
    (fun j => ((shiftFunctorZero' C _ (h₀ j)).app O).symm) h⟩

/-- The same along an equivalence of categories with shifts. -/
theorem exists_isColimit_copies_of_equivalence [LocallySmall.{w} C] {C' : Type*} [Category* C']
    [HasShift C' ℤ] (E : C ⥤ C') [E.IsEquivalence] [E.CommShift ℤ] {O' V : C'} (e : E.obj O ≅ O')
    (hV : ∀ n : ℤ, n ≠ 0 → Subsingleton (O'⟦n⟧ ⟶ V)) :
    ∃ (B : Type w) (i : B → (O' ⟶ V)), Nonempty (IsColimit (Cofan.mk V i)) := by
  let j : E.obj (E.objPreimage V) ≅ V := E.objObjPreimageIso V
  obtain ⟨B, i, ⟨hi⟩⟩ := exists_isColimit_copies hρ hc hgen hO (V := E.objPreimage V) fun n hn => by
    have := hV n hn
    have : Subsingleton (E.obj (O⟦n⟧) ⟶ E.obj (E.objPreimage V)) := (((E.commShiftIso n).app O ≪≫
      (shiftFunctor _ n).mapIso e).homCongr j).subsingleton_congr.2 this
    exact E.map_injective.subsingleton
  exact ⟨B, _, nonempty_isColimit_cofan_comp e.symm j ⟨isColimitCofanMkObjOfIsColimit E _ i hi⟩⟩

end SatakeTheory

end
