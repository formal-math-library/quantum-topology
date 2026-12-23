import Canon.Lemmas.SatakeTheory.Existence.FiberSums
import Canon.Lemmas.SatakeTheory.Existence.TupleSums
import Canon.Lemmas.SatakeTheory.Tori.Characters.SplitFamilySum

/-!
# Maps into coproducts with one effective summand

Let `L` be a functor with a right adjoint that preserves coproducts.  If there is only one map from
the values of `L` to the summands of a coproduct other than a given one, then maps from them to the
coproduct are maps to that summand.

## Main results

* `SatakeTheory.IsSumOver.isFiberSum`: sums over one label are coproducts.
* `SatakeTheory.existsUnique_hom_summand`: maps into a coproduct with one effective summand.
-/

universe w v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits Functor
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory

/-- **Sums over one label** are coproducts of the objects over it. -/
theorem IsSumOver.isFiberSum {𝒳 : Type u₁} [Category.{v₁} 𝒳]
    {P : 𝒳 ⥤ LanglandsStatement.FactorisationOperad.{u₂}} {Λ : Type w} {A : Λ → 𝒳} {K : 𝒳}
    {i : ∀ l, A l ⟶ K} (h : IsSumOver P (steps 1) i) : IsFiberSum P (steps 1) i := fun _ hD =>
  h (𝟙 (steps 1)) (fun _ => Option.some_ne_none _) hD

/-- **Maps into a coproduct with one effective summand** are maps into that summand. -/
theorem existsUnique_hom_summand {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
    {O : Type u₂} [Category.{v₂} O] {𝒳 : Type u₃} [Category.{v₃} 𝒳] {P : 𝒳 ⥤ O} {X : O}
    {L : C ⥤ P.Fiber X} {R : P.Fiber X ⥤ C} (adj : L ⊣ R) {Λ : Type w}
    [PreservesColimitsOfShape (Discrete Λ) R] {A : Λ → 𝒳} {K : 𝒳} {i : ∀ l, A l ⟶ K}
    (hi : IsFiberSum P X i) (hl : ∀ l, P.IsHomLift (𝟙 X) (i l)) {l₀ : Λ}
    (h₀ : ∀ l, l ≠ l₀ → ∀ (c : C) (d d' : (L.obj c).1 ⟶ A l), P.IsHomLift (𝟙 X) d →
      P.IsHomLift (𝟙 X) d' → d = d') (c : C) (d : (L.obj c).1 ⟶ K) (hd : P.IsHomLift (𝟙 X) d) :
    ∃! d₀ : (L.obj c).1 ⟶ A l₀, P.IsHomLift (𝟙 X) d₀ ∧ d₀ ≫ i l₀ = d := by
  let A' : Λ → P.Fiber X := fun l => ⟨A l, IsHomLift.domain_eq P (𝟙 X) (i l)⟩
  let K' : P.Fiber X := ⟨K, IsHomLift.codomain_eq P (𝟙 X) (i l₀)⟩
  let i' : ∀ l, A' l ⟶ K' := fun l => ⟨i l, hl l⟩
  obtain ⟨h⟩ := (isFiberSum_iff i').1 hi
  have h' : IsColimit (Cofan.mk (R.obj K') fun l => R.map (i' l)) :=
    isColimitCofanMkObjOfIsColimit R _ _ h
  have := Tori.isIso_inj_of_isZero h' l₀ fun l hll => (IsZero.iff_id_eq_zero _).2
    ((adj.homEquiv _ _).symm.injective (Subtype.ext (h₀ l hll _ _ _
      ((adj.homEquiv _ _).symm _).2 ((adj.homEquiv _ _).symm _).2)))
  let d' : L.obj c ⟶ K' := ⟨d, hd⟩
  let e : L.obj c ⟶ A' l₀ := (adj.homEquiv _ _).symm ((adj.homEquiv _ _) d' ≫ inv (R.map (i' l₀)))
  have he : e ≫ i' l₀ = d' := (adj.homEquiv _ _).injective (by
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id])
  refine ⟨e.1, ⟨e.2, congrArg Subtype.val he⟩, fun f ⟨hf, hfd⟩ => ?_⟩
  let f' : L.obj c ⟶ A' l₀ := ⟨f, hf⟩
  refine congrArg Subtype.val ((adj.homEquiv _ _).injective ((cancel_mono (R.map (i' l₀))).1 ?_) :
    f' = e)
  rw [← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_right, he]
  exact congrArg _ (Subtype.ext hfd)

end SatakeTheory
