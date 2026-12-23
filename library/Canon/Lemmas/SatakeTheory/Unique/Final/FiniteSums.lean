import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionOfEquivalence
import Canon.Lemmas.SatakeTheory.Existence.FiniteFiberSums
import Canon.Lemmas.SatakeTheory.Existence.Pairs.StableFiber

/-!
# Maps to the image of a finite sum of copies of one object

Let a functor between categories over a base keep the coproducts of the objects over one object of
the base, and let these objects form preadditive categories.  A map over the identity to the image
of a finite sum of copies of one object is known from its composites with the images of the maps to
this object.

## Main results

* `SatakeTheory.hasFiniteCoproducts_fiber`: finite coproducts of objects over one object.
* `SatakeTheory.eq_of_isFiberSum`: maps to finite sums.
-/

universe t v u v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits Functor Simplicial

noncomputable section

namespace SatakeTheory

open SSet InfinityCat in
/-- Finite families of objects over one object have coproducts when the fibre is stable. -/
theorem hasFiniteCoproducts_fiber {S : Type u} [Category.{v} S] {A : SSet.{max u v}}
    {p : A ⟶ nerve S} [Quasicategory A] [InnerFibration p] {s : (nerve S).obj (.op ⦋0⦌)}
    (h : IsStableCategory (fibre p s : SSet.{max u v})) :
    HasFiniteCoproducts ((indexFunctor p).Fiber (nerveEquiv s)) := by
  have := isEquivalence_fibreToFiber p s
  let : Preadditive (hoFunctor.obj (fibre p s : SSet.{max u v})) := hoPreadditive h
  have := hasFiniteBiproducts_hoFunctor h
  have : HasFiniteCoproducts ((truncation 2).obj (fibre p s : SSet.{max u v})).HomotopyCategory :=
    inferInstanceAs (HasFiniteCoproducts (hoFunctor.obj (fibre p s : SSet.{max u v})))
  exact ⟨fun n => Adjunction.hasColimitsOfShape_of_equivalence (fibreToFiber p s).inv⟩

variable {O : Type u₁} [Category.{v₁} O] {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ O} {𝒴 : Type u₃}
  [Category.{v₃} 𝒴] {Q : 𝒴 ⥤ O} {T : 𝒳 ⥤ 𝒴} (hT : T ⋙ Q = P) {X : O}
  [Preadditive (P.Fiber X)] [HasFiniteCoproducts (P.Fiber X)] [Preadditive (Q.Fiber X)]
  (hs : ∀ {Λ : Type t} [Finite Λ] {E : Λ → 𝒳} {K : 𝒳} (κ : ∀ l, E l ⟶ K), P.obj K = X →
    (∀ l, P.IsHomLift (𝟙 X) (κ l)) → IsFiberSum P X κ → IsFiberSum Q X fun l => T.map (κ l))

include hT hs

/-- **Maps to the image of a finite sum of copies of one object** are known from those to the image
of this object. -/
theorem eq_of_isFiberSum {J : Type t} [Finite J] {A B : 𝒳} (hA : P.obj A = X) (hB : P.obj B = X)
    {i : J → (A ⟶ B)} (hi : ∀ j, P.IsHomLift (𝟙 X) (i j)) (h : IsFiberSum P X i) {z : 𝒴}
    {f g : z ⟶ T.obj B} (hf : Q.IsHomLift (𝟙 X) f) (hg : Q.IsHomLift (𝟙 X) g)
    (hp : ∀ p : B ⟶ A, P.IsHomLift (𝟙 X) p → f ≫ T.map p = g ≫ T.map p) : f = g := by
  classical
  subst hT
  have := Fintype.ofFinite J
  have := HasFiniteBiproducts.of_hasFiniteCoproducts (C := (T ⋙ Q).Fiber X)
  let T' := SegalAction.fiberMap T Q X
  have hF : T'.Additive := additive_of_preservesFiniteCoproducts _
    (preservesFiniteCoproducts_of_isFiberSum.{_, _, _, _, _, _, t} fun {Λ _ V W} i hi =>
      hs (fun l => (i l).1) W.2 (fun l => (i l).2) ((isFiberSum_iff i).2 hi))
  let A' : (T ⋙ Q).Fiber X := ⟨A, hA⟩
  let B' : (T ⋙ Q).Fiber X := ⟨B, hB⟩
  let i' (j : J) : A' ⟶ B' := ⟨i j, hi j⟩
  obtain ⟨hi'⟩ := (isFiberSum_iff i').1 h
  let p (j : J) : B' ⟶ A' := Cofan.IsColimit.desc hi' fun l => if l = j then 𝟙 A' else 0
  have hp' : ∑ j, p j ≫ i' j = 𝟙 B' := by
    refine Cofan.IsColimit.hom_ext hi' _ _ fun l => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single l (fun j _ hj => ?_) (by simp)]
    · rw [Cofan.IsColimit.fac_assoc, if_pos rfl, Category.id_comp]
      exact (Category.comp_id (i' l)).symm
    · rw [Cofan.IsColimit.fac_assoc, if_neg hj.symm, zero_comp]
  let z' : Q.Fiber X := ⟨z, IsHomLift.domain_eq Q (𝟙 X) f⟩
  let f' : z' ⟶ T'.obj B' := ⟨f, hf⟩
  let g' : z' ⟶ T'.obj B' := ⟨g, hg⟩
  suffices f' = g' from congrArg Subtype.val this
  rw [← Category.comp_id f', ← Category.comp_id g', ← T'.map_id, ← hp', T'.map_sum,
    Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : f' ≫ T'.map (p j) = g' ≫ T'.map (p j) := Subtype.ext (hp (p j).1 (p j).2)
  rw [Functor.map_comp, reassoc_of% this]

end SatakeTheory
