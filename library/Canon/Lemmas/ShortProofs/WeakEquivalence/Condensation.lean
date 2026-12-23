/-
Condensates of one object and their condensation monads.
-/
import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Condensations

A condensate of sums of one object is a condensation of that object: a pair of 1-morphisms with
a retraction of the identity off their composite.  The other composite is then a condensation
monad, an object of the completion, and fully faithful functors lift it to their source.

* `ShortProofs.WeakEquivalence.isCondensate_const_iff`: condensates of one object.
* `ShortProofs.WeakEquivalence.exists_lift_condensationMonad`: the condensation monad of a
  condensation of a value comes from the source of a weak equivalence.
-/

universe w u

open CategoryTheory Bicategory Limits HigherFusion

namespace ShortProofs.WeakEquivalence

variable {k : Type w} [Field k] {B : LinearTwoCat.{w, u} k}

/-- An object is a condensate of sums of copies of `x` exactly when it is the target of a
condensation of `x`. -/
theorem isCondensate_const_iff {x y : B} [HasFiniteBiproducts (y ⟶ x)]
    [HasFiniteBiproducts (x ⟶ y)] :
    B.IsCondensate (fun _ : PUnit.{1} => x) y ↔
      ∃ (f : y ⟶ x) (g : x ⟶ y) (s : 𝟙 y ⟶ f ≫ g) (r : f ≫ g ⟶ 𝟙 y), s ≫ r = 𝟙 (𝟙 y) := by
  classical
  refine ⟨?_, fun ⟨f, g, s, r, h⟩ => ⟨1, fun _ => PUnit.unit, fun _ => f, fun _ => g, fun _ => s,
    fun _ => r, by simpa using h⟩⟩
  rintro ⟨n, a, f, g, s, r, h⟩
  refine ⟨⨁ f, ⨁ g, ∑ i, s i ≫ biproduct.ι f i ▷ g i ≫ (⨁ f) ◁ biproduct.ι g i,
    ∑ i, (⨁ f) ◁ biproduct.π g i ≫ biproduct.π f i ▷ g i ≫ r i, ?_⟩
  rw [← h, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single i]
  · simp only [Category.assoc, ← Bicategory.whiskerLeft_comp_assoc, biproduct.ι_π_self,
      Bicategory.whiskerLeft_id, Category.id_comp, ← Bicategory.comp_whiskerRight_assoc,
      Bicategory.id_whiskerRight]
  · intro j _ hj
    have h0 : (⨁ f) ◁ (0 : g i ⟶ g j) = 0 := by
      simpa using LocallyLinear.whiskerLeft_smul (k := k) (⨁ f) (0 : k) (0 : g i ⟶ g j)
    simp only [Category.assoc, ← Bicategory.whiskerLeft_comp_assoc, biproduct.ι_π_ne _ hj.symm,
      h0, zero_comp, comp_zero]
  · simp

variable {ι : Type} {D E : LinearGrayCat.{w, u} k ι}

/-- The composite of a condensation of a value of a weak equivalence is, up to isomorphism, the
value of a 1-endomorphism with a multiplication and a section of it: a condensation monad of the
source, whose splitting is the given object. -/
theorem exists_lift_condensationMonad {Φ : LinearGrayCat.Functor D E} (hΦ : Φ.IsWeakEquivalence)
    {i j : ι} {x : D.hom i j} {y : E.hom i j} (f : y ⟶ Φ.obj i j x) (g : Φ.obj i j x ⟶ y)
    (s : 𝟙 y ⟶ f ≫ g) (r : f ≫ g ⟶ 𝟙 y) (h : s ≫ r = 𝟙 (𝟙 y)) :
    ∃ (e : x ⟶ x) (μ : e ≫ e ⟶ e) (δ : e ⟶ e ≫ e),
      δ ≫ μ = 𝟙 e ∧ Nonempty (((Φ.fn i j).map x x).obj e ≅ g ≫ f) := by
  have := hΦ.isEquivalence i j x x
  let F := (Φ.fn i j).map x x
  let φ := F.objObjPreimageIso (g ≫ f)
  let e := F.objPreimage (g ≫ f)
  let θ : F.obj (e ≫ e) ≅ (g ≫ f) ≫ (g ≫ f) :=
    eqToIso ((Φ.fn i j).map_comp e e) ≪≫ whiskerRightIso φ _ ≪≫ whiskerLeftIso _ φ
  let m : (g ≫ f) ≫ (g ≫ f) ⟶ g ≫ f :=
    (α_ g f (g ≫ f)).hom ≫ g ◁ ((α_ f g f).inv ≫ r ▷ f ≫ (λ_ f).hom)
  let d : g ≫ f ⟶ (g ≫ f) ≫ (g ≫ f) :=
    g ◁ ((λ_ f).inv ≫ s ▷ f ≫ (α_ f g f).hom) ≫ (α_ g f (g ≫ f)).inv
  have hdm : d ≫ m = 𝟙 (g ≫ f) := by
    simp only [d, m, Category.assoc, Iso.inv_hom_id_assoc, ← Bicategory.whiskerLeft_comp,
      Iso.hom_inv_id_assoc, ← Bicategory.comp_whiskerRight_assoc, h, Bicategory.id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id]
  refine ⟨e, F.preimage (θ.hom ≫ m ≫ φ.inv), F.preimage (φ.hom ≫ d ≫ θ.inv), ?_, ⟨φ⟩⟩
  apply F.map_injective
  rw [F.map_comp, F.map_preimage, F.map_preimage, F.map_id]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hdm]
  exact φ.hom_inv_id

end ShortProofs.WeakEquivalence
