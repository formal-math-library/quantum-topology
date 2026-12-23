import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.Proofs.TestUniversal
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.WindowCrystals

/-!
# Universal products on test chains

If the product of two crystals on chains of three bundles has a universal arrow to the outer
bundles, then it has one on test chains.

## Main results

* `SatakeTheory.PullbackComp.isUniversalArrowTo_pullMul`, `SatakeTheory.isUniversalArrowTo_pullMul`:
  pullbacks of universal products.
* `SatakeTheory.hasUniversalTest_of_exists`: test chains.
-/

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral DerivedGeometry SatakeTheory.OneLabel Opposite
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (pullbackClass sheafClass sheafPullback qcohHo)
open InfinityCat.Operators (underlyingToColoursIso isEquivalence_underlyingToColours)

namespace SatakeTheory

section Strict

open InfinityCat InfinityCat.Operators SymmetricMonoidalInfinityCategory

variable {ℬ : Type u} [Category.{v} ℬ] {T : ℬ → SymmetricMonoidalInfinityCategory.{w}}
  {F : ∀ {X Y : ℬ}, (X ⟶ Y) → ((T Y).total ⟶ (T X).total)}
  {hF : ∀ {X Y : ℬ} (f : X ⟶ Y), IsSymmetricMonoidalFunctor (T Y) (T X) (F f)}
  (hF' : ∀ {X Y Z : ℬ} (f : X ⟶ Y) (g : Y ⟶ Z), F (f ≫ g) = F g ≫ F f)

/-- The isomorphisms of strict pullbacks are identifications of objects. -/
theorem PullbackComp.exists_ofStrict_iso {X Y Z : ℬ} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (w : f ≫ g = h) (A : Colours (isOperatorCategory_homotopyIndex (T Z))) :
    ∃ p, ((PullbackComp.ofStrict T F hF hF').iso w A).hom = eqToHom p :=
  exists_colourMapComp_app (hF g) (hF f) (hF h) ((hF' f g).symm.trans (congrArg F w)) A

/-- **The pullback of a product is universal** when that of the arrow is. -/
theorem PullbackComp.isUniversalArrowTo_pullMul {X Y Y' Z : ℬ} {a : X ⟶ Y} {f₁ f₂ f : Y ⟶ Z}
    {b₁ b₂ b : X ⟶ Y'} {q : Y' ⟶ Z} (w₁ : a ≫ f₁ = b₁ ≫ q) (w₂ : a ≫ f₂ = b₂ ≫ q)
    (w : a ≫ f = b ≫ q) {A B C : Colours (isOperatorCategory_homotopyIndex (T Z))}
    {x : (colourMap (hF f₁)).obj A ⊗ (colourMap (hF f₂)).obj B ⟶ (colourMap (hF f)).obj C}
    {e : (colourMap (hF a)).obj ((colourMap (hF f)).obj C) ⟶
      (colourMap (hF b)).obj ((colourMap (hF q)).obj C)} (he : ∃ p, e = eqToHom p)
    (h : (colourMap (hF b)).IsUniversalArrowTo ((colourMap (hF a)).map x ≫ e)) :
    (colourMap (hF b)).IsUniversalArrowTo
      ((PullbackComp.ofStrict T F hF hF').pullMul w₁ w₂ w x ≫
        ((PullbackComp.ofStrict T F hF hF').iso rfl C).inv) := by
  let κ := PullbackComp.ofStrict T F hF hF'
  obtain ⟨r, rfl⟩ := he
  obtain ⟨p, hp⟩ := PullbackComp.exists_ofStrict_iso hF' w C
  obtain ⟨p', hp'⟩ := PullbackComp.exists_ofStrict_iso hF' (rfl : b ≫ q = b ≫ q) C
  have hm : κ.pullMul w₁ w₂ w x ≫ (κ.iso rfl C).inv = (((κ.iso w₁ A).inv ⊗ₘ (κ.iso w₂ B).inv) ≫
      Functor.LaxMonoidal.μ (colourMap (hF a)) _ _) ≫ (colourMap (hF a)).map x ≫ eqToHom r := by
    rw [Iso.comp_inv_eq]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) hp').symm
    simp only [pullMul, Category.assoc, eqToHom_trans]
    exact congrArg (fun m => _ ≫ _ ≫ _ ≫ m) hp
  exact (congrArg (colourMap (hF b)).IsUniversalArrowTo hm).mpr
    ((Functor.IsUniversalArrowTo.precomp_iff _ _).2 h)

end Strict

section Sheaves

variable {k : Type u} [Field k] [CharZero k] {X Y Y' Z : Prestack k}

/-- The class of a product of pullbacks. -/
theorem sheafClass_eq_of_iso {f : X ⟶ Y} {g : X ⟶ Y'} {K : qcohHo.obj (op X)}
    {A : qcohHo.obj (op Y)} {B : qcohHo.obj (op Y')} (i : (toSheafColours X).obj K ≅
      (colourPullback f).obj ((toSheafColours Y).obj A) ⊗
        (colourPullback g).obj ((toSheafColours Y').obj B)) :
    sheafClass K.as.as =
      pullbackClass f (sheafClass A.as.as) * pullbackClass g (sheafClass B.as.as) := by
  exact (Prestack.sheafClass_eq_mul_iff.2 ⟨i ≪≫ tensorIso
    ((underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback f)).app A)
    ((underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback g)).app B)⟩).trans
      (congrArg₂ (· * ·) (Prestack.pullbackClass_sheafClass f _).symm
        (Prestack.pullbackClass_sheafClass g _).symm)

/-- **Pullbacks of universal products of sheaves** are universal where universal arrows are kept. -/
theorem isUniversalArrowTo_pullMul {a : X ⟶ Y} {f₁ f₂ f : Y ⟶ Z} {b₁ b₂ b : X ⟶ Y'} {q : Y' ⟶ Z}
    (w₁ : a ≫ f₁ = b₁ ≫ q) (w₂ : a ≫ f₂ = b₂ ≫ q) (w : a ≫ f = b ≫ q)
    (h : ∀ {M : qcohHo.obj (op Y)} {N : qcohHo.obj (op Z)} (η : M ⟶ (sheafPullback f).obj N),
      (sheafPullback f).IsUniversalArrowTo η → Prestack.IsKeptUniversal w η)
    {A B C : sheafColours Z}
    {x : (colourPullback f₁).obj A ⊗ (colourPullback f₂).obj B ⟶ (colourPullback f).obj C}
    (hx : (colourPullback f).IsUniversalArrowTo x) :
    (colourPullback b).IsUniversalArrowTo ((PullbackComp.sheaves k).pullMul w₁ w₂ w x ≫
      ((PullbackComp.sheaves k).iso rfl C).inv) := by
  obtain ⟨e, -, he⟩ := exists_colourPullback_square w
  exact PullbackComp.isUniversalArrowTo_pullMul Prestack.pullback_comp w₁ w₂ w ⟨_, he C⟩
    (isUniversalArrowTo_colourPullback_push w h hx he)

end Sheaves

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {C : Type v} [Category.{w} C] [MonoidalCategory C]
  {U : C ⥤ Crystals (loopPrestack k H (Fin 2))} {V W : C}

/-- **Universal products on test chains.** -/
theorem hasUniversalTest_of_exists (hU : Function.Surjective (U.map : (V ⊗ W ⟶ V ⊗ W) → _))
    (h : ∀ K : Crystals (loopPrestack k H (Fin 3)), sheafClass K.as.as =
      pullbackClass (deRhamMap (bundlePair k H (0 : Fin 3) 1)) (sheafClass (U.obj V).as.as) *
        pullbackClass (deRhamMap (bundlePair k H (1 : Fin 3) 2)) (sheafClass (U.obj W).as.as) →
      ∃ η : K ⟶ (sheafPullback (deRhamMap (bundlePair k H (0 : Fin 3) 2))).obj (U.obj (V ⊗ W)),
        (sheafPullback (deRhamMap (bundlePair k H (0 : Fin 3) 2))).IsUniversalArrowTo η) :
    HasUniversalTest hH 𝒜 F (U ⋙ toSheafColours _) V W := by
  have : (toSheafColours (loopPrestack k H (Fin 2)).deRham).IsEquivalence :=
    isEquivalence_underlyingToColours _
  have : (toSheafColours (loopPrestack k H (Fin 3)).deRham).IsEquivalence :=
    isEquivalence_underlyingToColours _
  let i := (toSheafColours (loopPrestack k H (Fin 3)).deRham).objObjPreimageIso
    ((colourPullback (deRhamMap (bundlePair k H (0 : Fin 3) 1))).obj
      ((U ⋙ toSheafColours _).obj V) ⊗ (colourPullback (deRhamMap (bundlePair k H
        (1 : Fin 3) 2))).obj ((U ⋙ toSheafColours _).obj W))
  obtain ⟨η, hη⟩ := h _ (sheafClass_eq_of_iso i)
  have hx := (Functor.IsUniversalArrowTo.precomp_iff i.inv _).2
    ((isUniversalArrowTo_colourPullback_iff _ η).2 hη)
  refine ⟨_, fun y => ?_, isUniversalArrowTo_pullMul _ _ _
    (fun η => isKeptUniversal_testLoops hH 𝒜 F) hx⟩
  obtain ⟨g, hg⟩ := (hx _).2 y
  obtain ⟨g, rfl⟩ := (toSheafColours (loopPrestack k H (Fin 2)).deRham).map_surjective g
  obtain ⟨f, rfl⟩ := hU g
  exact ⟨f, hg⟩

end SatakeTheory

end
