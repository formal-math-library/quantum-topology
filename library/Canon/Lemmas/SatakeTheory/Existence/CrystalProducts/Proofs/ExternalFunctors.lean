import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalComparison
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ClassWeights
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.ModuleTwists

/-!
# External products with one D-module

Comparisons of D-modules with crystals that keep external products of complexes take the external
product with one D-module to the tensor product with the class of its crystals.

## Main results

* `SatakeTheory.KeepsExternalProducts.takesExternalFunctors`: the external products.
-/

universe w u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory SSet
open DerivedCategory (singleFunctor)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory)
open LanglandsSpectral (colourPullback sheafColours sheafTensor toSheafColours)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {Y Z W : Prestack k}

/-- Pull back and tensor with an object of the monoidal category of sheaves: this is tensoring with
its class. -/
theorem nonempty_comp_tensorClass_iso {A : Type*} [Category* A] (φ : W ⟶ Y)
    {S : A ⥤ qcohHo.obj (op W)} {U : A ⥤ qcohHo.obj (op Y)} {o : sheafColours W}
    (j : S ⋙ toSheafColours W ≅ U ⋙ toSheafColours Y ⋙ colourPullback φ ⋙ tensorRight o) :
    Nonempty (S ≅ U ⋙ sheafPullback φ ⋙ Tori.tensorClass (toSkeleton o)) := by
  have : (toSheafColours W).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours (C := sheafTensor W)
  obtain ⟨i⟩ := Tori.nonempty_toSheafColours_comp_tensorRight_iso o
  let e : U ⋙ toSheafColours Y ⋙ colourPullback φ ⋙ tensorRight o ≅
      (U ⋙ sheafPullback φ ⋙ Tori.tensorClass (toSkeleton o)) ⋙ toSheafColours W :=
    Functor.isoWhiskerLeft U (Functor.isoWhiskerRight (toSheafColoursIso φ).symm (tensorRight o) ≪≫
      Functor.isoWhiskerLeft (sheafPullback φ) i)
  exact ⟨((Functor.FullyFaithful.ofFullyFaithful (toSheafColours W)).whiskeringRight _).preimageIso
    (j ≪≫ e)⟩

/-- The class of a pullback. -/
theorem toSkeleton_colourPullback (ψ : W ⟶ Z) {G : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {b : hoFunctor.obj (QCoh Z : SSet.{u + 1})} (g : hoObj G ≅ b) :
    toSkeleton ((colourPullback ψ).obj ((toSheafColours Z).obj b)) =
      pullbackClass ψ (sheafClass G) :=
  (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨(colourPullback ψ).mapIso
    ((toSheafColours Z).mapIso g.symm) ≪≫ ((toSheafColoursIso ψ).app (hoObj G)).symm⟩).trans
      (pullbackClass_sheafClass ψ G).symm

/-- Pull back and tensor with the pullback of a sheaf: this is tensoring with the pullback of its
class. -/
theorem nonempty_comp_tensorClass_pullback_iso {A A' B B' : Type*} [Category* A] [Category* A']
    [Category* B] [Category* B'] (φ : W ⟶ Y) (ψ : W ⟶ Z) {S₁ : A ⥤ A'} {S₂ : A' ⥤ B}
    {S₃ : B ⥤ hoFunctor.obj (QCoh W : SSet.{u + 1})} {U₁ : A ⥤ B'}
    {U₂ : B' ⥤ hoFunctor.obj (QCoh Y : SSet.{u + 1})} {G : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {b : hoFunctor.obj (QCoh Z : SSet.{u + 1})} (g : hoObj G ≅ b)
    (j : S₁ ⋙ S₂ ⋙ S₃ ⋙ toSheafColours W ≅ U₁ ⋙ U₂ ⋙ toSheafColours Y ⋙ colourPullback φ ⋙
      tensorRight ((colourPullback ψ).obj ((toSheafColours Z).obj b))) :
    Nonempty (S₁ ⋙ S₂ ⋙ S₃ ≅
      (U₁ ⋙ U₂) ⋙ sheafPullback φ ⋙ Tori.tensorClass (pullbackClass ψ (sheafClass G))) := by
  rw [← toSkeleton_colourPullback ψ g]
  exact nonempty_comp_tensorClass_iso φ (S := S₁ ⋙ S₂ ⋙ S₃) (U := U₁ ⋙ U₂) j

attribute [local instance] smooth_of_fullSubcategory

variable [∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}

/-- **The crystals of external products with one D-module** are the tensor products with its
crystals. -/
theorem KeepsExternalProducts.takesExternalFunctors (h : KeepsExternalProducts E) :
    TakesExternalFunctors E := by
  refine ⟨fun {X Y} N m n => ?_⟩
  obtain ⟨j⟩ := h.nonempty_flip_iso (X := X) (m := m) (n := n) rfl N
  obtain ⟨F, ⟨a⟩⟩ := exists_nonempty_hoObj_iso ((E Y).obj ((singleFunctor _ n).obj N))
  rw [← sheafClass_eq_dModuleClass_iff.2 ⟨a⟩]
  exact nonempty_comp_tensorClass_pullback_iso (Y := (schemePrestack X.obj).deRham)
    (Z := (schemePrestack Y.obj).deRham) (W := (schemePrestack (smoothProd X Y).obj).deRham)
    ((schemeDeRham k).map prod.fst) ((schemeDeRham k).map prod.snd) a j

end SatakeTheory

end
