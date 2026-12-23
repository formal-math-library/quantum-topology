import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.TupleArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.FramedCouniversal

/-!
# Couniversal arrows on framed bundles

Let `B` be the classifying stack of a connected reductive group and `x` a point of a complete curve.
Couniversal arrows over pairs of tuples, the first of which has `x` among its entries, give such
arrows on the bundles near `x` and the entries with a frame at `x`, for compact sheaves there.

## Main definitions

* `SatakeTheory.CoarseFunctor.framedArrows`: the arrows on framed bundles.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry LanglandsSpectral
  LanglandsSpectral.RankOne MonoidalCategory TensorPullback LanglandsStatement
open DerivedGeometry.Prestack (algebraPoints IsPerfectArtinStack)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

variable {S : Type*} [Category* S] {𝒜 : S → Type*} [∀ A, Category* (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {U O B Z : S} {o : U ⟶ O} {b : B ⟶ U} {b₀ : B ⟶ O} {q : B ⟶ Z} {z : Z ⟶ O}
  (hb : b ≫ o = b₀) (hz : q ≫ z = b₀) {e : 𝒜 U} {M : 𝒜 O}

theorem isIso_map_comp_inv (a : e ⟶ (F.map o).obj M) [IsIso a] :
    IsIso ((F.map b).map a ≫ (F.comp hb).hom.app M ≫ (F.comp hz).inv.app M) :=
  inferInstance

theorem isIso_comp_inv_map (a : (F.map o).obj M ⟶ e) [IsIso a] :
    IsIso ((F.comp hz).hom.app M ≫ (F.comp hb).inv.app M ≫ (F.map b).map a) :=
  inferInstance

end

open FramedFamily

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {x : (algebraPoints X).sections}
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H) {B : Prestack k}
  {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
  (hL : IsPerfectArtinStack (localSystems X B)) {Q : Type u} [Finite Q] [Nonempty Q] {κ : Type*}
  {J : κ → Type u} [∀ j, Finite (J j)] [∀ j, Nonempty (J j)] {𝒞 : Type*} [Category* 𝒞]
  {M : 𝒞 ⥤ ColoursQCoh hm ((spreads X B).obj (.ofKind ⊤))}
  {M' : 𝒞 ⥤ ColoursQCoh hm ((framedBundles x η).obj (all x))}
  (i : M' ≅ M ⋙ (colourPullbacks hm).map (forgetAll x _ _))
  {C : ColoursQCoh hm ((spreads X B).obj (.tuples X Q))} {R : 𝒞 ⥤ 𝒞}
  (θ : TupleArrows hm B (fun j => Option (J j)) M C R)
  {V : κ → FramedFamily x} {t : ∀ j, V j ⟶ tuples x Q} {t₁ : ∀ j, V j ⟶ tuples x (J j)}
  (hV : ∀ j, IsLimit (BinaryFan.mk (t j) (t₁ j)))
  {c : ColoursQCoh hm ((framedBundles x η).obj (tuples x Q))} (hc : factorsFiniteSums.{u} _ c)
  (κ₁ : c ⟶ ((colourPullbacks hm).map (forgetPoint x _ _ (.tuples X Q))).obj C) [IsIso κ₁]

/-- **Couniversal arrows on framed bundles**, from those over pairs of tuples. -/
def framedArrows : CouniversalArrows (framedPullbacks hm _ _) t t₁
    (fun j => toAll (tuples x (J j))) (fun j => toAll (V j)) M' c R :=
  θ.pull (G := framedBundles x η) (o := forgetAll x _ _) i
    (q₁ := fun j => forgetTo _ _ (consPoint x (J j)))
    (q := fun j => forgetTo _ _ (unionMap (t j) (t₁ j) (consPoint x (J j))))
    (fun j => forgetTo_unionMap_snd (t j) (t₁ j) (consPoint x (J j)) _ _)
    (fun j => forgetTo_unionMap_fst (t j) (t₁ j) (consPoint x (J j)) _ _)
    (fun j => (forgetTo_toSubsets _ _ (consPoint_subset x (J j))).symm)
    (fun j => (forgetTo_toSubsets _ _ (unionMap_subset (hV j) (consPoint_subset x (J j)))).symm)
    κ₁ fun j F a => by
      have h₁ := isIso_map_comp_inv (F := colourPullbacks hm)
        (forgetTo_toSubsets _ _ (consPoint_subset x (J j))).symm rfl (i.hom.app (R.obj F))
      have h₂ := isIso_comp_inv_map (F := colourPullbacks hm) (forgetTo_toSubsets _ _
        (unionMap_subset (hV j) (consPoint_subset x (J j)))).symm rfl (i.inv.app F)
      have h {d : ColoursQCoh hm ((framedBundles x η).obj (tuples x (J j)))} {z} (f₁ : d ⟶ _)
          (g : _ ⟶ z) (_ : IsIso f₁) (_ : IsIso g) (a) :=
        bijective_pullExterior_framedBundles hH hη hL (hV j) (isAdjointableMap_consPoint x (J j))
          (θ.bijective j F) hc κ₁ f₁ g a
      exact h _ _ h₁ h₂ a

end SatakeTheory.CoarseFunctor

end
