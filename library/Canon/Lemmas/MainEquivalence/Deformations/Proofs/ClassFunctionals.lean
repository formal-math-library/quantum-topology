import Canon.Lemmas.MainEquivalence.Deformations.FunctionalClasses
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ClosedPointImages

/-!
# Functionals and classes of deformations of sheaves

Let a prestack have a unit triangle along its closed point, and map to another prestack.  On the
maps of a sheaf on the target to shifts of a sheaf with a universal functional, composition with a
map of degree two is composition with the class of the deformation of the first sheaf.

## Main results

* `SatakeTheory.MainEquivalence.unitShiftIso`: the shift by two of the structure sheaf.
* `SatakeTheory.MainEquivalence.exists_comp_shiftedFunctional`: composition with maps of degree two.
-/

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

/-- Tensor powers of an object that one monoidal functor carries to the image of another. -/
theorem exists_obj_tensorPowers_iso {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory D] (H : B ⥤ D) [H.Monoidal]
    (R : A ⥤ D) [R.Monoidal] {P : B} {a : A} (e : H.obj P ≅ R.obj a) (n : ℕ) :
    ∃ b, Nonempty (H.obj (tensorPowers P n) ≅ R.obj b) := by
  induction n with
  | zero => exact ⟨𝟙_ A, ⟨(Functor.Monoidal.εIso H).symm ≪≫ Functor.Monoidal.εIso R⟩⟩
  | succ n ih =>
    obtain ⟨b, ⟨i⟩⟩ := ih
    exact ⟨b ⊗ a, ⟨(Functor.Monoidal.μIso H _ _).symm ≪≫ (i ⊗ᵢ e) ≪≫ Functor.Monoidal.μIso R _ _⟩⟩

/-- The shift by two of the unit, in the image of a monoidal functor. -/
def unitShiftIso {B C : Type*} [Category* B] [Category* C] [MonoidalCategory B] [MonoidalCategory C]
    [HasShift B ℤ] [HasShift C ℤ] (F : B ⥤ C) [F.Monoidal] [F.CommShift ℤ]
    (j : shiftFunctor B (1 : ℤ) ≅ tensorLeft ((𝟙_ B)⟦(1 : ℤ)⟧)) :
    F.obj ((𝟙_ B)⟦(1 : ℤ)⟧ ⊗ (𝟙_ B)⟦(1 : ℤ)⟧) ≅ (𝟙_ C)⟦(2 : ℤ)⟧ :=
  F.mapIso ((j.app _).symm ≪≫ (shiftFunctorAdd' _ (1 : ℤ) 1 2 (by norm_num)).symm.app _) ≪≫
    (F.commShiftIso (2 : ℤ)).app _ ≪≫ (shiftFunctor _ (2 : ℤ)).mapIso (Functor.Monoidal.εIso F).symm

/-- Identifications of the values of functors cancel. -/
theorem comp_eq_map_of_eqToHom {B C D E : Type*} [Category* B] [Category* C] [Category* D]
    [Category* E] {F : B ⥤ C} {G : C ⥤ D} {H : B ⥤ E} {I : E ⥤ D} (i : F ⋙ G ≅ H ⋙ I) {V M : B}
    (hi : ∃ h, i.hom.app V = eqToHom h) {W : E} (b : H.obj V = W)
    {X : C} {s : I.obj W ≅ G.obj X} (hs : ∃ h, s.hom = eqToHom h) {t : X ≅ F.obj M} {r : V ≅ M}
    (ht : ∃ h, t.hom = eqToHom h ≫ F.map r.hom) :
    i.hom.app V ≫ I.map (eqToHom b) ≫ s.hom ≫ G.map t.hom = G.map (F.map r.hom) := by
  obtain ⟨h₁, h₁'⟩ := hi
  obtain ⟨h₃, h₃'⟩ := hs
  obtain ⟨h₄, h₄'⟩ := ht
  simp [h₁', h₃', h₄', eqToHom_map]

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftPullback
  isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O Q Z B : Prestack k} {q : Q ⟶ O} {p : B ⟶ Q}
  {S : ColoursQCoh hm B ⥤ ColoursQCoh hm Q} {adj : pullbackColourMap hm p ⊣ S}
  [∀ M N, IsIso (adj.projectionMap M N)] {T : UnitTriangle adj}
  (hT : letI := adj.rightAdjointLaxMonoidal; T.IsDerivation)
  (hB : IsPointwiseEquivalence (toPoint B))
  {F : ColoursQCoh hm O ⥤ ColoursQCoh hm Z} [F.Monoidal] [F.CommShift ℤ] {u : B ⟶ Z}
  (hu : IsPointwiseEquivalence u)
  (i : F ⋙ pullbackColourMap hm u ≅ pullbackColourMap hm q ⋙ pullbackColourMap hm p)
  [NatTrans.IsMonoidal i.hom]
  (j : shiftFunctor (ColoursQCoh hm O) (1 : ℤ) ≅ tensorLeft ((𝟙_ _)⟦(1 : ℤ)⟧))

include hT hB hu i in
/-- **Composition with a map of degree two** is composition with the class of the deformation of a
sheaf, up to a map of the coefficients. -/
theorem exists_comp_shiftedFunctional
    (hS : ∀ {V W : ColoursQCoh hm B} (_ : V ≅ (𝟙_ _)⟦(2 : ℤ)⟧) (_ : W ≅ (𝟙_ _)⟦(2 : ℤ)⟧)
      (a : S.obj V ⟶ S.obj W), ∃ l, a = S.map l)
    {K M : ColoursQCoh hm O} {κ : F.obj K ⟶ 𝟙_ _} (hκ : ∀ f : F.obj K ⟶ 𝟙_ _, ∃ s, f = κ ≫ s)
    {ξ : ShiftedHom K K (2 : ℤ)} (hξ : ∀ {V : ColoursQCoh hm B} (_ : V ≅ (𝟙_ _)⟦(2 : ℤ)⟧)
      (ψ : (pullbackColourMap hm q).obj (K⟦(2 : ℤ)⟧) ⟶ S.obj V),
        ∃ (c : _ ⟶ S.obj (𝟙_ _)) (ζ : _ ⟶ _), (pullbackColourMap hm q).map ξ ≫ ψ = c ≫ ζ)
    {V : ColoursQCoh hm O} (hi : ∃ h, i.hom.app V = eqToHom h) (r : V ≅ M) {W : ColoursQCoh hm Q}
    (b : (pullbackColourMap hm q).obj V = W) {X : ColoursQCoh hm Z}
    (s : (pullbackColourMap hm p).obj W ≅ (pullbackColourMap hm u).obj X)
    (hs : ∃ h, s.hom = eqToHom h) (t : X ≅ F.obj M) (ht : ∃ h, t.hom = eqToHom h ≫ F.map r.hom)
    {L : ColoursQCoh hm Z} (e : L ≅ (𝟙_ _)⟦(2 : ℤ)⟧) {f : X ⟶ X ⊗ L}
    (l : (pullbackColourMap hm u).obj L ≅ T.degree)
    (hx : IsDeformationClass T (pullbackColourMap hm (toPoint Q))
      (s.hom ≫ (pullbackColourMap hm u).map f ≫ δ _ _ _ ≫ (s.inv ⊗ₘ l.hom))) :
    ∃ m : L ⟶ F.obj ((𝟙_ _)⟦(1 : ℤ)⟧ ⊗ (𝟙_ _)⟦(1 : ℤ)⟧), ∀ {n : ℕ} (h : (2 : ℤ) + n = (n + 2 : ℕ))
      (z : ShiftedHom M K (n : ℤ)), shiftedFunctional j F κ (z.comp ξ h) =
        (t.inv ≫ f ≫ t.hom ▷ L) ≫ shiftedFunctional j F κ z ▷ L ≫ _ ◁ m ≫ μ F _ _ ≫
          F.map (α_ (tensorPowers _ n) _ _).inv := by
  let := adj.rightAdjointLaxMonoidal
  have : (pullbackColourMap hm u).IsEquivalence := Tori.isEquivalence_colourPullback hu
  have : (pullbackColourMap hm (toPoint Q) ⋙ pullbackColourMap hm p).IsEquivalence := by
    have := Tori.isEquivalence_colourPullback hB
    exact Functor.isEquivalence_of_iso (F := pullbackColourMap hm (toPoint B))
      (eqToIso (pullbackColourMap_comp hm (comp_toPoint p)).symm)
  obtain ⟨E, hE⟩ := exists_naturalDerivation hT
    (R := pullbackColourMap hm (toPoint Q)) (pullbackColourMap hm q)
  let P : ColoursQCoh hm O := (𝟙_ _)⟦(1 : ℤ)⟧
  -- shifts of the structure sheaf
  let e₁ {Y Y' : Prestack k} (f : Y ⟶ Y') (n : ℤ) : (pullbackColourMap hm f).obj ((𝟙_ _)⟦n⟧) ≅
      (𝟙_ _)⟦n⟧ := ((pullbackColourMap hm f).commShiftIso n).app _ ≪≫
    (shiftFunctor _ n).mapIso (Functor.Monoidal.εIso _).symm
  let e₃ : (pullbackColourMap hm u).obj (F.obj (P ⊗ P)) ≅ (𝟙_ _)⟦(2 : ℤ)⟧ :=
    (pullbackColourMap hm u).mapIso (unitShiftIso F j) ≪≫ e₁ u 2
  have hP (n : ℕ) : E.app (tensorPowers P n) = 0 := by
    obtain ⟨a, ⟨e'⟩⟩ := exists_obj_tensorPowers_iso (pullbackColourMap hm q)
      (pullbackColourMap hm (toPoint Q)) (e₁ q 1 ≪≫ (e₁ (toPoint Q) 1).symm) n
    have h := (isDeformationClass_zero (T := T) (R := pullbackColourMap hm (toPoint Q))
      a).of_iso e'.symm
    exact (hE _).unique (by simpa using h)
  exact exists_shiftedFunctional_comp i E hE hP j hκ
    (fun f => (cancel_mono e₃.hom).1 ((eq_zero_of_hom_unit_shift hB (by norm_num) _).trans
      (Limits.zero_comp).symm))
    (fun a => hS (l.symm ≪≫ (pullbackColourMap hm u).mapIso e ≪≫ e₁ u 2) e₃ a)
    (fun ψ => hξ e₃ ψ) l.hom (IsDeformationClass.map_comp_δ_comp_eq i hE r (eqToIso b) s t
      (comp_eq_map_of_eqToHom i hi b hs ht) hx)

end SatakeTheory.MainEquivalence
