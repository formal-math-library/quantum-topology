import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ClassData
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.PointClasses

/-!
# Classes over the point in monoidal homotopy categories

A class over the point, a map from the unit to an object pulled back from the point in the
homotopy category of sheaves, gives one in the monoidal homotopy category, bijectively, linearly
and naturally in the prestack.

See more: Lurie, *Higher algebra*, Remark 4.1.1.12.

## Main definitions and results

* `LanglandsSpectral.RankOne.colourClass`, with `colourClass_pullback`, `colourClass_add`,
  `colourClass_bijective`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations CommDGAlgCat DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack
open InfinityCat.SymmetricMonoidalInfinityCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {W Y : Prestack k}
  {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}

/-- The colour of the unit of the point is the unit. -/
theorem nonempty_colourUnit_point :
    Nonempty ((hoToColours hm (Prestack.point k)).obj (unitSheaf (Prestack.point k)) ≅
      𝟙_ (ColoursQCoh hm (Prestack.point k))) :=
  nonempty_objColour_iso_unit (C := qcohMonoidal hm (Prestack.point k))
    (IsUnitVertex.isUnitObject _ (isUnitVertex_structureSheaf (Prestack.point k)))

/-- The colour of the unit of the point, identified with the unit. -/
def colourUnitPoint : (hoToColours hm (Prestack.point k)).obj (unitSheaf (Prestack.point k)) ≅
    𝟙_ (ColoursQCoh hm (Prestack.point k)) :=
  (nonempty_colourUnit_point hm).some

/-- The pullback of an object of the point, in the monoidal homotopy category. -/
abbrev colourFromPoint (Y : Prestack k) (L : hoFunctor.obj
    (QCoh (Prestack.point k) : SSet.{u + 1})) :
    ColoursQCoh hm Y :=
  (pullbackColourMap hm (toPoint Y)).obj ((hoToColours hm (Prestack.point k)).obj L)

/-- Pullback to a prestack commutes with the passage to colours. -/
theorem hoToColours_obj_hoPullback (f : W ⟶ Y) (M : hoFunctor.obj (QCoh Y : SSet.{u + 1})) :
    (pullbackColourMap hm f).obj ((hoToColours hm Y).obj M) =
      (hoToColours hm W).obj ((hoPullback f).obj M) :=
  rfl

/-- Pullback to a prestack commutes with the passage to colours on maps. -/
theorem map_hoToColours_map (f : W ⟶ Y) {M N : hoFunctor.obj (QCoh Y : SSet.{u + 1})} (g : M ⟶ N) :
    (pullbackColourMap hm f).map ((hoToColours hm Y).map g) =
      eqToHom (hoToColours_obj_hoPullback hm f M) ≫
        (hoToColours hm W).map ((hoPullback f).map g) ≫
          eqToHom (hoToColours_obj_hoPullback hm f N).symm := by
  have h := (underlyingToColoursIso (C := qcohMonoidal hm Y) (D := qcohMonoidal hm W)
    (isSymMonFunctor_pullback hm f)).hom.naturality g
  exact ((Category.comp_id _).symm.trans (h.trans (Category.id_comp _))).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Functors keep conjugates by identifications. -/
theorem map_eqToHom_conj {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B) {a b a' b' : A}
    (p : a = a') (g : a' ⟶ b') (q : b' = b) :
    F.map (eqToHom p ≫ g ≫ eqToHom q) =
      eqToHom (congrArg F.obj p) ≫ F.map g ≫ eqToHom (congrArg F.obj q) := by
  simp [eqToHom_map]

/-- The identity behind the naturality of colours of classes. -/
theorem conjugate_pullback {P A B : Type*} [Category* P] [Category* A] [Category* B]
    [MonoidalCategory P] [MonoidalCategory A] [MonoidalCategory B]
    {FA : P ⥤ A} [FA.Monoidal] {FB : P ⥤ B} [FB.Monoidal] {G : A ⥤ B} [G.Monoidal]
    (c : FB ≅ FA ⋙ G) [NatTrans.IsMonoidal c.hom] (hc : ∀ M, ∃ h, c.hom.app M = eqToHom h)
    {U Λ : P} (u : 𝟙_ P ⟶ U) {a b : A} {m : a ⟶ b} {a' b' : B} {m' : a' ⟶ b'}
    {p : G.obj a = a'} {p' : b' = G.obj b} (hm : G.map m = eqToHom p ≫ m' ≫ eqToHom p')
    {a'' b'' : B} {m'' : a'' ⟶ b''} {s : a'' = a'} {t : b' = b''}
    (hm'' : m'' = eqToHom s ≫ m' ≫ eqToHom t)
    {q : FA.obj U = a} {r : b = FA.obj Λ} {q' : FB.obj U = a''} {r' : b'' = FB.obj Λ}
    {X : 𝟙_ A ⟶ FA.obj Λ} (hX : X = (ε FA ≫ FA.map u ≫ eqToHom q) ≫ m ≫ eqToHom r)
    {X' : 𝟙_ B ⟶ FB.obj Λ} (hX' : X' = (ε FB ≫ FB.map u ≫ eqToHom q') ≫ m'' ≫ eqToHom r') :
    X' = ε G ≫ G.map X ≫ c.inv.app Λ := by
  subst hX hX'
  have hε : ε G ≫ G.map (ε FA) = ε FB ≫ c.hom.app _ := by
    simpa using (NatTrans.IsMonoidal.unit (τ := c.hom)).symm
  have hu := c.hom.naturality u
  simp only [Functor.comp_map] at hu
  obtain ⟨_, h₁⟩ := hc U
  obtain ⟨h₂', h₂⟩ := hc Λ
  have h₂i : c.inv.app Λ = eqToHom h₂'.symm := by
    rw [← cancel_epi (c.hom.app Λ), Iso.hom_inv_id_app, h₂, eqToHom_trans, eqToHom_refl]
  simp only [hm'', Functor.map_comp, eqToHom_map, hm, Category.assoc, h₂i]
  rw [reassoc_of% hε, ← reassoc_of% hu]
  erw [h₁]
  simp

/-- The unit, from the colour of the unit sheaf. -/
def colourUnit (Y : Prestack k) :
    𝟙_ (ColoursQCoh hm Y) ≅ (hoToColours hm Y).obj (unitSheaf Y) :=
  Functor.Monoidal.εIso (pullbackColourMap hm (toPoint Y)) ≪≫
    (pullbackColourMap hm (toPoint Y)).mapIso (colourUnitPoint hm).symm ≪≫
      eqToIso ((hoToColours_obj_hoPullback hm (toPoint Y) _).trans
        (congrArg (hoToColours hm Y).obj (hoPullback_obj_unitSheaf (toPoint Y))))

/-- **The colour of a class over the point.** -/
def colourClass (e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L) :
    𝟙_ (ColoursQCoh hm Y) ⟶ colourFromPoint hm Y L :=
  (colourUnit hm Y).hom ≫ (hoToColours hm Y).map e ≫
    eqToHom (hoToColours_obj_hoPullback hm (toPoint Y) L).symm

/-- Colours give all maps. -/
theorem colourClass_bijective : Function.Bijective (colourClass hm (Y := Y) (L := L)) := by
  have : (hoToColours hm Y).IsEquivalence := isEquivalence_underlyingToColours _
  refine ⟨fun a b h => (hoToColours hm Y).map_injective
    ((cancel_mono _).1 ((cancel_epi _).1 h)), fun c => ?_⟩
  obtain ⟨e, he⟩ := (hoToColours hm Y).map_surjective ((colourUnit hm Y).inv ≫ c ≫
    eqToHom (hoToColours_obj_hoPullback hm (toPoint Y) L))
  exact ⟨e, by simp [colourClass, he]⟩

/-- Colours of classes are linear. -/
theorem colourClass_add (e e' : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L) :
    letI := RK1.preadditive_hoSheaves Y
    colourClass hm (e + e') = colourClass hm e + colourClass hm e' := by
  let := (chosenColours hm Y).commShift
  have := (chosenColours hm Y).isTriangulated
  simp only [colourClass]
  refine Eq.trans ?_ (Preadditive.comp_add _ _ _ _ _ _)
  congr 1
  refine Eq.trans ?_ (Preadditive.add_comp _ _ _ _ _ _)
  exact congrArg (· ≫ _) ((hoToColours hm Y).map_add (f := e) (g := e'))

/-- The colour of a pullback of classes. -/
theorem map_pointClassPullback (f : W ⟶ Y)
    (e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L) :
    (hoToColours hm W).map (RK1.pointClassPullback f e) =
      eqToHom (congrArg (hoToColours hm W).obj (hoPullback_obj_unitSheaf f).symm) ≫
        (hoToColours hm W).map ((hoPullback f).map e) ≫
          eqToHom (congrArg (hoToColours hm W).obj
            (hoPullback_obj_base (toPoint_ext (f ≫ toPoint Y) (toPoint W)) L)) :=
  map_eqToHom_conj (hoToColours hm W) _ ((hoPullback f).map e) _

/-- The colour of a class, spelt out. -/
theorem colourClass_eq (e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L) :
    colourClass hm e = (ε (pullbackColourMap hm (toPoint Y)) ≫
      (pullbackColourMap hm (toPoint Y)).map (colourUnitPoint hm).inv ≫
        eqToHom ((hoToColours_obj_hoPullback hm (toPoint Y) _).trans
          (congrArg (hoToColours hm Y).obj (hoPullback_obj_unitSheaf (toPoint Y))))) ≫
      (hoToColours hm Y).map e ≫ eqToHom (hoToColours_obj_hoPullback hm (toPoint Y) L).symm :=
  rfl

/-- **Colours of classes are natural.** -/
theorem colourClass_pullback (f : W ⟶ Y) (e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L) :
    colourClass hm (RK1.pointClassPullback f e) =
      ε (pullbackColourMap hm f) ≫ (pullbackColourMap hm f).map (colourClass hm e) ≫
        (pullbackColourMapOfEq hm (toPoint_ext (f ≫ toPoint Y) (toPoint W))).inv.app _ := by
  exact conjugate_pullback (pullbackColourMapOfEq hm (toPoint_ext (f ≫ toPoint Y) (toPoint W)))
    (exists_pullbackColourMapOfEq_app hm (toPoint_ext (f ≫ toPoint Y) (toPoint W)))
    (colourUnitPoint hm).inv (map_hoToColours_map hm f e) (map_pointClassPullback hm f e)
    (colourClass_eq hm e) (colourClass_eq hm (RK1.pointClassPullback f e))

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
