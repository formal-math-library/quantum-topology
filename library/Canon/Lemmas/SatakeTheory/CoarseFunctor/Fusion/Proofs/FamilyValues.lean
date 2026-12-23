import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.RestrictedColours

/-!
# Families of colours of sheaves

Let objects over colours with labels be read as tuples of sheaves.  A family of objects over the
Hecke colours whose readings are sheaves consists of the colours of these sheaves, and its maps are
the restrictions along maps of labels.

See more: Beilinson–Drinfeld, *Chiral algebras*, Section 3.4.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.CommonLabels.over`: the Hecke colours with labels in a given set.
* `SatakeTheory.CoarseFunctor.SheafReading.exists_values`: such families are the colours of their
  sheaves.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne
open CategoryTheory.Functor (BaseChange)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open NewLabels

/-- The Hecke colours with a map of their labels onto given ones. -/
def CommonLabels.over (Q : NewLabels.{u + 1} 0) :
    Over Q ⥤ CommonLabels.{u + 1} (Fin (Q.card + 1)) where
  obj J := ⟨colour.obj J.left, fun _ _ _ => trivial, fun _ i => Hom.label J.hom i⟩
  map t := ⟨colour.map t.left, fun (_ _ : Fin 1) _ i =>
    congrArg (fun f : _ ⟶ Q => Hom.label f i) (Over.w t)⟩
  map_id J := Subtype.ext (colour.map_id J.left)
  map_comp t t' := Subtype.ext (colour.map_comp t.left t'.left)

namespace SheafReading

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} (R : SheafReading hm X W P O)

/-- **Families of colours whose readings are sheaves** have the restrictions of these sheaves as
maps. -/
theorem exists_values {ℱ : Type*} [Category* ℱ] (V : ℱ × NewLabels.{u + 1} 0 ⥤ 𝒳)
    (hV : ∀ {Z Z' : ℱ × NewLabels.{u + 1} 0} (f : Z ⟶ Z'),
      P.IsHomLift (NewLabels.colour.map f.2) (V.map f))
    (M : ∀ Q : NewLabels.{u + 1} 0, ℱ ⥤ ColoursQCoh hm (spreadPrestack X W (Labels.{u} Q.card)))
    (hM : ∀ {Q Q' : NewLabels.{u + 1} 0} (s : Q ⟶ Q') (G : ℱ),
      (sheafRelabel (Hom.label s)).obj ((M Q).obj G) = (M Q').obj G)
    (hread : ∀ Q, BaseChange.lift _ P (CategoryTheory.Prod.snd ℱ (Over Q) ⋙ CommonLabels.over Q)
      ((𝟭 ℱ).prod (Over.forget Q) ⋙ V) (fun f => hV (((𝟭 ℱ).prod (Over.forget Q)).map f)) ⋙
        R.read Q.card = CategoryTheory.Prod.fst _ _ ⋙ M Q ⋙ Functor.Fiber.fiberInclusion ⋙
          (R.sheaf Q.card).functor) :
    ∃ ν : ∀ (G : ℱ) (J : NewLabels.{u + 1} 0), V.obj (G, J) ≅ (R.colour J.card).obj ((M J).obj G),
      (∀ G J, P.IsHomLift (𝟙 (NewLabels.colour.obj J)) (ν G J).hom) ∧
      ∀ {G G' : ℱ} {J J' : NewLabels.{u + 1} 0} (g : G ⟶ G') (t : J ⟶ J'),
        V.map ((g, t) : (G, J) ⟶ (G', J')) ≫ (ν G' J').hom = (ν G J).hom ≫
          (R.restrictHom t _).total ≫ (R.colour J'.card).map (eqToHom (hM t G) ≫ (M J').map g) := by
  let L (Q : NewLabels.{u + 1} 0) := BaseChange.lift (CommonLabels.forget _) P
    (CategoryTheory.Prod.snd ℱ (Over Q) ⋙ CommonLabels.over Q)
    ((𝟭 ℱ).prod (Over.forget Q) ⋙ V) (fun f => hV (((𝟭 ℱ).prod (Over.forget Q)).map f))
  have hobj (G : ℱ) {J Q : NewLabels.{u + 1} 0} (t : J ⟶ Q) :
      (R.read Q.card).obj ((L Q).obj (G, Over.mk t)) =
        (R.read Q.card).obj ((R.point Q.card).obj ((M Q).obj G)) :=
    (Functor.congr_obj (hread Q) (G, Over.mk t)).trans (R.read_point _).symm
  have hex (G : ℱ) (J : NewLabels.{u + 1} 0) :
      ∃ ν : (L J).obj (G, Over.mk (𝟙 J)) ⟶ (R.point J.card).obj ((M J).obj G),
        ν.base.1 = 𝟙 (NewLabels.colour.obj J) ∧
          (R.read J.card).map ν = eqToHom (hobj G (𝟙 J)) := by
    obtain ⟨ν, ⟨hb, hr⟩, -⟩ := R.existsUnique_hom (x := (L J).obj (G, Over.mk (𝟙 J)))
      (A := (M J).obj G) ⟨𝟙 (NewLabels.colour.obj J), fun (_ _ : Fin 1) _ _ => rfl⟩
      (g := eqToHom (hobj G (𝟙 J))) (by
        refine (FactorisationOperad.toFinPtd.map_id _).symm ▸ ?_
        exact IsHomLift.eqToHom_domain_lift_id _ (Functor.congr_obj (R.read_comp _) _))
    exact ⟨ν, congrArg Subtype.val hb, hr⟩
  choose ν hb hr using hex
  have hi (G : ℱ) (J : NewLabels.{u + 1} 0) : IsIso (ν G J).total := by
    have h := R.isStronglyCocartesian_of_read (φ := ν G J) (hr G J ▸ isUniversalArrow_of_isIso _)
    rw [hb] at h
    have : P.IsStronglyCocartesian (𝟙 (NewLabels.colour.obj J)) (ν G J).total := h
    exact Functor.IsStronglyCocartesian.isIso_of_base_isIso P (𝟙 (NewLabels.colour.obj J)) _
  refine ⟨fun G J => @asIso _ _ _ _ (ν G J).total (hi G J), fun G J => ?_,
    fun {G G' J J'} g t => ?_⟩
  · exact hb G J ▸ (ν G J).isHomLift
  · have h : (L J').map ((g, Over.homMk t) : (G, Over.mk t) ⟶ (G', Over.mk (𝟙 J'))) ≫ ν G' J' =
        (relabelObjects (Hom.label t)).map (ν G J) ≫ R.restrictHom t _ ≫
          (R.point J'.card).map (eqToHom (hM t G) ≫ (M J').map g) := by
      refine R.hom_ext ?_ ?_
      · refine Subtype.ext ?_
        refine (congrArg (_ ≫ ·) (hb G' J')).trans (Eq.trans ?_ (congrArg₂ (· ≫ ·) (hb G J)
          (congrArg (fun f => f.1 ≫ 𝟙 _) (R.base_restrictHom t _))).symm)
        exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
      · have e₁ : (R.read J'.card).map ((L J').map
            ((g, Over.homMk t) : (G, Over.mk t) ⟶ (G', Over.mk (𝟙 J')))) =
              eqToHom (Functor.congr_obj (hread J') (G, Over.mk t)) ≫
                (R.sheaf J'.card).functor.map ((M J').map g).1 ≫
                  eqToHom (Functor.congr_obj (hread J') (G', Over.mk (𝟙 J'))).symm :=
          Functor.congr_hom (hread J') _
        have e₂ : (R.read J'.card).map ((relabelObjects (Hom.label t)).map (ν G J)) = _ :=
          (Functor.congr_hom (R.relabel_read (Hom.label t)) (ν G J)).trans
            (congrArg (fun f => _ ≫ f ≫ _) ((congrArg (R.pull (Hom.label t)).functor.map
              (hr G J)).trans (eqToHom_map _ _)))
        have e₃ : (R.sheaf J'.card).functor.map (eqToHom (hM t G) ≫ (M J').map g).1 =
            eqToHom (congrArg (fun A => (R.sheaf J'.card).functor.obj A.1) (hM t G)) ≫
              (R.sheaf J'.card).functor.map ((M J').map g).1 :=
          ((Functor.Fiber.fiberInclusion ⋙ (R.sheaf J'.card).functor).map_comp _ _).trans
            (congrArg (· ≫ _) (eqToHom_map _ _))
        refine ((R.read J'.card).map_comp _ _).trans (Eq.trans ?_ (((R.read J'.card).map_comp
          _ _).trans (congrArg (_ ≫ ·) ((R.read J'.card).map_comp _ _))).symm)
        refine (congrArg₂ (· ≫ ·) e₁ (hr G' J')).trans (Eq.trans ?_ (congrArg₂ (· ≫ ·) e₂
          (congrArg₂ (· ≫ ·) (R.read_restrictHom t _) ((R.read_map_point _).trans
            (congrArg (fun f => _ ≫ f ≫ _) e₃)))).symm)
        simp only [eqToHom_trans, eqToHom_trans_assoc, Category.assoc]
        exact congrArg (fun f => _ ≫ _ ≫ f) (eqToHom_trans _ _)
    exact congrArg BaseChange.Hom.total h

end SheafReading

end SatakeTheory.CoarseFunctor

end
