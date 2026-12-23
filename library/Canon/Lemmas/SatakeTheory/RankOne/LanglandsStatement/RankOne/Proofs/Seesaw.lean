import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ProperPushforward.UnitClass
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.BasePoint
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.ProductBaseChange
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.SheafClass

/-!
# The seesaw principle for a perfect stack with only constant functions

Let `W` be a perfect Artin stack with a point along which pullback is faithful, so that pullback
from the point to `W` is fully faithful, and let `π` be a point of `D` such that pullback to
`W × pt` detects isomorphisms.  A sheaf on `W × D` that is trivial on `W × pt` is pulled back
from `D`, as the counit of pullback and pushforward is invertible at it; so it is trivial as soon
as it is trivial on the other axis as well.

Original citation: Mumford, Abelian Varieties.
See more: Stacks Project, Tag 0EX7, for schemes.

## Main results

* `CategoryTheory.Adjunction.isIso_counit_app_of_square`: the categorical step.
* `DerivedGeometry.Prestack.sheafClass_eq_one_of_axes`: the seesaw principle.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory InfinityCat InfinityCat.Operators
open InfinityCat.SymmetricMonoidalInfinityCategory DerivedGeometry.PerfectStacks

noncomputable section

namespace SatakeTheory.RankOne.CategoryTheory.Adjunction

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {C' : Type u₃} [Category.{v₃} C'] {D' : Type u₄} [Category.{v₄} D']
  {L : D ⥤ C} {G : C ⥤ D} {L' : D' ⥤ C'} {G' : C' ⥤ D'}

/-- A counit is invertible at an object if after restriction, along which the adjunctions commute,
it lands in the image of a fully faithful left adjoint at an object whose endomorphisms commute,
and restriction detects isomorphisms. -/
theorem isIso_counit_app_of_square (adj : L ⊣ G) (adj' : L' ⊣ G') [L'.Full] [L'.Faithful]
    {U : C ⥤ C'} [U.ReflectsIsomorphisms] {u : D ⥤ D'} (sq : L ⋙ U ≅ u ⋙ L')
    (bc : G ⋙ u ≅ U ⋙ G') {X : C} {Y : D'} (e : U.obj X ≅ L'.obj Y)
    (hY : ∀ f g : Y ⟶ Y, f ≫ g = g ≫ f) : IsIso (adj.counit.app X) := by
  let ε := adj.counit.app X
  let j : U.obj (L.obj (G.obj X)) ≅ L'.obj Y :=
    sq.app (G.obj X) ≪≫ L'.mapIso (bc.app X ≪≫ G'.mapIso e ≪≫ (asIso (adj'.unit.app Y)).symm)
  let φ : L'.obj Y ⟶ L'.obj Y := j.inv ≫ U.map ε ≫ e.hom
  let ψ := L'.preimage φ
  have h₁ : IsSplitEpi (G.map ε) := IsSplitEpi.mk' ⟨adj.unit.app (G.obj X),
    adj.right_triangle_components X⟩
  have h₂ : G'.map (U.map ε) = bc.inv.app _ ≫ u.map (G.map ε) ≫ bc.hom.app X := by
    have h := bc.hom.naturality ε
    simp only [Functor.comp_map] at h
    exact (Iso.inv_hom_id_app_assoc bc _ _).symm.trans (congrArg (bc.inv.app _ ≫ ·) h.symm)
  have h₃ : IsSplitEpi (G'.map φ) := by
    simp only [φ, Functor.map_comp, h₂]
    infer_instance
  have h₄ : ψ = adj'.unit.app Y ≫ G'.map φ ≫ inv (adj'.unit.app Y) := by
    have h := adj'.unit.naturality ψ
    simp only [Functor.id_map, Functor.comp_map, ψ, Functor.map_preimage] at h
    rw [← reassoc_of% h, IsIso.hom_inv_id, Category.comp_id]
  have : IsSplitEpi ψ := by rw [h₄]; infer_instance
  have : IsIso ψ := ⟨section_ ψ, (hY _ _).trans (IsSplitEpi.id ψ), IsSplitEpi.id ψ⟩
  have hφ : IsIso φ := L'.map_preimage φ ▸ inferInstanceAs (IsIso (L'.map ψ))
  have : IsIso (U.map ε) := by
    rw [show U.map ε = j.hom ≫ φ ≫ e.inv by simp [φ]]
    infer_instance
  exact isIso_of_reflects_iso ε U

end SatakeTheory.RankOne.CategoryTheory.Adjunction

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- The structure sheaf has the class one. -/
theorem sheafClass_structureSheaf (Y : Prestack k) : sheafClass (structureSheaf Y) = 1 :=
  toSkeleton_eq_toSkeleton_iff.2 (nonempty_iso_unit_of_isTensorOf
    (C := qcohTensorCategory Y (isSymmetricMonoidal_qcoh Y))
    (LanglandsStatement.BasePoint.isTensorOf_structureSheaf Y ![] fun i => i.elim0)
    (underlyingColour (C := qcohTensorCategory Y (isSymmetricMonoidal_qcoh Y))
      (structureSheaf Y)).2)

/-- Endomorphisms of the structure sheaf commute. -/
theorem comp_comm_structureSheaf (Y : Prestack k)
    (f g : hoObj (structureSheaf Y) ⟶ hoObj (structureSheaf Y)) : f ≫ g = g ≫ f := by
  let C := qcohTensorCategory Y (isSymmetricMonoidal_qcoh Y)
  have := isEquivalence_underlyingToColours (C := C)
  obtain ⟨i⟩ := nonempty_iso_unit_of_isTensorOf (C := C)
    (LanglandsStatement.BasePoint.isTensorOf_structureSheaf Y ![] fun i => i.elim0)
    (underlyingColour (C := C) (structureSheaf Y)).2
  let F := underlyingToColours C
  have hcomm : ∀ a b : 𝟙_ (Colours (isOperatorCategory_homotopyIndex C)) ⟶ 𝟙_ _,
      a ≫ b = b ≫ a := fun a b => by
    have ha : a = (ρ_ _).inv ≫ a ▷ 𝟙_ _ ≫ (ρ_ _).hom := by
      rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]
    have hb : b = (ρ_ _).inv ≫ 𝟙_ _ ◁ b ≫ (ρ_ _).hom := by
      rw [← unitors_equal, leftUnitor_naturality, unitors_equal, Iso.inv_hom_id_assoc]
    rw [ha, hb]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [whisker_exchange_assoc]
  refine F.map_injective ((i.homCongr i).injective ?_)
  refine (congrArg (i.homCongr i) (F.map_comp f g)).trans
    ((Iso.homCongr_comp i i i _ _).trans ?_)
  exact (hcomm _ _).trans ((Iso.homCongr_comp i i i _ _).symm.trans
    (congrArg (i.homCongr i) (F.map_comp g f).symm))

/-- **A stack with a point along which pullback is faithful has only constant functions**:
pullback from the point to its product with the point is fully faithful. -/
theorem fullyFaithful_underlyingPullback_prodSnd_point {W : Prestack k} {w : Prestack.point k ⟶ W}
    (hw : (hoFunctor.map (underlyingPullback w)).toFunctor.Faithful) :
    (hoFunctor.map (underlyingPullback (prod.snd W (Prestack.point k)))).toFunctor.Full ∧
      (hoFunctor.map (underlyingPullback (prod.snd W (Prestack.point k)))).toFunctor.Faithful := by
  let c : W ⟶ Prestack.prod W (Prestack.point k) := prod.lift (𝟙 W) (toPoint W)
  have hpt : ∀ {Y : Prestack k} (f g : Y ⟶ Prestack.point k), f = g := fun {Y} f g =>
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((Category.comp_id _).symm.trans
      ((Over.w _).trans ((Over.w _).symm.trans (Category.comp_id _)))))
  have hc : prod.fst W (Prestack.point k) ≫ c = 𝟙 _ := prod.hom_ext
    (by rw [Category.assoc, prod.lift_fst, Category.comp_id, Category.id_comp]) (hpt _ _)
  have : IsIso (underlyingPullback c) := ⟨underlyingPullback (prod.fst W (Prestack.point k)),
    by rw [← underlyingPullback_comp, hc, underlyingPullback_id],
    by rw [← underlyingPullback_comp, prod.lift_fst, underlyingPullback_id]⟩
  let P := (hoFunctor.map (underlyingPullback (prod.snd W (Prestack.point k)))).toFunctor
  let S := (hoFunctor.map (underlyingPullback c)).toFunctor ⋙
    (hoFunctor.map (underlyingPullback w)).toFunctor
  have : (hoFunctor.map (underlyingPullback c)).toFunctor.IsEquivalence :=
    (Cat.equivOfIso (hoFunctor.mapIso (asIso (underlyingPullback c)))).isEquivalence_functor
  have : S.Faithful := Functor.Faithful.comp _ _
  let e : P ⋙ S ≅ 𝟭 _ := eqToIso (by
    change ((hoFunctor.map (underlyingPullback (prod.snd W (Prestack.point k))) ≫
      hoFunctor.map (underlyingPullback c) ≫ hoFunctor.map (underlyingPullback w)).toFunctor) = _
    rw [← hoFunctor.map_comp, ← hoFunctor.map_comp, ← underlyingPullback_comp,
      ← underlyingPullback_comp, hpt ((w ≫ c) ≫ prod.snd W (Prestack.point k)) (𝟙 _),
      underlyingPullback_id, hoFunctor.map_id]
    rfl)
  have : (P ⋙ S).Faithful := Functor.Faithful.of_iso e.symm
  have : (P ⋙ S).Full := Functor.Full.of_iso e.symm
  exact ⟨Functor.Full.of_comp_faithful P S, Functor.Faithful.of_comp P S⟩

/-- **The seesaw principle**: a sheaf on `W × D` that is trivial on both axes is trivial. -/
theorem sheafClass_eq_one_of_axes {W D : Prestack k} (hW : IsPerfectArtinStack W)
    {w : Prestack.point k ⟶ W} (hw : (hoFunctor.map (underlyingPullback w)).toFunctor.Faithful)
    {π : Prestack.point k ⟶ D}
    (hπ : (hoFunctor.map (underlyingPullback (prod.map (𝟙 W) π))).toFunctor.ReflectsIsomorphisms)
    {c : SheafClasses (Prestack.prod W D)} (h₁ : pullbackClass (prod.map (𝟙 W) π) c = 1)
    (h₂ : pullbackClass (prod.lift (toPoint D ≫ w) (𝟙 D)) c = 1) : c = 1 := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨G, adj, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW D
  obtain ⟨G', adj', -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW (Prestack.point k)
  obtain ⟨θ⟩ : Nonempty ((hoFunctor.map (G.hom ≫ underlyingPullback π)).toFunctor ≅
      (hoFunctor.map (underlyingPullback (prod.map (𝟙 W) π) ≫ G'.hom)).toFunctor) := by
    have := (underlyingQCat (qcohMonoidal hq (Prestack.prod W D))).property
    have := (underlyingQCat (qcohMonoidal hq (Prestack.point k))).property
    exact (areNaturallyEquivalent_pullback_prodSnd hq hW π adj adj').nonempty_iso_hoFunctor
  obtain ⟨M, rfl⟩ := exists_sheafClass_eq c
  rw [pullbackClass_sheafClass, ← sheafClass_structureSheaf, sheafClass_eq_iff] at h₁
  rw [pullbackClass_sheafClass] at h₂
  obtain ⟨hfull, hfaith⟩ := fullyFaithful_underlyingPullback_prodSnd_point hw
  let P := (hoFunctor.map (underlyingPullback (prod.snd W D))).toFunctor
  let U := (hoFunctor.map (underlyingPullback (prod.map (𝟙 W) π))).toFunctor
  let v := (hoFunctor.map (underlyingPullback π)).toFunctor
  let P' := (hoFunctor.map (underlyingPullback (prod.snd W (Prestack.point k)))).toFunctor
  let R := (hoFunctor.map G.hom).toFunctor
  let R' := (hoFunctor.map G'.hom).toFunctor
  let a : P ⊣ R := adj.homotopyCategoryAdjunction
  let a' : P' ⊣ R' := adj'.homotopyCategoryAdjunction
  let sq : P ⋙ U ≅ v ⋙ P' := eqToIso (by
    change (hoFunctor.map (underlyingPullback (prod.snd W D)) ≫
      hoFunctor.map (underlyingPullback (prod.map (𝟙 W) π))).toFunctor =
        (hoFunctor.map (underlyingPullback π) ≫
          hoFunctor.map (underlyingPullback (prod.snd W (Prestack.point k)))).toFunctor
    rw [← hoFunctor.map_comp, ← hoFunctor.map_comp, ← underlyingPullback_comp,
      ← underlyingPullback_comp, prod.map_snd])
  let bc : R ⋙ v ≅ U ⋙ R' :=
    (eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp G.hom _))).symm ≪≫ θ ≪≫
      eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ G'.hom))
  obtain ⟨e⟩ := h₁
  let e' : U.obj (hoObj M) ≅ P'.obj (hoObj (structureSheaf (Prestack.point k))) :=
    e ≪≫ eqToIso (congrArg hoObj
      (underlyingPullback_structureSheaf (prod.snd W (Prestack.point k))).symm)
  have : U.ReflectsIsomorphisms := hπ
  have : P'.Full := hfull
  have : P'.Faithful := hfaith
  have := CategoryTheory.Adjunction.isIso_counit_app_of_square a a' sq bc e'
    (comp_comm_structureSheaf _)
  obtain ⟨N, hN⟩ : ∃ N : (QCoh D : SSet.{u + 1}) _⦋0⦌, hoObj N = R.obj (hoObj M) :=
    Truncated.HomotopyCategory.mk_surjective (V := (truncation 2).obj (QCoh D : SSet.{u + 1})) _
  let i₁ : hoObj M ≅ P.obj (R.obj (hoObj M)) := (asIso (a.counit.app (hoObj M))).symm
  let i₂ : P.obj (R.obj (hoObj M)) ≅ P.obj (hoObj N) := eqToIso (congrArg P.obj hN.symm)
  let i₃ : P.obj (hoObj N) ≅ hoObj ((underlyingPullback (prod.snd W D)).app (op ⦋0⦌) N) :=
    Iso.refl _
  have hM : sheafClass M = pullbackClass (prod.snd W D) (sheafClass N) :=
    (sheafClass_eq_iff.2 ⟨i₁ ≪≫ i₂ ≪≫ i₃⟩).trans (pullbackClass_sheafClass _ N).symm
  rw [← pullbackClass_sheafClass, hM, pullbackClass_pullbackClass, prod.lift_snd,
    pullbackClass_sheafClass, underlyingPullback_id] at h₂
  rw [hM, show sheafClass N = 1 from h₂, map_one]

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
