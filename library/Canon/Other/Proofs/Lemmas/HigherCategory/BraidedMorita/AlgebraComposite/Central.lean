import Canon.Other.Proofs.Lemmas.Category.Center.AlongMiddle
import Canon.Other.Proofs.Lemmas.Category.Center.Prod
import Canon.Other.Proofs.Lemmas.Category.Monoidal.Lift
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CompositeExtension

/-!
# The central structures of a composite of central algebras

A tensor category with a monoidal projection from pairs of two composable central algebras, an
identification of the two images of the middle category respecting the half-braidings, and the
universal property of the balanced product over the middle category, is a composite of the two
central algebras: pairs of central objects which centralize the images of the middle category go
to its centre.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u v₁ v₂ v₃ u₁ u₂ u₃

section

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D]
  {T : Type u₃} [Category.{v₃} T] [MonoidalCategory T] (P : C × D ⥤ T) [P.Monoidal]

/-- The crossings of two pairs of centralizing central objects past each other are inverse. -/
theorem pairCrossing_comp {Z Z' : DrinfeldCenter C} {W W' : DrinfeldCenter D}
    (hZ : (β_ Z Z').hom ≫ (β_ Z' Z).hom = 𝟙 _) (hW : (β_ W W').hom ≫ (β_ W' W).hom = 𝟙 _) :
    pairCrossing P Z W (Z'.1, W'.1) ≫ pairCrossing P Z' W' (Z.1, W.1) = 𝟙 _ := by
  have h : Prod.mkHom (Z.2.β Z'.1).hom (W.2.β W'.1).hom ≫
      Prod.mkHom (Z'.2.β Z.1).hom (W'.2.β W.1).hom = 𝟙 ((Z.1, W.1) ⊗ (Z'.1, W'.1)) :=
    Prod.ext (congrArg (fun t ↦ t.f) hZ) (congrArg (fun t ↦ t.f) hW)
  simp only [pairCrossing, Category.assoc]
  erw [Functor.Monoidal.δ_μ_assoc, ← P.map_comp_assoc, h, P.map_id, Category.id_comp,
    Functor.Monoidal.μ_δ]

/-- A square with one pair of opposite sides inverted on the two ends commutes. -/
private theorem square_invert {K : Type*} [Category K] {X Y Z W : K} {f : X ⟶ Y} {g : Y ⟶ X}
    {h : W ⟶ Z} {h' : Z ⟶ W} {u : X ⟶ Z} {v : Y ⟶ W} (hf : f ≫ g = 𝟙 X) (hh : h ≫ h' = 𝟙 W)
    (e : g ≫ u = v ≫ h) : u ≫ h' = f ≫ v := by
  rw [← Category.id_comp (u ≫ h'), ← hf, Category.assoc, reassoc_of% e, hh, Category.comp_id]

end

/-- The unit centralizes every object. -/
theorem centralize_unit {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
    (X : C) : (β_ (𝟙_ C) X).hom ≫ (β_ X (𝟙_ C)).hom = 𝟙 _ := by
  simp [braiding_tensorUnit_left, braiding_tensorUnit_right]

/-- Every object centralizes the unit. -/
theorem centralize_unit' {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
    (X : C) : (β_ X (𝟙_ C)).hom ≫ (β_ (𝟙_ C) X).hom = 𝟙 _ := by
  simp [braiding_tensorUnit_left, braiding_tensorUnit_right]

attribute [local instance] prodBraidedCategory

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  {X : Type u₃} [Category.{v₃} X] [MonoidalCategory X]

/-- Including into the left factor keeps carrying a morphism to the braiding. -/
theorem comp_inclLeft_braiding (F : X ⥤ C) [F.Monoidal] {x y : X} (c : x ⊗ y ⟶ y ⊗ x)
    (h : μ F x y ≫ F.map c = (β_ (F.obj x) (F.obj y)).hom ≫ μ F y x) :
    μ (F ⋙ inclLeft C D) x y ≫ (F ⋙ inclLeft C D).map c =
      (β_ ((F ⋙ inclLeft C D).obj x) ((F ⋙ inclLeft C D).obj y)).hom ≫
        μ (F ⋙ inclLeft C D) y x := by
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
  apply Prod.ext
  · change ((μ (inclLeft C D) _ _).1 ≫ μ F x y) ≫ F.map c =
      (β_ (F.obj x) (F.obj y)).hom ≫ (μ (inclLeft C D) _ _).1 ≫ μ F y x
    rw [Functor.prod'_μ_fst, Functor.prod'_μ_fst]
    simp [h]
  · change ((μ (inclLeft C D) _ _).2 ≫ 𝟙 (𝟙_ D)) ≫ 𝟙 (𝟙_ D) =
      (β_ (𝟙_ D) (𝟙_ D)).hom ≫ (μ (inclLeft C D) _ _).2 ≫ 𝟙 (𝟙_ D)
    rw [Functor.prod'_μ_snd, Functor.prod'_μ_snd]
    change ((λ_ (𝟙_ D)).hom ≫ 𝟙 _) ≫ 𝟙 _ = (β_ _ _).hom ≫ (λ_ (𝟙_ D)).hom ≫ 𝟙 _
    simp [← unitors_equal]

/-- Including into the right factor keeps carrying a morphism to the braiding. -/
theorem comp_inclRight_braiding (F : X ⥤ D) [F.Monoidal] {x y : X} (c : x ⊗ y ⟶ y ⊗ x)
    (h : μ F x y ≫ F.map c = (β_ (F.obj x) (F.obj y)).hom ≫ μ F y x) :
    μ (F ⋙ inclRight C D) x y ≫ (F ⋙ inclRight C D).map c =
      (β_ ((F ⋙ inclRight C D).obj x) ((F ⋙ inclRight C D).obj y)).hom ≫
        μ (F ⋙ inclRight C D) y x := by
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
  apply Prod.ext
  · change ((μ (inclRight C D) _ _).1 ≫ 𝟙 (𝟙_ C)) ≫ 𝟙 (𝟙_ C) =
      (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (μ (inclRight C D) _ _).1 ≫ 𝟙 (𝟙_ C)
    rw [Functor.prod'_μ_fst, Functor.prod'_μ_fst]
    change ((λ_ (𝟙_ C)).hom ≫ 𝟙 _) ≫ 𝟙 _ = (β_ _ _).hom ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 _
    simp [← unitors_equal]
  · change ((μ (inclRight C D) _ _).2 ≫ μ F x y) ≫ F.map c =
      (β_ (F.obj x) (F.obj y)).hom ≫ (μ (inclRight C D) _ _).2 ≫ μ F y x
    rw [Functor.prod'_μ_snd, Functor.prod'_μ_snd]
    simp [h]

end

variable {k : Type w} [CommRing k] {A B E : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {D : CentralAlgebra B E}

namespace CompositeMiddle

/-- A pair of central objects of two composable central algebras centralizes the middle
category. -/
def CentralizesMiddle (Z : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier) : Prop :=
  (∀ b, (β_ Z.1 (C.central.right.obj b)).hom ≫ (β_ (C.central.right.obj b) Z.1).hom = 𝟙 _) ∧
    ∀ b, (β_ (D.central.left.obj b) Z.2).hom ≫ (β_ Z.2 (D.central.left.obj b)).hom = 𝟙 _

variable {T : TensorCat.{w, v, u} k} {proj : C.carrier × D.carrier ⥤ T.carrier} [proj.Monoidal]
  (middle : C.rightFunctor ⋙ inclLeft C.carrier D.carrier ⋙ proj ≅
    D.leftFunctor ⋙ inclRight C.carrier D.carrier ⋙ proj)
  (hc : ∀ (b : B.carrier) (p : C.carrier × D.carrier),
    pairCrossing proj (C.central.right.obj b) (𝟙_ _) p ≫ proj.obj p ◁ middle.hom.app b =
      middle.hom.app b ▷ proj.obj p ≫ pairCrossing proj (𝟙_ _) (D.central.left.obj b) p)

include hc

/-- A pair centralizing the middle category crosses the middle isomorphisms tensored with
pairs. -/
theorem crosses {Z : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier}
    (hZ : CentralizesMiddle Z) :
    ExtendsAlong.Crosses (b := proj) (middleFamily middle) (DrinfeldCenter.prodFunctor.obj Z) := by
  refine ExtendsAlong.crosses_whiskeredMiddle _ _ fun b ↦ ?_
  let a : proj.obj ((C.central.right.obj b).1, 𝟙_ D.carrier) ⟶
      proj.obj (𝟙_ C.carrier, (D.central.left.obj b).1) := middle.hom.app b
  have h₁ : pairCrossing proj Z.1 Z.2 ((C.central.right.obj b).1, 𝟙_ D.carrier) ≫
      pairCrossing proj (C.central.right.obj b) (𝟙_ _) (Z.1.1, Z.2.1) = 𝟙 _ :=
    pairCrossing_comp proj (hZ.1 b) (centralize_unit' Z.2)
  have h₂ : pairCrossing proj (𝟙_ _) (D.central.left.obj b) (Z.1.1, Z.2.1) ≫
      pairCrossing proj Z.1 Z.2 (𝟙_ C.carrier, (D.central.left.obj b).1) = 𝟙 _ :=
    pairCrossing_comp proj (centralize_unit Z.1) (hZ.2 b)
  have h : pairCrossing proj (C.central.right.obj b) (𝟙_ _) (Z.1.1, Z.2.1) ≫
      proj.obj (Z.1.1, Z.2.1) ◁ a =
      a ▷ proj.obj (Z.1.1, Z.2.1) ≫
        pairCrossing proj (𝟙_ _) (D.central.left.obj b) (Z.1.1, Z.2.1) :=
    hc b (Z.1.1, Z.2.1)
  change proj.obj (Z.1.1, Z.2.1) ◁ a ≫
      pairCrossing proj Z.1 Z.2 (𝟙_ C.carrier, (D.central.left.obj b).1) =
    pairCrossing proj Z.1 Z.2 ((C.central.right.obj b).1, 𝟙_ D.carrier) ≫
      a ▷ proj.obj (Z.1.1, Z.2.1)
  exact square_invert h₁ h₂ h

variable [NatTrans.IsMonoidal middle.hom]
  (hb : IsCocontinuousBilinear k (Functor.curry.obj proj))
  (hU : letI := restrictRightAction C.rightFunctor C.carrier
    letI := restrictLeftAction D.leftFunctor D.carrier
    (middleBalancedFunctor middle
      (fun c ↦ (hb.cocontinuousLinear_left c).isRightExactLinear)
      (fun d ↦ (hb.cocontinuousLinear_right d).isRightExactLinear)
      ).IsBalancedDeligneKellyProduct)
  {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  (F : X ⥤ DrinfeldCenter C.carrier × DrinfeldCenter D.carrier) [F.Monoidal]
  (hF : ∀ x, CentralizesMiddle (F.obj x))

/-- The functor to the centre induced by pairs centralizing the middle category. -/
noncomputable def centralLift : X ⥤ DrinfeldCenter T.carrier :=
  (ExtendsAlong.Crosses (b := proj) (middleFamily middle)).lift (F ⋙ DrinfeldCenter.prodFunctor)
      (fun x ↦ crosses middle hc (hF x)) ⋙
    (extendsAlong middle hc hb hU T).centerMap (b := proj)
      ⟨inferInstance, inferInstance, inferInstance⟩

/-- The induced functor to the centre is monoidal. -/
noncomputable instance centralLiftMonoidal : (centralLift middle hc hb hU F hF).Monoidal :=
  letI := (extendsAlong middle hc hb hU T).centerMapBraided (b := proj)
    ⟨inferInstance, inferInstance, inferInstance⟩
  letI := liftMonoidal (ExtendsAlong.Crosses (b := proj) (middleFamily middle))
    (F ⋙ DrinfeldCenter.prodFunctor) (fun x ↦ crosses middle hc (hF x))
  inferInstanceAs ((ExtendsAlong.Crosses (b := proj) (middleFamily middle)).lift
      (F ⋙ DrinfeldCenter.prodFunctor) (fun x ↦ crosses middle hc (hF x)) ⋙
    (extendsAlong middle hc hb hU T).centerMap (b := proj)
      ⟨inferInstance, inferInstance, inferInstance⟩).Monoidal

omit [MonoidalCategory X] [F.Monoidal] in
/-- The induced half-braidings are those of pairs. -/
theorem centralLift_β (x : X) (p : C.carrier × D.carrier) :
    (((centralLift middle hc hb hU F hF).obj x).2.β (proj.obj p)).hom =
      pairCrossing proj (F.obj x).1 (F.obj x).2 p :=
  (extendsAlong middle hc hb hU T).crossing_app (b := proj)
    ⟨inferInstance, inferInstance, inferInstance⟩
    ⟨DrinfeldCenter.prodFunctor.obj (F.obj x), crosses middle hc (hF x)⟩ p

/-- The induced functor carries a morphism to the braiding when the pair of functors does. -/
theorem centralLift_braiding {x y : X} (c : x ⊗ y ⟶ y ⊗ x)
    (h : μ F x y ≫ F.map c = (β_ (F.obj x) (F.obj y)).hom ≫ μ F y x) :
    μ (centralLift middle hc hb hU F hF) x y ≫ (centralLift middle hc hb hU F hF).map c =
      (β_ ((centralLift middle hc hb hU F hF).obj x)
        ((centralLift middle hc hb hU F hF).obj y)).hom ≫
          μ (centralLift middle hc hb hU F hF) y x := by
  let L := (ExtendsAlong.Crosses (b := proj) (middleFamily middle)).lift
    (F ⋙ DrinfeldCenter.prodFunctor) (fun x ↦ crosses middle hc (hF x))
  let : L.Monoidal := liftMonoidal _ _ _
  let := (extendsAlong middle hc hb hU T).centerMapBraided (b := proj)
    ⟨inferInstance, inferInstance, inferInstance⟩
  let M := (extendsAlong middle hc hb hU T).centerMap (b := proj)
    ⟨inferInstance, inferInstance, inferInstance⟩
  have e : μ L x y ≫ L.map c = (β_ (L.obj x) (L.obj y)).hom ≫ μ L y x := by
    apply (ExtendsAlong.Crosses (b := proj) (middleFamily middle)).hom_ext
    change μ (F ⋙ DrinfeldCenter.prodFunctor) x y ≫ (F ⋙ DrinfeldCenter.prodFunctor).map c =
      (β_ (DrinfeldCenter.prodFunctor.obj (F.obj x))
        (DrinfeldCenter.prodFunctor.obj (F.obj y))).hom ≫ μ (F ⋙ DrinfeldCenter.prodFunctor) y x
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc,
      ← Functor.map_comp, h, Functor.map_comp, Functor.LaxBraided.braided_assoc]
  change μ (L ⋙ M) x y ≫ (L ⋙ M).map c = (β_ (M.obj (L.obj x)) (M.obj (L.obj y))).hom ≫
    μ (L ⋙ M) y x
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc,
    ← M.map_comp, e, M.map_comp, Functor.LaxBraided.braided_assoc]

/-- The underlying functor of the lift of a central functor into the left factor. -/
noncomputable def centralLiftInclLeft (U : X ⥤ DrinfeldCenter C.carrier) [U.Monoidal]
    (hF : ∀ x, CentralizesMiddle
      ((U ⋙ inclLeft (DrinfeldCenter C.carrier) (DrinfeldCenter D.carrier)).obj x)) :
    centralLift middle hc hb hU _ hF ⋙ DrinfeldCenter.forget T.carrier ≅
      (U ⋙ DrinfeldCenter.forget C.carrier) ⋙ inclLeft C.carrier D.carrier ⋙ proj :=
  NatIso.ofComponents (fun x ↦ Iso.refl (proj.obj ((U.obj x).1, 𝟙_ _)))
    fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

/-- The comparison for the left factor is monoidal. -/
theorem centralLiftInclLeft_isMonoidal (U : X ⥤ DrinfeldCenter C.carrier) [U.Monoidal]
    (hF : ∀ x, CentralizesMiddle
      ((U ⋙ inclLeft (DrinfeldCenter C.carrier) (DrinfeldCenter D.carrier)).obj x)) :
    NatTrans.IsMonoidal (centralLiftInclLeft middle hc hb hU U hF).hom where
  unit := by
    refine (Category.comp_id _).trans ?_
    rw [Functor.LaxMonoidal.comp_ε]
    change 𝟙 _ ≫ ε proj ≫ proj.map (ε
        ((U ⋙ inclLeft (DrinfeldCenter C.carrier) (DrinfeldCenter D.carrier)) ⋙
          DrinfeldCenter.prodFunctor)).f =
      (ε proj ≫ proj.map (ε (inclLeft C.carrier D.carrier))) ≫
        proj.map ((inclLeft C.carrier D.carrier).map (ε (U ⋙ DrinfeldCenter.forget C.carrier)))
    rw [Category.assoc, ← proj.map_comp]
    erw [Category.id_comp]
    refine congrArg (fun t ↦ ε proj ≫ proj.map t) (Prod.ext ?_ ?_)
    · change 𝟙 _ ≫ ((ε (inclLeft (DrinfeldCenter C.carrier) (DrinfeldCenter D.carrier))).1 ≫
          ε U).f =
        (ε (inclLeft C.carrier D.carrier)).1 ≫ 𝟙 _ ≫ (ε U).f
      rw [Functor.prod'_ε_fst, Functor.prod'_ε_fst]
      simp
    · change 𝟙 _ ≫ ((ε (inclLeft (DrinfeldCenter C.carrier) (DrinfeldCenter D.carrier))).2 ≫
          𝟙 (𝟙_ (DrinfeldCenter D.carrier))).f =
        (ε (inclLeft C.carrier D.carrier)).2 ≫ 𝟙 (𝟙_ D.carrier)
      rw [Functor.prod'_ε_snd, Functor.prod'_ε_snd]
      change 𝟙 _ ≫ (𝟙 (𝟙_ (DrinfeldCenter D.carrier)) ≫ 𝟙 _).f = 𝟙 (𝟙_ D.carrier) ≫ 𝟙 _
      simp
  tensor := fun x y ↦ by
    refine (Category.comp_id _).trans ?_
    refine Eq.trans ?_ ((congrArg (· ≫ _) (MonoidalCategory.id_tensorHom_id _ _)).trans
      (Category.id_comp _)).symm
    change 𝟙 _ ≫ μ proj _ _ ≫ proj.map (μ
        ((U ⋙ inclLeft (DrinfeldCenter C.carrier) (DrinfeldCenter D.carrier)) ⋙
          DrinfeldCenter.prodFunctor) x y).f =
      (μ proj _ _ ≫ proj.map (μ (inclLeft C.carrier D.carrier)
          (U.obj x).1 (U.obj y).1)) ≫
        proj.map ((inclLeft C.carrier D.carrier).map
          (μ (U ⋙ DrinfeldCenter.forget C.carrier) x y))
    rw [Category.assoc, ← proj.map_comp]
    erw [Category.id_comp]
    refine congrArg (fun t ↦ μ proj _ _ ≫ proj.map t) (Prod.ext ?_ ?_)
    · change 𝟙 _ ≫ ((μ (inclLeft (DrinfeldCenter C.carrier) (DrinfeldCenter D.carrier))
            (U.obj x) (U.obj y)).1 ≫ μ U x y).f =
        (μ (inclLeft C.carrier D.carrier) (U.obj x).1
            (U.obj y).1).1 ≫ 𝟙 _ ≫ (μ U x y).f
      rw [Functor.prod'_μ_fst, Functor.prod'_μ_fst]
      simp
    · change 𝟙 _ ≫ ((μ (inclLeft (DrinfeldCenter C.carrier) (DrinfeldCenter D.carrier))
            (U.obj x) (U.obj y)).2 ≫
          𝟙 (𝟙_ (DrinfeldCenter D.carrier))).f =
        (μ (inclLeft C.carrier D.carrier) (U.obj x).1
            (U.obj y).1).2 ≫ 𝟙 (𝟙_ D.carrier)
      rw [Functor.prod'_μ_snd, Functor.prod'_μ_snd]
      change 𝟙 _ ≫ ((λ_ (𝟙_ (DrinfeldCenter D.carrier))).hom ≫ 𝟙 _).f =
        (λ_ (𝟙_ D.carrier)).hom ≫ 𝟙 _
      simp

/-- The comparison for the left factor crosses pairs by their crossings. -/
theorem centralLiftInclLeft_crossing (U : X ⥤ DrinfeldCenter C.carrier) [U.Monoidal]
    (hF : ∀ x, CentralizesMiddle
      ((U ⋙ inclLeft (DrinfeldCenter C.carrier) (DrinfeldCenter D.carrier)).obj x))
    (x : X) (p : C.carrier × D.carrier) :
    (((centralLift middle hc hb hU _ hF).obj x).2.β (proj.obj p)).hom ≫
        proj.obj p ◁ (centralLiftInclLeft middle hc hb hU U hF).hom.app x =
      (centralLiftInclLeft middle hc hb hU U hF).hom.app x ▷ proj.obj p ≫
        pairCrossing proj (U.obj x) (𝟙_ _) p :=
  (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans
    ((Category.comp_id _).trans ((centralLift_β middle hc hb hU _ hF x p).trans
      ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).symm))

/-- The underlying functor of the lift of a central functor into the right factor. -/
noncomputable def centralLiftInclRight (U : X ⥤ DrinfeldCenter D.carrier) [U.Monoidal]
    (hF : ∀ x, CentralizesMiddle
      ((U ⋙ inclRight (DrinfeldCenter C.carrier) (DrinfeldCenter D.carrier)).obj x)) :
    centralLift middle hc hb hU _ hF ⋙ DrinfeldCenter.forget T.carrier ≅
      (U ⋙ DrinfeldCenter.forget D.carrier) ⋙ inclRight C.carrier D.carrier ⋙ proj :=
  NatIso.ofComponents (fun x ↦ Iso.refl (proj.obj (𝟙_ _, (U.obj x).1)))
    fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

/-- The comparison for the right factor is monoidal. -/
theorem centralLiftInclRight_isMonoidal (U : X ⥤ DrinfeldCenter D.carrier) [U.Monoidal]
    (hF : ∀ x, CentralizesMiddle
      ((U ⋙ inclRight (DrinfeldCenter C.carrier) (DrinfeldCenter D.carrier)).obj x)) :
    NatTrans.IsMonoidal (centralLiftInclRight middle hc hb hU U hF).hom where
  unit := by
    refine (Category.comp_id _).trans ?_
    rw [Functor.LaxMonoidal.comp_ε]
    change 𝟙 _ ≫ ε proj ≫ proj.map (ε
        ((U ⋙ inclRight (DrinfeldCenter C.carrier) (DrinfeldCenter D.carrier)) ⋙
          DrinfeldCenter.prodFunctor)).f =
      (ε proj ≫ proj.map (ε (inclRight C.carrier D.carrier))) ≫
        proj.map ((inclRight C.carrier D.carrier).map (ε (U ⋙ DrinfeldCenter.forget D.carrier)))
    rw [Category.assoc, ← proj.map_comp]
    erw [Category.id_comp]
    refine congrArg (fun t ↦ ε proj ≫ proj.map t) (Prod.ext ?_ ?_)
    · change 𝟙 _ ≫ ((ε (inclRight (DrinfeldCenter C.carrier) (DrinfeldCenter D.carrier))).1 ≫
          𝟙 (𝟙_ (DrinfeldCenter C.carrier))).f =
        (ε (inclRight C.carrier D.carrier)).1 ≫ 𝟙 (𝟙_ C.carrier)
      rw [Functor.prod'_ε_fst, Functor.prod'_ε_fst]
      change 𝟙 _ ≫ (𝟙 (𝟙_ (DrinfeldCenter C.carrier)) ≫ 𝟙 _).f = 𝟙 (𝟙_ C.carrier) ≫ 𝟙 _
      simp
    · change 𝟙 _ ≫ ((ε (inclRight (DrinfeldCenter C.carrier) (DrinfeldCenter D.carrier))).2 ≫
          ε U).f =
        (ε (inclRight C.carrier D.carrier)).2 ≫ 𝟙 _ ≫ (ε U).f
      rw [Functor.prod'_ε_snd, Functor.prod'_ε_snd]
      simp
  tensor := fun x y ↦ by
    refine (Category.comp_id _).trans ?_
    refine Eq.trans ?_ ((congrArg (· ≫ _) (MonoidalCategory.id_tensorHom_id _ _)).trans
      (Category.id_comp _)).symm
    change 𝟙 _ ≫ μ proj _ _ ≫ proj.map (μ
        ((U ⋙ inclRight (DrinfeldCenter C.carrier) (DrinfeldCenter D.carrier)) ⋙
          DrinfeldCenter.prodFunctor) x y).f =
      (μ proj _ _ ≫ proj.map (μ (inclRight C.carrier D.carrier)
          (U.obj x).1 (U.obj y).1)) ≫
        proj.map ((inclRight C.carrier D.carrier).map
          (μ (U ⋙ DrinfeldCenter.forget D.carrier) x y))
    rw [Category.assoc, ← proj.map_comp]
    erw [Category.id_comp]
    refine congrArg (fun t ↦ μ proj _ _ ≫ proj.map t) (Prod.ext ?_ ?_)
    · change 𝟙 _ ≫ ((μ (inclRight (DrinfeldCenter C.carrier) (DrinfeldCenter D.carrier))
            (U.obj x) (U.obj y)).1 ≫ 𝟙 (𝟙_ (DrinfeldCenter C.carrier))).f =
        (μ (inclRight C.carrier D.carrier) (U.obj x).1 (U.obj y).1).1 ≫ 𝟙 (𝟙_ C.carrier)
      rw [Functor.prod'_μ_fst, Functor.prod'_μ_fst]
      change 𝟙 _ ≫ ((λ_ (𝟙_ (DrinfeldCenter C.carrier))).hom ≫ 𝟙 _).f =
        (λ_ (𝟙_ C.carrier)).hom ≫ 𝟙 _
      simp
    · change 𝟙 _ ≫ ((μ (inclRight (DrinfeldCenter C.carrier) (DrinfeldCenter D.carrier))
            (U.obj x) (U.obj y)).2 ≫ μ U x y).f =
        (μ (inclRight C.carrier D.carrier) (U.obj x).1 (U.obj y).1).2 ≫ 𝟙 _ ≫ (μ U x y).f
      rw [Functor.prod'_μ_snd, Functor.prod'_μ_snd]
      simp

/-- The comparison for the right factor crosses pairs by their crossings. -/
theorem centralLiftInclRight_crossing (U : X ⥤ DrinfeldCenter D.carrier) [U.Monoidal]
    (hF : ∀ x, CentralizesMiddle
      ((U ⋙ inclRight (DrinfeldCenter C.carrier) (DrinfeldCenter D.carrier)).obj x))
    (x : X) (p : C.carrier × D.carrier) :
    (((centralLift middle hc hb hU _ hF).obj x).2.β (proj.obj p)).hom ≫
        proj.obj p ◁ (centralLiftInclRight middle hc hb hU U hF).hom.app x =
      (centralLiftInclRight middle hc hb hU U hF).hom.app x ▷ proj.obj p ≫
        pairCrossing proj (𝟙_ _) (U.obj x) p :=
  (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans
    ((Category.comp_id _).trans ((centralLift_β middle hc hb hU _ hF x p).trans
      ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).symm))

end CompositeMiddle

open CompositeMiddle in
/-- A tensor category with a monoidal projection from pairs, an identification of the two images
of the middle category respecting the half-braidings, and the universal property of the balanced
product, is a composite of the two central algebras. -/
theorem CentralAlgebraComposition.exists_of_data {T : TensorCat.{w, v, u} k}
    (proj : C.carrier × D.carrier ⥤ T.carrier) [proj.Monoidal]
    (hb : IsCocontinuousBilinear k (Functor.curry.obj proj))
    (middle : C.rightFunctor ⋙ inclLeft C.carrier D.carrier ⋙ proj ≅
      D.leftFunctor ⋙ inclRight C.carrier D.carrier ⋙ proj)
    [NatTrans.IsMonoidal middle.hom]
    (hc : ∀ (b : B.carrier) (p : C.carrier × D.carrier),
      pairCrossing proj (C.central.right.obj b) (𝟙_ _) p ≫ proj.obj p ◁ middle.hom.app b =
        middle.hom.app b ▷ proj.obj p ≫ pairCrossing proj (𝟙_ _) (D.central.left.obj b) p)
    (hU : letI := restrictRightAction C.rightFunctor C.carrier
      letI := restrictLeftAction D.leftFunctor D.carrier
      (middleBalancedFunctor middle
        (fun c ↦ (hb.cocontinuousLinear_left c).isRightExactLinear)
        (fun d ↦ (hb.cocontinuousLinear_right d).isRightExactLinear)
        ).IsBalancedDeligneKellyProduct) :
    ∃ T' : CentralAlgebra A E, T'.toTensorCat = T ∧
      Nonempty (CentralAlgebraComposition C D T') := by
  let F := C.central.left ⋙ inclLeft (DrinfeldCenter C.carrier) (DrinfeldCenter D.carrier)
  let G := D.central.right ⋙ inclRight (DrinfeldCenter C.carrier) (DrinfeldCenter D.carrier)
  have hF : ∀ a, CentralizesMiddle (F.obj a) := fun a ↦
    ⟨fun b ↦ C.central.centralize a b, fun b ↦ centralize_unit' _⟩
  have hG : ∀ e, CentralizesMiddle (G.obj e) := fun e ↦
    ⟨fun b ↦ centralize_unit _, fun b ↦ D.central.centralize b e⟩
  let L := centralLift middle hc hb hU F hF
  let R := centralLift middle hc hb hU G hG
  have hL₀ : IsCocontinuousLinear k C.leftFunctor :=
    ⟨C.central.left_additive, C.central.left_linear, C.central.left_preservesColimits⟩
  have hL : IsCocontinuousLinear k (L ⋙ DrinfeldCenter.forget T.carrier) := by
    have h := hL₀.comp (hb.cocontinuousLinear_right (𝟙_ D.carrier))
    exact h
  have hR₀ : IsCocontinuousLinear k D.rightFunctor :=
    ⟨D.central.right_additive, D.central.right_linear, D.central.right_preservesColimits⟩
  have hR : IsCocontinuousLinear k (R ⋙ DrinfeldCenter.forget T.carrier) := by
    have h := hR₀.comp (hb.cocontinuousLinear_left (𝟙_ C.carrier))
    exact h
  have hLb : ∀ x y, μ L x y ≫ L.map (β_ x y).hom = (β_ (L.obj x) (L.obj y)).hom ≫ μ L y x :=
    fun x y ↦ centralLift_braiding middle hc hb hU F hF _
      (comp_inclLeft_braiding C.central.left _ (Functor.LaxBraided.braided x y))
  have hRb : ∀ x y, μ R x y ≫ R.map (β_ y x).inv = (β_ (R.obj x) (R.obj y)).hom ≫ μ R y x :=
    fun x y ↦ centralLift_braiding middle hc hb hU G hG _
      (comp_inclRight_braiding D.central.right _ (D.central.right_braided x y))
  have hcen : ∀ a e, (β_ (L.obj a) (R.obj e)).hom ≫ (β_ (R.obj e) (L.obj a)).hom = 𝟙 _ :=
    fun a e ↦ DrinfeldCenter.hom_ext <| by
      change ((L.obj a).2.β (proj.obj ((G.obj e).1.1, (G.obj e).2.1))).hom ≫
        ((R.obj e).2.β (proj.obj ((F.obj a).1.1, (F.obj a).2.1))).hom = 𝟙 _
      rw [centralLift_β middle hc hb hU F hF, centralLift_β middle hc hb hU G hG]
      exact pairCrossing_comp proj (centralize_unit' _) (centralize_unit _)
  refine ⟨
    { toTensorCat := T
      central :=
        { left := L
          leftBraided := { braided := hLb }
          right := R
          right_braided := hRb
          centralize := hcen
          left_additive := hL.additive
          left_linear := hL.linear
          left_preservesColimits := hL.preservesColimits
          right_additive := hR.additive
          right_linear := hR.linear
          right_preservesColimits := hR.preservesColimits } }, rfl, ⟨?_⟩⟩
  exact
    { proj := proj
      cocontinuousBilinear := hb
      middle := middle
      middle_isMonoidal := inferInstance
      middle_crossing := hc
      leftIso := centralLiftInclLeft middle hc hb hU C.central.left hF
      leftIso_isMonoidal := centralLiftInclLeft_isMonoidal middle hc hb hU C.central.left hF
      leftIso_crossing := centralLiftInclLeft_crossing middle hc hb hU C.central.left hF
      rightIso := centralLiftInclRight middle hc hb hU D.central.right hG
      rightIso_isMonoidal := centralLiftInclRight_isMonoidal middle hc hb hU D.central.right hG
      rightIso_crossing := centralLiftInclRight_crossing middle hc hb hU D.central.right hG
      universal := hU }

end Canon
