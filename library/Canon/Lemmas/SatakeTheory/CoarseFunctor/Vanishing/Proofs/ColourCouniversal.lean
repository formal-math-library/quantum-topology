import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.SheafArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.SheafColourMaps

/-!
# Couniversal arrows of sheaves from actions of colours

Let modules have sheaves over all tuples of points.  An action of a colour `C` on a module `G`, with
values in a module `H`, gives an arrow from the exterior product of `C` with the sheaf of `G` to the
sheaf of `H`.  It is couniversal if the action is, natural in the colours and the modules, and
compatible with bijections of the labels of both factors.

## Main definitions

* `SatakeTheory.SheafArrows`: the arrows of colours given by the actions.
* `SatakeTheory.SheafArrows.exteriorArrow`: the arrow from the exterior product.
* `SatakeTheory.PairArrows`, `SatakeTheory.ActionFamily`: such arrows, and actions, for all modules.

## Main results

* `SatakeTheory.exists_couniversalArrows`: the couniversal arrows.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory Opposite MonoidalCategory LanglandsStatement TensorPullback

noncomputable section

namespace SatakeTheory

open NewLabels

variable {𝒟 𝒳 𝒴 : Type*} [Category* 𝒟] [Category* 𝒳] [Category* 𝒴]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {P' : 𝒴 ⥤ PlainOperator.{w}} {B : 𝒳 ⥤ 𝒴} {D : 𝒟 ⥤ 𝒴}

/-- Arrows to the sheaves of modules, from the actions of colours on other modules. -/
structure SheafArrows (V : SheafEvaluation P P' B D) (c : 𝒴 ⥤ 𝒳) where
  /-- The arrow given by one to the sheaf of the first module and one to the colour. -/
  arrow {Q : NewLabels.{w} 0} {C : 𝒳} {G H : 𝒟} (A : ActionArrow V c Q C G H) (J : NewLabels.{w} 0)
    {T : 𝒳} (a : T ⟶ V.sheaf.obj (G, J)) (b : T ⟶ C) (_ : P.IsHomLift (keepLabels.app (J, Q)) a)
    (_ : P.IsHomLift (keepFurther.app (J, Q)) b) : T ⟶ V.sheaf.obj (H, union.obj (J, Q))
  isHomLift_arrow {Q : NewLabels.{w} 0} {C : 𝒳} {G H : 𝒟} (A : ActionArrow V c Q C G H)
    (J : NewLabels.{w} 0) {T : 𝒳} {a : T ⟶ V.sheaf.obj (G, J)} {b : T ⟶ C}
    (ha : P.IsHomLift (keepLabels.app (J, Q)) a) (hb : P.IsHomLift (keepFurther.app (J, Q)) b) :
    P.IsHomLift (convolve.app (J, Q)) (arrow A J a b ha hb)
  naturality {Q Q' : NewLabels.{w} 0} {C C' : 𝒳} {G G' H H' : 𝒟} {A : ActionArrow V c Q C G H}
    {A' : ActionArrow V c Q' C' G' H'} {s : Q' ⟶ Q} {f : C' ⟶ C} {g : G' ⟶ G} {h : H' ⟶ H}
    (_ : A'.IsMap A s f g h) {J J' : NewLabels.{w} 0} (t : J' ⟶ J) {T T' : 𝒳}
    {a : T ⟶ V.sheaf.obj (G, J)} {b : T ⟶ C} (ha : P.IsHomLift (keepLabels.app (J, Q)) a)
    (hb : P.IsHomLift (keepFurther.app (J, Q)) b) {a' : T' ⟶ V.sheaf.obj (G', J')} {b' : T' ⟶ C'}
    (ha' : P.IsHomLift (keepLabels.app (J', Q')) a')
    (hb' : P.IsHomLift (keepFurther.app (J', Q')) b') {k : T' ⟶ T}
    (_ : P.IsHomLift ((besideColour ⋙ LabelledOperator.colours).map
      ((t, s) : (J', Q') ⟶ (J, Q))) k)
    (_ : a' ≫ V.sheaf.map ((g, t) : (G', J') ⟶ (G, J)) = k ≫ a) (_ : b' ≫ f = k ≫ b) :
    arrow A' J' a' b' ha' hb' ≫ V.sheaf.map ((h, union.map ((t, s) : (J', Q') ⟶ (J, Q))) :
      (H', union.obj (J', Q')) ⟶ (H, union.obj (J, Q))) = k ≫ arrow A J a b ha hb
  existsUnique {Q : NewLabels.{w} 0} {C : 𝒳} {G H : 𝒟} {A : ActionArrow V c Q C G H}
    (_ : A.IsCouniversal) (J : NewLabels.{w} 0) {T Z : 𝒳} {a : T ⟶ Z} {b : T ⟶ C}
    (_ : P.IsStronglyCocartesian (keepLabels.app (J, Q)) a)
    (hb : P.IsStronglyCocartesian (keepFurther.app (J, Q)) b)
    {φ : T ⟶ V.sheaf.obj (H, union.obj (J, Q))} (_ : P.IsHomLift (convolve.app (J, Q)) φ) :
    ∃! g : Z ⟶ V.sheaf.obj (G, J), P.IsHomLift (𝟙 (NewLabels.colour.obj J)) g ∧
      ∃ ha : P.IsHomLift (keepLabels.app (J, Q)) (a ≫ g),
        arrow A J (a ≫ g) b ha hb.toIsHomLift = φ

theorem nonempty_sheafArrows (V : SheafEvaluation P P' B D) {c : 𝒴 ⥤ 𝒳} (hc : IsColouring P P' c)
    (hB : KeepsLifts P P' PlainOperator.besideModule B) (β : B ⋙ c ≅ 𝟭 𝒳)
    (hβ : ∀ K, P.IsHomLift (𝟙 (P.obj K)) (β.hom.app K)) : Nonempty (SheafArrows V c) := by
  obtain ⟨θ, h₁, h₂, h₃⟩ := exists_sheafArrows (S := V) hc hB β hβ
  exact ⟨⟨θ, fun A J _ _ _ => h₁ A J _ _,
    fun ⟨e, he, he₁, he₂, he₃⟩ _ _ t => h₂ _ _ _ _ _ _ e he he₁ he₂ he₃ t _ _, h₃ _⟩⟩

variable {V : SheafEvaluation P P' B D} {c : 𝒴 ⥤ 𝒳}

theorem ActionArrow.isMap_id {Q : NewLabels.{w} 0} {C : 𝒳} {G H : 𝒟} (A : ActionArrow V c Q C G H) :
    A.IsMap A (𝟙 Q) (𝟙 C) (𝟙 G) (𝟙 H) := by
  have h := A.isHomLift_act
  refine ⟨𝟙 _, ?_, by simp, by simp, (Category.id_comp _).trans ((congrArg (A.act ≫ ·)
    (V.pull.map_id _)).trans (Category.comp_id _)).symm⟩
  rw [NewLabels.colour.map_id, PlainOperator.besideModule.map_id]
  exact IsHomLift.id (IsHomLift.domain_eq P' (actOnModule Q) A.act)

/-- The arrows are natural in the colours and the modules. -/
theorem SheafArrows.arrow_comp_map (Θ : SheafArrows V c) {Q : NewLabels.{w} 0} {C C' : 𝒳}
    {G G' H H' : 𝒟} {A : ActionArrow V c Q C G H} {A' : ActionArrow V c Q C' G' H'} {f : C' ⟶ C}
    {g : G' ⟶ G} {h : H' ⟶ H} (hA : A'.IsMap A (𝟙 Q) f g h) {J : NewLabels.{w} 0} {T T' : 𝒳}
    {a : T ⟶ V.sheaf.obj (G, J)} {b : T ⟶ C} (ha : P.IsHomLift (keepLabels.app (J, Q)) a)
    (hb : P.IsHomLift (keepFurther.app (J, Q)) b) {a' : T' ⟶ V.sheaf.obj (G', J)} {b' : T' ⟶ C'}
    (ha' : P.IsHomLift (keepLabels.app (J, Q)) a') (hb' : P.IsHomLift (keepFurther.app (J, Q)) b')
    {k : T' ⟶ T} (hk : P.IsHomLift (𝟙 ((besideColour ⋙ LabelledOperator.colours).obj (J, Q))) k)
    (e : a' ≫ V.sheaf.map ((g, 𝟙 J) : (G', J) ⟶ (G, J)) = k ≫ a) (e' : b' ≫ f = k ≫ b) :
    Θ.arrow A' J a' b' ha' hb' ≫ V.sheaf.map ((h, 𝟙 _) :
      (H', union.obj (J, Q)) ⟶ (H, union.obj (J, Q))) = k ≫ Θ.arrow A J a b ha hb := by
  have h₁ : union.map ((𝟙 J, 𝟙 Q) : (J, Q) ⟶ (J, Q)) = 𝟙 _ := union.map_id (J, Q)
  rw [← h₁]
  exact Θ.naturality hA (𝟙 J) ha hb ha' hb'
    (((besideColour ⋙ LabelledOperator.colours).map_id (J, Q)).symm ▸ hk) e e'

section

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {Y : (NewLabels.{w} 0)ᵒᵖ ⥤ S} {first : union.op ⋙ Y ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y}
  {second : union.op ⋙ Y ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y} (Θ : SheafArrows V c)
  (hP : SplitsColours P) (K : SheafColours P F Y first second) {O : S} {z : ∀ J, Y.obj (op J) ⟶ O}
  {N : 𝒟 ⥤ 𝒜 O} {ν : ∀ G J, V.sheaf.obj (G, J) ≅ (K.colour J).obj ((F.map (z J)).obj (N.obj G))}
  (hν : ∀ G J, P.IsHomLift (𝟙 (NewLabels.colour.obj J)) (ν G J).hom)

include hν in
theorem SheafColours.isHomLift_inv (G : 𝒟) (J : NewLabels.{w} 0) :
    P.IsHomLift (𝟙 (NewLabels.colour.obj J)) (ν G J).inv :=
  have := hν G J
  IsHomLift.lift_id_inv P _ (ν G J)

namespace SheafArrows

variable {Q : NewLabels.{w} 0} {C : 𝒜 (Y.obj (op Q))} {G H : 𝒟}
  (A : ActionArrow V c Q ((K.colour Q).obj C) G H) (J : NewLabels.{w} 0)

include hP hν

/-- The arrow of colours of an action is a map of sheaves. -/
theorem exists_exteriorArrow :
    ∃ θ : (F.map (second.app (op (J, Q)))).obj C ⊗ (F.map (first.app (op (J, Q)))).obj
        ((F.map (z J)).obj (N.obj G)) ⟶ (F.map (z (union.obj (J, Q)))).obj (N.obj H),
      ∀ {T : 𝒳} {X : 𝒜 (Y.obj (op J))} {X' : 𝒜 (Y.obj (op Q))} {a : T ⟶ (K.colour J).obj X}
        {b : T ⟶ (K.colour Q).obj X'} (ha : P.IsStronglyCocartesian (keepLabels.app (J, Q)) a)
        (hb : P.IsStronglyCocartesian (keepFurther.app (J, Q)) b) (f : X' ⟶ C)
        (g : X ⟶ (F.map (z J)).obj (N.obj G)) (h) (h'),
        K.fuse ha hb ≫ (K.colour _).map (((F.map (second.app (op (J, Q)))).map f ⊗ₘ
          (F.map (first.app (op (J, Q)))).map g) ≫ θ) =
          Θ.arrow A J (a ≫ (K.colour J).map g ≫ (ν G J).inv) (b ≫ (K.colour Q).map f) h h' ≫
            (ν H _).hom := by
  obtain ⟨T₀, a₀, b₀, ha₀, hb₀⟩ := hP.exists_parts (J, Q) (K.obj_colour _) (K.obj_colour C)
  have h₀ := ha₀.toIsHomLift.comp_right_id (K.isHomLift_inv hν G J)
  obtain ⟨θ, hθ, -⟩ := K.existsUnique_comp_map (K.isStronglyCocartesian_fuse ha₀ hb₀)
    ((Θ.isHomLift_arrow A J h₀ hb₀.toIsHomLift).comp_right_id (hν H _))
  refine ⟨θ, fun {T X X' a b} ha hb f g h h' => ?_⟩
  obtain ⟨k, ⟨hk, hka, hkb⟩, -⟩ := hP.existsUnique ha₀ hb₀ (𝟙 _)
    ((Category.id_comp (keepLabels.app (J, Q))).symm ▸
      ha.toIsHomLift.comp_right_id (K.isHomLift_map g))
    ((Category.id_comp (keepFurther.app (J, Q))).symm ▸ h')
  have h₁ := Θ.arrow_comp_map A.isMap_id h₀ hb₀.toIsHomLift h h' hk
    ((congrArg (_ ≫ ·) (V.sheaf.map_id (G, J))).trans (by simp [reassoc_of% hka]))
    (by rw [hkb, Category.comp_id])
  rw [(K.colour _).map_comp, reassoc_of% K.fuse_naturality ha hb ha₀ hb₀ hka.symm hkb.symm, hθ,
    ← reassoc_of% h₁]
  exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) (V.sheaf.map_id (H, union.obj (J, Q)))).trans
    (Category.id_comp _))

/-- The arrow from the exterior product of a colour and the sheaf of a module, given by an action of
the colour on the module. -/
def exteriorArrow : (F.map (second.app (op (J, Q)))).obj C ⊗ (F.map (first.app (op (J, Q)))).obj
    ((F.map (z J)).obj (N.obj G)) ⟶ (F.map (z (union.obj (J, Q)))).obj (N.obj H) :=
  (Θ.exists_exteriorArrow hP K hν A J).choose

section

variable {A J} {T : 𝒳} {X : 𝒜 (Y.obj (op J))} {a : T ⟶ (K.colour J).obj X}

theorem fuse_comp_tensorHom {X' : 𝒜 (Y.obj (op Q))} {b : T ⟶ (K.colour Q).obj X'}
    (ha : P.IsStronglyCocartesian (keepLabels.app (J, Q)) a)
    (hb : P.IsStronglyCocartesian (keepFurther.app (J, Q)) b) (f : X' ⟶ C)
    (g : X ⟶ (F.map (z J)).obj (N.obj G)) (h) (h') :
    K.fuse ha hb ≫ (K.colour _).map (((F.map (second.app (op (J, Q)))).map f ⊗ₘ
      (F.map (first.app (op (J, Q)))).map g) ≫ Θ.exteriorArrow hP K hν A J) =
      Θ.arrow A J (a ≫ (K.colour J).map g ≫ (ν G J).inv) (b ≫ (K.colour Q).map f) h h' ≫
        (ν H _).hom :=
  (Θ.exists_exteriorArrow hP K hν A J).choose_spec ha hb f g h h'

variable {b : T ⟶ (K.colour Q).obj C} (hb : P.IsStronglyCocartesian (keepFurther.app (J, Q)) b)

theorem fuse_comp_whiskerLeft (ha : P.IsStronglyCocartesian (keepLabels.app (J, Q)) a)
    (g : X ⟶ (F.map (z J)).obj (N.obj G)) (h) :
    K.fuse ha hb ≫ (K.colour _).map (_ ◁ (F.map (first.app (op (J, Q)))).map g ≫
      Θ.exteriorArrow hP K hν A J) =
      Θ.arrow A J (a ≫ (K.colour J).map g ≫ (ν G J).inv) b h hb.toIsHomLift ≫ (ν H _).hom := by
  have h' := Θ.fuse_comp_tensorHom hP K hν (A := A) ha hb (𝟙 C) g h
  simp only [CategoryTheory.Functor.map_id, Category.comp_id, id_tensorHom] at h'
  exact h' hb.toIsHomLift

theorem fuse_comp_exteriorArrow {a : T ⟶ (K.colour J).obj ((F.map (z J)).obj (N.obj G))}
    (ha : P.IsStronglyCocartesian (keepLabels.app (J, Q)) a) (h) :
    K.fuse ha hb ≫ (K.colour _).map (Θ.exteriorArrow hP K hν A J) =
      Θ.arrow A J (a ≫ (ν G J).inv) b h hb.toIsHomLift ≫ (ν H _).hom := by
  have h' := Θ.fuse_comp_whiskerLeft hP K hν (A := A) hb ha (𝟙 _)
  simp only [CategoryTheory.Functor.map_id, whiskerLeft_id, Category.id_comp] at h'
  exact h' h

end

/-- **Exterior arrows of couniversal actions** are couniversal. -/
theorem bijective_exteriorArrow (hA : A.IsCouniversal) (X : 𝒜 (Y.obj (op J))) :
    Function.Bijective fun g : X ⟶ (F.map (z J)).obj (N.obj G) =>
      _ ◁ (F.map (first.app (op (J, Q)))).map g ≫ Θ.exteriorArrow hP K hν A J := by
  obtain ⟨T, a, b, ha, hb⟩ := hP.exists_parts (J, Q) (K.obj_colour X) (K.obj_colour C)
  have hf := K.isStronglyCocartesian_fuse ha hb
  refine (Function.bijective_iff_existsUnique _).2 fun τ => ?_
  obtain ⟨g', ⟨hg, h₁, h₂⟩, h₃⟩ := Θ.existsUnique hA J ha hb (φ := K.fuse ha hb ≫
    (K.colour _).map τ ≫ (ν H _).inv) (hf.toIsHomLift.comp_right_id
      ((K.isHomLift_map τ).comp_right_id (K.isHomLift_inv hν H _)))
  obtain ⟨g, hg', -⟩ := K.existsUnique (hg.comp_right_id (hν G J))
  obtain rfl : (K.colour J).map g ≫ (ν G J).inv = g' := (Iso.comp_inv_eq _).2 hg'
  refine ⟨g, K.hom_ext hf ?_, fun g₁ h => ?_⟩
  · rw [Θ.fuse_comp_whiskerLeft hP K hν hb ha g h₁, h₂, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  · have h₄ := (K.isHomLift_map g₁).comp_right_id (K.isHomLift_inv hν G J)
    have h₅ := ha.toIsHomLift.comp_right_id h₄
    have h₆ := Θ.fuse_comp_whiskerLeft hP K hν hb ha (A := A) g₁ h₅
    beta_reduce at h
    rw [h] at h₆
    exact K.map_injective ((cancel_mono _).1 (h₃ _ ⟨h₄, h₅,
      ((Iso.eq_comp_inv _).2 h₆.symm).trans (Category.assoc _ _ _)⟩))

variable {hz : ∀ {J J' : NewLabels.{w} 0} (t : J ⟶ J'), Y.map t.op ≫ z J = z J'}
  (hν' : ∀ {G G' J J'} (g : G ⟶ G') (t : J ⟶ J'),
    V.sheaf.map ((g, t) : (G, J) ⟶ (G', J')) ≫ (ν G' J').hom =
      (ν G J).hom ≫ (K.restrict t).app _ ≫ (K.colour J').map
        ((F.comp (hz t)).hom.app (N.obj G) ≫ (F.map (z J')).map (N.map g)))

include hν'

omit hP hν in
theorem map_comp_restrict (G : 𝒟) {J J' : NewLabels.{w} 0} (t : J ⟶ J') :
    V.sheaf.map ((𝟙 G, t) : (G, J) ⟶ (G, J')) ≫ (ν G J').hom = (ν G J).hom ≫
      (K.restrict t).app _ ≫ (K.colour J').map ((F.comp (hz t)).hom.app (N.obj G)) := by
  have h := hν' (𝟙 G) t
  rwa [N.map_id, (F.map _).map_id, Category.comp_id] at h

omit hP hν in
theorem map_comp_map (J : NewLabels.{w} 0) {G G' : 𝒟} (g : G ⟶ G') :
    V.sheaf.map ((g, 𝟙 J) : (G, J) ⟶ (G', J)) ≫ (ν G' J).hom =
      (ν G J).hom ≫ (K.colour J).map ((F.map (z J)).map (N.map g)) := by
  have h : (ν G J).hom = (ν G J).hom ≫ (K.restrict (𝟙 J)).app _ ≫
      (K.colour J).map ((F.comp (hz (𝟙 J))).hom.app (N.obj G)) :=
    (((congrArg (· ≫ _) (V.sheaf.map_id (G, J))).trans (Category.id_comp _)).symm).trans
      (map_comp_restrict K hν' G (𝟙 J))
  refine (hν' g (𝟙 J)).trans (Eq.trans ?_ (congrArg (· ≫ _) h.symm))
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]

/-- **Exterior arrows are natural** in the colours and the modules. -/
theorem exteriorArrow_naturality {C' : 𝒜 (Y.obj (op Q))} {G' H' : 𝒟}
    (A' : ActionArrow V c Q ((K.colour Q).obj C') G' H') {f : C' ⟶ C} {g : G' ⟶ G} {h : H' ⟶ H}
    (hA : A'.IsMap A (𝟙 Q) ((K.colour Q).map f) g h) :
    ((F.map (second.app (op (J, Q)))).map f ⊗ₘ (F.map (first.app (op (J, Q)))).map
        ((F.map (z J)).map (N.map g))) ≫ Θ.exteriorArrow hP K hν A J =
      Θ.exteriorArrow hP K hν A' J ≫ (F.map (z (union.obj (J, Q)))).map (N.map h) := by
  obtain ⟨T, a, b, ha, hb⟩ := hP.exists_parts (J, Q)
    (K.obj_colour ((F.map (z J)).obj (N.obj G'))) (K.obj_colour C')
  have h₁ := ha.toIsHomLift.comp_right_id (K.isHomLift_inv hν G' J)
  have h₂ := ha.toIsHomLift.comp_right_id ((K.isHomLift_map ((F.map (z J)).map
    (N.map g))).comp_right_id (K.isHomLift_inv hν G J))
  have h₃ := hb.toIsHomLift.comp_right_id (K.isHomLift_map f)
  have h₄ := Θ.arrow_comp_map hA h₂ h₃ h₁ hb.toIsHomLift (k := 𝟙 T)
    (IsHomLift.id (IsHomLift.domain_eq P (keepLabels.app (J, Q)) a))
    (by
      rw [Category.id_comp, Category.assoc]
      exact congrArg (a ≫ ·) ((Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2
        (map_comp_map K hν' J g)).trans (Category.assoc _ _ _))))
    (Category.id_comp _).symm
  refine K.hom_ext (K.isStronglyCocartesian_fuse ha hb)
    ((Θ.fuse_comp_tensorHom hP K hν ha hb f _ h₂ h₃).trans ?_)
  rw [(K.colour _).map_comp, reassoc_of% Θ.fuse_comp_exteriorArrow hP K hν (A := A') hb ha h₁,
    ← map_comp_map K hν', reassoc_of% h₄]

/-- **Exterior arrows are compatible with bijections of the labels.** -/
theorem exteriorArrow_eq_pullExterior {J' Q' : NewLabels.{w} 0} {C' : 𝒜 (Y.obj (op Q'))}
    (A' : ActionArrow V c Q' ((K.colour Q').obj C') G H) (t : J' ⟶ J) [IsIso t] (s : Q' ⟶ Q)
    [IsIso s] {φ : (K.colour Q).obj C ⟶ (K.colour Q').obj C'}
    (hA : A.IsMap A' (inv s) φ (𝟙 _) (𝟙 _)) {f : C ⟶ (F.map (Y.map s.op)).obj C'}
    (hf : φ ≫ (K.restrict s).app C' = (K.colour Q).map f) :
    Θ.exteriorArrow hP K hν A J =
      pullExterior (s := Y.map (union.map ((t, s) : (J', Q') ⟶ (J, Q))).op) (r := Y.map s.op)
        (r₁ := Y.map t.op) (second.naturality (Quiver.Hom.op ((t, s) : (J', Q') ⟶ (J, Q))))
        (first.naturality (Quiver.Hom.op ((t, s) : (J', Q') ⟶ (J, Q)))) f
        ((F.comp (hz t)).inv.app (N.obj G)) (Θ.exteriorArrow hP K hν A' J')
        ((F.comp (hz (union.map ((t, s) : (J', Q') ⟶ (J, Q))))).hom.app (N.obj H)) := by
  obtain ⟨T, a, b, ha, hb⟩ := hP.exists_parts (J, Q)
    (K.obj_colour ((F.map (z J)).obj (N.obj G))) (K.obj_colour C)
  obtain ⟨T', a', b', ha', hb'⟩ := hP.exists_parts (J', Q')
    (K.obj_colour ((F.map (z J')).obj (N.obj G))) (K.obj_colour C')
  obtain ⟨T'', a'', b'', ha'', hb''⟩ := hP.exists_parts (J, Q)
    (K.obj_colour ((F.map (Y.map t.op)).obj ((F.map (z J')).obj (N.obj G))))
    (K.obj_colour ((F.map (Y.map s.op)).obj C'))
  have h₁ := ha.toIsHomLift.comp_right_id (K.isHomLift_inv hν G J)
  have h₁' := ha'.toIsHomLift.comp_right_id (K.isHomLift_inv hν G J')
  have hR := K.isStronglyCocartesian_restrict s C'
  have : IsIso ((K.restrict s).app C') :=
    Functor.IsStronglyCocartesian.isIso_of_base_isIso P (NewLabels.colour.map s) _
  have hφ : P.IsHomLift (NewLabels.colour.map (inv s)) φ := by
    rw [← IsIso.eq_comp_inv] at hf
    rw [hf]
    exact (K.isHomLift_map f).comp_of_eq (IsHomLift.inv P (NewLabels.colour.map s) _)
      ((Category.id_comp _).trans (NewLabels.colour.map_inv s).symm)
  -- the parts with labels `J, Q` map to those with labels `J', Q'`, and these back
  obtain ⟨k, ⟨hk, hka, hkb⟩, -⟩ := hP.existsUnique ha' hb'
    ((besideColour ⋙ LabelledOperator.colours).map ((inv t, inv s) : (J, Q) ⟶ (J', Q')))
    (a' := (a ≫ (ν G J).inv) ≫ V.sheaf.map ((𝟙 G, inv t) : (G, J) ⟶ (G, J')) ≫ (ν G J').hom)
    (b' := b ≫ φ)
    (h₁.comp_of_eq ((V.isHomLift_sheaf ((𝟙 G, inv t) : (G, J) ⟶ (G, J'))).comp_right_id (hν G J'))
      (keepLabels.naturality ((inv t, inv s) : (J, Q) ⟶ (J', Q'))).symm)
    (hb.toIsHomLift.comp_of_eq hφ
      (keepFurther.naturality ((inv t, inv s) : (J, Q) ⟶ (J', Q'))).symm)
  obtain ⟨l, ⟨hl, hla, hlb⟩, -⟩ := hP.existsUnique ha'' hb''
    ((besideColour ⋙ LabelledOperator.colours).map ((t, s) : (J', Q') ⟶ (J, Q)))
    (a' := a' ≫ (K.restrict t).app _) (b' := b' ≫ (K.restrict s).app _)
    (ha'.toIsHomLift.comp_of_eq (K.isStronglyCocartesian_restrict t _).toIsHomLift
      (keepLabels.naturality ((t, s) : (J', Q') ⟶ (J, Q))).symm)
    (hb'.toIsHomLift.comp_of_eq hR.toIsHomLift
      (keepFurther.naturality ((t, s) : (J', Q') ⟶ (J, Q))).symm)
  have e₁ := K.fuse_restrict t s ha' hb' ha'' hb'' hla.symm hlb.symm
  have e₂ (G : 𝒟) {J J' : NewLabels.{w} 0} {t : J' ⟶ J} {t' : J ⟶ J'} (h : t' ≫ t = 𝟙 J) :
      V.sheaf.map ((𝟙 G, t') : (G, J) ⟶ (G, J')) ≫
        V.sheaf.map ((𝟙 G, t) : (G, J') ⟶ (G, J)) = 𝟙 _ := by
    rw [← V.sheaf.map_comp, ← V.sheaf.map_id]
    exact congrArg _ (CategoryTheory.Prod.hom_ext (Category.comp_id _) h)
  have e₃ : a ≫ (K.colour J).map ((F.comp (hz t)).inv.app (N.obj G)) = (k ≫ l) ≫ a'' := by
    rw [← cancel_mono ((K.colour J).map ((F.comp (hz t)).hom.app (N.obj G)))]
    simp only [Category.assoc]
    rw [← (K.colour J).map_comp, Iso.inv_hom_id_app, reassoc_of% hla, reassoc_of% hka,
      ← map_comp_restrict K hν' G t, reassoc_of% e₂ G (IsIso.inv_hom_id t), Iso.inv_hom_id]
    exact congrArg (a ≫ ·) ((K.colour J).map_id _)
  have e₄ := K.fuse_naturality ha hb ha'' hb'' (g := f) e₃
    (by rw [Category.assoc, hlb, reassoc_of% hkb, hf])
  have e₅ := Θ.fuse_comp_exteriorArrow hP K hν (A := A') hb' ha' h₁'
  have e₆ := Θ.naturality hA (inv t) h₁' hb'.toIsHomLift h₁ hb.toIsHomLift (k := k) hk
    (by rw [reassoc_of% hka, Iso.hom_inv_id, Category.comp_id, Category.assoc]) hkb.symm
  have e₇ := (K.restrict (union.map ((t, s) : (J', Q') ⟶ (J, Q)))).naturality
    (Θ.exteriorArrow hP K hν A' J')
  rw [Functor.comp_map] at e₇
  have e₈ : union.map ((inv t, inv s) : (J, Q) ⟶ (J', Q')) ≫
      union.map ((t, s) : (J', Q') ⟶ (J, Q)) = 𝟙 _ :=
    (union.map_comp _ _).symm.trans ((congrArg union.map (CategoryTheory.Prod.hom_ext
      (IsIso.inv_hom_id t) (IsIso.inv_hom_id s))).trans (union.map_id (J, Q)))
  refine K.hom_ext (K.isStronglyCocartesian_fuse ha hb)
    ((Θ.fuse_comp_exteriorArrow hP K hν hb ha h₁).trans ?_)
  rw [pullExterior_eq_comp]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc] at e₁ e₄ ⊢
  rw [reassoc_of% e₄, ← reassoc_of% e₁, ← reassoc_of% e₇, reassoc_of% e₅,
    ← map_comp_restrict K hν' H, ← reassoc_of% e₆, reassoc_of% e₂ H e₈]

end SheafArrows

/-- The couniversal arrows over pairs of sets of labels, the second of which is `Q`. -/
abbrev PairArrows (F : TensorPullback 𝒜)
    (first : union.op ⋙ Y ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y)
    (second : union.op ⋙ Y ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y) (z : ∀ J, Y.obj (op J) ⟶ O)
    (N : 𝒟 ⥤ 𝒜 O) {Q : NewLabels.{w} 0} (C : 𝒜 (Y.obj (op Q))) (R : 𝒟 ⥤ 𝒟) :=
  CouniversalArrows F (Y := Y.obj (op Q)) (Z := fun J => Y.obj (op J))
    (V := fun J => Y.obj (op (union.obj (J, Q)))) (fun J => second.app (op (J, Q)))
    (fun J => first.app (op (J, Q))) z (fun J => z (union.obj (J, Q))) N C R

end

/-- Actions of one colour, naturally in the modules. -/
structure ActionFamily (V : SheafEvaluation P P' B D) (c : 𝒴 ⥤ 𝒳) (Q : NewLabels.{w} 0) (C : 𝒳)
    (R : 𝒟 ⥤ 𝒟) where
  /-- The actions. -/
  arrow (G : 𝒟) : ActionArrow V c Q C (R.obj G) G
  isCouniversal (G : 𝒟) : (arrow G).IsCouniversal
  isMap {G G' : 𝒟} (g : G ⟶ G') : (arrow G).IsMap (arrow G') (𝟙 Q) (𝟙 C) (R.map g) g

variable (V) (hc : IsColouring P P' c) (hB : KeepsLifts P P' PlainOperator.besideModule B)
  (β : B ⋙ c ≅ 𝟭 𝒳) (hβ : ∀ K, P.IsHomLift (𝟙 (P.obj K)) (β.hom.app K)) (hP : SplitsColours P)
  {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {Y : (NewLabels.{w} 0)ᵒᵖ ⥤ S} {first : union.op ⋙ Y ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y}
  {second : union.op ⋙ Y ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y}
  (K : SheafColours P F Y first second) {O : S} {z : ∀ J, Y.obj (op J) ⟶ O}
  (hz : ∀ {J J' : NewLabels.{w} 0} (t : J ⟶ J'), Y.map t.op ≫ z J = z J') {N : 𝒟 ⥤ 𝒜 O}
  (ν : ∀ G J, V.sheaf.obj (G, J) ≅ (K.colour J).obj ((F.map (z J)).obj (N.obj G)))
  (hν : ∀ G J, P.IsHomLift (𝟙 (NewLabels.colour.obj J)) (ν G J).hom)
  (hν' : ∀ {G G' J J'} (g : G ⟶ G') (t : J ⟶ J'),
    V.sheaf.map ((g, t) : (G, J) ⟶ (G', J')) ≫ (ν G' J').hom =
      (ν G J).hom ≫ (K.restrict t).app _ ≫ (K.colour J').map
        ((F.comp (hz t)).hom.app (N.obj G) ≫ (F.map (z J')).map (N.map g)))

include hc hB β hβ hP hν hν' in
/-- **Couniversal arrows of sheaves from actions of colours on modules**, compatible with bijections
of all labels. -/
theorem exists_couniversalArrows :
    ∃ θ : ∀ {Q : NewLabels.{w} 0} {C : 𝒜 (Y.obj (op Q))} {R : 𝒟 ⥤ 𝒟}
        (_ : ActionFamily V c Q ((K.colour Q).obj C) R), PairArrows F first second z N C R,
      (∀ {Q C R} (A : ActionFamily V c Q ((K.colour Q).obj C) R) {J : NewLabels.{w} 0} (t : J ⟶ J)
        [IsIso t], CouniversalArrows.IsNaturalAlong (θ A) (j := J) (r := Y.map t.op)
          (s := Y.map (union.map ((t, 𝟙 Q) : (J, Q) ⟶ (J, Q))).op)
          ((second.naturality (Quiver.Hom.op ((t, 𝟙 Q) : (J, Q) ⟶ (J, Q)))).trans
            (congrArg (_ ≫ ·) (Y.map_id _)))
          (first.naturality (Quiver.Hom.op ((t, 𝟙 Q) : (J, Q) ⟶ (J, Q)))) (hz t) (hz _)) ∧
      (∀ {Q C C' R R'} (A : ActionFamily V c Q ((K.colour Q).obj C) R)
        (A' : ActionFamily V c Q ((K.colour Q).obj C') R') (f : C ⟶ C') {G : 𝒟}
        (ρ : R'.obj G ⟶ R.obj G) (A₀ : ActionArrow V c Q ((K.colour Q).obj C) (R'.obj G) G)
        (_ : A₀.IsMap (A'.arrow G) (𝟙 Q) ((K.colour Q).map f) (𝟙 _) (𝟙 _))
        (_ : A₀.IsMap (A.arrow G) (𝟙 Q) (𝟙 _) ρ (𝟙 _)) (J : NewLabels.{w} 0),
        _ ◁ (F.map (first.app (op (J, Q)))).map ((F.map (z J)).map (N.map ρ)) ≫ (θ A).arrow J G =
          (F.map (second.app (op (J, Q)))).map f ▷ _ ≫ (θ A').arrow J G) ∧
      ∀ {Q C C' R R'} (A : ActionFamily V c Q ((K.colour Q).obj C) R)
        (A' : ActionFamily V c Q ((K.colour Q).obj C') R') (s : Q ⟶ Q) [IsIso s]
        (f : C ⟶ (F.map (Y.map s.op)).obj C') {G : 𝒟} (ρ : R'.obj G ⟶ R.obj G)
        (A₀ : ActionArrow V c Q ((K.colour Q).obj C) (R'.obj G) G)
        (φ : (K.colour Q).obj C ⟶ (K.colour Q).obj C')
        (_ : φ ≫ (K.restrict s).app C' = (K.colour Q).map f)
        (_ : A₀.IsMap (A'.arrow G) (inv s) φ (𝟙 _) (𝟙 _))
        (_ : A₀.IsMap (A.arrow G) (𝟙 Q) (𝟙 _) ρ (𝟙 _)),
        CouniversalArrows.IsCompatible (θ A) (θ A') f
          (s := fun J => Y.map (union.map ((𝟙 J, s) : (J, Q) ⟶ (J, Q))).op)
          (fun J => second.naturality (Quiver.Hom.op ((𝟙 J, s) : (J, Q) ⟶ (J, Q))))
          (fun J => (first.naturality (Quiver.Hom.op ((𝟙 J, s) : (J, Q) ⟶ (J, Q)))).trans
            (congrArg (_ ≫ ·) (Y.map_id _))) (fun _ => hz _) ρ := by
  obtain ⟨Θ⟩ := nonempty_sheafArrows V hc hB β hβ
  have natural {Q} {C : 𝒜 (Y.obj (op Q))} {G G' H H' : 𝒟} (J : NewLabels.{w} 0)
      (A : ActionArrow V c Q ((K.colour Q).obj C) G H)
      (A' : ActionArrow V c Q ((K.colour Q).obj C) G' H') {g : G' ⟶ G} {h : H' ⟶ H}
      (hA : A'.IsMap A (𝟙 Q) (𝟙 _) g h) :
      _ ◁ (F.map (first.app (op (J, Q)))).map ((F.map (z J)).map (N.map g)) ≫
          Θ.exteriorArrow hP K hν A J =
        Θ.exteriorArrow hP K hν A' J ≫ (F.map (z (union.obj (J, Q)))).map (N.map h) := by
    rw [← Θ.exteriorArrow_naturality hP K hν A J hν' A' (((K.colour Q).map_id C).symm ▸ hA),
      (F.map _).map_id, id_tensorHom]
  refine ⟨fun A => {
      arrow J G := Θ.exteriorArrow hP K hν (A.arrow G) J
      bijective J G a := Θ.bijective_exteriorArrow hP K hν _ J (A.isCouniversal G) a
      natural J G G' g := natural J _ _ (A.isMap g) }, ?_, ?_, ?_⟩
  · intro Q C R A J t _ G
    refine Eq.trans ?_ (Θ.exteriorArrow_eq_pullExterior hP K hν (A.arrow G) J hν' (A.arrow G) t
      (𝟙 Q) (φ := 𝟙 _) (f := ((F.along Y).idIso C).hom) ?_ ?_).symm
    · exact congrArg (· ≫ _) (congrArg (· ⊗ₘ _) (squareArrow_idIso_along Y _ _ C).symm)
    · rw [IsIso.inv_id]
      exact (A.arrow G).isMap_id
    · exact (Category.id_comp _).trans (K.restrict_id C)
  · intro Q C C' R R' A A' f G ρ A₀ h₁ h₂ J
    have h := Θ.exteriorArrow_naturality hP K hν (A'.arrow G) J hν' A₀ h₁
    simp only [CategoryTheory.Functor.map_id, Category.comp_id, tensorHom_id] at h
    refine (natural J (A.arrow G) A₀ h₂).trans (Eq.trans ?_ h.symm)
    rw [N.map_id, (F.map _).map_id, Category.comp_id]
  · intro Q C C' R R' A A' s _ f G ρ A₀ φ hφ h₁ h₂ J
    refine (natural J (A.arrow G) A₀ h₂).trans ?_
    rw [N.map_id, (F.map _).map_id, Category.comp_id]
    refine (Θ.exteriorArrow_eq_pullExterior hP K hν A₀ J hν' (A'.arrow G) (𝟙 J) s h₁ hφ).trans ?_
    exact congrArg (· ≫ _) (congrArg (_ ⊗ₘ ·) (squareArrow_comp_inv (Y.map_id _) _ _ _ _))

end SatakeTheory
