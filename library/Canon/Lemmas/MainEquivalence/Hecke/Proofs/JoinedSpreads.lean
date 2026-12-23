import Canon.Lemmas.MainEquivalence.Hecke.Proofs.TotalColours
import Canon.Lemmas.MainEquivalence.Hecke.SheavesInTurn

/-!
# The product of a sheaf with one at a further label

Let a sheaf be given at some labels, one of which is marked, and one at a further label.  Their
exterior product is restricted to the tuples where the further label is equal to the marked one.
This is functorial where labels come together.

## Main definitions and results

* `MainEquivalence.LabelWord.besideFurther`: the product of a sheaf with one at a further label.
* `MainEquivalence.LabelWord.mapBesideFurther`: maps of such products, over maps of the labels.
* `MainEquivalence.LabelWord.join_comp_overSpread`: the arrows of colours.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsSpectral MonoidalCategory Opposite
  SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence InfinityCat Functor.LaxMonoidal
  Functor.OplaxMonoidal Functor.Monoidal LanglandsStatement TensorPullback

namespace SatakeTheory.SheafColours

open NewLabels

variable {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {S : Type*} [Category* S]
  {𝒜 : S → Type*} [∀ A, Category* (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)]
  [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜} {Y : (NewLabels.{u + 1} 0)ᵒᵖ ⥤ S}
  {first : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y}
  {second : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y}
  (K : SheafColours P F Y first second)

/-- The identity of the labels does not change the pullbacks. -/
theorem exists_restrict_id {J : NewLabels.{u + 1} 0} (A : 𝒜 (Y.obj (op J))) :
    ∃ (j : A ⟶ (F.map (Y.map (𝟙 J).op)).obj A) (_ : IsIso j),
      (K.restrict (𝟙 J)).app A = (K.colour J).map j ∧
        ∀ {V V' : S} {t : V ⟶ Y.obj (op J)} {t' : V' ⟶ Y.obj (op J)} {s : V ⟶ V'}
          (e : s ≫ t' = t ≫ Y.map (𝟙 J).op) (w : s ≫ t' = t),
          (F.map t).map j ≫ squareArrow e (𝟙 _) ≫ (F.comp w).hom.app A = 𝟙 _ := by
  refine ⟨((F.along Y).idIso A).hom, ((F.along Y).idIso A).isIso_hom, K.restrict_id A,
    fun {V V' t t' s} e w => ?_⟩
  have e' : s ≫ t' = t ≫ 𝟙 _ := w.trans (Category.comp_id t).symm
  have key {z : V ⟶ Y.obj (op J)} (hz : z = t) (h₁ : t ≫ 𝟙 _ = z) (h₂ : s ≫ t' = z) :
      (F.map t).map (F.idIso A).hom ≫ (F.comp h₁).hom.app A ≫ (F.comp h₂).inv.app A ≫
        (F.comp w).hom.app A = 𝟙 _ := by
    subst hz
    rw [Iso.inv_hom_id_app]
    exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (F.map_idIso _ h₁ A)
  have h := (congrArg (· ≫ (F.comp w).hom.app A) (squareArrow_idIso_along Y e e' A)).trans
    (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans
      (key (Category.comp_id t) rfl e'))
  refine Eq.trans ?_ h
  simp only [squareArrow, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]

/-- **The convolution with a colour** is compatible with maps of the other labels. -/
theorem fuse_comp_arrow (hF : F.IsStrict) {J Q Q' : NewLabels.{u + 1} 0} (s : Q ⟶ Q')
    {A : 𝒜 (Y.obj (op J))} {B : 𝒜 (Y.obj (op Q))} {B' : 𝒜 (Y.obj (op Q'))}
    {f : (F.map (Y.map s.op)).obj B ⟶ B'} (hf : IsIso f) {T T' : 𝒳}
    {a : T ⟶ (K.colour J).obj A} {b : T ⟶ (K.colour Q).obj B}
    (ha : P.IsStronglyCocartesian (keepLabels.app (J, Q)) a)
    (hb : P.IsStronglyCocartesian (keepFurther.app (J, Q)) b)
    {a' : T' ⟶ (K.colour J).obj A} {b' : T' ⟶ (K.colour Q').obj B'}
    (ha' : P.IsStronglyCocartesian (keepLabels.app (J, Q')) a')
    (hb' : P.IsStronglyCocartesian (keepFurther.app (J, Q')) b') {l : T ⟶ T'} (h₁ : l ≫ a' = a)
    (h₂ : l ≫ b' = b ≫ K.arrow s rfl f)
    (w : Y.map (union.map ((𝟙 J, s) : (J, Q) ⟶ (J, Q'))).op ≫ first.app (op (J, Q)) =
      first.app (op (J, Q'))) (p) (p') :
    K.fuse ha hb ≫ K.arrow (union.map ((𝟙 J, s) : (J, Q) ⟶ (J, Q'))) rfl
      (δ (F.map (Y.map (union.map ((𝟙 J, s) : (J, Q) ⟶ (J, Q'))).op)) _ _ ≫
        (eqToHom p ≫ (F.map (second.app (op (J, Q')))).map f ⊗ₘ eqToHom p')) =
      l ≫ K.fuse ha' hb' := by
  have hi {Q : NewLabels.{u + 1} 0} {C C' : 𝒜 (Y.obj (op Q))} (i : C ⟶ C') [IsIso i] :
      P.IsStronglyCocartesian (𝟙 (NewLabels.colour.obj Q)) ((K.colour Q).map i) := by
    have := K.isHomLift_map i
    infer_instance
  obtain ⟨j, _, hj, hj'⟩ := K.exists_restrict_id A
  have h₃ := ha'.comp_right_id (hi j)
  have h₄ := hb'.comp_right_id (hi (inv f))
  have h₅ : b ≫ (K.restrict s).app B = l ≫ b' ≫ (K.colour Q').map (inv f) := by
    rw [← Category.assoc, h₂]
    simp [arrow]
  have e₁ := K.fuse_restrict (𝟙 J) s ha hb h₃ h₄ (k := l)
    ((congrArg (a ≫ ·) hj).trans ((congrArg (· ≫ _) h₁.symm).trans (Category.assoc _ _ _))) h₅
  have e₂ := K.fuse_naturality ha' hb' h₃ h₄ (k := 𝟙 T') (Category.id_comp _).symm
    (Category.id_comp _).symm
  rw [Category.id_comp] at e₂
  rw [← e₂] at e₁
  have w' : Y.map (union.map ((𝟙 J, s) : (J, Q) ⟶ (J, Q'))).op ≫ second.app (op (J, Q)) =
      second.app (op (J, Q')) ≫ Y.map s.op :=
    second.naturality (Quiver.Hom.op ((𝟙 J, s) : (J, Q) ⟶ (J, Q')))
  have h₆ : (F.map (second.app (op (J, Q')))).map (inv f) ≫ squareArrow w' (𝟙 _) ≫ eqToHom p ≫
      (F.map (second.app (op (J, Q')))).map f = 𝟙 _ := by
    simp [squareArrow, reassoc_of% (hF.exists_square w' B).choose_spec]
  have h₇ := hj' (t := first.app (op (J, Q'))) (t' := first.app (op (J, Q)))
    (first.naturality (Quiver.Hom.op ((𝟙 J, s) : (J, Q) ⟶ (J, Q')))) w
  rw [(hF w A).choose_spec] at h₇
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (K.colour _).map _) e₁)).trans ?_
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp]
  refine congrArg (l ≫ ·) (Eq.trans (congrArg (K.fuse ha' hb' ≫ ·)
    (((K.colour _).congr_map ?_).trans ((K.colour _).map_id _))) (Category.comp_id _))
  rw [μ_δ_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h₆]
  exact (congrArg (_ ⊗ₘ ·) h₇).trans (id_tensorHom_id _ _)

/-- Equal maps of the labels have the same arrows. -/
theorem arrow_congr {Q Q' : NewLabels.{u + 1} 0} {s s' : Q ⟶ Q'} (h : s = s')
    {φ : Y.obj (op Q') ⟶ Y.obj (op Q)} (hφ : Y.map s.op = φ) (hφ' : Y.map s'.op = φ)
    {A : 𝒜 (Y.obj (op Q))} {A' : 𝒜 (Y.obj (op Q'))} (f : (F.map φ).obj A ⟶ A') :
    K.arrow s hφ f = K.arrow s' hφ' f := by
  subst h
  rfl

variable {Q Q' : NewLabels.{u + 1} 1} (t : Q ⟶ Q') {A : 𝒜 (Y.obj (op ⟨0, Fin.elim0⟩))}
  {B C : 𝒜 (Y.obj (op ((forgetMarks 1).obj Q)))} {B' C' : 𝒜 (Y.obj (op ((forgetMarks 1).obj Q')))}
  (e : (F.map (Y.map ((joinMarks 0).app Q).op)).obj
    ((F.map (second.app (op ((withFirst 0).obj Q)))).obj B ⊗
      (F.map (first.app (op ((withFirst 0).obj Q)))).obj A) ≅ C)
  (e' : (F.map (Y.map ((joinMarks 0).app Q').op)).obj
    ((F.map (second.app (op ((withFirst 0).obj Q')))).obj B' ⊗
      (F.map (first.app (op ((withFirst 0).obj Q')))).obj A) ≅ C')
  {g : (F.map (Y.map ((forgetMarks 1).map t).op)).obj C ⟶ C'} {T T' : 𝒳}
  {a : T ⟶ (K.colour ⟨0, Fin.elim0⟩).obj A} {b : T ⟶ (K.colour ((forgetMarks 1).obj Q)).obj B}
  (ha : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj Q)) a)
  (hb : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj Q)) b)
  {a' : T' ⟶ (K.colour ⟨0, Fin.elim0⟩).obj A} {b' : T' ⟶ (K.colour ((forgetMarks 1).obj Q')).obj B'}
  (ha' : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj Q')) a')
  (hb' : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj Q')) b') {l : T ⟶ T'}
  (hF : F.IsStrict)

include hF

/-- The product of a sheaf with one at its marked labels is compatible with maps of the labels, if
their convolution is. -/
theorem join_comp_arrow_of_fuse {x : (F.map (Y.map (union.map ((withFirst 0).map t)).op)).obj
      ((F.map (second.app (op ((withFirst 0).obj Q)))).obj B ⊗
        (F.map (first.app (op ((withFirst 0).obj Q)))).obj A) ⟶
          (F.map (second.app (op ((withFirst 0).obj Q')))).obj B' ⊗
            (F.map (first.app (op ((withFirst 0).obj Q')))).obj A} {p}
    (h : (F.map (Y.map ((forgetMarks 1).map t).op)).map e.hom ≫ g =
      (eqToHom p ≫ (F.map (Y.map ((joinMarks 0).app Q').op)).map x) ≫ e'.hom)
    (hx : K.fuse ha hb ≫ K.arrow (union.map ((withFirst 0).map t)) rfl x = l ≫ K.fuse ha' hb') :
    K.join e ha hb ≫ K.arrow ((forgetMarks 1).map t) rfl g = l ≫ K.join e' ha' hb' := by
  have e₂ : (joinMarks 0).app Q ≫ (forgetMarks 1).map t =
    union.map ((withFirst 0).map t) ≫ (joinMarks 0).app Q' := ((joinMarks 0).naturality t).symm
  have w : Y.map ((joinMarks 0).app Q').op ≫ Y.map (union.map ((withFirst 0).map t)).op =
      Y.map ((forgetMarks 1).map t).op ≫ Y.map ((joinMarks 0).app Q).op :=
    (Y.map_comp _ _).symm.trans ((congrArg (fun i => Y.map (Quiver.Hom.op i)) e₂.symm).trans
      (Y.map_comp _ _))
  have e₃ := K.arrow_comp (s := (joinMarks 0).app Q) (s' := (forgetMarks 1).map t) rfl rfl
    (Y.map_comp _ _) rfl e.hom g
  have e₄ := K.arrow_comp (s := union.map ((withFirst 0).map t)) (s' := (joinMarks 0).app Q') rfl
    rfl ((Y.map_comp _ _).trans w) w x e'.hom
  have e₆ {V W W' Z : S} {i : V ⟶ W} {j : W ⟶ Z} {i' : V ⟶ W'} {j' : W' ⟶ Z}
      (w : i' ≫ j' = i ≫ j) {c : 𝒜 Z} (p) {c' : 𝒜 V} (x : (F.map i').obj ((F.map j').obj c) ⟶ c') :
      (F.comp rfl).inv.app c ≫ eqToHom p ≫ x = (F.comp w).inv.app c ≫ x := by
    rw [← (hF.exists_square w c).choose_spec, Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [h, K.arrow_congr e₂ _ ((Y.map_comp _ _).trans w), Category.assoc] at e₃
  erw [e₆ w] at e₃
  have e₅ := e₃.trans e₄.symm
  calc K.join e ha hb ≫ K.arrow ((forgetMarks 1).map t) rfl g
      = K.fuse ha hb ≫ K.arrow ((joinMarks 0).app Q) rfl e.hom ≫
          K.arrow ((forgetMarks 1).map t) rfl g := Category.assoc _ _ _
    _ = _ := congrArg (K.fuse ha hb ≫ ·) e₅
    _ = _ := (Category.assoc _ _ _).symm
    _ = _ := congrArg (· ≫ K.arrow ((joinMarks 0).app Q') rfl e'.hom) hx
    _ = _ := Category.assoc _ _ _

/-- **The product of a sheaf with one at its marked labels** is compatible with maps of the
labels. -/
theorem join_comp_arrow {f : (F.map (Y.map ((forgetMarks 1).map t).op)).obj B ⟶ B'} (hf : IsIso f)
    (w : Y.map (union.map ((withFirst 0).map t)).op ≫ first.app (op ((withFirst 0).obj Q)) =
      first.app (op ((withFirst 0).obj Q'))) {p p' p''}
    (h : (F.map (Y.map ((forgetMarks 1).map t).op)).map e.hom ≫ g =
      (eqToHom p ≫ (F.map (Y.map ((joinMarks 0).app Q').op)).map
        (δ (F.map (Y.map (union.map ((withFirst 0).map t)).op))
          ((F.map (second.app (op ((withFirst 0).obj Q)))).obj B)
          ((F.map (first.app (op ((withFirst 0).obj Q)))).obj A) ≫
            (eqToHom p' ≫ (F.map (second.app (op ((withFirst 0).obj Q')))).map f ⊗ₘ
              eqToHom p''))) ≫ e'.hom)
    (h₁ : l ≫ a' = a) (h₂ : l ≫ b' = b ≫ K.arrow ((forgetMarks 1).map t) rfl f) :
    K.join e ha hb ≫ K.arrow ((forgetMarks 1).map t) rfl g = l ≫ K.join e' ha' hb' :=
  K.join_comp_arrow_of_fuse t e e' ha hb ha' hb' hF h
    (K.fuse_comp_arrow hF ((forgetMarks 1).map t) hf ha hb ha' hb' h₁ h₂ w _ _)

end SatakeTheory.SheafColours

namespace MainEquivalence.LabelWord

open NewLabels (forgetMarks joinMarks withFirst union keepLabels keepFurther)

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {B : Prestack k}

variable (X B) in
/-- The diagonal where the further label is equal to the marked one. -/
abbrev joinSpread (Q : NewLabels.{u + 1} 1) := (labelledSpreads X B).map ((joinMarks 0).app Q).op

variable (X B) in
/-- The projection to the further label. -/
abbrev furtherSpread (Q : NewLabels.{u + 1} 1) :=
  (firstLabels X B).app (op ((withFirst 0).obj Q))

variable (X B) in
/-- The projection to the other labels. -/
abbrev otherSpread (Q : NewLabels.{u + 1} 1) :=
  (secondLabels X B).app (op ((withFirst 0).obj Q))

variable (X B) in
/-- The diagonal where labels come together. -/
abbrev spreadOf {Q Q' : NewLabels.{u + 1} 1} (t : Q ⟶ Q') :=
  (labelledSpreads X B).map ((forgetMarks 1).map t).op

variable (X B) in
/-- The diagonal where labels come together, beside a further one. -/
abbrev spreadBeside {Q Q' : NewLabels.{u + 1} 1} (t : Q ⟶ Q') :=
  (labelledSpreads X B).map (union.map ((withFirst 0).map t)).op

variable {Q Q' : NewLabels.{u + 1} 1} (t : Q ⟶ Q')

theorem spreadOf_joinSpread : spreadOf X B t ≫ joinSpread X B Q =
    joinSpread X B Q' ≫ spreadBeside X B t := by
  have h := congrArg (fun f => (labelledSpreads X B).map f.op) ((joinMarks 0).naturality t)
  exact ((labelledSpreads X B).map_comp _ _).symm.trans
    (h.symm.trans ((labelledSpreads X B).map_comp _ _))

theorem spreadBeside_otherSpread : spreadBeside X B t ≫ otherSpread X B Q =
    otherSpread X B Q' ≫ spreadOf X B t :=
  (secondLabels X B).naturality ((withFirst 0).map t).op

theorem spreadBeside_furtherSpread : spreadBeside X B t ≫ furtherSpread X B Q =
    furtherSpread X B Q' :=
  ((firstLabels X B).naturality ((withFirst 0).map t).op).trans
    ((congrArg (furtherSpread X B Q' ≫ ·) ((labelledSpreads X B).map_id _)).trans
      (Category.comp_id _))

variable [CharZero k] [SSet.Quasicategory (DGAlgebra k)]

/-- Sheaves on the spread prestack with the labels `Q`. -/
abbrev spreadColours (X : Over (Spec (CommRingCat.of k))) (B : Prestack k)
    (Q : NewLabels.{u + 1} 1) :=
  sheafColours ((labelledSpreads X B).obj (op ((forgetMarks 1).obj Q)))

/-- A sheaf at a further label, beside one at the other labels, where the further label is
marked. -/
abbrev besideFurther {Q : NewLabels.{u + 1} 1} (C : spreadColours X B Q)
    (A : sheafColours ((labelledSpreads X B).obj (op ⟨0, Fin.elim0⟩))) : spreadColours X B Q :=
  (colourPullback (joinSpread X B Q)).obj ((colourPullback (otherSpread X B Q)).obj C ⊗
    (colourPullback (furtherSpread X B Q)).obj A)

variable {A : sheafColours ((labelledSpreads X B).obj (op ⟨0, Fin.elim0⟩))}
  {C D : spreadColours X B Q} {C' D' : spreadColours X B Q'}

/-- Maps of sheaves beside a further one, where labels come together. -/
def mapBesideFurther (f : (colourPullback (spreadOf X B t)).obj C ⟶ C') :
    (colourPullback (spreadOf X B t)).obj (besideFurther C A) ⟶ besideFurther C' A :=
  eqToHom (colourPullback_obj_comm (spreadOf_joinSpread t) _) ≫
    (colourPullback (joinSpread X B Q')).map (δ (colourPullback (spreadBeside X B t)) _ _ ≫
      (eqToHom (colourPullback_obj_comm (spreadBeside_otherSpread t) _) ≫
        (colourPullback (otherSpread X B Q')).map f ⊗ₘ
          eqToHom (colourPullback_obj_of_comp (spreadBeside_furtherSpread t) _).symm))

variable {hm : IsCoCartesianFamily (moduleFamilyProj k)} {𝒳 : Type*} [Category* 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} (K : SheafColours P (colourPullbacks hm)
    (labelledSpreads X B) (firstLabels X B) (secondLabels X B))

set_option maxHeartbeats 800000 in -- pullbacks of sheaves are compared
/-- **The product of a sheaf with a further one**, where labels come together. -/
theorem join_comp_overSpread (e : besideFurther C A ≅ D) (e' : besideFurther C' A ≅ D')
    {f : (colourPullback (spreadOf X B t)).obj C ⟶ C'} [IsIso f]
    {g : (colourPullback (spreadOf X B t)).obj D ⟶ D'}
    (h : (colourPullback (spreadOf X B t)).map e.hom ≫ g = mapBesideFurther t f ≫ e'.hom)
    {T T' : 𝒳} {a₀ : T ⟶ (K.colour ⟨0, Fin.elim0⟩).obj A}
    {b₀ : T ⟶ (K.colour ((forgetMarks 1).obj Q)).obj C}
    (ha₀ : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj Q)) a₀)
    (hb₀ : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj Q)) b₀)
    {a₁ : T' ⟶ (K.colour ⟨0, Fin.elim0⟩).obj A}
    {b₁ : T' ⟶ (K.colour ((forgetMarks 1).obj Q')).obj C'}
    (ha₁ : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj Q')) a₁)
    (hb₁ : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj Q')) b₁)
    {l : T ⟶ T'} (h₁ : l ≫ a₁ = a₀)
    (h₂ : l ≫ b₁ = b₀ ≫ K.arrow ((forgetMarks 1).map t) rfl f) :
    K.join e ha₀ hb₀ ≫ K.arrow ((forgetMarks 1).map t) rfl g = l ≫ K.join e' ha₁ hb₁ := by
  unfold mapBesideFurther at h
  exact K.join_comp_arrow t e e' ha₀ hb₀ ha₁ hb₁ (isStrict_colourPullbacks hm) ‹IsIso f›
    (spreadBeside_furtherSpread t) h h₁ h₂

end MainEquivalence.LabelWord

end
