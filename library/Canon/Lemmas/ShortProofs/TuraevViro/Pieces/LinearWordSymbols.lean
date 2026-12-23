/-
Units, counits and modifications on pure tensors of colours.
-/
import Canon.Lemmas.DelignePseudomonoid.BalanceLaw
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.LinearSystem

/-!
# The word symbols on coloured words

In linear categories the vector of a sentence of structure symbols is the inverse of the
identification of pure tensors composed along the sentence.  The units, counits, comparisons of
identities and the modifications are composites of these identifications, so their components
carry the vector of the source to that of the target.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.canonPure`: the composed identification.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.act_canon_linearSystem`: word symbols carry vectors to
  vectors.
-/

open CategoryTheory Bicategory TensorProduct
open CategoryTheory.FinSemisimpleLinCat CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w v u' u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {k : Type w} [Field k] (V : DeligneSymMonBicat.{w, v, u'} k) {G₀ : Type u}
  (o : G₀ → FinSemisimpleLinCat.{w, v, u'} k)
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (wordCat V o a ⟶ wordCat V o b))
  {I : Type u} (c : ∀ g, I → o g)

/-- The identification of pure tensors along a sentence of structure symbols. -/
def canonPure : ∀ {a b : FreeMonoidalCategory G₀} (s : BinarySentence G₁ a b)
    (h : IsStructural s) (X : WordColour I a),
    (sentenceMap V o m s).functor.obj (colourPure V o c a X) ≅
      colourPure V o c b (structuralPerm s h X)
  | _, _, .word (.gen _), h, _ => False.elim h
  | _, _, .word (.sym x), _, X => symPure V o c x X
  | _, _, .word (.symInv x), _, Y => symInvPure V o c x Y
  | _, _, .comp f g, h, X =>
    (sentenceMap V o m f).functor.mapIso (canonPure g h.2 X) ≪≫ canonPure f h.1 _
  | _, _, .tensor f g, h, X =>
    V.box.mapPure (sentenceMap V o m f) (sentenceMap V o m g) _ _ ≪≫
      V.pureIso (canonPure f h.1 X.1) (canonPure g h.2 X.2)

/-- The invertible 2-cell of a structure symbol. -/
abbrev symCell {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) : sentenceMap V o m f ≅ sentenceMap V o m g :=
  V.toSymMonBicat.evalSymbol₂ o m x

variable {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b →
    Type u}
  (t₂ : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (sentenceMap V o m f ⟶ sentenceMap V o m g))
  (hc : ∀ g, IsSimpleFamily k (c g))

/-- The vector of a sentence of structure symbols is the inverse of the identification. -/
theorem canon_linearSystem : ∀ {a b : FreeMonoidalCategory G₀} (s : BinarySentence G₁ a b)
    (h : IsStructural s) (X : WordColour I a),
    (linearSystem V o m c t₂ hc).canon s h X = (canonPure V o m c s h X).inv
  | _, _, .word (.gen _), h, _ => False.elim h
  | _, _, .word (.sym _), _, _ => rfl
  | _, _, .word (.symInv _), _, _ => rfl
  | _, _, .comp f g, h, X =>
    (congrArg₂ (fun q p => pieceGlue V o m c f g X _ _ q p)
      (canon_linearSystem g h.2 X) (canon_linearSystem f h.1 _)).trans rfl
  | _, _, .tensor f g, h, X =>
    ((congrArg₂ (fun q p => pieceUnion V o m c f g _ _ _ _ q p)
      (canon_linearSystem f h.1 X.1) (canon_linearSystem g h.2 X.2)).trans
        (pieceUnion_apply V o m c f g _ _ _ _ _ _)).trans rfl

/-- An invertible cell whose component composed with one identification is another carries their
inverses. -/
theorem inv_comp_app_eq {C D : FinSemisimpleLinCat.{w, v, u'} k} {F G : C ⟶ D} (σ : F ≅ G) {x : C}
    {P : D} (J : F.functor.obj x ≅ P) (J' : G.functor.obj x ≅ P) (h : appIso σ x ≪≫ J' = J) :
    J.inv ≫ NatTrans.app σ.hom x = J'.inv := by
  subst h
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (appIso σ x).inv_hom_id).trans
    (Category.comp_id _))

/-- An isomorphism undone by another is inverse to it. -/
theorem symm_eq_of_trans_eq_refl {E : Type*} [Category E] {x y : E} {e : x ≅ y} {e' : y ≅ x}
    (h : e ≪≫ e' = Iso.refl x) : e.symm = e' := by
  rw [← Iso.trans_refl e.symm, ← h, Iso.symm_self_id_assoc]

/-- A word symbol whose component composed with the identification of its target is that of its
source carries the vector of the source to that of the target. -/
theorem act_canon_of_eq {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) (hf : IsStructural f) (hg : IsStructural g)
    (X : WordColour I a) (hX : structuralPerm f hf X = structuralPerm g hg X)
    (h : appIso (symCell V o m x) (colourPure V o c a X) ≪≫
        canonPure V o m c g hg X = canonPure V o m c f hf X ≪≫
          eqToIso (congrArg (colourPure V o c b) hX)) :
    (⟨structuralPerm f hf X, (linearSystem V o m c t₂ hc).act (.ofSym x) X _
        ((linearSystem V o m c t₂ hc).canon f hf X)⟩ :
        Σ Y, (linearSystem V o m c t₂ hc).space g X Y) =
      ⟨structuralPerm g hg X, (linearSystem V o m c t₂ hc).canon g hg X⟩ := by
  have e : ∀ {Y : WordColour I b}
      (J : (sentenceMap V o m f).functor.obj (colourPure V o c a X) ≅ colourPure V o c b Y)
      (hY : Y = structuralPerm g hg X),
      appIso (symCell V o m x) (colourPure V o c a X) ≪≫
          canonPure V o m c g hg X = J ≪≫ eqToIso (congrArg (colourPure V o c b) hY) →
      (⟨Y, pieceCell V o m c (symCell V o m x).hom X Y J.inv⟩ :
          Σ Y, pieceHom V o m c g X Y) = ⟨_, (canonPure V o m c g hg X).inv⟩ := by
    rintro Y J rfl h
    rw [eqToIso_refl, Iso.trans_refl] at h
    exact congrArg (Sigma.mk _) (inv_comp_app_eq _ J _ h)
  refine Eq.trans ?_ ((e (canonPure V o m c f hf X) hX h).trans ?_)
  · exact congrArg (fun v => (⟨_, pieceCell V o m c (symCell V o m x).hom X _ v⟩ :
      Σ Y, pieceHom V o m c g X Y)) (canon_linearSystem V o m c t₂ hc f hf X)
  · exact congrArg (fun v => (⟨_, v⟩ : Σ Y, pieceHom V o m c g X Y))
      (canon_linearSystem V o m c t₂ hc g hg X).symm

section Modifications

/-- Isomorphisms of the entries pass through the identification at a pure tensor. -/
theorem mapPure_conj {C C' D D' : FinSemisimpleLinCat.{w, v, u'} k} (F : C ⟶ C') (G : D ⟶ D')
    {x x' : C} {y y' : D} {z : C'} {t : D'} (f : x ≅ x') (g : y ≅ y') (h : F.functor.obj x' ≅ z)
    (h' : G.functor.obj y' ≅ t) :
    (V.monoidal.tensorHom F G).functor.mapIso (V.pureIso f g) ≪≫ V.box.mapPure F G x' y' ≪≫
        V.pureIso h h' =
      V.box.mapPure F G x y ≪≫ V.pureIso (F.functor.mapIso f ≪≫ h) (G.functor.mapIso g ≪≫ h') := by
  rw [mapIso_pureIso, Iso.trans_assoc, Iso.trans_assoc, Iso.symm_self_id_assoc, pureIso_trans]

/-- A cancellation in a chain of isomorphisms. -/
theorem middle_cancel {E E' : Type*} [Category E] [Category E'] (G : E ⥤ E') {P₀ P₁ P₂ : E}
    {R N₁ N₂ Q L : E'} {U₀ : E'} (u : U₀ ≅ R) (K : R ≅ Q) (e₀ : P₀ ≅ P₁) (e₁ : P₁ ≅ P₂)
    (M₂ : G.obj P₂ ≅ N₂) (Q₂ : N₂ ≅ Q) (M₁ : G.obj P₁ ≅ N₁) (Q₁ : N₁ ≅ Q) {S : E'} (Mc : S ≅ N₁)
    (Mi : L ≅ Q) (h : G.mapIso e₁ ≪≫ M₂ ≪≫ Q₂ = M₁ ≪≫ Q₁) :
    (u ≪≫ (K ≪≫ (M₂ ≪≫ Q₂).symm) ≪≫ (G.mapIso (e₀ ≪≫ e₁)).symm) ≪≫
        (G.mapIso e₀ ≪≫ M₁ ≪≫ Mc.symm) ≪≫ (Mc ≪≫ Q₁ ≪≫ Mi.symm) ≪≫ Mi = u ≪≫ K := by
  simp only [Functor.mapIso_trans, Iso.trans_symm, Iso.trans_assoc, Iso.symm_self_id_assoc,
    Iso.symm_self_id, Iso.trans_refl]
  rw [← h]
  simp only [Iso.symm_self_id_assoc, Iso.symm_self_id, Iso.trans_refl]

variable {A B : FinSemisimpleLinCat.{w, v, u'} k} (x : A) (y : B)

variable (A B) in
/-- The middle 2-unitor of the presentation, between linear functors. -/
abbrev middleCell :
    V.monoidal.tensorHom (V.monoidal.tensorUnit.rightUnitor.inv.app A) (𝟙 B) ≫
        V.monoidal.assocApp A V.monoidal.tensorUnit.unit B ≫
          V.monoidal.tensorHom (𝟙 A) (V.monoidal.tensorUnit.lApp B) ≅
      𝟙 (V.monoidal.tensorObj A B) :=
  V.toSymMonBicat.middleUnitorIso A B

variable (A B) in
/-- The right 2-unitor of the presentation, between linear functors. -/
abbrev rightCell :
    V.monoidal.tensorHom (𝟙 A) (V.monoidal.tensorUnit.rightUnitor.inv.app B) ≅
      V.monoidal.tensorUnit.rightUnitor.inv.app (V.monoidal.tensorObj A B) ≫
        V.monoidal.assocApp A B V.monoidal.tensorUnit.unit :=
  V.toSymMonBicat.rightUnitorIso₂ A B

/-- The comparison of the tensor product of identities with the identity. -/
theorem appIso_tensorUnit_comp :
    (appIso (V.monoidal.tensorIdIso A B) (V.box.pure x y)).symm ≪≫
        V.box.mapPure (𝟙 A) (𝟙 B) x y ≪≫ V.pureIso (Iso.refl x) (Iso.refl y) = Iso.refl _ := by
  rw [V.appIso_tensorIdIso_pure]
  erw [V.pureIso_refl, Iso.trans_refl, Iso.symm_self_id]

/-- The middle 2-unitor in the form of the presentation. -/
theorem appIso_middleUnitor :
    appIso (middleCell V A B) (V.box.pure x y) =
      (V.monoidal.tensorHom (𝟙 A) (V.monoidal.tensorUnit.lApp B)).functor.mapIso
          ((V.monoidal.assocApp A V.monoidal.tensorUnit.unit B).functor.mapIso
            (V.box.mapPure (V.monoidal.tensorUnit.rightUnitor.inv.app A) (𝟙 B) x y ≪≫
              V.pureIso (invPure (V.monoidal.tensorUnit.rightUnitor.unitAppIso A) (V.rightPure x))
                (Iso.refl y))) ≪≫
        (V.monoidal.tensorHom (𝟙 A) (V.monoidal.tensorUnit.lApp B)).functor.mapIso
            (V.assocPure x V.unitObj y) ≪≫
          V.box.mapPure (𝟙 A) (V.monoidal.tensorUnit.lApp B) x (V.box.pure V.unitObj y) ≪≫
          V.pureIso (Iso.refl x) (V.leftPure y) := by
  let s' := invPure (V.monoidal.tensorUnit.rightUnitor.unitAppIso A) (V.rightPure x)
  have hε : appIso (V.monoidal.tensorUnit.rightUnitor.counitAppIso A) x =
      (V.monoidal.tensorUnit.rApp A).functor.mapIso s' ≪≫ V.rightPure x :=
    appIso_counit_invPure _ _ (app_unit_triangle V.monoidal.tensorUnit.rightUnitor A)
      (V.rightPure x)
  change appIso (V.monoidal.twoUnitors.middleApp A B)
      ((V.monoidal.tensorHom (V.monoidal.tensorUnit.rightUnitor.inv.app A) (𝟙 B)).functor.obj
        (V.box.pure x y)) ≪≫
    appIso (tensorator V.monoidal.tensor (V.monoidal.tensorUnit.rightUnitor.inv.app A)
      (V.monoidal.tensorUnit.rApp A) (𝟙 B) (𝟙 B)) (V.box.pure x y) ≪≫
    appIso (V.monoidal.tensorHomIso (V.monoidal.tensorUnit.rightUnitor.counitAppIso A)
      (λ_ (𝟙 B))) (V.box.pure x y) ≪≫
    appIso (V.monoidal.tensorIdIso A B) (V.box.pure x y) = _
  rw [appIso_of_iso (V.monoidal.twoUnitors.middleApp A B)
      (V.box.mapPure (V.monoidal.tensorUnit.rightUnitor.inv.app A) (𝟙 B) x y ≪≫
        V.pureIso s' (Iso.refl y))]
  erw [appIso_middleApp_pure V x y, appIso_tensorator_pure V, appIso_tensorHomIso_pure V,
    appIso_tensorIdIso_pure V, hε]
  have key : (V.monoidal.tensorHom (V.monoidal.tensorUnit.rApp A) (𝟙 B)).functor.mapIso
        (V.pureIso s' (Iso.refl y)) ≪≫
      V.box.mapPure (V.monoidal.tensorUnit.rApp A) (𝟙 B) (V.box.pure x V.unitObj) y ≪≫
        V.pureIso (V.rightPure x) (Iso.refl y) =
      V.box.mapPure (V.monoidal.tensorUnit.rApp A) (𝟙 B)
          ((V.monoidal.tensorUnit.rightUnitor.inv.app A).functor.obj x) y ≪≫
        V.pureIso ((V.monoidal.tensorUnit.rApp A).functor.mapIso s' ≪≫ V.rightPure x)
          (appIso (λ_ (𝟙 B)) y) := by
    refine (mapPure_conj V _ _ _ _ _ _).trans
      (congrArg (V.box.mapPure _ _ _ _ ≪≫ ·) (congrArg (V.pureIso _) ?_))
    ext
    exact (Category.comp_id _).trans (((𝟙 B : B ⟶ B).functor.map_id y).trans rfl)
  exact (middle_cancel _ _ _ _ _ _ _ _ _ _ _ key).trans rfl

/-- Inverse chains which share their middle cancel. -/
theorem outer_cancel {E₀ E E' : Type*} [Category E₀] [Category E] [Category E'] (G : E₀ ⥤ E)
    (H : E ⥤ E') {u q : E₀} {N₁ N₂ : E} {L Q R S : E'} (j : u ≅ q)
    (M₁ : G.obj q ≅ N₁) (p : N₁ ≅ N₂) (M₂ : H.obj N₁ ≅ L) (W : L ≅ Q) (Mc : S ≅ L) (Mi : R ≅ Q)
    (T : H.obj N₂ ≅ Q) (h : H.mapIso p ≪≫ T = M₂ ≪≫ W) {U : E'} (j' : U ≅ Q) :
    (H.mapIso (G.mapIso j ≪≫ M₁ ≪≫ p).symm ≪≫
        (H.mapIso (G.mapIso j) ≪≫
          ((H.mapIso M₁ ≪≫ M₂ ≪≫ Mc.symm) ≪≫ (Mc ≪≫ W ≪≫ Mi.symm) ≪≫ Mi) ≪≫ j'.symm)) ≪≫ j' =
      T := by
  have h' : (H.mapIso p).symm ≪≫ M₂ ≪≫ W = T := by
    rw [← h, Iso.symm_self_id_assoc]
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, Iso.trans_symm, Iso.trans_assoc,
    Iso.symm_self_id_assoc, Iso.symm_self_id, Iso.trans_refl]
  exact h'

/-- The head of an inverse chain cancels. -/
theorem head_cancel {E₁ E₂ E₃ : Type*} [Category E₁] [Category E₂] [Category E₃] (F : E₁ ⥤ E₂)
    (G : E₂ ⥤ E₃) {Z Z' : E₁} {Q : E₂} {N₁ N₂ P₀ P₁ : E₃} (e : Z ≅ Z') (t : F.obj Z' ≅ Q)
    (M : G.obj Q ≅ N₁) (p : N₁ ≅ N₂) (a : P₀ ≅ P₁) (b : P₁ ≅ N₂) :
    (a ≪≫ b).symm ≪≫
        ((F ⋙ G).mapIso e ≪≫ ((G.mapIso t ≪≫ M ≪≫ p) ≪≫ b.symm) ≪≫ a.symm).symm =
      (G.mapIso (F.mapIso e ≪≫ t) ≪≫ M ≪≫ p).symm := by
  simp only [Functor.mapIso_trans, FinSemisimpleLinCat.mapIso_comp, Iso.trans_symm,
    Iso.trans_assoc, Iso.symm_symm_eq, Iso.symm_self_id_assoc]

/-- The component of a pasting along an equivalence. -/
theorem appIso_pasting {U Q S : FinSemisimpleLinCat.{w, v, u'} k} (R : U ⟶ Q) (As : Q ⟶ S)
    (T : S ⟶ U) (T' : U ⟶ S) {r : Q ⟶ U} (ε : R ≫ r ≅ 𝟙 U) (K : As ≫ T ≅ r)
    (Bk : T ≫ T' ≅ 𝟙 S) (P : U) :
    appIso ((λ_ T').symm ≪≫ whiskerRightIso ε.symm T' ≪≫
        whiskerRightIso (whiskerLeftIso R K.symm) T' ≪≫ α_ R (As ≫ T) T' ≪≫
          whiskerLeftIso R (α_ As T T' ≪≫ whiskerLeftIso As Bk ≪≫ ρ_ As)) P =
      T'.functor.mapIso ((appIso ε P).symm ≪≫ (appIso K (R.functor.obj P)).symm) ≪≫
        appIso Bk (As.functor.obj (R.functor.obj P)) := by
  refine Iso.ext ?_
  simp [appIso, FinSemisimpleLinCat.app_comp, FinSemisimpleLinCat.app_whiskerLeft,
    FinSemisimpleLinCat.app_whiskerRight, FinSemisimpleLinCat.app_associator_hom,
    FinSemisimpleLinCat.app_associator_inv, FinSemisimpleLinCat.app_leftUnitor_inv,
    FinSemisimpleLinCat.app_rightUnitor_hom]

/-- The component of the right 2-unitor of the presentation. -/
theorem appIso_rightCell (P : V.monoidal.tensorObj A B) :
    appIso (rightCell V A B) P =
      (V.monoidal.tensorHom (𝟙 A) (V.monoidal.tensorUnit.rightUnitor.inv.app B)).functor.mapIso
          ((appIso (V.monoidal.tensorUnit.rightUnitor.counitAppIso (V.monoidal.tensorObj A B)) P).symm
            ≪≫ (appIso (V.monoidal.twoUnitors.rightApp A B)
              ((V.monoidal.tensorUnit.rightUnitor.inv.app (V.monoidal.tensorObj A B)).functor.obj
                P)).symm) ≪≫
        appIso
          (tensorator V.monoidal.tensor (𝟙 A) (𝟙 A) (V.monoidal.tensorUnit.rApp B)
              (V.monoidal.tensorUnit.rightUnitor.inv.app B) ≪≫
            V.monoidal.tensorHomIso (λ_ (𝟙 A))
              (V.monoidal.tensorUnit.rightUnitor.unitAppIso B).symm ≪≫
            V.monoidal.tensorIdIso A (V.monoidal.tensorObj B V.monoidal.tensorUnit.unit))
          ((V.monoidal.assocApp A B V.monoidal.tensorUnit.unit).functor.obj
            ((V.monoidal.tensorUnit.rightUnitor.inv.app (V.monoidal.tensorObj A B)).functor.obj
              P)) :=
  appIso_pasting _ _ _ _ _ _ _ P

/-- The right 2-unitor in the form of the presentation. -/
theorem appIso_rightUnitor₂ :
    appIso (rightCell V A B) (V.box.pure x y) ≪≫
      (V.monoidal.assocApp A B V.monoidal.tensorUnit.unit).functor.mapIso
          (invPure (V.monoidal.tensorUnit.rightUnitor.unitAppIso (V.monoidal.tensorObj A B))
            (V.rightPure (V.box.pure x y))) ≪≫
        V.assocPure x y V.unitObj =
      V.box.mapPure (𝟙 A) (V.monoidal.tensorUnit.rightUnitor.inv.app B) x y ≪≫
        V.pureIso (Iso.refl x)
          (invPure (V.monoidal.tensorUnit.rightUnitor.unitAppIso B) (V.rightPure y)) := by
  erw [appIso_rightCell V (V.box.pure x y)]
  let s₀ := invPure (V.monoidal.tensorUnit.rightUnitor.unitAppIso (V.monoidal.tensorObj A B))
    (V.rightPure (V.box.pure x y))
  have hε : appIso (V.monoidal.tensorUnit.rightUnitor.counitAppIso (V.monoidal.tensorObj A B))
        (V.box.pure x y) =
      (V.monoidal.tensorUnit.rApp (V.monoidal.tensorObj A B)).functor.mapIso s₀ ≪≫
        V.rightPure (V.box.pure x y) :=
    appIso_counit_invPure _ _
      (app_unit_triangle V.monoidal.tensorUnit.rightUnitor (V.monoidal.tensorObj A B))
      (V.rightPure (V.box.pure x y))
  have hη : (appIso (V.monoidal.tensorUnit.rightUnitor.unitAppIso B)
        (V.box.pure y V.unitObj)).symm =
      (V.monoidal.tensorUnit.rightUnitor.inv.app B).functor.mapIso (V.rightPure y) ≪≫
        invPure (V.monoidal.tensorUnit.rightUnitor.unitAppIso B) (V.rightPure y) :=
    symm_eq_of_trans_eq_refl (appIso_unit_invPure _ _)
  have hK : appIso (V.monoidal.twoUnitors.rightApp A B)
        (V.box.pure (V.box.pure x y) V.unitObj) =
      ((V.monoidal.tensorHom (𝟙 A) (V.monoidal.tensorUnit.rApp B)).functor.mapIso
          (V.assocPure x y V.unitObj) ≪≫
        V.box.mapPure (𝟙 A) (V.monoidal.tensorUnit.rApp B) x (V.box.pure y V.unitObj) ≪≫
        V.pureIso (Iso.refl x) (V.rightPure y)) ≪≫ (V.rightPure (V.box.pure x y)).symm :=
    eq_trans_symm (Iso.ext (V.rightUnitor_pure x y))
  erw [hε, appIso_of_iso (V.monoidal.twoUnitors.rightApp A B) s₀, hK,
    appIso_of_iso (tensorator V.monoidal.tensor (𝟙 A) (𝟙 A) (V.monoidal.tensorUnit.rApp B)
        (V.monoidal.tensorUnit.rightUnitor.inv.app B) ≪≫
      V.monoidal.tensorHomIso (λ_ (𝟙 A)) (V.monoidal.tensorUnit.rightUnitor.unitAppIso B).symm ≪≫
        V.monoidal.tensorIdIso A (V.monoidal.tensorObj B V.monoidal.tensorUnit.unit))
      ((V.monoidal.assocApp A B V.monoidal.tensorUnit.unit).functor.mapIso s₀ ≪≫
        V.assocPure x y V.unitObj),
    appIso_trans, appIso_trans, appIso_tensorator_pure V, appIso_tensorHomIso_pure V,
    appIso_tensorIdIso_pure V, appIso_symm, hη, head_cancel]
  have key : (V.monoidal.tensorHom (𝟙 A) (V.monoidal.tensorUnit.rightUnitor.inv.app B)).functor.mapIso
        (V.pureIso (Iso.refl x) (V.rightPure y)) ≪≫
      V.box.mapPure (𝟙 A) (V.monoidal.tensorUnit.rightUnitor.inv.app B) x y ≪≫
        V.pureIso (Iso.refl x)
          (invPure (V.monoidal.tensorUnit.rightUnitor.unitAppIso B) (V.rightPure y)) =
      V.box.mapPure (𝟙 A) (V.monoidal.tensorUnit.rightUnitor.inv.app B) x
          ((V.monoidal.tensorUnit.rApp B).functor.obj (V.box.pure y V.unitObj)) ≪≫
        V.pureIso (appIso (λ_ (𝟙 A)) x)
          ((V.monoidal.tensorUnit.rightUnitor.inv.app B).functor.mapIso (V.rightPure y) ≪≫
            invPure (V.monoidal.tensorUnit.rightUnitor.unitAppIso B) (V.rightPure y)) := by
    refine (mapPure_conj V _ _ _ _ _ _).trans
      (congrArg (V.box.mapPure _ _ _ _ ≪≫ ·) (congrArg (fun e => V.pureIso e _) ?_))
    ext
    exact (Category.comp_id _).trans (((𝟙 A : A ⟶ A).functor.map_id x).trans rfl)
  exact outer_cancel _ _ _ _ _ _ _ _ _ _ key _

/-- The unit of an identity. -/
theorem appIso_idUnit :
    appIso (Iso.refl (𝟙 A) ≪≫ (λ_ (𝟙 A)).symm) x ≪≫
        (𝟙 A : A ⟶ A).functor.mapIso (Iso.refl x) ≪≫ Iso.refl x = Iso.refl x := by
  ext
  simp [appIso, FinSemisimpleLinCat.app_rightUnitor_inv]

/-- The counit of an identity. -/
theorem appIso_idCounit :
    appIso (ρ_ (𝟙 A) ≪≫ (Iso.refl (𝟙 A)).symm) x =
      (𝟙 A : A ⟶ A).functor.mapIso (Iso.refl x) ≪≫ Iso.refl x := by
  ext
  simp [appIso, FinSemisimpleLinCat.app_rightUnitor_hom]

variable {C D : FinSemisimpleLinCat.{w, v, u'} k} (z : C) (t : D)

/-- The pentagonator. -/
theorem appIso_pentagonator :
    appIso (V.monoidal.pentagonator.app A B C D)
        (V.box.pure (V.box.pure (V.box.pure x y) z) t) ≪≫
      (V.monoidal.assocApp A B (V.monoidal.tensorObj C D)).functor.mapIso
          (V.assocPure (V.box.pure x y) z t) ≪≫ V.assocPure x y (V.box.pure z t) =
      (V.monoidal.tensorHom (𝟙 A) (V.monoidal.assocApp B C D)).functor.mapIso
          ((V.monoidal.assocApp A (V.monoidal.tensorObj B C) D).functor.mapIso
            (V.box.mapPure (V.monoidal.assocApp A B C) (𝟙 D) (V.box.pure (V.box.pure x y) z) t ≪≫
              V.pureIso (V.assocPure x y z) (Iso.refl t))) ≪≫
        (V.monoidal.tensorHom (𝟙 A) (V.monoidal.assocApp B C D)).functor.mapIso
            (V.assocPure x (V.box.pure y z) t) ≪≫
          V.box.mapPure (𝟙 A) (V.monoidal.assocApp B C D) x (V.box.pure (V.box.pure y z) t) ≪≫
          V.pureIso (Iso.refl x) (V.assocPure y z t) := by
  refine Iso.ext ((V.pentagonator_pure x y z t).trans ?_)
  simp [DeligneSymMonBicat.pureIso]

/-- The left 2-unitor in the form of the presentation. -/
theorem appIso_leftUnitor₂ :
    appIso (V.monoidal.twoUnitors.leftApp A B).symm (V.box.pure (V.box.pure V.unitObj x) y) ≪≫
      (V.monoidal.tensorUnit.lApp (V.monoidal.tensorObj A B)).functor.mapIso
          (V.assocPure V.unitObj x y) ≪≫ V.leftPure (V.box.pure x y) =
      V.box.mapPure (V.monoidal.tensorUnit.lApp A) (𝟙 B) (V.box.pure V.unitObj x) y ≪≫
        V.pureIso (V.leftPure x) (Iso.refl y) := by
  refine Iso.ext ?_
  refine (congrArg (_ ≫ ·) (V.leftUnitor_pure x y).symm).trans ?_
  exact (appIso (V.monoidal.twoUnitors.lambda A B) _).hom_inv_id_assoc _

/-- The first hexagonator. -/
theorem appIso_hexR :
    appIso (V.symmetric.hexagonators.hexR A B C) (V.box.pure (V.box.pure x y) z) ≪≫
      ((V.monoidal.tensorHom (𝟙 B) (V.symmetric.braiding.bApp A C)).functor.mapIso
          ((V.monoidal.assocApp B A C).functor.mapIso
            (V.box.mapPure (V.symmetric.braiding.bApp A B) (𝟙 C) (V.box.pure x y) z ≪≫
              V.pureIso (V.braidPure x y) (Iso.refl z))) ≪≫
        (V.monoidal.tensorHom (𝟙 B) (V.symmetric.braiding.bApp A C)).functor.mapIso
            (V.assocPure y x z) ≪≫
          V.box.mapPure (𝟙 B) (V.symmetric.braiding.bApp A C) y (V.box.pure x z) ≪≫
          V.pureIso (Iso.refl y) (V.braidPure x z)) =
      (V.monoidal.assocApp B C A).functor.mapIso
          ((V.symmetric.braiding.bApp A (V.monoidal.tensorObj B C)).functor.mapIso
            (V.assocPure x y z)) ≪≫
        (V.monoidal.assocApp B C A).functor.mapIso (V.braidPure x (V.box.pure y z)) ≪≫
          V.assocPure y z x := by
  refine Iso.ext (Eq.trans ?_ ((V.hexR_pure x y z).trans ?_)) <;>
    simp [DeligneSymMonBicat.pureIso, appIso]

/-- The second hexagonator. -/
theorem appIso_hexS :
    appIso (V.symmetric.hexagonators.hexS A B C) (V.box.pure x (V.box.pure y z)) ≪≫
      ((V.monoidal.tensorHom (V.symmetric.braiding.bApp A C) (𝟙 B)).functor.mapIso
          ((V.monoidal.assocInvApp A C B).functor.mapIso
            (V.box.mapPure (𝟙 A) (V.symmetric.braiding.bApp B C) x (V.box.pure y z) ≪≫
              V.pureIso (Iso.refl x) (V.braidPure y z))) ≪≫
        (V.monoidal.tensorHom (V.symmetric.braiding.bApp A C) (𝟙 B)).functor.mapIso
            (V.box.assocInvPure (V.assocPure x z y)) ≪≫
          V.box.mapPure (V.symmetric.braiding.bApp A C) (𝟙 B) (V.box.pure x z) y ≪≫
          V.pureIso (V.braidPure x z) (Iso.refl y)) =
      (V.monoidal.assocInvApp C A B).functor.mapIso
          ((V.symmetric.braiding.bApp (V.monoidal.tensorObj A B) C).functor.mapIso
            (V.box.assocInvPure (V.assocPure x y z))) ≪≫
        (V.monoidal.assocInvApp C A B).functor.mapIso (V.braidPure (V.box.pure x y) z) ≪≫
          V.box.assocInvPure (V.assocPure z x y) := by
  refine Iso.ext (Eq.trans ?_ ((V.hexS_pure x y z).trans ?_)) <;>
    simp [DeligneSymMonBicat.pureIso, appIso]

end Modifications

/-- Every word symbol carries the vector of its source to that of its target. -/
theorem act_canon_linearSystem {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) (hx : IsWordSymbol x) (hf : IsStructural f)
    (hg : IsStructural g) (X : WordColour I a) :
    (⟨structuralPerm f hf X, (linearSystem V o m c t₂ hc).act (.ofSym x) X _
        ((linearSystem V o m c t₂ hc).canon f hf X)⟩ :
        Σ Y, (linearSystem V o m c t₂ hc).space g X Y) =
      ⟨structuralPerm g hg X, (linearSystem V o m c t₂ hc).canon g hg X⟩ := by
  cases x with
  | unit z =>
    cases z <;> refine act_canon_of_eq V o m c t₂ hc _ hf hg X rfl ?_ <;>
      refine Eq.trans ?_ (Iso.trans_refl _).symm
    case id a =>
      exact appIso_idUnit (k := k) _
    case assoc a b d => exact appIso_unit_invPure _ _
    case leftUnitor a => exact appIso_unit_invPure _ _
    case rightUnitor a =>
      refine (congrArg (_ ≪≫ ·) (appIso_counit_invPure _ _
        (app_unit_triangle V.monoidal.tensorUnit.rightUnitor (wordCat V o a))
          (V.rightPure (colourPure V o c a X))).symm).trans ?_
      exact Iso.symm_self_id (appIso (V.monoidal.tensorUnit.rightUnitor.counitAppIso
        (wordCat V o a)) (colourPure V o c a X))
    case braid a b => exact appIso_unit_invPure _ _
  | counit z =>
    cases z <;> refine act_canon_of_eq V o m c t₂ hc _ hf hg X rfl ?_ <;>
      refine Eq.trans ((Iso.trans_refl _).trans ?_) (Iso.trans_refl _).symm
    case id a =>
      exact appIso_idCounit (k := k) _
    case assoc a b d =>
      exact appIso_counit_invPure _ _
        (app_unit_triangle V.monoidal.associator ((wordCat V o a, wordCat V o b), wordCat V o d))
        (V.assocPure _ _ _)
    case leftUnitor a =>
      exact appIso_counit_invPure _ _
        (app_unit_triangle V.monoidal.tensorUnit.leftUnitor (wordCat V o a)) (V.leftPure _)
    case rightUnitor a =>
      have h := appIso_unit_invPure
        (V.monoidal.tensorUnit.rightUnitor.unitAppIso (wordCat V o a))
        (V.rightPure (colourPure V o c a X.1))
      exact symm_eq_of_trans_eq_refl h
    case braid a b =>
      exact appIso_counit_invPure _ _
        (app_unit_triangle V.symmetric.braiding (wordCat V o a, wordCat V o b))
        (V.braidPure _ _)
  | tensorUnit a a' =>
    refine act_canon_of_eq V o m c t₂ hc _ hf hg X rfl ?_
    exact (appIso_tensorUnit_comp V _ _).trans (Iso.trans_refl _).symm
  | pentagonator a b d e =>
    refine act_canon_of_eq V o m c t₂ hc _ hf hg X rfl ?_
    exact (appIso_pentagonator V (colourPure V o c a X.1.1.1) (colourPure V o c b X.1.1.2)
      (colourPure V o c d X.1.2) (colourPure V o c e X.2)).trans (Iso.trans_refl _).symm
  | middleUnitor a b =>
    refine act_canon_of_eq V o m c t₂ hc _ hf hg X rfl ?_
    exact ((Iso.trans_refl _).trans (appIso_middleUnitor V (colourPure V o c a X.1)
      (colourPure V o c b X.2))).trans (Iso.trans_refl _).symm
  | leftUnitor₂ a b =>
    refine act_canon_of_eq V o m c t₂ hc _ hf hg X rfl ?_
    exact (appIso_leftUnitor₂ V (colourPure V o c a X.1.2) (colourPure V o c b X.2)).trans
      (Iso.trans_refl _).symm
  | rightUnitor₂ a b =>
    refine act_canon_of_eq V o m c t₂ hc _ hf hg X rfl ?_
    exact (appIso_rightUnitor₂ V _ _).trans (Iso.trans_refl _).symm
  | hexR a b d =>
    refine act_canon_of_eq V o m c t₂ hc _ hf hg X rfl ?_
    exact (appIso_hexR V (colourPure V o c a X.1.1) (colourPure V o c b X.1.2)
      (colourPure V o c d X.2)).trans (Iso.trans_refl _).symm
  | hexS a b d =>
    refine act_canon_of_eq V o m c t₂ hc _ hf hg X rfl ?_
    exact (appIso_hexS V (colourPure V o c a X.1) (colourPure V o c b X.2.1)
      (colourPure V o c d X.2.2)).trans (Iso.trans_refl _).symm
  | syllepsis a b =>
    refine act_canon_of_eq V o m c t₂ hc _ hf hg X rfl ?_
    refine Eq.trans ?_ (Iso.trans_refl _).symm
    have h : appIso (V.symmetric.syllepsis.fullTwistIso (wordCat V o a) (wordCat V o b))
        (V.box.pure (colourPure V o c a X.1) (colourPure V o c b X.2)) =
        (V.symmetric.braiding.bApp (wordCat V o b) (wordCat V o a)).functor.mapIso
          (V.braidPure _ _) ≪≫ V.braidPure _ _ :=
      Iso.ext (DeligneSymMonBicat.app_fullTwistIso_pure V _ _)
    refine (congrArg (_ ≪≫ ·) h.symm).trans ?_
    exact Iso.symm_self_id (appIso (V.symmetric.syllepsis.fullTwistIso (wordCat V o a)
      (wordCat V o b)) (V.box.pure (colourPure V o c a X.1) (colourPure V o c b X.2)))
  | _ => exact False.elim hx

end ShortProofs.TuraevViroExtended.Pieces

end
