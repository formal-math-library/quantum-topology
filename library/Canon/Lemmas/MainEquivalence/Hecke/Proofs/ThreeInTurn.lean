import Canon.Lemmas.MainEquivalence.Hecke.Proofs.OrderedJoins
import Canon.Lemmas.MainEquivalence.Hecke.ThreeColours

/-!
# Three sheaves act in turn

Three sheaves act on a module in turn.  The value is that of the product of the last two after the
first one, and that of the last one after the product of the first two.  Both of them are compared
with the value of the product of all three, in the same way.

## Main results

* `SatakeTheory.SheafColours.ActInTurn.trans`: the values over one tuple of three colours.
* `SatakeTheory.SheafColours.JoinsInOrder.actInTurn_trans`: the values of the products agree.
-/

universe v₂ u₂ u

open CategoryTheory Opposite MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory

open NewLabels SatakeTheory.MainEquivalence
open Functor.LaxMonoidal (μ)

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {𝒜 : Prestack k → Type u₂} [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)]
  [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜} {𝒳 : Type*} [Category* 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {K : SheafColours P F (labelledSpreads X W) (firstLabels X W) (secondLabels X W)} {r : ℕ}
  {Q : NewLabels.{u + 1} (r + 1)} {A V A₁ : 𝒜 ((labelledSpreads X W).obj (op ⟨r, Fin.elim0⟩))}
  {B B₁ D : 𝒜 ((labelledSpreads X W).obj (op ((forgetMarks (r + 1)).obj Q)))}
  {𝒴 𝒦 : Type*} [Category* 𝒴] [Category* 𝒦] {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳}
  {M M₁ M₂ N N₁ N₂ : 𝒦 ⥤ 𝒴}
  {vA : ColourValues P P' c ((Functor.const 𝒦).map (actAt.{u} (r := r) id id))
    ((Functor.const 𝒦).obj ((K.colour ⟨r, Fin.elim0⟩).obj A)) M M₁}
  {vV : ColourValues P P' c ((Functor.const 𝒦).map (actAt.{u} (r := r) id id))
    ((Functor.const 𝒦).obj ((K.colour ⟨r, Fin.elim0⟩).obj V)) M₁ M₂}
  {vA₁ : ColourValues P P' c ((Functor.const 𝒦).map (actAt.{u} (r := r) id id))
    ((Functor.const 𝒦).obj ((K.colour ⟨r, Fin.elim0⟩).obj A₁)) M M₂}
  {vB : ColourValues P P' c (Functor.whiskerLeft ((Functor.const 𝒦).obj Q) (actMarked (r + 1)))
    ((Functor.const 𝒦).obj ((K.colour ((forgetMarks (r + 1)).obj Q)).obj B)) M₂ N}
  {vB₁ : ColourValues P P' c (Functor.whiskerLeft ((Functor.const 𝒦).obj Q) (actMarked (r + 1)))
    ((Functor.const 𝒦).obj ((K.colour ((forgetMarks (r + 1)).obj Q)).obj B₁)) M₁ N₁}
  {vD : ColourValues P P' c (Functor.whiskerLeft ((Functor.const 𝒦).obj Q) (actMarked (r + 1)))
    ((Functor.const 𝒦).obj ((K.colour ((forgetMarks (r + 1)).obj Q)).obj D)) M N₂}

/-- **Three sheaves act in turn**: the values agree if the colours of both products do, over a tuple
`T` of three colours and the couples `T₁`, `T₂`, `T₃` and `T₄` that it gives. -/
theorem SheafColours.ActInTurn.trans (hc : IsColouring P P' c) {e₁ : _ ≅ A₁}
    (h₁ : K.ActInTurn (Q := allMarked r) e₁ vA vV.allMarked vA₁.allMarked (Iso.refl M₂))
    {e₂ : _ ≅ B₁} {i : N ≅ N₁} (h₂ : K.ActInTurn e₂ vV vB vB₁ i) {e₃ : _ ≅ D} {j : N₁ ≅ N₂}
    (h₃ : K.ActInTurn e₃ vA vB₁ vD j) {e₄ : _ ≅ D} {l : N ≅ N₂} (h₄ : K.ActInTurn e₄ vA₁ vB vD l)
    {T T₁ T₂ T₃ T₄ : 𝒳} {p₁ : T ⟶ T₁} {p₂ : T ⟶ T₂} {p₃ : T ⟶ T₃} {p₄ : T ⟶ T₄}
    {a₁ : T₁ ⟶ _} {v₁ : T₁ ⟶ _} {v₂ : T₂ ⟶ _} {b₂ : T₂ ⟶ _} {a₃ : T₃ ⟶ _} {b₃ : T₃ ⟶ _}
    {a₄ : T₄ ⟶ _} {b₄ : T₄ ⟶ _}
    (ha₁ : P.IsStronglyCocartesian (keepLabels.app ((withFirst r).obj (allMarked r))) a₁)
    (hv₁ : P.IsStronglyCocartesian (keepFurther.app ((withFirst r).obj (allMarked r))) v₁)
    (hv₂ : P.IsStronglyCocartesian (keepLabels.app ((withFirst r).obj Q)) v₂)
    (hb₂ : P.IsStronglyCocartesian (keepFurther.app ((withFirst r).obj Q)) b₂)
    (ha₃ : P.IsStronglyCocartesian (keepLabels.app ((withFirst r).obj Q)) a₃)
    (hb₃ : P.IsStronglyCocartesian (keepFurther.app ((withFirst r).obj Q)) b₃)
    (ha₄ : P.IsStronglyCocartesian (keepLabels.app ((withFirst r).obj Q)) a₄)
    (hb₄ : P.IsStronglyCocartesian (keepFurther.app ((withFirst r).obj Q)) b₄)
    -- their operations
    {t₁ : tripleColours.{u + 1} r r Q.card ⟶ (markedPairs r).obj (allMarked r)}
    {t₂ t₃ t₄ : tripleColours.{u + 1} r r Q.card ⟶ (markedPairs r).obj Q}
    (l₁ : P.IsHomLift t₁ p₁) (l₂ : P.IsHomLift t₂ p₂) (l₃ : P.IsHomLift t₃ p₃)
    (l₄ : P.IsHomLift t₄ p₄) (ht : t₂.index (0 : Fin 3) = none)
    (k₄ : t₄ ≫ keepLabels.app ((withFirst r).obj Q) = t₁ ≫ (joinMarked r).app (allMarked r))
    (k₄' : t₄ ≫ keepFurther.app ((withFirst r).obj Q) =
      positionMap (tripleColours r r Q.card) (2 : Fin 3))
    (ha : P.IsStronglyCocartesian (positionMap (tripleColours r r Q.card) (0 : Fin 3)) (p₁ ≫ a₁))
    (hv : P.IsStronglyCocartesian (positionMap (tripleColours r r Q.card) (1 : Fin 3)) (p₁ ≫ v₁))
    (hb : P.IsStronglyCocartesian (positionMap (tripleColours r r Q.card) (2 : Fin 3)) (p₂ ≫ b₂))
    (q₂ : p₂ ≫ v₂ = p₁ ≫ v₁) (q₃ : p₃ ≫ a₃ = p₁ ≫ a₁) (q₃' : p₃ ≫ b₃ = p₂ ≫ K.join e₂ hv₂ hb₂)
    (q₄ : p₄ ≫ a₄ = p₁ ≫ K.join (Q := allMarked r) e₁ ha₁ hv₁) (q₄' : p₄ ≫ b₄ = p₂ ≫ b₂)
    (hE : p₃ ≫ K.join e₃ ha₃ hb₃ = p₄ ≫ K.join e₄ ha₄ hb₄) : i ≪≫ j = l := by
  ext Z
  let R := PlainOperator.besideLabels (r + 1)
  have hA := vA.isStronglyCocartesian_toModule Z
  obtain ⟨S, m, γ, hm, hγ⟩ := hc.exists_pair (R.obj (tripleColours.{u + 1} r r Q.card))
    (v := M.obj Z) (@IsHomLift.codomain_eq _ _ _ _ P' _ _ _ _ _ _ hA.toIsHomLift) (K := T)
    (IsHomLift.domain_eq P t₁ p₁ :)
  have hγc : P.IsStronglyCocartesian (𝟙 (tripleColours.{u + 1} r r Q.card)) γ.hom :=
    have : P.IsHomLift (𝟙 (tripleColours.{u + 1} r r Q.card)) γ.hom := hγ
    .of_isIso P _ γ.hom
  have hX {E : FactorisationOperad.{u + 1}} (g : tripleColours r r Q.card ⟶ E) :
      P'.IsStronglyCocartesian (R.map g ≫ (R.obj E).toModule) m :=
    (congrArg (P'.IsStronglyCocartesian · m)
      (PlainOperator.besideLabels_map_comp_toModule g (r + 1))).mpr hm
  -- the first sheaf acts, and then the second one
  obtain ⟨sA, hsA, cA, mA⟩ := vA.exists_universal_pair hc (Z := Z)
    (R.map (positionMap (tripleColours.{u + 1} r r Q.card) (0 : Fin 3)))
    (ha.comp_left_id hγc) (hX _)
  obtain ⟨f, hf, hf'⟩ := exists_actFirst
    (t := positionMap (tripleColours.{u + 1} r r Q.card) (1 : Fin 3)) rfl
  have hA' := @Functor.IsStronglyCocartesian.comp _ _ _ _ P' _ _ _ _ _ _ _ _ _ _ hsA
    (vA.isStronglyCocartesian_act Z)
  obtain ⟨sV, hsV, cV, mV⟩ := vV.exists_universal_pair hc (Z := Z) f
    ((congrArg (P.IsStronglyCocartesian · _) hf).mpr (hv.comp_left_id hγc))
    ((congrArg (P'.IsStronglyCocartesian · _) hf').mpr hA')
  -- their product acts
  obtain ⟨sA₁, hsA₁, cA₁, mA₁⟩ := vA₁.exists_hom_pair hc (Z := Z)
    (R.map (t₁ ≫ (joinMarked r).app (allMarked r))) (Functor.IsHomLift.comp_left_id
      (@IsHomLift.comp _ _ _ _ P _ _ _ _ _ _ _ _ _ _ l₁
        (K.isStronglyCocartesian_join (Q := allMarked r) e₁ ha₁ hv₁).toIsHomLift) hγ)
    (hX _).toIsHomLift
  have E₁ := (h₁ ha₁ hv₁).comp_act hc (Z := Z) (f := R.map t₁) (q := γ.hom ≫ p₁)
    (l₁.comp_left_id hγ) (s₁ := sA) (s₂ := sV) (s := sA₁) (mA.symm ▸ (hX _).toIsHomLift)
    (cA.trans (Category.assoc _ _ _).symm) (cV.trans (Category.assoc _ _ _).symm)
    (cA₁.trans (Category.assoc _ _ _).symm) mV (mA₁.trans mA.symm)
  have E₁' : sV ≫ vV.act.app Z = sA₁ ≫ vA₁.act.app Z :=
    (congrArg (sV ≫ ·) (Category.comp_id _)).symm.trans E₁
  -- the third sheaf acts
  let g := R.map t₄ ≫ (actFirstMarked r).app Q
  have hg : g ≫ ((besideMarked (r + 1)).obj Q).toModule =
      R.map (t₁ ≫ (joinMarked r).app (allMarked r)) ≫ actAt.{u} id id := by
    refine (Category.assoc _ _ _).trans ((congrArg (R.map t₄ ≫ ·)
      (actFirstMarked_comp_toModule r Q)).trans ((Category.assoc _ _ _).symm.trans ?_))
    exact congrArg (· ≫ actAt.{u} id id) ((R.map_comp _ _).symm.trans (congrArg R.map k₄))
  have hV := @Functor.IsStronglyCocartesian.comp _ _ _ _ P' _ _ _ _ _ _ _ _ _ _ hsV
    (vV.isStronglyCocartesian_act Z)
  have hV' : P'.IsHomLift (R.map (t₁ ≫ (joinMarked r).app (allMarked r)) ≫ actAt.{u} id id)
      (sV ≫ vV.act.app Z) :=
    E₁' ▸ @IsHomLift.comp _ _ _ _ P' _ _ _ _ _ _ _ _ _ _ hsA₁
      (vA₁.isStronglyCocartesian_act Z).toIsHomLift
  obtain ⟨sB, hsB, cB, mB⟩ := vB.exists_universal_pair hc (Z := Z) g
    ((congrArg (P.IsStronglyCocartesian · _) k₄').mpr (hb.comp_left_id hγc))
    ((congrArg (P'.IsStronglyCocartesian · _) (hg.trans
      ((@IsHomLift.fac _ _ _ _ P' _ _ _ _ _ _ hV').trans
        (@IsHomLift.fac _ _ _ _ P' _ _ _ _ _ _ hV.toIsHomLift).symm))).mpr hV)
  -- the first sheaf acts, and then the product of the others
  obtain ⟨f₂, hf₂, hf₂'⟩ := exists_actFirst (t := t₂) ht
  obtain ⟨f₃, hf₃, hf₃'⟩ := exists_actFirst (t := t₂ ≫ (joinMarked r).app Q)
    (congrArg (Option.bind · _) ht)
  obtain ⟨sB₁, -, cB₁, mB₁⟩ := vB₁.exists_hom_pair hc (Z := Z) f₃
    ((congrArg (P.IsHomLift · _) hf₃).mpr (Functor.IsHomLift.comp_left_id
      (@IsHomLift.comp _ _ _ _ P _ _ _ _ _ _ _ _ _ _ l₂
        (K.isStronglyCocartesian_join e₂ hv₂ hb₂).toIsHomLift) hγ))
    ((congrArg (P'.IsHomLift · _) hf₃').mpr hA'.toIsHomLift)
  have E₂ := (h₂ hv₂ hb₂).comp_act hc (Z := Z) (f := f₂) (q := γ.hom ≫ p₂)
    ((congrArg (P.IsHomLift · _) hf₂).mpr (l₂.comp_left_id hγ)) (s₁ := sV) (s₂ := sB) (s := sB₁)
    (mV.symm ▸ (congrArg (P'.IsHomLift · _) hf₂').mpr hA'.toIsHomLift)
    (cV.trans ((congrArg (γ.hom ≫ ·) q₂.symm).trans (Category.assoc _ _ _).symm))
    (cB.trans (Category.assoc _ _ _).symm) (cB₁.trans (Category.assoc _ _ _).symm) mB
    (mB₁.trans mV.symm)
  -- all three of them are joined
  obtain ⟨sD, -, cD, mD⟩ := vD.exists_hom_pair hc (Z := Z) (R.map (t₃ ≫ (joinMarked r).app Q))
    (Functor.IsHomLift.comp_left_id (@IsHomLift.comp _ _ _ _ P _ _ _ _ _ _ _ _ _ _ l₃
      (K.isStronglyCocartesian_join e₃ ha₃ hb₃).toIsHomLift) hγ) (hX _).toIsHomLift
  have E₃ := (h₃ ha₃ hb₃).comp_act hc (Z := Z) (f := R.map t₃) (q := γ.hom ≫ p₃)
    (l₃.comp_left_id hγ) (s₁ := sA) (s₂ := sB₁) (s := sD) (mA.symm ▸ (hX _).toIsHomLift)
    (cA.trans ((congrArg (γ.hom ≫ ·) q₃.symm).trans (Category.assoc _ _ _).symm))
    (cB₁.trans ((congrArg (γ.hom ≫ ·) q₃'.symm).trans (Category.assoc _ _ _).symm))
    (cD.trans (Category.assoc _ _ _).symm) mB₁ (mD.trans mA.symm)
  have E₄ := (h₄ ha₄ hb₄).comp_act hc (Z := Z) (f := R.map t₄) (q := γ.hom ≫ p₄)
    (l₄.comp_left_id hγ) (s₁ := sA₁) (s₂ := sB) (s := sD) (mA₁.symm ▸ (hX _).toIsHomLift)
    (cA₁.trans ((congrArg (γ.hom ≫ ·) q₄.symm).trans (Category.assoc _ _ _).symm))
    (cB.trans ((congrArg (γ.hom ≫ ·) q₄'.symm).trans (Category.assoc _ _ _).symm))
    (cD.trans ((congrArg (γ.hom ≫ ·) hE).trans (Category.assoc _ _ _).symm)) (mB.trans E₁')
    (mD.trans mA₁.symm)
  obtain ⟨e, he, he'⟩ := exists_act_actMarked g (x := (2 : Fin 3)) fun a ha =>
    index_positionMap.1
      ((congrArg (fun t => FactorisationOperad.Hom.index t a) k₄').symm.trans ha)
  refine hom_ext_of_act (P' := P') he he'
    (@Functor.IsStronglyCocartesian.comp _ _ _ _ P' _ _ _ _ _ _ _ _ _ _ hsB
      (vB.isStronglyCocartesian_act Z)) (@IsHomLift.codomain_eq _ _ _ _ P' _ _ _ _ _ _
        (vD.isStronglyCocartesian_act Z).toIsHomLift) ?_
  rw [Iso.trans_hom, NatTrans.comp_app, Category.assoc, Category.assoc, reassoc_of% E₂, E₃, E₄]

/-- The product of two sheaves, compared with a further one. -/
theorem SheafColours.join_trans (K : SheafColours P F (labelledSpreads X W) (firstLabels X W)
    (secondLabels X W)) (e : _ ≅ B₁) (e' : B₁ ≅ D) {T : 𝒳} {a : T ⟶ _} {b : T ⟶ _}
    (ha : P.IsStronglyCocartesian (keepLabels.app ((withFirst r).obj Q)) a)
    (hb : P.IsStronglyCocartesian (keepFurther.app ((withFirst r).obj Q)) b) :
    K.join (A := A) (B := B) (e ≪≫ e') ha hb = K.join e ha hb ≫ (K.colour _).map e'.hom := by
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (K.fuse ha hb ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) ((K.colour _).map_comp e.hom e'.hom)

/-- **Three sheaves act in turn**: the values of the products of two of them agree. -/
theorem SheafColours.JoinsInOrder.actInTurn_trans (hK : K.JoinsInOrder) (hP : HasTuples P)
    (hc : IsColouring P P' c) {e₁ : A ⊗ V ≅ A₁}
    {e₂ : B ⊗ (F.map (graphSpread X W Q)).obj V ≅ B₁}
    {e₃ : B₁ ⊗ (F.map (graphSpread X W Q)).obj A ≅ D}
    {e₄ : B ⊗ (F.map (graphSpread X W Q)).obj A₁ ≅ D}
    (h : e₂.hom ▷ _ ≫ e₃.hom = (α_ _ _ _).hom ≫ B ◁ (μ (F.map (graphSpread X W Q)) V A ≫
      (F.map (graphSpread X W Q)).map ((β_ V A).hom ≫ e₁.hom)) ≫ e₄.hom)
    (h₁ : K.ActInTurn (Q := allMarked r) (F.diagonalProduct (joinMarks_firstLabels X W r)
      (joinMarks_secondLabels X W r) A V ≪≫ e₁) vA vV.allMarked vA₁.allMarked (Iso.refl M₂))
    {i : N ≅ N₁} (h₂ : K.ActInTurn (graphColour F V B ≪≫ e₂) vV vB vB₁ i)
    {j : N₁ ≅ N₂} (h₃ : K.ActInTurn (graphColour F A B₁ ≪≫ e₃) vA vB₁ vD j)
    {l : N ≅ N₂} (h₄ : K.ActInTurn (graphColour F A₁ B ≪≫ e₄) vA₁ vB vD l) : i ≪≫ j = l := by
  obtain ⟨t₁, t₂, t₃, t₄, ⟨k₁, k₁'⟩, ⟨k₂, k₂'⟩, ⟨k₃, k₃'⟩, ⟨k₄, k₄'⟩, ht⟩ := exists_threeInTurn Q
  have hS := hP.splitsColours
  obtain ⟨T, π, -, hπ⟩ := hP.exists_tuple (tripleColours r r Q.card)
    (fun b : Fin 3 => match b with
      | 0 => (K.colour ⟨r, Fin.elim0⟩).obj A
      | 1 => (K.colour ⟨r, Fin.elim0⟩).obj V
      | 2 => (K.colour ((forgetMarks (r + 1)).obj Q)).obj B)
    (fun b : Fin 3 => match b with
      | 0 => K.obj_colour A
      | 1 => K.obj_colour V
      | 2 => K.obj_colour B)
  have ha := hπ (0 : Fin 3)
  have hv := hπ (1 : Fin 3)
  have hb := hπ (2 : Fin 3)
  obtain ⟨T₁, a₁, v₁, ha₁, hv₁⟩ := hS.exists_parts ((withFirst r).obj (allMarked r))
    (K.obj_colour A) (K.obj_colour V)
  obtain ⟨p₁, ⟨l₁, q₁, q₁'⟩, -⟩ := hS.existsUnique ha₁ hv₁ t₁
    ((congrArg (P.IsHomLift · (π (0 : Fin 3))) k₁).mpr ha.toIsHomLift)
    ((congrArg (P.IsHomLift · (π (1 : Fin 3))) k₁').mpr hv.toIsHomLift)
  obtain ⟨T₂, v₂, b₂, hv₂, hb₂⟩ := hS.exists_parts ((withFirst r).obj Q)
    (K.obj_colour V) (K.obj_colour B)
  obtain ⟨p₂, ⟨l₂, q₂, q₂'⟩, -⟩ := hS.existsUnique hv₂ hb₂ t₂
    ((congrArg (P.IsHomLift · (π (1 : Fin 3))) k₂).mpr hv.toIsHomLift)
    ((congrArg (P.IsHomLift · (π (2 : Fin 3))) k₂').mpr hb.toIsHomLift)
  obtain ⟨T₃, a₃, b₃, ha₃, hb₃⟩ := hS.exists_parts ((withFirst r).obj Q)
    (K.obj_colour A) (K.obj_colour B₁)
  obtain ⟨p₃, ⟨l₃, q₃, q₃'⟩, -⟩ := hS.existsUnique ha₃ hb₃ t₃
    ((congrArg (P.IsHomLift · (π (0 : Fin 3))) k₃).mpr ha.toIsHomLift)
    ((congrArg (P.IsHomLift · _) k₃').mpr (@IsHomLift.comp _ _ _ _ P _ _ _ _ _ _ _ _ _ _ l₂
      (K.isStronglyCocartesian_join (graphColour F V B ≪≫ e₂) hv₂ hb₂).toIsHomLift))
  obtain ⟨T₄, a₄, b₄, ha₄, hb₄⟩ := hS.exists_parts ((withFirst r).obj Q)
    (K.obj_colour A₁) (K.obj_colour B)
  obtain ⟨p₄, ⟨l₄, q₄, q₄'⟩, -⟩ := hS.existsUnique ha₄ hb₄ t₄
    ((congrArg (P.IsHomLift · _) k₄).mpr (@IsHomLift.comp _ _ _ _ P _ _ _ _ _ _ _ _ _ _ l₁
      (K.isStronglyCocartesian_join (Q := allMarked r) (F.diagonalProduct
        (joinMarks_firstLabels X W r) (joinMarks_secondLabels X W r) A V ≪≫ e₁) ha₁
          hv₁).toIsHomLift))
    ((congrArg (P.IsHomLift · (π (2 : Fin 3))) k₄').mpr hb.toIsHomLift)
  exact h₁.trans hc h₂ h₃ h₄ ha₁ hv₁ hv₂ hb₂ ha₃ hb₃ ha₄ hb₄ l₁ l₂ l₃ l₄ ht k₄ k₄' (q₁.symm ▸ ha)
    (q₁'.symm ▸ hv) (q₂'.symm ▸ hb) (q₂.trans q₁'.symm) (q₃.trans q₁.symm) q₃' q₄
    (q₄'.trans q₂'.symm) (hK h ha hv hb ha₁ hv₁ q₁ q₁' hv₂ hb₂ q₂ q₂' ha₃ hb₃ q₃ q₃' ha₄ hb₄
      (q₄.trans (congrArg (p₁ ≫ ·) (K.join_trans (Q := allMarked r) _ e₁ ha₁ hv₁))) q₄')

end SatakeTheory

end
