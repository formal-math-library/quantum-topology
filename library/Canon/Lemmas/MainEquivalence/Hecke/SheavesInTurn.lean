import Canon.Lemmas.MainEquivalence.Hecke.MarkedPairs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.SheafColourMaps

/-!
# Products of sheaves that act in turn on modules

A sheaf acts on a module with the same labels, and then a further sheaf, among whose labels those of
the module are marked.  The value is that of the product of the further sheaf with the pullback of
the first one.

## Main definitions and results

* `SatakeTheory.ColourValues.ActInTurn.of_iso`: isomorphic pairs of colours act in turn.
* `SatakeTheory.SheafColours.join`: the product of two sheaves, as a colour.
* `SatakeTheory.SheafColours.ActInTurn`: sheaves that act in turn as their product.
* `SatakeTheory.SheafColours.exists_actInTurn`: the values.
-/

universe v₁ v₂ u₁ u₂ w u

open CategoryTheory Opposite MonoidalCategory LanglandsStatement TensorPullback

noncomputable section

namespace SatakeTheory

open NewLabels MainEquivalence

/-- **Isomorphic pairs of colours** act in turn with the same values. -/
theorem ColourValues.ActInTurn.of_iso {𝒳 𝒴 𝒜 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒜]
    {P : 𝒳 ⥤ FactorisationOperad.{w}} {P' : 𝒴 ⥤ PlainOperator.{w}} {c : 𝒴 ⥤ 𝒳}
    {X₃ X₁ X₂ X Y₁ Y : 𝒜 ⥤ PlainOperator.{w}} {β₁ : X₁ ⟶ Y₁} {β₂ : X₂ ⟶ Y} {β : X ⟶ Y}
    {V C T : 𝒜 ⥤ 𝒳} {M M₁ N N' : 𝒜 ⥤ 𝒴} {v₁ : ColourValues P P' c β₁ V M M₁}
    {v₂ : ColourValues P P' c β₂ C M₁ N} {v : ColourValues P P' c β T M N'} {π : X₃ ⟶ X₁}
    {α : X₃ ⟶ X₂} {κ : X₃ ⟶ X} {K : 𝒜 ⥤ 𝒳} {k₁ : K ⟶ V} {k₂ : K ⟶ C} {k : K ⟶ T} {i : N ≅ N'}
    (h : v₁.ActInTurn v₂ v π α κ k₁ k₂ k i) {K' : 𝒜 ⥤ 𝒳} (φ : K ≅ K')
    (hφ : ∀ a, P.IsHomLift (𝟙 (X₃.obj a).points) (φ.hom.app a)) {k₁' : K' ⟶ V} {k₂' : K' ⟶ C}
    {k' : K' ⟶ T} (h₁ : φ.hom ≫ k₁' = k₁) (h₂ : φ.hom ≫ k₂' = k₂) (h₃ : φ.hom ≫ k' = k) :
    v₁.ActInTurn v₂ v π α κ k₁' k₂' k' i := by
  subst h₁ h₂ h₃
  obtain ⟨W, t, γ, g₁, g₂, g, ht, hγ, hg₁, hg₂, hg, e₁, e₂, e₃, h⟩ := h
  refine ⟨W, t, γ ≪≫ φ, g₁, g₂, g, ht, fun a => ?_, hg₁, hg₂, hg, ?_, ?_, ?_, h⟩
  · have := hγ a
    have := hφ a
    exact inferInstanceAs (P.IsHomLift _ (γ.hom.app a ≫ φ.hom.app a))
  · rw [e₁, Iso.trans_hom, Category.assoc]
  · rw [e₂, Iso.trans_hom, Category.assoc]
  · rw [e₃, Iso.trans_hom, Category.assoc]

/-- **Pairs of colours with the same parts** are isomorphic. -/
theorem SplitsColours.exists_iso {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
    (hP : SplitsColours P) {Z : NewLabels.{w} 0 × NewLabels.{w} 0} {T T' A B : 𝒳} {a : T ⟶ A}
    {b : T ⟶ B} (ha : P.IsStronglyCocartesian (keepLabels.app Z) a)
    (hb : P.IsStronglyCocartesian (keepFurther.app Z) b) {a' : T' ⟶ A} {b' : T' ⟶ B}
    (ha' : P.IsStronglyCocartesian (keepLabels.app Z) a')
    (hb' : P.IsStronglyCocartesian (keepFurther.app Z) b') :
    ∃ φ : T ≅ T', P.IsHomLift (𝟙 ((besideColour ⋙ LabelledOperator.colours).obj Z)) φ.hom ∧
      φ.hom ≫ a' = a ∧ φ.hom ≫ b' = b := by
  have h {R R' : FactorisationOperad.{w}} {X Y : 𝒳} {f : R ⟶ R'} {φ : X ⟶ Y}
      (h : P.IsStronglyCocartesian f φ) : P.IsHomLift (𝟙 R ≫ f) φ :=
    (congrArg (P.IsHomLift · φ) (Category.id_comp f)).mpr h.toIsHomLift
  let R := (besideColour ⋙ LabelledOperator.colours).obj
  have key {T : 𝒳} {a : T ⟶ A} {b : T ⟶ B} (ha : P.IsStronglyCocartesian (keepLabels.app Z) a)
      (hb : P.IsStronglyCocartesian (keepFurther.app Z) b) {k : T ⟶ T}
      (hk : P.IsHomLift (𝟙 (R Z) ≫ 𝟙 (R Z)) k) (h₁ : k ≫ a = a) (h₂ : k ≫ b = b) : k = 𝟙 T :=
    (hP.existsUnique ha hb (𝟙 _) (h ha) (h hb)).unique ⟨Category.comp_id (𝟙 (R Z)) ▸ hk, h₁, h₂⟩
      ⟨IsHomLift.id (IsHomLift.domain_eq P (keepLabels.app Z) a), Category.id_comp _,
        Category.id_comp _⟩
  obtain ⟨φ, ⟨hφ, h₁, h₂⟩, -⟩ := hP.existsUnique ha' hb' (𝟙 _) (h ha) (h hb)
  obtain ⟨ψ, ⟨hψ, h₃, h₄⟩, -⟩ := hP.existsUnique ha hb (𝟙 _) (h ha') (h hb')
  exact ⟨⟨φ, ψ, key ha hb inferInstance (by rw [Category.assoc, h₃, h₁])
    (by rw [Category.assoc, h₄, h₂]), key ha' hb' inferInstance (by rw [Category.assoc, h₁, h₃])
      (by rw [Category.assoc, h₂, h₄])⟩, hφ, h₁, h₂⟩

variable {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {S : Type u₁}
  [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)]
  [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜} {Y : (NewLabels.{u + 1} 0)ᵒᵖ ⥤ S}
  {first : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y}
  {second : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y}

namespace SheafColours

variable (K : SheafColours P F Y first second) {r : ℕ} {Q : NewLabels.{u + 1} (r + 1)}
  {A : 𝒜 (Y.obj (op ⟨r, Fin.elim0⟩))} {B C : 𝒜 (Y.obj (op ((forgetMarks (r + 1)).obj Q)))}
  (e : (F.map (Y.map ((joinMarks r).app Q).op)).obj
    ((F.map (second.app (op ((withFirst r).obj Q)))).obj B ⊗
      (F.map (first.app (op ((withFirst r).obj Q)))).obj A) ≅ C)

section

variable {T : 𝒳} {a : T ⟶ (K.colour ⟨r, Fin.elim0⟩).obj A}
  {b : T ⟶ (K.colour ((forgetMarks (r + 1)).obj Q)).obj B}
  (ha : P.IsStronglyCocartesian (keepLabels.app (⟨r, Fin.elim0⟩, (forgetMarks (r + 1)).obj Q)) a)
  (hb : P.IsStronglyCocartesian (keepFurther.app (⟨r, Fin.elim0⟩, (forgetMarks (r + 1)).obj Q)) b)

/-- **The product of a sheaf with one at its marked labels**, as a colour. -/
def join : T ⟶ (K.colour ((forgetMarks (r + 1)).obj Q)).obj C :=
  K.fuse ha hb ≫ (K.restrict ((joinMarks r).app Q)).app _ ≫ (K.colour _).map e.hom

theorem isStronglyCocartesian_join :
    P.IsStronglyCocartesian ((joinMarked r).app Q) (K.join e ha hb) := by
  have h₁ := K.isStronglyCocartesian_fuse ha hb
  have h₂ := K.isStronglyCocartesian_restrict ((joinMarks r).app Q)
    ((F.map (second.app (op (⟨r, Fin.elim0⟩, (forgetMarks (r + 1)).obj Q)))).obj B ⊗
      (F.map (first.app (op (⟨r, Fin.elim0⟩, (forgetMarks (r + 1)).obj Q)))).obj A)
  have h₃ := K.isHomLift_map e.hom
  have h₄ : P.IsStronglyCocartesian (𝟙 (NewLabels.colour.obj ((forgetMarks (r + 1)).obj Q)))
    ((K.colour ((forgetMarks (r + 1)).obj Q)).map e.hom) := inferInstance
  have h := @Functor.IsStronglyCocartesian.comp _ _ _ _ P _ _ _ _ _ _ _ _ _ _ h₁
    (@Functor.IsStronglyCocartesian.comp _ _ _ _ P _ _ _ _ _ _ _ _ _ _ h₂ h₄)
  exact (congrArg (fun f => P.IsStronglyCocartesian (convolve.app _ ≫ f) _)
    (Category.comp_id (NewLabels.colour.map ((joinMarks r).app Q)))).mp h

end

variable {𝒞 𝒴 : Type*} [Category* 𝒞] [Category* 𝒴] {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳}
  (hP : SplitsColours P) (hc : IsColouring P P' c) {M M₁ N N' : 𝒞 ⥤ 𝒴}
  (v₁ : ColourValues P P' c ((Functor.const 𝒞).map (actAt.{u} (r := r) id id))
    ((Functor.const 𝒞).obj ((K.colour ⟨r, Fin.elim0⟩).obj A)) M M₁)
  (v₂ : ColourValues P P' c (Functor.whiskerLeft ((Functor.const 𝒞).obj Q) (actMarked (r + 1)))
    ((Functor.const 𝒞).obj ((K.colour ((forgetMarks (r + 1)).obj Q)).obj B)) M₁ N)
  (v : ColourValues P P' c (Functor.whiskerLeft ((Functor.const 𝒞).obj Q) (actMarked (r + 1)))
    ((Functor.const 𝒞).obj ((K.colour ((forgetMarks (r + 1)).obj Q)).obj C)) M N')

/-- The isomorphism `i` of values says that the sheaves `A` and `B` act in turn as their product
`C`: it is compatible with the actions of all three. -/
def ActInTurn (i : N ≅ N') : Prop :=
  ∀ {T : 𝒳} {a : T ⟶ (K.colour ⟨r, Fin.elim0⟩).obj A}
    {b : T ⟶ (K.colour ((forgetMarks (r + 1)).obj Q)).obj B}
    (ha : P.IsStronglyCocartesian (keepLabels.app (⟨r, Fin.elim0⟩, (forgetMarks (r + 1)).obj Q)) a)
    (hb : P.IsStronglyCocartesian
      (keepFurther.app (⟨r, Fin.elim0⟩, (forgetMarks (r + 1)).obj Q)) b),
    v₁.ActInTurn v₂ v (Functor.whiskerLeft ((Functor.const 𝒞).obj Q) (keepFirstMarked r))
      (Functor.whiskerLeft ((Functor.const 𝒞).obj Q) (actFirstMarked r))
      (Functor.whiskerLeft ((Functor.const 𝒞).obj Q)
        (Functor.whiskerRight (joinMarked r) (PlainOperator.besideLabels (r + 1))))
      ((Functor.const 𝒞).map a) ((Functor.const 𝒞).map b) ((Functor.const 𝒞).map (K.join e ha hb)) i

include hP hc in
/-- **Sheaves that act in turn on modules** act as their product. -/
theorem exists_actInTurn (hM : ∀ {Z Z' : 𝒞} (f : Z ⟶ Z'),
      P'.IsHomLift (𝟙 (PlainOperator.moduleObject (r + 1))) (M.map f)) :
    ∃ i : N ≅ N',
      (∀ Z, P'.IsHomLift (𝟙 (PlainOperator.moduleObject (Q.card + 1))) (i.hom.app Z)) ∧
        K.ActInTurn e v₁ v₂ v i := by
  obtain ⟨T, a, b, ha, hb⟩ := hP.exists_parts (⟨r, Fin.elim0⟩, (forgetMarks (r + 1)).obj Q)
    (K.obj_colour A) (K.obj_colour B)
  have hT : P.IsHomLift (𝟙 ((markedPairs r).obj Q)) (𝟙 T) :=
    IsHomLift.id (@IsHomLift.domain_eq _ _ _ _ P _ _ _ _ _ _ ha.toIsHomLift)
  obtain ⟨i, hi, h⟩ := ColourValues.exists_actInTurn_marked hc (Q := (Functor.const 𝒞).obj Q) v₁ v₂
    v hM (K := (Functor.const 𝒞).obj T) (fun _ => (markedPairs r).map_id Q ▸ hT)
    (k₁ := (Functor.const 𝒞).map a) (k₂ := (Functor.const 𝒞).map b)
    (k := (Functor.const 𝒞).map (K.join e ha hb)) (fun _ => ha) (fun _ => hb)
    fun _ => K.isStronglyCocartesian_join e ha hb
  refine ⟨i, hi, fun {T' a' b'} ha' hb' => ?_⟩
  obtain ⟨φ, hφ, h₁, h₂⟩ := hP.exists_iso ha hb ha' hb'
  refine h.of_iso ((Functor.const 𝒞).mapIso φ) (fun _ => hφ) ?_ ?_ ?_
  · exact ((Functor.const 𝒞).map_comp _ _).symm.trans (congrArg _ h₁)
  · exact ((Functor.const 𝒞).map_comp _ _).symm.trans (congrArg _ h₂)
  · have h₃ := K.fuse_naturality ha hb ha' hb' (f := 𝟙 A) (g := 𝟙 B) (k := φ.hom)
      (by rw [CategoryTheory.Functor.map_id, Category.comp_id, h₁])
      (by rw [CategoryTheory.Functor.map_id, Category.comp_id, h₂])
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, id_tensorHom_id,
      CategoryTheory.Functor.map_id, Category.comp_id] at h₃
    exact ((Functor.const 𝒞).map_comp _ _).symm.trans (congrArg _
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₃.symm)))

end SheafColours

end SatakeTheory

end
