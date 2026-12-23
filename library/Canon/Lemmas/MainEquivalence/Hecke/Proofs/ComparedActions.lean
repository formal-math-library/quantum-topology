import Canon.Lemmas.MainEquivalence.Hecke.Proofs.AloneComparisons
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedProducts
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.FirstValues
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ValueComparisons

/-!
# Comparisons of the values of colours on two modules

Colours of two families act on modules of these families.  If the colours and the modules are
compared, then so are the values, naturally in both.  This is compatible with sheaves that act in
turn as their product.

## Main definitions and results

* `SatakeTheory.ColourValues.ComparesAt`: comparisons of the values of a colour on two modules.
* `SatakeTheory.ColourValues.existsUnique_comparesAt`, `SatakeTheory.ColourValues.ComparesAt.commutes`:
  they exist, and they commute with arrows.
* `SatakeTheory.MainEquivalence.ComparesValues.exists_natTrans`: maps that are given by comparisons
  are natural.
* `SatakeTheory.SheafColours.ActInTurn.commutes`: comparisons for sheaves that act in turn.
-/

noncomputable section

universe v₁ v₂ u₁ u₂ w u

open CategoryTheory InfinityCat LanglandsStatement MonoidalCategory Opposite
  SatakeTheory.MainEquivalence

namespace SatakeTheory

/-- The identity of a colour alone. -/
theorem ColoursAlone.alone_map_id {𝒳 𝒴 𝒜 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒜]
    {P : 𝒳 ⥤ FactorisationOperad.{w}} {P' : 𝒴 ⥤ PlainOperator.{w}} {c : 𝒴 ⥤ 𝒳}
    (z : ColoursAlone P P' c) {X : 𝒜 ⥤ PlainOperator.{w}} {F : 𝒜 ⥤ 𝒳} {a : 𝒜} {h} (e) :
    z.alone.map ⟨X.map (𝟙 a), F.map (𝟙 a), e⟩ = 𝟙 (z.alone.obj ⟨X.obj a, F.obj a, h⟩) :=
  (congrArg z.alone.map (Functor.BaseChange.Hom.ext (X.map_id a) (F.map_id a))).trans
    (z.alone.map_id _)

variable {k : Type u} {𝒳₁ 𝒴₁ 𝒳₂ 𝒴₂ 𝒲 𝒞₁ 𝒞₂ : Type*} [Category* 𝒳₁] [Category* 𝒴₁] [Category* 𝒳₂]
  [Category* 𝒴₂] [Category* 𝒲] [Category* 𝒞₁] [Category* 𝒞₂]
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₁' : 𝒴₁ ⥤ PlainOperator.{u + 1}} {c₁ : 𝒴₁ ⥤ 𝒳₁}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {P₂' : 𝒴₂ ⥤ PlainOperator.{u + 1}} {c₂ : 𝒴₂ ⥤ 𝒳₂}
  {z₁ : ColoursAlone P₁ P₁' c₁} {z₂ : ColoursAlone P₂ P₂' c₂}
  {𝒯 : ObjectProperty PlainOperator.{u + 1}}

section Values

variable [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {t : PlainOperator.{u + 1} ⥤ O} {R₁ : ImagedReadings hlift hfac (P₁' ⋙ t)}
  {R₂ : ImagedReadings hlift hfac (P₂' ⋙ t)} {Z : ObjectProperty (Operation π)}

section Maps

variable (H : ComparesValues R₁ R₂ Z z₁ z₂ 𝒯) (hc₁ : IsColouring P₁ P₁' c₁)
  {o : PlainOperator.{u + 1}} (ho : 𝒯 o)

include H hc₁ ho

/-- **An isomorphism with which comparisons commute** can be cancelled. -/
theorem MainEquivalence.ComparesValues.commutes_inv_comp {x₁ y₁ w₁ : 𝒴₁} {i : x₁ ≅ y₁}
    (hi : P₁'.IsHomLift (𝟙 o) i.hom) {x₂ y₂ : 𝒴₂} {j : x₂ ≅ y₂} (hj : P₂'.IsHomLift (𝟙 o) j.hom)
    {c : Comparison R₁ R₂ Z x₁ x₂} {d : Comparison R₁ R₂ Z y₁ y₂} (h : c.Commutes d i.hom j.hom)
    {e : Comparison R₁ R₂ Z w₁ x₂} {a₁ : x₁ ⟶ w₁} {a₂ : x₂ ⟶ x₂} (ha₂ : a₂ = 𝟙 x₂)
    (h' : c.Commutes e a₁ a₂) : d.Commutes e (i.inv ≫ a₁) j.inv := by
  have h₁ : d.Commutes c i.inv j.inv := by
    refine H.commutes_of_comp hc₁ ho (Functor.IsStronglyCocartesian.of_iso P₁' (𝟙 o) i)
      (IsHomLift.lift_id_inv P₁' o i) hj (IsHomLift.lift_id_inv P₂' o j) h ?_
    rw [Iso.hom_inv_id, Iso.hom_inv_id]
    exact c.commutes_id
  have h₂ := h₁.comp h'
  rwa [ha₂, Category.comp_id] at h₂

variable {M₁ : 𝒞₁ ⥤ 𝒴₁} (hM₁ : ∀ {S T : 𝒞₁} (f : S ⟶ T), P₁'.IsHomLift (𝟙 o) (M₁.map f))
  {M₂ : 𝒞₂ ⥤ 𝒴₂} (hM₂ : ∀ {S T : 𝒞₂} (f : S ⟶ T), P₂'.IsHomLift (𝟙 o) (M₂.map f)) {F : 𝒞₂ ⥤ 𝒞₁}
  {ε : ∀ T, Comparison R₁ R₂ Z (M₁.obj (F.obj T)) (M₂.obj T)}
  (hu : ∀ {S : 𝒞₁} {T : 𝒞₂} (d : Comparison R₁ R₂ Z (M₁.obj S) (M₂.obj T)),
    ∃! f : S ⟶ F.obj T, d.Commutes (ε T) (M₁.map f) (𝟙 _))

include hM₁ hM₂ hu

/-- Maps are determined by comparisons that commute with them. -/
theorem MainEquivalence.ComparesValues.eq_of_commutes {S : 𝒞₁} {T T' : 𝒞₂}
    {d : Comparison R₁ R₂ Z (M₁.obj S) (M₂.obj T)} {f f' : S ⟶ F.obj T'} {g : T ⟶ T'}
    (h : d.Commutes (ε T') (M₁.map f) (M₂.map g))
    (h' : d.Commutes (ε T') (M₁.map f') (M₂.map g)) : f = f' := by
  have hS : P₁'.obj (M₁.obj S) = o := IsHomLift.domain_eq P₁' (𝟙 o) (M₁.map f)
  have hS' : P₁'.IsStronglyCocartesian (𝟙 o) (𝟙 (M₁.obj S)) := by
    subst hS
    infer_instance
  obtain ⟨d', hd', -⟩ := H.existsUnique_value ho hS' (hM₂ g) d
  have key {f : S ⟶ F.obj T'} (h : d.Commutes (ε T') (M₁.map f) (M₂.map g)) :
      d'.Commutes (ε T') (M₁.map f) (𝟙 _) := by
    refine H.commutes_of_comp hc₁ ho hS' (hM₁ f) (hM₂ g) (M₂.map_id T' ▸ hM₂ (𝟙 T')) hd' ?_
    rwa [Category.id_comp, Category.comp_id]
  exact (hu d').unique (key h) (key h')

/-- **Maps that are given by natural comparisons are natural.** -/
theorem MainEquivalence.ComparesValues.exists_natTrans
    (hε : ∀ {S T : 𝒞₂} (f : S ⟶ T), (ε S).Commutes (ε T) (M₁.map (F.map f)) (M₂.map f))
    {𝒟 : Type*} [Category* 𝒟] {G : 𝒟 ⥤ 𝒞₁} {W : 𝒟 ⥤ 𝒞₂}
    {ν : ∀ A, Comparison R₁ R₂ Z (M₁.obj (G.obj A)) (M₂.obj (W.obj A))}
    (hν : ∀ {A B : 𝒟} (f : A ⟶ B), (ν A).Commutes (ν B) (M₁.map (G.map f)) (M₂.map (W.map f))) :
    ∃ τ : G ⟶ W ⋙ F, ∀ A, (ν A).Commutes (ε (W.obj A)) (M₁.map (τ.app A)) (𝟙 _) := by
  choose τ hτ using fun A => (hu (ν A)).exists
  refine ⟨⟨τ, fun A B f => H.eq_of_commutes hc₁ ho hM₁ hM₂ hu (d := ν A) (g := W.map f) ?_ ?_⟩, hτ⟩
  · have h := (hν f).comp (hτ B)
    rwa [Category.comp_id, ← M₁.map_comp] at h
  · have h := (hτ A).comp (hε (W.map f))
    rwa [Category.id_comp, ← M₁.map_comp] at h

end Maps

namespace ColourValues

variable {X Y : 𝒲 ⥤ PlainOperator.{u + 1}} {α : X ⟶ Y} {F₁ : 𝒲 ⥤ 𝒳₁} {F₂ : 𝒲 ⥤ 𝒳₂} {M₁ : 𝒞₁ ⥤ 𝒴₁}
  {M₂ : 𝒞₂ ⥤ 𝒴₂} {N₁ : 𝒲 × 𝒞₁ ⥤ 𝒴₁} {N₂ : 𝒲 × 𝒞₂ ⥤ 𝒴₂}
  (v₁ : ColourValues P₁ P₁' c₁ (Functor.whiskerLeft (CategoryTheory.Prod.fst 𝒲 𝒞₁) α)
    (CategoryTheory.Prod.fst _ _ ⋙ F₁) (CategoryTheory.Prod.snd _ _ ⋙ M₁) N₁)
  (v₂ : ColourValues P₂ P₂' c₂ (Functor.whiskerLeft (CategoryTheory.Prod.fst 𝒲 𝒞₂) α)
    (CategoryTheory.Prod.fst _ _ ⋙ F₂) (CategoryTheory.Prod.snd _ _ ⋙ M₂) N₂)

/-- **The comparison `δ` of the values of a colour on two modules** is given by those of the colour
and of the modules. -/
def ComparesAt (a : 𝒲) (S : 𝒞₁) (T : 𝒞₂) {h₁ h₂}
    (κ : Comparison R₁ R₂ Z (z₁.alone.obj ⟨X.obj a, F₁.obj a, h₁⟩)
      (z₂.alone.obj ⟨X.obj a, F₂.obj a, h₂⟩))
    (d : Comparison R₁ R₂ Z (M₁.obj S) (M₂.obj T))
    (δ : Comparison R₁ R₂ Z (N₁.obj (a, S)) (N₂.obj (a, T))) : Prop :=
  (v₁.restrict ((𝟭 𝒲).prod (CategoryTheory.Prod.fst 𝒞₁ 𝒞₂))).Compares
    (v₂.restrict ((𝟭 𝒲).prod (CategoryTheory.Prod.snd 𝒞₁ 𝒞₂))) (a, S, T) κ d δ

variable {v₁ v₂} (H : ComparesValues R₁ R₂ Z z₁ z₂ 𝒯) {a a' : 𝒲} {S S' : 𝒞₁} {T T' : 𝒞₂}
  {h₁ h₂ h₁' h₂'} {κ : Comparison R₁ R₂ Z (z₁.alone.obj ⟨X.obj a, F₁.obj a, h₁⟩)
    (z₂.alone.obj ⟨X.obj a, F₂.obj a, h₂⟩)} {d : Comparison R₁ R₂ Z (M₁.obj S) (M₂.obj T)}

include H

/-- **Comparisons of a colour and of two modules** give one comparison of the values. -/
theorem existsUnique_comparesAt (hY : 𝒯 (Y.obj a)) : ∃! δ, v₁.ComparesAt v₂ a S T κ d δ :=
  existsUnique_compares H (v₁ := v₁.restrict ((𝟭 𝒲).prod (CategoryTheory.Prod.fst 𝒞₁ 𝒞₂)))
    (v₂ := v₂.restrict ((𝟭 𝒲).prod (CategoryTheory.Prod.snd 𝒞₁ 𝒞₂))) (a := (a, S, T)) hY

variable (hc₁ : IsColouring P₁ P₁' c₁) (hc₂ : IsColouring P₂ P₂' c₂)
  {δ : Comparison R₁ R₂ Z (N₁.obj (a, S)) (N₂.obj (a, T))}

include hc₁ hc₂

/-- **Comparisons of the values commute with arrows** of colours and of modules. -/
theorem ComparesAt.commutes (hY : 𝒯 (Y.obj a')) (hδ : v₁.ComparesAt v₂ a S T κ d δ)
    {κ' : Comparison R₁ R₂ Z (z₁.alone.obj ⟨X.obj a', F₁.obj a', h₁'⟩)
      (z₂.alone.obj ⟨X.obj a', F₂.obj a', h₂'⟩)}
    {d' : Comparison R₁ R₂ Z (M₁.obj S') (M₂.obj T')}
    {δ' : Comparison R₁ R₂ Z (N₁.obj (a', S')) (N₂.obj (a', T'))}
    (hδ' : v₁.ComparesAt v₂ a' S' T' κ' d' δ') {i : a ⟶ a'} {f : S ⟶ S'} {g : T ⟶ T'} {e₁ e₂}
    (hκ : κ.Commutes κ' (z₁.alone.map ⟨X.map i, F₁.map i, e₁⟩)
      (z₂.alone.map ⟨X.map i, F₂.map i, e₂⟩)) (hd : d.Commutes d' (M₁.map f) (M₂.map g)) :
    δ.Commutes δ' (N₁.map (Prod.mkHom i f)) (N₂.map (Prod.mkHom i g)) :=
  Compares.commutes H (𝒜 := 𝒲 × 𝒞₁ × 𝒞₂) (a := (a, S, T)) (a' := (a', S', T')) hY hc₁ hc₂ hδ hδ'
    (Prod.mkHom i (Prod.mkHom f g)) hκ hd

/-- Comparisons of the values commute with maps of modules. -/
theorem ComparesAt.commutes_map (hY : 𝒯 (Y.obj a)) (hδ : v₁.ComparesAt v₂ a S T κ d δ)
    {d' : Comparison R₁ R₂ Z (M₁.obj S') (M₂.obj T')}
    {δ' : Comparison R₁ R₂ Z (N₁.obj (a, S')) (N₂.obj (a, T'))}
    (hδ' : v₁.ComparesAt v₂ a S' T' κ d' δ') {f : S ⟶ S'} {g : T ⟶ T'}
    (hd : d.Commutes d' (M₁.map f) (M₂.map g)) :
    δ.Commutes δ' (N₁.map (Prod.mkHom (𝟙 a) f)) (N₂.map (Prod.mkHom (𝟙 a) g)) := by
  refine Compares.commutes H (𝒜 := 𝒲 × 𝒞₁ × 𝒞₂) (a := (a, S, T)) (a' := (a, S', T')) hY hc₁ hc₂
    hδ hδ' (Prod.mkHom (𝟙 a) (Prod.mkHom f g)) ?_ hd
  have h := κ.commutes_id
  rwa [← z₁.alone_map_id, ← z₂.alone_map_id] at h

/-- **The values of one colour are compared**, naturally in the modules. -/
theorem exists_constantComparisons {X₀ Y₀ : PlainOperator.{u + 1}} {m : X₀ ⟶ Y₀} {C₁ : 𝒳₁} {C₂ : 𝒳₂}
    {L₁ : 𝒞₁ ⥤ 𝒴₁} {L₂ : 𝒞₂ ⥤ 𝒴₂}
    (u₁ : ColourValues P₁ P₁' c₁ ((Functor.const 𝒞₁).map m) ((Functor.const 𝒞₁).obj C₁) M₁ L₁)
    (u₂ : ColourValues P₂ P₂' c₂ ((Functor.const 𝒞₂).map m) ((Functor.const 𝒞₂).obj C₂) M₂ L₂)
    (hY : 𝒯 Y₀) {h₁ h₂}
    (κ : Comparison R₁ R₂ Z (z₁.alone.obj ⟨X₀, C₁, h₁⟩) (z₂.alone.obj ⟨X₀, C₂, h₂⟩)) {F : 𝒞₂ ⥤ 𝒞₁}
    {ε : ∀ T, Comparison R₁ R₂ Z (M₁.obj (F.obj T)) (M₂.obj T)}
    (hε : ∀ {S T : 𝒞₂} (f : S ⟶ T), (ε S).Commutes (ε T) (M₁.map (F.map f)) (M₂.map f)) :
    ∃ ν : ∀ T, Comparison R₁ R₂ Z (L₁.obj (F.obj T)) (L₂.obj T),
      (∀ T, (u₁.restrict (CategoryTheory.Prod.fst 𝒞₁ 𝒞₂)).Compares
        (u₂.restrict (CategoryTheory.Prod.snd 𝒞₁ 𝒞₂)) (F.obj T, T) κ (ε T) (ν T)) ∧
      ∀ {S T : 𝒞₂} (f : S ⟶ T), (ν S).Commutes (ν T) (L₁.map (F.map f)) (L₂.map f) := by
  choose ν hν using fun T => (existsUnique_compares H
    (v₁ := u₁.restrict (CategoryTheory.Prod.fst 𝒞₁ 𝒞₂))
    (v₂ := u₂.restrict (CategoryTheory.Prod.snd 𝒞₁ 𝒞₂)) (a := (F.obj T, T)) (κ := κ) (d := ε T)
    hY).exists
  refine ⟨ν, hν, fun {S T} f => ?_⟩
  refine Compares.commutes H (𝒜 := 𝒞₁ × 𝒞₂) (a := (F.obj S, S)) (a' := (F.obj T, T)) hY hc₁ hc₂
    (hν S) (hν T) (Prod.mkHom (F.map f) f) ?_ (hε f)
  have h := κ.commutes_id
  rwa [← z₁.alone.map_id, ← z₂.alone.map_id] at h

end ColourValues

end Values

section Sheaves

open NewLabels

variable [Field k] [CharZero k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {R₁ : ImagedReadings hlift hfac (P₁' ⋙ PlainOperator.toHecke)}
  {R₂ : ImagedReadings hlift hfac (P₂' ⋙ PlainOperator.toHecke)} {S : Type u₁} [Category.{v₁} S]
  {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)]
  [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜} {Y₁ Y₂ : (NewLabels.{u + 1} 0)ᵒᵖ ⥤ S}
  {first₁ : NewLabels.union.op ⋙ Y₁ ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y₁}
  {second₁ : NewLabels.union.op ⋙ Y₁ ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y₁}
  {first₂ : NewLabels.union.op ⋙ Y₂ ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y₂}
  {second₂ : NewLabels.union.op ⋙ Y₂ ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y₂}
  {K₁ : SheafColours P₁ F Y₁ first₁ second₁} {K₂ : SheafColours P₂ F Y₂ first₂ second₂} {r : ℕ}
  {I : NewLabels.{u + 1} (r + 1)}
  -- sheaves of the first family, and their values
  {A₁ : 𝒜 (Y₁.obj (op ⟨r, Fin.elim0⟩))} {B₁ C₁ : 𝒜 (Y₁.obj (op ((forgetMarks (r + 1)).obj I)))}
  {e₁ : (F.map (Y₁.map ((joinMarks r).app I).op)).obj
    ((F.map (second₁.app (op ((withFirst r).obj I)))).obj B₁ ⊗
      (F.map (first₁.app (op ((withFirst r).obj I)))).obj A₁) ≅ C₁} {M₁ L₁ N₁ N₁' : 𝒞₁ ⥤ 𝒴₁}
  {u₁ : ColourValues P₁ P₁' c₁ ((Functor.const 𝒞₁).map (actAt.{u} (r := r) id id))
    ((Functor.const 𝒞₁).obj ((K₁.colour ⟨r, Fin.elim0⟩).obj A₁)) M₁ L₁}
  {u₂ : ColourValues P₁ P₁' c₁ (Functor.whiskerLeft ((Functor.const 𝒞₁).obj I) (actMarked (r + 1)))
    ((Functor.const 𝒞₁).obj ((K₁.colour ((forgetMarks (r + 1)).obj I)).obj B₁)) L₁ N₁}
  {u₃ : ColourValues P₁ P₁' c₁ (Functor.whiskerLeft ((Functor.const 𝒞₁).obj I) (actMarked (r + 1)))
    ((Functor.const 𝒞₁).obj ((K₁.colour ((forgetMarks (r + 1)).obj I)).obj C₁)) M₁ N₁'}
  {i : N₁ ≅ N₁'}
  -- sheaves of the second family, and their values
  {A₂ : 𝒜 (Y₂.obj (op ⟨r, Fin.elim0⟩))} {B₂ C₂ : 𝒜 (Y₂.obj (op ((forgetMarks (r + 1)).obj I)))}
  {e₂ : (F.map (Y₂.map ((joinMarks r).app I).op)).obj
    ((F.map (second₂.app (op ((withFirst r).obj I)))).obj B₂ ⊗
      (F.map (first₂.app (op ((withFirst r).obj I)))).obj A₂) ≅ C₂} {M₂ L₂ N₂ N₂' : 𝒞₂ ⥤ 𝒴₂}
  {v₁ : ColourValues P₂ P₂' c₂ ((Functor.const 𝒞₂).map (actAt.{u} (r := r) id id))
    ((Functor.const 𝒞₂).obj ((K₂.colour ⟨r, Fin.elim0⟩).obj A₂)) M₂ L₂}
  {v₂ : ColourValues P₂ P₂' c₂ (Functor.whiskerLeft ((Functor.const 𝒞₂).obj I) (actMarked (r + 1)))
    ((Functor.const 𝒞₂).obj ((K₂.colour ((forgetMarks (r + 1)).obj I)).obj B₂)) L₂ N₂}
  {v₃ : ColourValues P₂ P₂' c₂ (Functor.whiskerLeft ((Functor.const 𝒞₂).obj I) (actMarked (r + 1)))
    ((Functor.const 𝒞₂).obj ((K₂.colour ((forgetMarks (r + 1)).obj I)).obj C₂)) M₂ N₂'}
  {j : N₂ ≅ N₂'}
  -- comparisons of the sheaves
  {a : ColourComparison (z₁.readings R₁) (z₂.readings R₂) ((K₁.colour ⟨r, Fin.elim0⟩).obj A₁)
    ((K₂.colour ⟨r, Fin.elim0⟩).obj A₂)}
  {b : ColourComparison (z₁.readings R₁) (z₂.readings R₂)
    ((K₁.colour ((forgetMarks (r + 1)).obj I)).obj B₁)
    ((K₂.colour ((forgetMarks (r + 1)).obj I)).obj B₂)}
  {c : ColourComparison (z₁.readings R₁) (z₂.readings R₂)
    ((K₁.colour ((forgetMarks (r + 1)).obj I)).obj C₁)
    ((K₂.colour ((forgetMarks (r + 1)).obj I)).obj C₂)}

/-- **Comparisons of the values of sheaves that act in turn**, if their product is compared by the
product of the comparisons. -/
theorem SheafColours.ActInTurn.commutes (H : ComparesValues R₁ R₂ moduleOutputs z₁ z₂ 𝒯)
    (hP₁ : SplitsColours P₁) (hP₂ : SplitsColours P₂) (hc₁ : IsColouring P₁ P₁' c₁)
    (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), LanglandsTheory.IsNodeBijective o →
      (pullImaged (hlift := hlift) (hfac := hfac)
        (ModuleOperation.toOperation.map o)).IsEquivalence)
    (hR₁ : (z₁.readings R₁).IsRead) (hR₂ : (z₂.readings R₂).IsRead)
    (hc : ∀ {T₁ a₁ b₁} (ha₁ : P₁.IsStronglyCocartesian (keepLabels.app ((withFirst r).obj I)) a₁)
      (hb₁ : P₁.IsStronglyCocartesian (keepFurther.app ((withFirst r).obj I)) b₁) {T₂ a₂ b₂}
      (ha₂ : P₂.IsStronglyCocartesian (keepLabels.app ((withFirst r).obj I)) a₂)
      (hb₂ : P₂.IsStronglyCocartesian (keepFurther.app ((withFirst r).obj I)) b₂)
      {p : ColourComparison (z₁.readings R₁) (z₂.readings R₂) T₁ T₂} (_ : p.Commutes a a₁ a₂)
      (_ : p.Commutes b b₁ b₂), p.Commutes c (K₁.join e₁ ha₁ hb₁) (K₂.join e₂ ha₂ hb₂))
    (hi : K₁.ActInTurn e₁ u₁ u₂ u₃ i) (hj : K₂.ActInTurn e₂ v₁ v₂ v₃ j) {A : 𝒞₁} {B : 𝒞₂}
    (hi' : P₁'.IsHomLift (𝟙 (PlainOperator.moduleObject (I.card + 1))) (i.hom.app A))
    (hj' : P₂'.IsHomLift (𝟙 (PlainOperator.moduleObject (I.card + 1))) (j.hom.app B))
    (h𝒯 : 𝒯 (PlainOperator.moduleObject (I.card + 1)))
    {d : Comparison R₁ R₂ moduleOutputs (M₁.obj A) (M₂.obj B)}
    {δ : Comparison R₁ R₂ moduleOutputs (L₁.obj A) (L₂.obj B)}
    {ε : Comparison R₁ R₂ moduleOutputs (N₁.obj A) (N₂.obj B)}
    {ε' : Comparison R₁ R₂ moduleOutputs (N₁'.obj A) (N₂'.obj B)} {h₁ h₁' h₂ h₂' h₃ h₃'}
    (hδ : (u₁.restrict (CategoryTheory.Prod.fst 𝒞₁ 𝒞₂)).Compares
      (v₁.restrict (CategoryTheory.Prod.snd 𝒞₁ 𝒞₂)) (A, B) (a.alone h₁ h₁') d δ)
    (hε : (u₂.restrict (CategoryTheory.Prod.fst 𝒞₁ 𝒞₂)).Compares
      (v₂.restrict (CategoryTheory.Prod.snd 𝒞₁ 𝒞₂)) (A, B) (b.alone h₂ h₂') δ ε)
    (hε' : (u₃.restrict (CategoryTheory.Prod.fst 𝒞₁ 𝒞₂)).Compares
      (v₃.restrict (CategoryTheory.Prod.snd 𝒞₁ 𝒞₂)) (A, B) (c.alone h₃ h₃') d ε') :
    ε.Commutes ε' (i.hom.app A) (j.hom.app B) := by
  obtain ⟨T₁, a₁, b₁, ha₁, hb₁⟩ := hP₁.exists_parts (⟨r, Fin.elim0⟩, (forgetMarks (r + 1)).obj I)
    (K₁.obj_colour A₁) (K₁.obj_colour B₁)
  obtain ⟨T₂, a₂, b₂, ha₂, hb₂⟩ := hP₂.exists_parts (⟨r, Fin.elim0⟩, (forgetMarks (r + 1)).obj I)
    (K₂.obj_colour A₂) (K₂.obj_colour B₂)
  obtain ⟨p, ⟨hp, hp'⟩, -⟩ := ColourComparison.existsUnique_pair ha₁ hb₁ ha₂ hb₂ a b hE hR₁ hR₂
  have hp₃ : p.Commutes c (K₁.join e₁ ha₁ hb₁) (K₂.join e₂ ha₂ hb₂) :=
    hc ha₁ hb₁ ha₂ hb₂ (fun {_ _} => hp) fun {_ _} => hp'
  have hT₁ : P₁.obj T₁ = (markedPairs r).obj I :=
    @IsHomLift.domain_eq _ _ _ _ P₁ _ _ _ _ _ _ ha₁.toIsHomLift
  have hT₂ : P₂.obj T₂ = (markedPairs r).obj I :=
    @IsHomLift.domain_eq _ _ _ _ P₂ _ _ _ _ _ _ ha₂.toIsHomLift
  exact ColourValues.ActInTurn.commutes H (𝒜 := 𝒞₁ × 𝒞₂) (a := (A, B)) h𝒯 hc₁
    ((hi ha₁ hb₁).restrict (CategoryTheory.Prod.fst 𝒞₁ 𝒞₂)) hi'
    ((hj ha₂ hb₂).restrict (CategoryTheory.Prod.snd 𝒞₁ 𝒞₂)) hj' hδ hε hε'
    (κ := p.alone (X := (markedPairs r ⋙ PlainOperator.besideLabels (r + 1)).obj I) hT₁ hT₂)
    (h₁ := ha₁.toIsHomLift) (h₁' := ha₂.toIsHomLift) (h₂ := hb₁.toIsHomLift)
    (h₂' := hb₂.toIsHomLift) (h₃ := (K₁.isStronglyCocartesian_join e₁ ha₁ hb₁).toIsHomLift)
    (h₃' := (K₂.isStronglyCocartesian_join e₂ ha₂ hb₂).toIsHomLift)
    (hp.alone ((keepFirstMarked r).app I) _ _ _ _ _ _)
    (hp'.alone ((actFirstMarked r).app I) _ _ _ _ _ _)
    (hp₃.alone ((PlainOperator.besideLabels (r + 1)).map ((joinMarked r).app I)) _ _ _ _ _ _)

end Sheaves

end SatakeTheory

end
