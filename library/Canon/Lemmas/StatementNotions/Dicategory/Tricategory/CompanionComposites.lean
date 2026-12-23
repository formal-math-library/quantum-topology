/-
Companions of identities and of composites in a dicategory object.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.CompanionLaws

/-!
# Companions of identities and composites

The companion of an identity is an identity and that of a composite is the composite of the
companions, coherently.

## Main definitions

* `StatementNotions.HomBicategory.companionUnit`, `StatementNotions.HomBicategory.companionComp`: the
  comparisons.

## Main results

* `StatementNotions.HomBicategory.companionCell_paste`: squares with a common side compose.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b : ZeroCell C}
  {D E F G D' E' D'' E'' : HomBicategory C a b}

/-- The identity of a 1-morphism as an isomorphism over identities. -/
def Tight.refl (D : HomBicategory C a b) : Tight D D :=
  ⟨Iso.refl D.1, IsEqToHom.map _ (h := IsEqToHom.refl _), IsEqToHom.map _ (h := IsEqToHom.refl _)⟩

/-- The composite of two isomorphisms over identities. -/
def Tight.trans (φ : Tight D E) (ψ : Tight E F) : Tight D F :=
  ⟨φ.1 ≪≫ ψ.1, by
    rw [Iso.trans_hom, Functor.map_comp]
    exact isEqToHom_comp φ.2.1 ψ.2.1, by
    rw [Iso.trans_hom, Functor.map_comp]
    exact isEqToHom_comp φ.2.2 ψ.2.2⟩

/-- An identity on the left of a composite. -/
theorem Tight.refl_trans (φ : Tight D E) : (Tight.refl D).trans φ = φ :=
  Subtype.ext (Iso.refl_trans φ.1)

/-- An identity on the right of a composite. -/
theorem Tight.trans_refl (φ : Tight D E) : φ.trans (Tight.refl E) = φ :=
  Subtype.ext (Iso.trans_refl φ.1)

/-- Composites are associative. -/
theorem Tight.trans_assoc (φ : Tight D E) (ψ : Tight E F) (χ : Tight F G) :
    (φ.trans ψ).trans χ = φ.trans (ψ.trans χ) :=
  Subtype.ext (Iso.trans_assoc φ.1 ψ.1 χ.1)

/-- The companion of an identity is an identity. -/
def companionUnit (D : HomBicategory C a b) : 𝟙 D ≅ (Tight.refl D).companion :=
  ofCellIso (Tight.refl D).arrow (Tight.refl D).isOver_arrow

/-- The isomorphism from an identity to the companion of `ψ`, along an isomorphism `φ` before. -/
def Tight.shift (φ : Tight D E) (ψ : Tight E F) : (𝟙 D : D ⟶ D).1 ≅ ψ.companion.1 :=
  C.id₂.toFunctor.mapIso φ.1 ≪≫ ψ.arrow

/-- It is over the first isomorphism and the composite. -/
theorem Tight.isOver_shift (φ : Tight D E) (ψ : Tight E F) :
    IsOver φ.1.hom (φ.trans ψ).1.hom (φ.shift ψ).hom :=
  ((isOver_idMap φ.1.hom).comp ψ.isOver_arrow).congr (Category.comp_id _) rfl

/-- Two companions, one above the other, in place of identities. -/
def companionPair (φ : Tight D E) (ψ : Tight E F) :
    (𝟙 D ≫ 𝟙 D).1 ≅ (φ.companion ≫ ψ.companion).1 :=
  stackIso φ.arrow (φ.shift ψ) (φ.isOver_arrow.composable (φ.isOver_shift ψ))

/-- They are over an identity and the composite. -/
theorem isOver_companionPair (φ : Tight D E) (ψ : Tight E F) :
    IsOver (Iso.refl D.1).hom (φ.trans ψ).1.hom (companionPair φ ψ).hom :=
  φ.isOver_arrow.stack (φ.isOver_shift ψ)

/-- The companion of a composite is the composite of the companions. -/
def companionComp (φ : Tight D E) (ψ : Tight E F) :
    φ.companion ≫ ψ.companion ≅ (φ.trans ψ).companion :=
  ofCellIso ((companionPair φ ψ).symm ≪≫ toCellIso (λ_ (𝟙 D)) ≪≫ (φ.trans ψ).arrow)
    (((isOver_companionPair φ ψ).inv.comp ((isOver_val (λ_ (𝟙 D)).hom).comp
      (φ.trans ψ).isOver_arrow)).congr (by simp) (by simp))

/-- The comparison of an identity corresponds to an identity. -/
theorem corresponds_companionUnit (D : HomBicategory C a b) :
    Corresponds (𝟙 _) (Tight.refl D).arrow.hom (𝟙 (𝟙 D)) (companionUnit D).hom :=
  rfl

/-- The comparison of composites corresponds to the composite of identities. -/
theorem corresponds_companionComp (φ : Tight D E) (ψ : Tight E F) :
    Corresponds (companionPair φ ψ).hom (φ.trans ψ).arrow.hom (λ_ (𝟙 D)).hom
      (companionComp φ ψ).hom := by
  show (toCellIso (λ_ (𝟙 D))).hom ≫ _ = (companionPair φ ψ).hom ≫ (companionPair φ ψ).inv ≫ _
  rw [Iso.hom_inv_id_assoc]
  rfl

/-- Squares with a common side compose. -/
theorem companionCell_paste {f : D ⟶ E} {g : D' ⟶ E'} {h : D'' ⟶ E''} {φ : Tight D D'}
    {ψ : Tight E E'} {φ' : Tight D' D''} {ψ' : Tight E' E''} {p : f.1 ≅ g.1} {q : g.1 ≅ h.1}
    (hp : IsOver φ.1.hom ψ.1.hom p.hom) (hq : IsOver φ'.1.hom ψ'.1.hom q.hom) :
    f ◁ (companionComp ψ ψ').hom ≫
        (companionCell (φ.trans φ') (ψ.trans ψ') (p ≪≫ q) (hp.comp hq)).hom =
      (pasteNat (companionCell φ ψ p hp) (companionCell φ' ψ' q hq)).hom ≫
        (companionComp φ φ').hom ▷ h := by
  have hf := isOver_id f
  have cφ := φ.isOver_arrow
  have cψ := ψ.isOver_arrow
  have sφ := φ.isOver_shift φ'
  have sψ := ψ.isOver_shift ψ'
  have hpq : IsOver (φ.trans φ').1.hom (ψ.trans ψ').1.hom (p.hom ≫ q.hom) := hp.comp hq
  have t : Corresponds (f := f ≫ 𝟙 E) (g := 𝟙 D ≫ f) (f' := g ≫ ψ'.companion)
      (g' := φ'.companion ≫ h) (stack p.hom (ψ.shift ψ').hom (hp.composable sψ))
        (stack (φ.shift φ').hom (p.hom ≫ q.hom) (sφ.composable hpq)) ((ρ_ f).hom ≫ (λ_ f).inv)
          (companionCell φ' ψ' q hq).hom := by
    have l := corresponds_leftUnitor p.hom hp.1 ((isOver_idMap φ.1.hom).composable hp)
    exact (((corresponds_rightUnitor p.hom hp.2 (hp.composable (isOver_idMap ψ.1.hom))).comp
      (Corresponds.symm l)).trans (corresponds_companionCell hq)).congr
        (stack_comp _ ((isOver_id g).composable ψ'.isOver_arrow) _ (Category.comp_id _) rfl)
        (stack_comp _ _ _ rfl rfl) rfl
  have k₁ := (corresponds_companionComp ψ ψ').whiskerLeft (h := f) (h' := f) (d := 𝟙 f.1)
    (hf.composable (isOver_companionPair ψ ψ')) (hf.composable (ψ.trans ψ').isOver_arrow)
  have k₂ := corresponds_associator (𝟙 f.1) ψ.arrow.hom (ψ.shift ψ').hom (hf.composable cψ)
    (cψ.composable sψ) ((hf.stack cψ).composable sψ) (hf.composable (cψ.stack sψ))
  have k₃ := (corresponds_companionCell hp).whiskerRight ((hf.stack cψ).composable sψ)
    ((cφ.stack hp).composable sψ)
  have k₄ := corresponds_associator φ.arrow.hom p.hom (ψ.shift ψ').hom (cφ.composable hp)
    (hp.composable sψ) ((cφ.stack hp).composable sψ) (cφ.composable (hp.stack sψ))
  have k₅ := t.whiskerLeft (cφ.composable (hp.stack sψ)) (cφ.composable (sφ.stack hpq))
  have k₆ := corresponds_associator φ.arrow.hom (φ.shift φ').hom (p.hom ≫ q.hom)
    (cφ.composable sφ) (sφ.composable hpq) ((cφ.stack sφ).composable hpq)
      (cφ.composable (sφ.stack hpq))
  have k₇ := (corresponds_companionComp φ φ').whiskerRight (h := f) (h' := h)
    (d := p.hom ≫ q.hom) ((isOver_companionPair φ φ').composable hpq)
      ((φ.trans φ').isOver_arrow.composable hpq)
  have l := (Corresponds.symm k₂).comp (k₃.comp (k₄.comp (k₅.comp ((Corresponds.symm k₆).comp k₇))))
  refine ((k₁.comp (corresponds_companionCell (hp.comp hq))).unique (l.congr rfl rfl ?_)).trans ?_
  · simp only [whiskerLeft_comp, comp_whiskerRight]
    bicategory
  · simp [pasteNat]

/-- Companions of equal isomorphisms. -/
theorem corresponds_eqToHom {φ φ' : Tight D E} (h : φ = φ') :
    Corresponds φ.arrow.hom φ'.arrow.hom (𝟙 (𝟙 D)) (eqToHom (congrArg Tight.companion h)) := by
  subst h
  exact corresponds_id _

/-- The comparison of composites is associative. -/
theorem companionComp_assoc (φ : Tight D E) (ψ : Tight E F) (χ : Tight F G) :
    (α_ φ.companion ψ.companion χ.companion).hom ≫ φ.companion ◁ (companionComp ψ χ).hom ≫
        (companionComp φ (ψ.trans χ)).hom =
      (companionComp φ ψ).hom ▷ χ.companion ≫ (companionComp (φ.trans ψ) χ).hom ≫
        eqToHom (congrArg Tight.companion (φ.trans_assoc ψ χ)) := by
  have hφ := φ.isOver_arrow
  have i := isOver_idMap φ.1.hom
  have s := φ.isOver_shift ψ
  have s' := (φ.trans ψ).isOver_shift χ
  have e : C.id₂.toFunctor.map φ.1.hom ≫ (ψ.shift χ).hom = ((φ.trans ψ).shift χ).hom := by
    show _ ≫ C.id₂.toFunctor.map ψ.1.hom ≫ _ = C.id₂.toFunctor.map (φ.1.hom ≫ ψ.1.hom) ≫ _
    rw [Functor.map_comp, Category.assoc]
  have t : Corresponds (stack (φ.shift ψ).hom ((φ.trans ψ).shift χ).hom (s.composable s'))
      (φ.shift (ψ.trans χ)).hom (λ_ (𝟙 D)).hom (companionComp ψ χ).hom :=
    ((corresponds_leftUnitor (C.id₂.toFunctor.map φ.1.hom) i.1 (i.composable i)).trans
      (corresponds_companionComp ψ χ)).congr
        (stack_comp _ (ψ.isOver_arrow.composable (ψ.isOver_shift χ)) _ rfl e) rfl rfl
  have k₁ := corresponds_associator φ.arrow.hom (φ.shift ψ).hom ((φ.trans ψ).shift χ).hom
    (hφ.composable s) (s.composable s') ((hφ.stack s).composable s') (hφ.composable (s.stack s'))
  have k₂ := t.whiskerLeft (hφ.composable (s.stack s'))
    (hφ.composable (φ.isOver_shift (ψ.trans χ)))
  have k₃ := (corresponds_companionComp φ ψ).whiskerRight
    ((isOver_companionPair φ ψ).composable s') ((φ.trans ψ).isOver_arrow.composable s')
  refine (k₁.comp (k₂.comp (corresponds_companionComp φ (ψ.trans χ)))).unique
    ((k₃.comp ((corresponds_companionComp (φ.trans ψ) χ).comp (corresponds_eqToHom
      (φ.trans_assoc ψ χ)))).congr rfl rfl ?_)
  bicategory

/-- The comparison of composites with an identity on the left. -/
theorem companionUnit_left (φ : Tight D E) :
    (λ_ φ.companion).hom = (companionUnit D).hom ▷ φ.companion ≫
      (companionComp (Tight.refl D) φ).hom ≫ eqToHom (congrArg Tight.companion φ.refl_trans) := by
  have h := φ.isOver_arrow
  have e : C.id₂.toFunctor.map (𝟙 D.1) = 𝟙 (C.idCell₂ D.1) := C.id₂.toFunctor.map_id _
  have e' : ((Tight.refl D).shift φ).hom = φ.arrow.hom :=
    (congrArg (· ≫ φ.arrow.hom) e).trans (Category.id_comp _)
  have w := (isOver_id (𝟙 D)).composable h
  have k₁ := (corresponds_leftUnitor φ.arrow.hom h.1 ((isOver_idMap (𝟙 D.1)).composable h)).congr
    (p' := stack (𝟙 (𝟙 D : D ⟶ D).1) φ.arrow.hom w) (by simp only [e]; rfl) rfl rfl
  have k₂ := (corresponds_companionUnit D).whiskerRight (d := φ.arrow.hom)
    w ((Tight.refl D).isOver_arrow.composable h)
  have k₃ := (corresponds_companionComp (Tight.refl D) φ).congr
    (p' := stack (Tight.refl D).arrow.hom φ.arrow.hom ((Tight.refl D).isOver_arrow.composable h))
    (by simp only [← e']; rfl) rfl rfl
  refine k₁.unique ((k₂.comp (k₃.comp (corresponds_eqToHom φ.refl_trans))).congr rfl rfl ?_)
  simp

/-- The comparison of composites with an identity on the right. -/
theorem companionUnit_right (φ : Tight D E) :
    (ρ_ φ.companion).hom = φ.companion ◁ (companionUnit E).hom ≫
      (companionComp φ (Tight.refl E)).hom ≫ eqToHom (congrArg Tight.companion φ.trans_refl) := by
  have h := φ.isOver_arrow
  have i := isOver_idMap φ.1.hom
  have k₁ := corresponds_rightUnitor φ.arrow.hom h.2 (h.composable i)
  have t := ((corresponds_id (f := 𝟙 D) (f' := 𝟙 E) (C.id₂.toFunctor.map φ.1.hom)).trans
    (corresponds_companionUnit E)).congr (Category.comp_id _) rfl rfl
  have k₂ := t.whiskerLeft (h.composable i) (h.composable (φ.isOver_shift (Tight.refl E)))
  have : IsIso (stack (g := 𝟙 D) (g' := 𝟙 E) φ.arrow.hom (C.id₂.toFunctor.map φ.1.hom)
      (h.composable i)) :=
    (stackIso (g := 𝟙 D) (g' := 𝟙 E) φ.arrow (C.id₂.toFunctor.mapIso φ.1)
      (h.composable i)).isIso_hom
  refine k₁.unique ((k₂.comp ((corresponds_companionComp φ (Tight.refl E)).comp
    (corresponds_eqToHom φ.trans_refl))).congr rfl rfl ?_)
  simp [unitors_equal]

/-- The square of an identity. -/
theorem companionCell_id (f : D ⟶ E) : f ◁ (companionUnit E).hom ≫
    (companionCell (Tight.refl D) (Tight.refl E) (Iso.refl f.1) (isOver_id f)).hom =
      (idNat f).hom ≫ (companionUnit D).hom ▷ f := by
  have hf := isOver_id f
  have k₁ := (corresponds_companionUnit E).whiskerLeft (d := 𝟙 f.1) (hf.composable (isOver_id _))
    (hf.composable (Tight.refl E).isOver_arrow)
  have k₂ := (corresponds_companionUnit D).whiskerRight (d := 𝟙 f.1) ((isOver_id _).composable hf)
    ((Tight.refl D).isOver_arrow.composable hf)
  have k₃ : Corresponds (stack (𝟙 f.1) (𝟙 (𝟙 E : E ⟶ E).1) (hf.composable (isOver_id _)))
      (stack (𝟙 (𝟙 D : D ⟶ D).1) (𝟙 f.1) ((isOver_id _).composable hf)) (idNat f).hom
        (idNat f).hom := (corresponds_self _).congr (stack_id _).symm (stack_id _).symm rfl
  refine (k₁.comp (corresponds_companionCell (isOver_id f))).unique ((k₃.comp k₂).congr rfl rfl ?_)
  simp [idNat]

end StatementNotions.HomBicategory
