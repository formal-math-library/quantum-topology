/-
The unit cells and the handle cells of an anomaly-free modular object in `LinCat^ss_k` are forced
by the associator, the braiding and the twist.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.HandleGauge
import Canon.Lemmas.ShortProofs.TuraevViro.Units.UnitorScalar

/-!
# Correcting the cup so that the unit cells agree

Let `D` be an anomaly-free modular object of `LinCat^ss_k` with simple unit and `D'` anomaly-free
data with the same object, pants, cup, associator, braiding and twist.  The triangle equation
makes the two pairs of unit cells differ by a nonzero scalar, so a scalar on the cup followed by
the correction of the copants and of the cap carries the value of every paragraph in `D` to its
value in `D'`.

## Main results

* `ShortProofs.TuraevViroExtended.dataValue_comp_cupIso`: moving data along a change of the cup.
* `ShortProofs.TuraevViroExtended.exists_unitScalarIso`: the scalar on the cup.
* `ShortProofs.TuraevViroExtended.exists_unitHandleGauge`: the whole correction.
-/

universe w v u w₂ v₂ u₂ u'

open CategoryTheory Bicategory BordismPresentation RibbonGen₁ RibbonGen₂
  CategoryTheory.FinSemisimpleLinCat CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open scoped CategoryTheory.Prod

namespace ShortProofs.TuraevViroExtended

section Squares

variable {M : Type*} [Bicategory M] {a b : M} {f : a ⟶ b} {g : b ⟶ a}

/-- A cell into `f ≫ g`, moved by a change of `f`, in the form of a naturality square. -/
theorem unit_square_first (x : 𝟙 a ⟶ f ≫ g) (c : f ≅ f) :
    (x ≫ c.inv ▷ g) ≫ (whiskerRightIso c g ≪≫ whiskerLeftIso f (Iso.refl g)).hom =
      (Iso.refl (𝟙 a)).hom ≫ x := by
  simp

/-- A cell out of `f ≫ g`, moved by a change of `f`, in the form of a naturality square. -/
theorem counit_square_first (x : f ≫ g ⟶ 𝟙 a) (c : f ≅ f) :
    (c.hom ▷ g ≫ x) ≫ (Iso.refl (𝟙 a)).hom =
      (whiskerRightIso c g ≪≫ whiskerLeftIso f (Iso.refl g)).hom ≫ x := by
  simp

/-- A cell into `g ≫ f`, moved by a change of `f`, in the form of a naturality square. -/
theorem unit_square_second (x : 𝟙 b ⟶ g ≫ f) (c : f ≅ f) :
    (x ≫ g ◁ c.inv) ≫ (whiskerRightIso (Iso.refl g) f ≪≫ whiskerLeftIso g c).hom =
      (Iso.refl (𝟙 b)).hom ≫ x := by
  simp

/-- A cell out of `g ≫ f`, moved by a change of `f`, in the form of a naturality square. -/
theorem counit_square_second (x : g ≫ f ⟶ 𝟙 b) (c : f ≅ f) :
    (g ◁ c.hom ≫ x) ≫ (Iso.refl (𝟙 b)).hom =
      (whiskerRightIso (Iso.refl g) f ≪≫ whiskerLeftIso g c).hom ≫ x := by
  simp

end Squares

section Cup

variable {N : SymMonBicat.{w₂, v₂, u₂}} (D : ModularObjectData N)
  (leftUnit : N.monoidal.tensorHom D.unit (𝟙 D.obj) ≫ D.mul ≅ N.monoidal.tensorUnit.lApp D.obj)
  (rightUnit : N.monoidal.tensorHom (𝟙 D.obj) D.unit ≫ D.mul ≅ N.monoidal.tensorUnit.rApp D.obj)

/-- The data `D` with the unit cells replaced. -/
abbrev withUnitors : ModularObjectData N :=
  { D with leftUnit := leftUnit, rightUnit := rightUnit }

/-- The data `D` with the four cells of the cup and the cap moved along a change of the cup. -/
abbrev cupMoved (c : D.unit ≅ D.unit) : ModularObjectData N :=
  { D with
    nu := D.nu ≫ c.inv ▷ D.counit
    mu := D.counit ◁ c.hom ≫ D.mu
    nuDagger := c.hom ▷ D.counit ≫ D.nuDagger
    muDagger := D.muDagger ≫ D.counit ◁ c.inv }

/-- The comparison of the values of the generating 1-morphisms: the given 2-cell at the cup, the
identity at pants, copants and cap. -/
def cupIso (c : D.unit ≅ D.unit) :
    {a b : FreeMonoidalCategory PUnit.{u' + 1}} → (x : RibbonGen₁.{u'} a b) →
      (dataHom (withUnitors (cupMoved D c) leftUnit rightUnit) x ≅ dataHom D x)
  | _, _, .pants => Iso.refl _
  | _, _, .copants => Iso.refl _
  | _, _, .cup => c
  | _, _, .cap => Iso.refl _

/-- **Moving data along a change of the cup.**  When a change of the cup carries new unit cells to
those of `D`, it carries the value of every paragraph in the moved data to its value in `D`. -/
theorem dataValue_comp_cupIso (c : D.unit ≅ D.unit)
    (hl : leftUnit.hom =
      (N.monoidal.tensorHomIso c (Iso.refl (𝟙 D.obj))).hom ▷ D.mul ≫ D.leftUnit.hom)
    (hr : rightUnit.hom =
      (N.monoidal.tensorHomIso (Iso.refl (𝟙 D.obj)) c).hom ▷ D.mul ≫ D.rightUnit.hom)
    {a b : FreeMonoidalCategory PUnit.{u' + 1}} {f g : BinarySentence RibbonGen₁.{u'} a b}
    (p : Paragraph RibbonGen₂.{u'} f g) :
    dataValue (withUnitors (cupMoved D c) leftUnit rightUnit) p ≫
        (sentenceIso (cupIso D leftUnit rightUnit c) g).hom =
      (sentenceIso (cupIso D leftUnit rightUnit c) f).hom ≫ dataValue D p := by
  refine evalParagraph_comp_sentenceIso _ (fun x => ?_) p
  cases x with
  | alpha =>
    exact square_of_eq_id _ (whisker_eq_id (tensorMap₂_eq_id _ rfl rfl) rfl)
      (whisker_eq_id rfl (whisker_eq_id (tensorMap₂_eq_id _ rfl rfl) rfl))
  | alphaInv =>
    exact square_of_eq_id _
      (whisker_eq_id rfl (whisker_eq_id (tensorMap₂_eq_id _ rfl rfl) rfl))
      (whisker_eq_id (tensorMap₂_eq_id _ rfl rfl) rfl)
  | lam =>
    change leftUnit.hom ≫ 𝟙 _ = (_ ▷ D.mul ≫ _ ◁ 𝟙 _) ≫ D.leftUnit.hom
    rw [whiskerLeft_id, Category.comp_id, Category.comp_id]
    exact hl
  | lamInv =>
    change leftUnit.inv ≫ (_ ▷ D.mul ≫ _ ◁ 𝟙 _) = 𝟙 _ ≫ D.leftUnit.inv
    rw [whiskerLeft_id, Category.comp_id, Category.id_comp, Iso.inv_comp_eq, hl, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    rfl
  | rho =>
    change rightUnit.hom ≫ 𝟙 _ = (_ ▷ D.mul ≫ _ ◁ 𝟙 _) ≫ D.rightUnit.hom
    rw [whiskerLeft_id, Category.comp_id, Category.comp_id]
    exact hr
  | rhoInv =>
    change rightUnit.inv ≫ (_ ▷ D.mul ≫ _ ◁ 𝟙 _) = 𝟙 _ ≫ D.rightUnit.inv
    rw [whiskerLeft_id, Category.comp_id, Category.id_comp, Iso.inv_comp_eq, hr, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    rfl
  | beta => exact square_of_eq_id _ rfl (whisker_eq_id rfl rfl)
  | betaInv => exact square_of_eq_id _ (whisker_eq_id rfl rfl) rfl
  | theta => exact square_of_eq_id _ rfl rfl
  | thetaInv => exact square_of_eq_id _ rfl rfl
  | eta => exact square_of_eq_id _ rfl (whisker_eq_id rfl rfl)
  | epsilon => exact square_of_eq_id _ (whisker_eq_id rfl rfl) rfl
  | etaDagger => exact square_of_eq_id _ (whisker_eq_id rfl rfl) rfl
  | epsilonDagger => exact square_of_eq_id _ rfl (whisker_eq_id rfl rfl)
  | nu => exact unit_square_first D.nu c
  | mu => exact counit_square_second D.mu c
  | nuDagger => exact counit_square_first D.nuDagger c
  | muDagger => exact unit_square_second D.muDagger c

/-- Data moved along a change of the cup stay anomaly-free. -/
theorem isAnomalyFree_cupMoved (c : D.unit ≅ D.unit)
    (hl : leftUnit.hom =
      (N.monoidal.tensorHomIso c (Iso.refl (𝟙 D.obj))).hom ▷ D.mul ≫ D.leftUnit.hom)
    (hr : rightUnit.hom =
      (N.monoidal.tensorHomIso (Iso.refl (𝟙 D.obj)) c).hom ▷ D.mul ≫ D.rightUnit.hom)
    (hD : D.IsAnomalyFree) :
    (withUnitors (cupMoved D c) leftUnit rightUnit).IsAnomalyFree :=
  isAnomalyFree_of_dataValue_eq.{_, _, _, _, _, _, 0} hD fun p q e =>
    (cancel_mono (sentenceIso (cupIso.{_, _, _, 0} D leftUnit rightUnit c) _).hom).1
      (by rw [dataValue_comp_cupIso D leftUnit rightUnit c hl hr p,
        dataValue_comp_cupIso D leftUnit rightUnit c hl hr q, e])

end Cup

section Scalar

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} {m : V.monoidal.tensorObj A A ⟶ A}
  {e : V.monoidal.tensorUnit.unit ⟶ A}

/-- A scalar on the cup tensored with an identity on the right is that scalar. -/
theorem tensorHomIso_whiskerRight_smul_left (c : e ≅ e) (b : k) (hc : c.hom = b • 𝟙 e) :
    (V.monoidal.tensorHomIso c (Iso.refl (𝟙 A))).hom ▷ m = b • 𝟙 _ := by
  refine (V.generates_unit_pure).natTrans_ext ?_
  rintro ⟨⟨⟩, x⟩
  change m.functor.map (NatTrans.app (V.monoidal.tensorHomIso c (Iso.refl (𝟙 A))).hom _) =
    b • 𝟙 (m.functor.obj _)
  rw [app_tensorHomIso_pure, hc, Functor.map_comp, Functor.map_comp]
  change _ ≫ V.mulHom m (b • 𝟙 _) (𝟙 _) ≫ _ = _
  rw [mulHom_smul_left V m b (𝟙 _) (𝟙 _), V.mulHom_id]
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, ← Functor.map_comp, Iso.hom_inv_id]
  exact congrArg (b • ·) (m.functor.map_id _)

/-- A scalar on the cup tensored with an identity on the left is that scalar. -/
theorem tensorHomIso_whiskerRight_smul_right (c : e ≅ e) (b : k) (hc : c.hom = b • 𝟙 e) :
    (V.monoidal.tensorHomIso (Iso.refl (𝟙 A)) c).hom ▷ m = b • 𝟙 _ := by
  refine (V.generates_pure_unit).natTrans_ext ?_
  rintro ⟨x, ⟨⟩⟩
  change m.functor.map (NatTrans.app (V.monoidal.tensorHomIso (Iso.refl (𝟙 A)) c).hom _) =
    b • 𝟙 (m.functor.obj _)
  rw [app_tensorHomIso_pure, hc, Functor.map_comp, Functor.map_comp]
  change _ ≫ V.mulHom m (𝟙 _) (b • 𝟙 _) ≫ _ = _
  rw [mulHom_smul_right V m b (𝟙 _) (𝟙 _), V.mulHom_id]
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, ← Functor.map_comp, Iso.hom_inv_id]
  exact congrArg (b • ·) (m.functor.map_id _)

variable {α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
    V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m}
  {l l' : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A}
  {r r' : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A}

/-- **The scalar on the cup.**  Two pairs of unit cells over one associator are carried to each
other by an invertible scalar on the cup. -/
theorem exists_unitScalarIso (h : Pseudomonoid.TriangleLaw V.monoidal.twoUnitors m e α l r)
    (h' : Pseudomonoid.TriangleLaw V.monoidal.twoUnitors m e α l' r')
    (hsimple : ∀ f : e.functor.obj V.unitObj ⟶ e.functor.obj V.unitObj,
      ∃ a : k, f = a • 𝟙 _) :
    ∃ c : e ≅ e, (∃ b : k, b ≠ 0 ∧ c.hom = b • 𝟙 e) ∧
      l.hom = (V.monoidal.tensorHomIso c (Iso.refl (𝟙 A))).hom ▷ m ≫ l'.hom ∧
      r.hom = (V.monoidal.tensorHomIso (Iso.refl (𝟙 A)) c).hom ▷ m ≫ r'.hom := by
  obtain ⟨a, ha, hl, hr⟩ := exists_smul_of_triangleLaw V h h' hsimple
  let c : e ≅ e :=
    { hom := a⁻¹ • 𝟙 e
      inv := a • 𝟙 e
      hom_inv_id := by
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, inv_mul_cancel₀ ha,
          one_smul]
      inv_hom_id := by
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_inv_cancel₀ ha,
          one_smul] }
  refine ⟨c, ⟨a⁻¹, inv_ne_zero ha, rfl⟩, ?_, ?_⟩
  · rw [tensorHomIso_whiskerRight_smul_left c a⁻¹ rfl, Linear.smul_comp, Category.id_comp, hl,
      smul_smul, inv_mul_cancel₀ ha, one_smul]
  · rw [tensorHomIso_whiskerRight_smul_right c a⁻¹ rfl, Linear.smul_comp, Category.id_comp, hr,
      smul_smul, inv_mul_cancel₀ ha, one_smul]

end Scalar

section Gauge

variable {k : Type w} [Field k] [IsAlgClosed k] (V : DeligneSymMonBicat.{w, v, u} k)

/-- The unit object of data in `LinCat^ss_k` has only scalar endomorphisms. -/
def HasSimpleUnit (D : ModularObjectData V.toSymMonBicat) : Prop :=
  let A : FinSemisimpleLinCat.{w, v, u} k := D.obj
  let e : V.monoidal.tensorUnit.unit ⟶ A := D.unit
  ∀ f : e.functor.obj V.unitObj ⟶ e.functor.obj V.unitObj, ∃ a : k, f = a • 𝟙 (e.functor.obj V.unitObj)

/-- **The correction of cup, copants and cap.**  Anomaly-free data with simple unit which differ
from `D` only in the unit cells, the copants, the cap and the eight handle cells differ by a
change of cup, copants and cap, which carries the value of every paragraph in `D` to its value
in these data. -/
theorem exists_unitHandleGauge (D : ModularObjectData V.toSymMonBicat) (hD : D.IsAnomalyFree)
    (hsimple : HasSimpleUnit V D)
    (leftUnit : V.toSymMonBicat.monoidal.tensorHom D.unit (𝟙 D.obj) ≫ D.mul ≅
      V.toSymMonBicat.monoidal.tensorUnit.lApp D.obj)
    (rightUnit : V.toSymMonBicat.monoidal.tensorHom (𝟙 D.obj) D.unit ≫ D.mul ≅
      V.toSymMonBicat.monoidal.tensorUnit.rApp D.obj)
    (comul : D.obj ⟶ V.toSymMonBicat.monoidal.tensorObj D.obj D.obj)
    (counit : D.obj ⟶ V.toSymMonBicat.monoidal.tensorUnit.unit)
    (eta : 𝟙 (V.toSymMonBicat.monoidal.tensorObj D.obj D.obj) ⟶ D.mul ≫ comul)
    (epsilon : comul ≫ D.mul ⟶ 𝟙 D.obj)
    (etaDagger : D.mul ≫ comul ⟶ 𝟙 (V.toSymMonBicat.monoidal.tensorObj D.obj D.obj))
    (epsilonDagger : 𝟙 D.obj ⟶ comul ≫ D.mul)
    (nu : 𝟙 V.toSymMonBicat.monoidal.tensorUnit.unit ⟶ D.unit ≫ counit)
    (mu : counit ≫ D.unit ⟶ 𝟙 D.obj)
    (nuDagger : D.unit ≫ counit ⟶ 𝟙 V.toSymMonBicat.monoidal.tensorUnit.unit)
    (muDagger : 𝟙 D.obj ⟶ counit ≫ D.unit)
    (hD' : (withHandles (withUnitors D leftUnit rightUnit) comul counit eta epsilon etaDagger
      epsilonDagger nu mu nuDagger muDagger).IsAnomalyFree) :
    let D' := withHandles (withUnitors D leftUnit rightUnit) comul counit eta epsilon etaDagger
      epsilonDagger nu mu nuDagger muDagger
    ∃ (c : D.unit ≅ D.unit) (δ : D.comul ≅ comul) (γ : D.counit ≅ counit),
      ∀ {a b : FreeMonoidalCategory PUnit.{u' + 1}} {f g : BinarySentence RibbonGen₁.{u'} a b}
        (p : Paragraph RibbonGen₂.{u'} f g),
        dataValue D p ≫
            ((sentenceIso (handleIso (D := D) eta epsilon etaDagger epsilonDagger
                (nu ≫ c.inv ▷ counit) (counit ◁ c.hom ≫ mu) (c.hom ▷ counit ≫ nuDagger)
                (muDagger ≫ counit ◁ c.inv) δ γ) g).hom ≫
              (sentenceIso (cupIso D' D.leftUnit D.rightUnit c) g).hom) =
          ((sentenceIso (handleIso (D := D) eta epsilon etaDagger epsilonDagger
                (nu ≫ c.inv ▷ counit) (counit ◁ c.hom ≫ mu) (c.hom ▷ counit ≫ nuDagger)
                (muDagger ≫ counit ◁ c.inv) δ γ) f).hom ≫
              (sentenceIso (cupIso D' D.leftUnit D.rightUnit c) f).hom) ≫ dataValue D' p := by
  intro D'
  let A : FinSemisimpleLinCat.{w, v, u} k := D.obj
  let e : V.monoidal.tensorUnit.unit ⟶ A := D.unit
  obtain ⟨c₀, -, hl, hr⟩ := exists_unitScalarIso (V := V) (A := A) (e := e)
    (triangleLaw_of_isRibbon hD.1.1) (triangleLaw_of_isRibbon hD'.1.1)
    (fun f => hsimple f)
  let c : D.unit ≅ D.unit := c₀
  obtain ⟨δ, γ, h⟩ := exists_handleGauge_of_isAnomalyFree.{w, v, u, u'} (D := D) eta epsilon
    etaDagger epsilonDagger (nu ≫ c.inv ▷ counit) (counit ◁ c.hom ≫ mu)
    (c.hom ▷ counit ≫ nuDagger) (muDagger ≫ counit ◁ c.inv) hD
    (isAnomalyFree_cupMoved D' D.leftUnit D.rightUnit c hl hr hD')
  refine ⟨c, δ, γ, fun p => ?_⟩
  rw [← Category.assoc, h p, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (dataValue_comp_cupIso D' D.leftUnit D.rightUnit c hl hr p)

end Gauge

end ShortProofs.TuraevViroExtended
