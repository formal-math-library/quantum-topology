import Canon.ClassicalLanglands.ChernClass
import Canon.Lemmas.SatakeTheory.CohomologyNotions.LogSplitting

/-!
# The first Chern class does not depend on the model of the logarithmic extension

The class of a line bundle `L` is the product of the class of `0 → N → D_X → O_X → 0` and the class
of any extension of `N` by `O_X` that splits over the frames of `L` with change of splitting
`P ↦ P (log g)`: the splittings glue to a map from the logarithmic extension. The logarithmic
extension itself splits so, with value zero at the frame.

## Main results

* `ClassicalLanglands.chernClass_eq_of_isLogSplitting`: the class by any such extension.
* `ClassicalLanglands.isLogSplitting_logSequence`: the logarithmic extension.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
  DerivedGeometry LanglandsStatement

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [CharZero k]
  {L : X.left.Modules} {E : SheafOfModules.{u} (differentialOperatorSheaf X)}

attribute [local instance] sectionsAlgebra sectionOperatorsRing

namespace IsLogSplitting

/-- The image in the extension of a section of the logarithmic extension, on the support of a
frame. -/
def value (i : structureModule X ⟶ E) (s : ∀ c : Frame L ⊤,
      (augmentationIdeal X).val.obj (op c.support.1) ⟶ E.val.obj (op c.support.1))
    {U : X.left.Opens} (z : logExtensionSections X L U) (c : Frame L U) :
    E.val.obj (op c.support.1) :=
  (show E.val.obj (op c.support.1) from s (c.widen le_top) (restrictSection (augmentationIdeal X)
    c.le (⟨z.1.2, z.2.1⟩ : augmentationSections X U))) + i.val.app (op c.support.1) (z.1.1 c).fn

variable {i : structureModule X ⟶ E} {p : E ⟶ augmentationIdeal X}
  {s : ∀ c : Frame L ⊤, (augmentationIdeal X).val.obj (op c.support.1) ⟶
      E.val.obj (op c.support.1)} (hs : IsLogSplitting i p s)

include hs in
theorem restrictSection_value {U : X.left.Opens} (z : logExtensionSections X L U) (c d : Frame L U)
    (h : d.support.1 ≤ c.support.1) :
    restrictSection E h (value i s z c) = value i s z d := by
  obtain ⟨g, hg⟩ := IsFrame.exists_unit (c.isFrame.map h) d.isFrame
  let P : augmentationSections X U := ⟨z.1.2, z.2.1⟩
  let Pc : augmentationSections X c.support.1 := restrictSection (augmentationIdeal X) c.le P
  let l : Γ(X.left, d.support.1) := logDerivative g (operatorAt P.1 d.support d.le)
  let σ : E.val.obj (op d.support.1) :=
    s (d.widen le_top) (restrictSection (augmentationIdeal X) d.le P)
  have h₁ : restrictSection E h (s (c.widen le_top) Pc) = σ + i.val.app (op d.support.1) l :=
    hs.restrict_apply (c.widen le_top) (d.widen le_top) h g hg Pc
  have h₂ : (z.1.1 d).fn = restrictSections X h (z.1.1 c).fn + l :=
    logExtensionSections_transition z.2 c d h g hg
  have h₃ : restrictSection E h (i.val.app (op c.support.1) (z.1.1 c).fn) =
      i.val.app (op d.support.1) (restrictSections X h (z.1.1 c).fn) :=
    restrictSection_app i h (z.1.1 c).fn
  refine ((restrictSection E h).map_add _ _).trans ((congrArg₂ (· + ·) h₁ h₃).trans ?_)
  refine Eq.trans ?_ (congrArg (fun a : Γ(X.left, d.support.1) =>
    σ + i.val.app (op d.support.1) a) h₂).symm
  refine Eq.trans ?_ (congrArg (σ + ·) ((i.val.app (op d.support.1)).hom.map_add
    (restrictSections X h (z.1.1 c).fn) l).symm)
  exact (add_assoc _ _ _).trans (congrArg (σ + ·) (add_comm _ _))

include hs in
/-- The images glue. -/
theorem existsUnique_value (hL : HasFrames L) {U : X.left.Opens} (z : logExtensionSections X L U) :
    ∃! t : E.val.obj (op U), ∀ c : Frame L U, restrictSection E c.le t = value i s z c := by
  refine existsUnique_restrictSection_eq E (fun c : Frame L U => c.le)
    (fun x hx => hL.exists_frame hx) (value i s z) fun c d x hx => ?_
  obtain ⟨W, hW, hxW, hle⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens hx
  have hc : W ≤ c.support.1 := hle.trans inf_le_left
  have hd : W ≤ d.support.1 := hle.trans inf_le_right
  let e : Frame L U := c.restrict ⟨W, hW⟩ hc (hc.trans c.le)
  exact ⟨W, hc, hd, hxW, (hs.restrictSection_value z c e hc).trans
    (hs.restrictSection_value z d e hd).symm⟩

theorem value_add {U : X.left.Opens} (z z' : logExtensionSections X L U) (c : Frame L U) :
    value i s (z + z') c = value i s z c + value i s z' c := by
  let P : logExtensionSections X L U → (augmentationIdeal X).val.obj (op c.support.1) := fun z =>
    restrictSection (augmentationIdeal X) c.le (⟨z.1.2, z.2.1⟩ : augmentationSections X U)
  let σ : (augmentationIdeal X).val.obj (op c.support.1) ⟶ E.val.obj (op c.support.1) :=
    s (c.widen le_top)
  have h₁ : σ (P (z + z')) = σ (P z) + σ (P z') := σ.hom.map_add (P z) (P z')
  have h₂ := (i.val.app (op c.support.1)).hom.map_add (z.1.1 c).fn (z'.1.1 c).fn
  exact (congrArg₂ (fun a b : E.val.obj (op c.support.1) => a + b) h₁ h₂).trans
    (add_add_add_comm _ _ _ _)

set_option synthInstance.maxHeartbeats 400000 in
theorem value_smul {U : X.left.Opens} (Q : differentialOperatorsOn X U)
    (z : logExtensionSections X L U) (c : Frame L U) :
    value i s (Q • z) c = (show (differentialOperatorSheaf X).obj.obj (op c.support.1) from
      restrictOperators X c.le Q) • value i s z c := by
  let P : logExtensionSections X L U → (augmentationIdeal X).val.obj (op c.support.1) := fun z =>
    restrictSection (augmentationIdeal X) c.le (⟨z.1.2, z.2.1⟩ : augmentationSections X U)
  let q : (differentialOperatorSheaf X).obj.obj (op c.support.1) := restrictOperators X c.le Q
  let σ : (augmentationIdeal X).val.obj (op c.support.1) ⟶ E.val.obj (op c.support.1) :=
    s (c.widen le_top)
  have h₁ : σ (P (Q • z)) = q • σ (P z) := σ.hom.map_smul q (P z)
  have h₂ := (i.val.app (op c.support.1)).hom.map_smul q (z.1.1 c).fn
  exact (congrArg₂ (fun a b : E.val.obj (op c.support.1) => a + b) h₁ h₂).trans
    (smul_add q _ _).symm

variable (hL : HasFrames L)

/-- The glued image of a section of the logarithmic extension. -/
def glued {U : X.left.Opens} (z : logExtensionSections X L U) : E.val.obj (op U) :=
  (hs.existsUnique_value hL z).choose

theorem restrictSection_glued {U : X.left.Opens} (z : logExtensionSections X L U) (c : Frame L U) :
    restrictSection E c.le (hs.glued hL z) = value i s z c :=
  (hs.existsUnique_value hL z).choose_spec.1 c

theorem eq_glued {U : X.left.Opens} {z : logExtensionSections X L U} {t : E.val.obj (op U)}
    (ht : ∀ c : Frame L U, restrictSection E c.le t = value i s z c) : t = hs.glued hL z :=
  (hs.existsUnique_value hL z).choose_spec.2 t ht

theorem glued_add {U : X.left.Opens} (z z' : logExtensionSections X L U) :
    hs.glued hL (z + z') = hs.glued hL z + hs.glued hL z' :=
  (hs.eq_glued hL fun c => ((restrictSection E c.le).map_add _ _).trans
    ((congrArg₂ (· + ·) (hs.restrictSection_glued hL z c)
      (hs.restrictSection_glued hL z' c)).trans (value_add z z' c).symm)).symm

set_option synthInstance.maxHeartbeats 400000 in
theorem glued_smul {U : X.left.Opens} (Q : differentialOperatorsOn X U)
    (z : logExtensionSections X L U) :
    hs.glued hL (Q • z) = (show (differentialOperatorSheaf X).obj.obj (op U) from Q) •
      hs.glued hL z :=
  (hs.eq_glued hL fun c => (PresheafOfModules.map_smul E.val (homOfLE c.le).op _ _).trans
    ((congrArg (fun t : E.val.obj (op c.support.1) => (show (differentialOperatorSheaf
      X).obj.obj (op c.support.1) from restrictOperators X c.le Q) • t)
        (hs.restrictSection_glued hL z c)).trans (value_smul Q z c).symm)).symm

theorem restrictSection_glued_eq {U V : X.left.Opens} (h : V ≤ U)
    (z : logExtensionSections X L U) :
    restrictSection E h (hs.glued hL z) = hs.glued hL (restrictLogExtension X L h z) :=
  hs.eq_glued hL fun c => (restrictSection_restrictSection E c.le h _).trans
    (hs.restrictSection_glued hL z (c.widen h))

/-- The map from the logarithmic extension. -/
def ofLogExtension : logExtension X L ⟶ E :=
  ⟨{ app := fun U => ModuleCat.ofHom
      (X := (logExtensionPresheaf X L).obj U) (Y := E.val.obj U)
      { toFun := fun z => hs.glued hL z
        map_add' := hs.glued_add hL
        map_smul' := hs.glued_smul hL }
     naturality := fun {_ _} f => ModuleCat.hom_ext (LinearMap.ext fun z =>
      (hs.restrictSection_glued_eq hL f.unop.le z).symm) }⟩

theorem ofLogExtension_comp (w : i ≫ p = 0) :
    hs.ofLogExtension hL ≫ p = logExtensionToAugmentation X L := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun z => ?_))
  let P : augmentationSections X U.unop := ⟨z.1.2, z.2.1⟩
  refine TopCat.Presheaf.IsSheaf.section_ext (augmentationIdeal X).isSheaf fun x hx => ?_
  obtain ⟨c, hc⟩ := hL.exists_frame hx
  refine ⟨c.support.1, c.le, hc, ?_⟩
  have h₁ : p.val.app (op c.support.1) (value i s z c) =
      restrictSection (augmentationIdeal X) c.le P := by
    refine ((p.val.app (op c.support.1)).hom.map_add _ _).trans ((congrArg₂
      (fun a b : (augmentationIdeal X).val.obj (op c.support.1) => a + b)
      (hs.app_apply (c.widen le_top) _) ?_).trans (add_zero _))
    exact congrArg (fun j : structureModule X ⟶ augmentationIdeal X =>
      j.val.app (op c.support.1) (z.1.1 c).fn) w
  exact (restrictSection_app p c.le (hs.glued hL z)).trans
    ((congrArg _ (hs.restrictSection_glued hL z c)).trans h₁)

theorem functionsToLogExtension_comp :
    functionsToLogExtension X L ≫ hs.ofLogExtension hL = i := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun a => ?_))
  refine (hs.eq_glued hL (z := functionSection X L U.unop a) fun c => ?_).symm
  refine (restrictSection_app i c.le a).trans ((zero_add _).symm.trans (congrArg (· + _) ?_))
  exact ((s (c.widen le_top)).hom.map_zero).symm

end IsLogSplitting

attribute [local instance] SheafOfModules.hasExt

/-- **The Chern class does not depend on the model of the logarithmic extension**: it is the product
of the class of `0 → N → D_X → O_X → 0` and that of every extension of `N` by `O_X` that splits over
the frames of `L` with change of splitting `P ↦ P (log g)`. -/
theorem chernClass_eq_of_isLogSplitting (hL : HasFrames L) {i : structureModule X ⟶ E}
    {p : E ⟶ augmentationIdeal X} {w : i ≫ p = 0} (hS : (ShortComplex.mk i p w).ShortExact)
    {s : ∀ c : Frame L ⊤, (augmentationIdeal X).val.obj (op c.support.1) ⟶
      E.val.obj (op c.support.1)} (hs : IsLogSplitting i p s) :
    chernClass X L hL = (augmentationSequence_shortExact X).extClass.comp hS.extClass rfl := by
  let F : logSequence X L ⟶ ShortComplex.mk i p w :=
    { τ₁ := 𝟙 (structureModule X)
      τ₂ := hs.ofLogExtension hL
      τ₃ := 𝟙 (augmentationIdeal X)
      comm₁₂ := (Category.id_comp _).trans (hs.functionsToLogExtension_comp hL).symm
      comm₂₃ := (hs.ofLogExtension_comp hL w).trans (Category.comp_id _).symm }
  have h := ShortComplex.ShortExact.extClass_naturality (logSequence_shortExact X L hL) hS F
  have h' : (logSequence_shortExact X L hL).extClass = hS.extClass :=
    ((Abelian.Ext.comp_mk₀_id _).symm.trans h).trans (Abelian.Ext.mk₀_id_comp _)
  exact congrArg (fun e => (augmentationSequence_shortExact X).extClass.comp e rfl) h'

variable (X L) in
/-- The logarithmic extension splits over the frames, with value zero at the frame. -/
theorem isLogSplitting_logSequence :
    IsLogSplitting (functionsToLogExtension X L) (logExtensionToAugmentation X L)
      (frameSection (L := L)) :=
  isLogSplitting_frameSection (fun _ _ => rfl) fun _ _ => rfl

end ClassicalLanglands

end
