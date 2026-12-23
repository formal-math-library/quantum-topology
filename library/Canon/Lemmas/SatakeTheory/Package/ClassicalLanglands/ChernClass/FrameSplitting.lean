import Canon.ClassicalLanglands.ChernClass
import Canon.Lemmas.LanglandsStatement.Semipurity.OpenDirectImage

/-!
# The splitting of the logarithmic extension over an open with a frame

A frame `e` of `L` on any open `U` splits `0 → O_X → E_L → N → 0` over `U`: an operator `P` goes
to the section with value `P (log g)` at a frame `g e`. Two frames `e`, `e' = g e` give two
splittings, which differ by `P ↦ P (log g)` over the intersection.

## Main definitions

* `ClassicalLanglands.frameSplitting`: the lift to `E_L` of the operators supported in `U`.
* `ClassicalLanglands.frameTransition`: the difference of two splittings, with values in `O_X`.

## Main results

* `ClassicalLanglands.frameTransition_app`: it is `P ↦ P (log g)`.
-/

universe u

noncomputable section

namespace SatakePackage.LanglandsStatement

open _root_.LanglandsStatement

open SatakePackage

open CategoryTheory Opposite TopologicalSpace

section LocalHom

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- Linear maps of the sections over the opens inside `U` that commute with restriction. -/
structure LocalHom (A B : SheafOfModules.{u} R) (U : Opens X) where
  /-- The map over an open inside `U`. -/
  app {W : Opens X} (hW : W ≤ U) (s : A.val.obj (op W)) : B.val.obj (op W)
  app_add {W : Opens X} (hW : W ≤ U) (s t : A.val.obj (op W)) :
    app hW (s + t) = app hW s + app hW t
  app_smul {W : Opens X} (hW : W ≤ U) (r : R.obj.obj (op W)) (s : A.val.obj (op W)) :
    app hW (r • s) = r • app hW s
  restrict_app {V W : Opens X} (hW : W ≤ U) (h : V ≤ W) (s : A.val.obj (op W)) :
    restrictSection B h (app hW s) = app (h.trans hW) (restrictSection A h s)

variable {A B : SheafOfModules.{u} R} {U : Opens X} (φ : LocalHom A B U)

/-- Maps over the opens inside `U`, as a map to the direct image from `U`. -/
def LocalHom.toDirectImage : A ⟶ (openDirectImage U).obj B :=
  ⟨PresheafOfModules.homMk
    { app := fun W => AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (fun P => φ.app (inf_le_left : U ⊓ W.unop ≤ U)
          (restrictSection A inf_le_right P)) fun P Q =>
            (congrArg (φ.app _) (map_add _ P Q)).trans (φ.app_add _ _ _))
      naturality := fun W W' g => by
        ext s
        refine Eq.trans (congrArg (φ.app _) ?_)
          (φ.restrict_app inf_le_left (inf_le_inf_left U g.unop.le) _).symm
        exact (restrictSection_restrictSection A _ _ s).trans
          (restrictSection_restrictSection A _ _ s).symm }
    fun _ r P => (congrArg (φ.app inf_le_left)
      (PresheafOfModules.map_smul A.val (homOfLE inf_le_right).op r P)).trans
      (φ.app_smul _ _ _)⟩

/-- Maps over the opens inside `U` extend to the sections supported in `U`. -/
def LocalHom.extend : sectionsSupportedIn A U ⟶ B :=
  ofDirectImage φ.toDirectImage

/-- Inside `U` the extension is the given map. -/
theorem LocalHom.extend_app {W : Opens X} (hW : W ≤ U)
    (s : (sectionsSupportedIn A U).val.obj (op W)) :
    φ.extend.val.app (op W) s = φ.app hW s.1 :=
  (eq_gluedImage φ.toDirectImage s
    ⟨φ.restrict_app hW inf_le_right s.1, fun _ hx hxU => absurd (hW hx) hxU⟩).symm

/-- Sections of a map inside `U` extend to sections of it. -/
theorem LocalHom.extend_comp (p : B ⟶ A)
    (hp : ∀ {W : Opens X} (hW : W ≤ U) (s : A.val.obj (op W)), p.val.app (op W) (φ.app hW s) = s) :
    φ.extend ≫ p = sectionsSupportedInι A U := by
  refine (supportedHomEquiv _ _).injective
    (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ?_))
  obtain ⟨W⟩ := W
  ext P
  exact (congrArg (p.val.app (op (U ⊓ W))) (φ.extend_app inf_le_left (toSupported U _ P))).trans
    (hp _ _)

end LocalHom

section Lift

/-- Two splittings of a map agree after it. -/
theorem sub_comp_eq_zero {C : Type*} [Category C] [Preadditive C] {A A' B D T : C} {g : B ⟶ D}
    {s : A ⟶ B} {s' : A' ⟶ B} {i : A ⟶ D} {i' : A' ⟶ D} (hs : s ≫ g = i) (hs' : s' ≫ g = i')
    {j : T ⟶ A} {j' : T ⟶ A'} (h : j ≫ i = j' ≫ i') : (j ≫ s - j' ≫ s') ≫ g = 0 := by
  rw [Preadditive.sub_comp, Category.assoc, Category.assoc, hs, hs', h, sub_self]

variable {C : Type*} [Category C] [Preadditive C] [Balanced C] {A B D : C} {f : A ⟶ B} {g : B ⟶ D}
  {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).ShortExact) {T : C} (t : T ⟶ B) (ht : t ≫ g = 0)

/-- A map killed by the second map of a short exact sequence lifts along the first. -/
def liftOfShortExact : T ⟶ A :=
  haveI := h.mono_f
  h.exact.lift t ht

theorem liftOfShortExact_comp : liftOfShortExact h t ht ≫ f = t :=
  haveI := h.mono_f
  h.exact.lift_f t ht

end Lift

end SatakePackage.LanglandsStatement

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry LanglandsStatement
  _root_.LanglandsStatement

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra sectionOperatorsRing

variable {L : X.left.Modules} {U : X.left.Opens} {e : Γ(L, U)} (he : IsFrame L e)

/-- The function that takes the frame `e` to another frame inside `U`. -/
def frameUnit {W : X.left.Opens} (hW : W ≤ U) (c : Frame L W) : Γ(X.left, c.support.1)ˣ :=
  (IsFrame.exists_unit (he.map (c.le.trans hW)) c.isFrame).choose

theorem frameUnit_spec {W : X.left.Opens} (hW : W ≤ U) (c : Frame L W) :
    c.vec = (frameUnit he hW c : Γ(X.left, c.support.1)) •
      L.presheaf.map (homOfLE (c.le.trans hW)).op e :=
  (IsFrame.exists_unit (he.map (c.le.trans hW)) c.isFrame).choose_spec

theorem eq_frameUnit {W : X.left.Opens} (hW : W ≤ U) (c : Frame L W)
    (g : Γ(X.left, c.support.1)ˣ)
    (hg : c.vec = (g : Γ(X.left, c.support.1)) • L.presheaf.map (homOfLE (c.le.trans hW)).op e) :
    g = frameUnit he hW c :=
  Units.ext ((he c.support.1 (c.le.trans hW)).1 (hg.symm.trans (frameUnit_spec he hW c)))

variable [CharZero k]

/-- The values at the frames of the section with a given operator that is `0` at `e` change as
those of the extension. -/
theorem frameValues_mem {W : X.left.Opens} (hW : W ≤ U) (P : augmentationSections X W) :
    ((fun c => logDerivative (frameUnit he hW c) (operatorAt P.1 c.support c.le), P.1) :
      (∀ c : Frame L W, FrameValue c) × differentialOperatorsOn X W) ∈
        logExtensionSections X L W :=
  ⟨P.2, fun c d h g hg => by
    show logDerivative (frameUnit he hW d) _ =
      restrictSections X h (logDerivative (frameUnit he hW c) _) + _
    have e₁ : frameUnit he hW d =
        g * Units.map (restrictSections X h : Γ(X.left, c.support.1) →* _)
          (frameUnit he hW c) := by
      refine (eq_frameUnit he hW d _ ?_).symm
      rw [hg, frameUnit_spec he hW c, Scheme.Modules.map_smul,
        map_map_sections (c.le.trans hW) h, Units.val_mul, mul_smul]
      rfl
    rw [e₁, logDerivative_mul, add_comm,
      map_logDerivative (restrictSections X h) (frameUnit he hW c)
        (operatorAt P.1 c.support c.le) (operatorAt P.1 d.support d.le)
        fun s => P.1.2.1 ⟨c.support.1, c.le⟩ ⟨d.support.1, d.le⟩ h s]⟩

/-- The section of the extension over an open inside `U` with a given operator that is `0` at
`e`. -/
def frameSection {W : X.left.Opens} (hW : W ≤ U) (P : augmentationSections X W) :
    logExtensionSections X L W :=
  ⟨_, frameValues_mem he hW P⟩

/-- The sections with a given operator that are `0` at `e`, over the opens inside `U`. -/
def frameLocalHom : LocalHom (augmentationIdeal X) (logExtension X L) U where
  app hW P := frameSection he hW P
  app_add hW P Q := Subtype.ext (Prod.ext (funext fun c =>
    map_add (logDerivative (frameUnit he hW c)) (operatorAt P.1 c.support c.le)
      (operatorAt Q.1 c.support c.le)) rfl)
  app_smul hW Q P := Subtype.ext (Prod.ext (funext fun c =>
    logDerivative_mul_of_apply_one_eq_zero (frameUnit he hW c) (operatorAt Q c.support c.le)
      (operatorAt P.1 c.support c.le) (P.2 ⟨c.support.1, c.le⟩)) rfl)
  restrict_app _ _ _ := rfl

/-- The lift at `e` of the operators supported in `U`. -/
def frameSplitting : sectionsSupportedIn (augmentationIdeal X) U ⟶ logExtension X L :=
  (frameLocalHom he).extend

/-- Inside `U` the splitting is the lift at `e`. -/
theorem frameSplitting_app {W : X.left.Opens} (hW : W ≤ U)
    (s : (sectionsSupportedIn (augmentationIdeal X) U).val.obj (op W)) :
    (frameSplitting he).val.app (op W) s = frameSection he hW s.1 :=
  (frameLocalHom he).extend_app hW s

/-- It splits the extension. -/
theorem frameSplitting_comp :
    frameSplitting he ≫ logExtensionToAugmentation X L =
      sectionsSupportedInι (augmentationIdeal X) U :=
  (frameLocalHom he).extend_comp _ fun _ _ => rfl

variable (hL : HasFrames L) {V : X.left.Opens} {e' : Γ(L, V)} (he' : IsFrame L e')

/-- The difference of the two splittings over the intersection has values in `O_X`. -/
def frameTransition : sectionsSupportedIn (augmentationIdeal X) (U ⊓ V) ⟶ structureModule X :=
  liftOfShortExact (logSequence_shortExact X L hL)
    (sectionsSupportedInOfLE _ inf_le_left ≫ frameSplitting he -
      sectionsSupportedInOfLE _ inf_le_right ≫ frameSplitting he')
    (sub_comp_eq_zero (frameSplitting_comp he) (frameSplitting_comp he') rfl)

theorem frameTransition_comp :
    frameTransition he hL he' ≫ functionsToLogExtension X L =
      sectionsSupportedInOfLE _ inf_le_left ≫ frameSplitting he -
        sectionsSupportedInOfLE _ inf_le_right ≫ frameSplitting he' :=
  liftOfShortExact_comp _ _ _

/-- If `e' = g e` on an affine open `W`, the transition takes `P` to `P (log g)` there. -/
theorem frameTransition_app (W : X.left.affineOpens) (hW : W.1 ≤ U ⊓ V) (g : Γ(X.left, W.1)ˣ)
    (hg : L.presheaf.map (homOfLE (hW.trans inf_le_right)).op e' =
      (g : Γ(X.left, W.1)) • L.presheaf.map (homOfLE (hW.trans inf_le_left)).op e)
    (s : (sectionsSupportedIn (augmentationIdeal X) (U ⊓ V)).val.obj (op W.1)) :
    (frameTransition he hL he').val.app (op W.1) s =
      logDerivative g (operatorAt s.1.1 W le_rfl) := by
  let c : Frame L W.1 := Frame.mk W le_rfl
    (L.presheaf.map (homOfLE (hW.trans inf_le_left)).op e) (he.map _)
  have h := congrArg (fun φ : sectionsSupportedIn (augmentationIdeal X) (U ⊓ V) ⟶ logExtension X L
    => φ.val.app (op W.1) s) (frameTransition_comp he hL he')
  have hU := frameSplitting_app he (hW.trans inf_le_left)
    ((sectionsSupportedInOfLE (augmentationIdeal X) inf_le_left).val.app (op W.1) s)
  have hV := frameSplitting_app he' (hW.trans inf_le_right)
    ((sectionsSupportedInOfLE (augmentationIdeal X) inf_le_right).val.app (op W.1) s)
  have hc := congrArg (fun p : logExtensionSections X L W.1 => (p.1.1 c).fn)
    (h.trans (congrArg₂ (· - ·) hU hV))
  have h₁ : frameUnit he (hW.trans inf_le_left) c = 1 :=
    (eq_frameUnit he _ c 1 (one_smul _ _).symm).symm
  have h₂ : frameUnit he' (hW.trans inf_le_right) c = g⁻¹ := by
    refine (eq_frameUnit he' _ c _ ?_).symm
    show L.presheaf.map (homOfLE (hW.trans inf_le_left)).op e = _
    exact ((congrArg ((↑g⁻¹ : Γ(X.left, W.1)) • ·) hg).trans ((mul_smul _ _ _).symm.trans
      ((congrArg (· • _) (Units.inv_mul g)).trans (one_smul _ _)))).symm
  have hz : logDerivative g⁻¹ (operatorAt s.1.1 W le_rfl) +
      logDerivative g (operatorAt s.1.1 W le_rfl) = 0 := by
    rw [← logDerivative_mul, inv_mul_cancel, logDerivative_one_eq_zero]
  let a : Γ(X.left, W.1) := (frameTransition he hL he').val.app (op W.1) s
  have hc' : restrictSections X (le_refl W.1) a = _ := hc
  refine ((restrictSections_self X _ a).symm.trans hc').trans ?_
  show logDerivative (frameUnit he (hW.trans inf_le_left) c) (operatorAt s.1.1 W le_rfl) -
    logDerivative (frameUnit he' (hW.trans inf_le_right) c) (operatorAt s.1.1 W le_rfl) = _
  rw [h₁, h₂]
  exact ((congrArg (· - _) (logDerivative_one_eq_zero (A := Γ(X.left, W.1)) _)).trans
    (zero_sub _)).trans (neg_eq_of_add_eq_zero_right hz)

end SatakePackage.ClassicalLanglands

end
