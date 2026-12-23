import Canon.Lemmas.MainEquivalence.Families.Proofs.RestrictedTuples

/-!
# Universal readings on a part

Objects over tuples are read at the objects over operations with their images.  A square of a part
of these over an operation and a part of those over its output restricts the readings, and an arrow
over the operation may have a universal reading there.  Comparisons of the ends of two such arrows
are isomorphisms on the part if those of their sources are.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ImagedReadings.ReadsUniversallyOn`: universal readings on a part.
* `SatakeTheory.MainEquivalence.Comparison.isIso_restrict_of_readsUniversallyOn`: comparisons of the
  ends of arrows with universal readings.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry
open CategoryTheory.Functor (BaseChange)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.SegalFibration (mapHo)
open InfinityCat.Operators (ofSymMon)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {ρ : Operation π} {S T : ClassicalPrestack k}
  {j : S.toBasedCategory ⥤ᵇ (imagedPrestack q hlift hfac ρ).toBasedCategory}
  {t : T.toBasedCategory ⥤ᵇ
    (imagedPrestack q hlift hfac (Operation.identity ρ.tgt ρ.root)).toBasedCategory}
  {r : S.toBasedCategory ⥤ᵇ T.toBasedCategory}
  (w : j.comp (imagedAlong (toOutput ρ.hom ρ.root)) = r.comp t)

namespace ImagedReadings

variable {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ O} (R : ImagedReadings hlift hfac P)

include w in
/-- The reading at the output of an operation, on a part. -/
theorem restrict_read_output {z : 𝒴} (hz : P.obj z = ρ.tgt) :
    (restrictImaged j).obj ((R.read ρ).obj ⟨RootTuple.output ρ, z, hz⟩) =
      (mapHo (pullValues (deRhamMap r))).obj ((restrictImaged t).obj
        ((R.read (Operation.identity ρ.tgt ρ.root)).obj ⟨RootTuple.output _, z, hz⟩)) :=
  (congrArg (restrictImaged j).obj (R.read_output ρ hz)).trans
    (Functor.congr_obj (pullImaged_restrictImaged w) _)

/-- The restricted reading of an arrow lies over the map of positions. -/
theorem isHomLift_restrict_read {x z : 𝒴} {φ : x ⟶ z} (hx : P.obj x = ρ.src) (hz : P.obj z = ρ.tgt)
    (h : P.IsHomLift ρ.hom φ) :
    (valuePositions S.deRham).IsHomLift ((RootTuple.part ρ).map (RootTuple.operation ρ))
      ((restrictImaged j).map ((R.read ρ).map (⟨RootTuple.operation ρ, φ, h⟩ :
        (⟨_, x, hx⟩ : BaseChange _ P) ⟶ ⟨_, z, hz⟩)) ≫ eqToHom (R.restrict_read_output w hz)) := by
  have h₁ : (R.read ρ ⋙ restrictImaged j) ⋙ valuePositions S.deRham =
      BaseChange.toBase _ _ ⋙ RootTuple.part ρ :=
    (congrArg (R.read ρ ⋙ ·) (ofSymMon
      (isSymmetricMonoidalFunctor_pullValues (deRhamMap j))).over_eq).trans (R.read_index ρ)
  have h₂ := isHomLift_of_comp_eq h₁ (⟨RootTuple.operation ρ, φ, h⟩ :
    (⟨_, x, hx⟩ : BaseChange _ P) ⟶ ⟨_, z, hz⟩)
  exact @IsHomLift.eqToHom_comp_lift _ _ _ _ _ _ _ _ _ _ _ h₂ _ _

/-- **An arrow over an operation has a universal reading on a part** of the objects with their
images: it is universal for inverse images from a part of those over the output. -/
def ReadsUniversallyOn {x z : 𝒴} (φ : x ⟶ z) : Prop :=
  ∀ (hx : P.obj x = ρ.src) (hz : P.obj z = ρ.tgt) (h : P.IsHomLift ρ.hom φ),
    LanglandsSpectral.IsUniversalOver (valuePositions S.deRham) (valuePositions T.deRham)
      (mapHo (pullValues (deRhamMap r))) ((RootTuple.part ρ).map (RootTuple.operation ρ)) (𝟙 _)
      ((restrictImaged j).map ((R.read ρ).map (⟨RootTuple.operation ρ, φ, h⟩ :
        (⟨_, x, hx⟩ : BaseChange _ P) ⟶ ⟨_, z, hz⟩)) ≫ eqToHom (R.restrict_read_output w hz))

end ImagedReadings

variable {𝒴₁ 𝒴₂ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] {P₁ : 𝒴₁ ⥤ O} {P₂ : 𝒴₂ ⥤ O}
  {R₁ : ImagedReadings hlift hfac P₁} {R₂ : ImagedReadings hlift hfac P₂}
  {Z : ObjectProperty (Operation π)} {x₁ z₁ : 𝒴₁} {x₂ z₂ : 𝒴₂}

include w in
/-- Comparisons at the output of an operation, on a part. -/
theorem Comparison.restrict_app_output (d : Comparison R₁ R₂ Z z₁ z₂) (hρ : Z ρ)
    (hσ : Z (Operation.identity ρ.tgt ρ.root)) (hz : P₁.obj z₁ = ρ.tgt) (hz' : P₂.obj z₂ = ρ.tgt) :
    (restrictImaged j).map (d.app hρ (RootTuple.output ρ) hz hz') ≫
        eqToHom (R₂.restrict_read_output w hz') =
      eqToHom (R₁.restrict_read_output w hz) ≫ (mapHo (pullValues (deRhamMap r))).map
        ((restrictImaged t).map (d.app hσ (RootTuple.output _) hz hz')) := by
  have k₁ {Y : RootTuple ρ} (hY : Y = RootTuple.output ρ) (h₃ h₄) :
      HEq (d.app hρ (RootTuple.output ρ) hz hz') (d.app hρ Y h₃ h₄) := by
    subst hY
    rfl
  have k₂ {C D : Type _} [Category C] [Category D] (F : C ⥤ D) {A B A' B' : C} (hA : A = A')
      (hB : B = B') {x : A ⟶ B} {y : A' ⟶ B'} (h : HEq x y) : HEq (F.map x) (F.map y) := by
    subst hA hB h
    rfl
  have k₃ {D : Type _} [Category D] {A B A' B' : D} {x : A ⟶ B} {y : A' ⟶ B'} (h : HEq x y)
      (hA : A = A') (hB : B = B') : x ≫ eqToHom hB = eqToHom hA ≫ y := by
    subst hA hB h
    simp
  exact k₃ ((k₂ _ (R₁.read_output ρ hz) (R₂.read_output ρ hz')
    ((k₁ (RootTuple.along_output ρ) hz hz').trans
      (d.along hρ hσ (toOutput ρ.hom ρ.root) (RootTuple.output _) hz hz'))).trans
        (Functor.hcongr_hom (pullImaged_restrictImaged w) _)) _ _

/-- **Comparisons of the ends of arrows with universal readings** on a part are isomorphisms there
if those of their sources are. -/
theorem Comparison.isIso_restrict_of_readsUniversallyOn {c : Comparison R₁ R₂ Z x₁ x₂}
    {d : Comparison R₁ R₂ Z z₁ z₂} {φ₁ : x₁ ⟶ z₁} {φ₂ : x₂ ⟶ z₂} (h : c.Commutes d φ₁ φ₂)
    (h₁ : R₁.ReadsUniversallyOn w φ₁) (h₂ : R₂.ReadsUniversallyOn w φ₂) (hρ : Z ρ)
    (hσ : Z (Operation.identity ρ.tgt ρ.root)) (hφ : P₁.IsHomLift ρ.hom φ₁)
    (hc : ∀ hx hx', IsIso ((restrictImaged j).map (c.app hρ (RootTuple.inputs ρ) hx hx')))
    (hz hz') : IsIso ((restrictImaged t).map (d.app hσ (RootTuple.output _) hz hz')) := by
  have hx₁ : P₁.obj x₁ = ρ.src := IsHomLift.domain_eq P₁ ρ.hom φ₁
  have hx₂ : P₂.obj x₂ = ρ.src := c.obj_eq.symm.trans hx₁
  have hφ₂ : P₂.IsHomLift ρ.hom φ₂ := by
    refine IsHomLift.of_fac' P₂ ρ.hom φ₂ hx₂ hz' ?_
    have h₃ := h.map_eq
    rw [IsHomLift.fac' P₁ ρ.hom φ₁] at h₃
    rw [← cancel_epi (eqToHom c.obj_eq), ← cancel_mono (eqToHom d.obj_eq.symm), Category.assoc,
      ← h₃]
    simp
  refine (h₁ hx₁ hz hφ).isIso (h₂ hx₂ hz' hφ₂) (R₁.isHomLift_restrict_read w hx₁ hz hφ)
    (R₂.isHomLift_restrict_read w hx₂ hz' hφ₂)
    (isHomLift_restrictImaged (c.isHomLift hρ (RootTuple.inputs ρ) hx₁ hx₂)) (hc hx₁ hx₂)
    (isHomLift_restrictImaged (d.isHomLift hσ (RootTuple.output _) hz hz')) ?_
  have h₃ := congrArg (restrictImaged j).map
    (h.map_comp_app hρ (RootTuple.operation ρ) hx₁ hx₂ hz hz' hφ hφ₂)
  rw [Functor.map_comp, Functor.map_comp] at h₃
  exact (Category.assoc _ _ _).trans ((_ ≫= (d.restrict_app_output w hρ hσ hz hz').symm).trans
    ((Category.assoc _ _ _).symm.trans ((h₃ =≫ _).trans (Category.assoc _ _ _))))

end SatakeTheory.MainEquivalence

end
