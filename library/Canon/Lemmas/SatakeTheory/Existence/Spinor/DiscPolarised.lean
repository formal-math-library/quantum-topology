import Canon.Lemmas.SatakeTheory.Existence.Spinor.DiscForm
import Canon.Lemmas.SatakeTheory.Existence.Spinor.DiscLattice
import Canon.Lemmas.SatakeTheory.Existence.Spinor.HalfFormResidue
import Canon.Lemmas.SatakeTheory.Existence.Spinor.SeriesVector

/-!
# Adjoint sections on the disc of one point as a polarised lattice

On the punctured disc of one point half the residue of the invariant form of adjoint sections is a
quadratic form over the parameters.  The sections of a bundle on the disc with a frame are a
Lagrangian lattice, and with another lattice of the same index they satisfy the hypotheses under
which spinors have relative determinants.

## Main definitions

* `SatakeTheory.residueForm`: the quadratic form.

## Main results

* `SatakeTheory.polar_residueForm`
* `SatakeTheory.isPolarised_residueForm`
-/

noncomputable section

universe u w

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral QuadraticMap
open AlgebraicGeometry.SchemeTorsor
open LanglandsTheory.PointsDescend (toPunctureAll)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open scoped MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory

/-- A section of a torsor gives a coordinate: the point that moves the section to a given one. -/
theorem exists_map_of_section {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y : Over B}
    (P : SchemeTorsor G Y) {s : Y ⟶ P.tot} (hs : s ≫ P.proj = 𝟙 Y) :
    ∃ γ : P.tot ⟶ G, P.act ≫ γ = fst P.tot G ≫ γ * snd P.tot G := by
  let d := P.isPullback.lift (𝟙 P.tot) (P.proj ≫ s)
    (by rw [Category.id_comp, Category.assoc, hs, Category.comp_id])
  have h₁ : d ≫ P.act = 𝟙 P.tot := P.isPullback.lift_fst _ _ _
  have h₂ : d ≫ fst P.tot G = P.proj ≫ s := P.isPullback.lift_snd _ _ _
  have h₃ : d = lift (P.proj ≫ s) (d ≫ snd P.tot G) :=
    CartesianMonoidalCategory.hom_ext _ _ (h₂.trans (lift_fst _ _).symm) (lift_snd _ _).symm
  have h : P.act ≫ d = lift (fst P.tot G ≫ P.proj ≫ s)
      ((fst P.tot G ≫ d ≫ snd P.tot G) * snd P.tot G) := by
    refine P.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, h₁, Category.comp_id, SchemeTorsor.act, P.action.act_mul, ← comp_lift,
        ← h₃, Category.assoc, h₁, Category.comp_id, lift_fst_snd, Category.id_comp]
    · rw [Category.assoc, h₂, lift_fst, ← Category.assoc, P.act_proj, Category.assoc]
  refine ⟨d ≫ snd P.tot G, ?_⟩
  rw [← Category.assoc, h, lift_snd]

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {D : PuncturedDiscData X}

/-- The parameters act on the functions on the punctured disc. -/
local instance punctureAlgebra : Algebra D.algebra (functionsFunctor.obj (punctureAll D)) :=
  DiscSections.baseAlgebra (punctureAll D)

/-- The parameters act on the sections on the punctured disc. -/
local instance punctureModule
    {P' : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj (punctureAll D)))} :
    Module D.algebra (DiscSections (punctureAll D) P') :=
  DiscSections.moduleAlgebra (D := punctureAll D)

variable (𝒜 : HalfFormAtlas X) (i : 𝒜.Chart)
  (P' : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj (punctureAll D))))
  {d : ℕ} (b : Module.Basis (Fin d) k (adjointComodule k H)) {β : Matrix (Fin d) (Fin d) k}
  (hβ : (Matrix.of (FDComod.coeff (adjointComodule k H) b)).transpose * β.map (algebraMap k H) *
    Matrix.of (FDComod.coeff (adjointComodule k H) b) = β.map (algebraMap k H))

omit [IsSmoothProjectiveCurve X.hom] in
variable (D) in
/-- Two is invertible in the parameters. -/
theorem isUnit_two : IsUnit (2 : D.algebra) := by
  have h := (IsUnit.mk0 (2 : k) two_ne_zero).map (algebraMap k D.algebra)
  rwa [map_ofNat] at h

/-- The residue of the invariant form of two sections off the point. -/
def residuePairing : LinearMap.BilinForm D.algebra (DiscSections (punctureAll D) P') :=
  LinearMap.mk₂ D.algebra (fun s t => residue 𝒜 i D (discForm P' b hβ s t))
    (fun s s' t => by rw [map_add, LinearMap.add_apply, map_add])
    (fun c s t => by
      change residue 𝒜 i D (discForm P' b hβ ((punctureAll D).baseHom c • s) t) = _
      rw [map_smul, LinearMap.smul_apply]
      exact (residue 𝒜 i D).map_smul c _)
    (fun s t t' => by rw [map_add, map_add])
    (fun c s t => by
      change residue 𝒜 i D (discForm P' b hβ s ((punctureAll D).baseHom c • t)) = _
      rw [map_smul]
      exact (residue 𝒜 i D).map_smul c _)

/-- The quadratic form of a chart on the sections off the point: half the residue of the invariant
form. -/
def residueForm : QuadraticForm D.algebra (DiscSections (punctureAll D) P') :=
  (2⁻¹ : k) • LinearMap.BilinMap.toQuadraticMap (residuePairing 𝒜 i P' b hβ)

/-- Twice the form is the residue of the invariant form. -/
theorem two_mul_residueForm (s : DiscSections (punctureAll D) P') :
    2 * residueForm 𝒜 i P' b hβ s = residue 𝒜 i D (discForm P' b hβ s s) := by
  have h : (2 : D.algebra) = algebraMap k D.algebra 2 := (map_ofNat _ 2).symm
  rw [h, ← Algebra.smul_def, residueForm, smul_apply, smul_inv_smul₀ two_ne_zero]
  rfl

/-- Its polar form is the residue of the invariant form. -/
theorem polar_residueForm (hsymm : β.IsSymm) (s t : DiscSections (punctureAll D) P') :
    polar (residueForm 𝒜 i P' b hβ) s t = residue 𝒜 i D (discForm P' b hβ s t) := by
  refine (isUnit_two D).mul_left_cancel ?_
  rw [polar, mul_sub, mul_sub, two_mul_residueForm, two_mul_residueForm, two_mul_residueForm]
  simp only [map_add, LinearMap.add_apply, discForm_comm _ _ _ hsymm t s]
  ring

variable [IsAlgClosed k] {𝒜 i P'}
  {P : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj D))}

/-- Sections of a bundle with a frame are polarised with any lattice of the same index, and some of
them are orthogonal to given vectors and dual to another. -/
theorem isPolarised_and_exists_polar (hsymm : β.IsSymm) (hdet : IsUnit β.det) (hD : D.punctured = ∅)
    (hone : D.points.card = 1) (hi : 𝒜.mem i D)
    (e : MapOver (testHom (functionsFunctor.map (toPunctureAll D))) P' P)
    {s : testScheme (functionsFunctor.obj D) ⟶ P.tot} (hs : s ≫ P.proj = 𝟙 _)
    {j₀ : DiscSections D P →ₗ[D.algebra] DiscSections (punctureAll D) P'}
    (hj₀ : ∀ s, j₀ s = DiscSections.pullback (toPunctureAll D) e s)
    {N₁ : Type u} [AddCommGroup N₁] [Module (functionsFunctor.obj D) N₁] [Module D.algebra N₁]
    [IsScalarTower D.algebra (functionsFunctor.obj D) N₁]
    {j₁ : N₁ →ₗ[D.algebra] DiscSections (punctureAll D) P'} (hj₁ : Function.Injective j₁)
    {I : Ideal (functionsFunctor.obj D)} (hI : I = graphsFunctionsIdeal D)
    {Γ : Submodule (functionsFunctor.obj D) (DiscSections D P × N₁)}
    (hΓ : ∀ p, p ∈ Γ ↔ j₀ p.1 = j₁ p.2)
    (hst : ∃ e₀, ∀ e, e₀ ≤ e → IsStage D.algebra I Γ (powerStage I Γ e) (e * d) ∧
      (powerStage I Γ e).map (LinearMap.fst _ _ _) = I ^ e • ⊤)
    (hle : ∀ s : Stage D.algebra I Γ, ∃ e₁, ∀ e, e₁ ≤ e → powerStage I Γ e ≤ s.1.1) :
    IsPolarised (residueForm 𝒜 i P' b hβ) j₀ j₁ I Γ ∧
      ∀ (_ : Fin d) (F : Finset (DiscSections (punctureAll D) P')),
        ∃ x, (∀ v ∈ F, polar (residueForm 𝒜 i P' b hβ) (j₀ x) v = 0) ∧
          ∃ y, polar (residueForm 𝒜 i P' b hβ) (j₀ x) y = 1 := by
  subst hI
  have hT := 𝒜.span_coordinate hi hD hone
  obtain ⟨E, hE⟩ := DiscExpansion.exists_series_eq_X hD hone hT
  obtain ⟨w, hw⟩ := E.exists_inverse hE
  obtain ⟨u, hu, hu'⟩ := exists_residue_dual hi hD hone (toPunctureAll D) rfl hw
  obtain ⟨ρ, hρ⟩ := E.exists_retraction
  obtain ⟨γ, hγ⟩ := exists_map_of_section _ hs
  let f := (functionsFunctor.map (toPunctureAll D)).hom
  let := f.toRingHom.toAlgebra
  let : Module (functionsFunctor.obj D) (DiscSections (punctureAll D) P') :=
    Module.compHom _ f.toRingHom
  have hf (r : D.algebra) : f (D.baseHom r) = (punctureAll D).baseHom r :=
    PuncturedDiscData.functionsFunctor_baseHom (toPunctureAll D) r
  have : IsScalarTower D.algebra (functionsFunctor.obj D) (functionsFunctor.obj (punctureAll D)) :=
    .of_algebraMap_eq fun r => (hf r).symm
  have : IsScalarTower D.algebra (functionsFunctor.obj (punctureAll D))
      (DiscSections (punctureAll D) P') := DiscSections.instIsScalarTower (D := punctureAll D)
  have : IsScalarTower (functionsFunctor.obj D) (functionsFunctor.obj (punctureAll D))
      (DiscSections (punctureAll D) P') := ⟨fun r c s => mul_smul (f r) c s⟩
  have : IsScalarTower D.algebra (functionsFunctor.obj D) (DiscSections (punctureAll D) P') :=
    .of_algebraMap_smul fun r s => by
      change f (D.baseHom r) • s = _
      rw [hf]
      rfl
  let := (isUnit_two D).invertible
  have hγ' : P'.act ≫ e.hom ≫ γ =
      fst P'.tot (hopfGroup k H) ≫ (e.hom ≫ γ) * snd P'.tot (hopfGroup k H) := by
    rw [← Category.assoc, e.act_hom, Category.assoc, hγ, MonObj.comp_mul, lift_fst_assoc, lift_snd,
      Category.assoc]
  let b₀ := LanglandsTheory.DiscSections.frameBasis γ hγ b
  let b₁ := LanglandsTheory.DiscSections.frameBasis (e.hom ≫ γ) hγ' b
  have hj (c : functionsFunctor.obj D) (s : DiscSections D P) : j₀ (c • s) = c • j₀ s := by
    rw [hj₀, hj₀, map_smulₛₗ]
    rfl
  have hb₀ (i : Fin d) : j₀ (b₀ i) = b₁ i := by
    rw [hj₀, LanglandsTheory.DiscSections.frameBasis_apply,
      LanglandsTheory.DiscSections.frameBasis_apply]
    exact LanglandsTheory.DiscSections.pullback_frameSection γ hγ e hγ' rfl (b i)
  have hβ' : IsUnit (β.map (algebraMap k (functionsFunctor.obj D))).det := by
    have h := hdet.map (algebraMap k (functionsFunctor.obj D))
    rwa [RingHom.map_det] at h
  have hb₁ (i j : Fin d) : discForm P' b hβ (b₁ i) (b₁ j) =
      algebraMap _ _ (β.map (algebraMap k (functionsFunctor.obj D)) i j) := by
    rw [LanglandsTheory.DiscSections.frameBasis_apply, LanglandsTheory.DiscSections.frameBasis_apply,
      discForm_frameSection]
    exact ((functionsFunctor.map (toPunctureAll D)).hom.commutes (β i j)).symm
  have hB := discForm_comm P' b hβ hsymm
  refine ⟨isPolarised_of_basis (B := discForm P' b hβ) (T := 𝒜.coordinate i D) hw
    (E.exists_eq_baseHom_add hE) (E.exists_eq_pow_mul hE hw) (res := residue 𝒜 i D)
    (residue_map hi hD hone _ rfl) hu hu' hρ ⟨hB⟩
    (two_mul_residueForm 𝒜 i P' b hβ) b₁ hβ' hb₁ b₀ hj hb₀ hj₁ hT hΓ hst hle, fun l F => ?_⟩
  obtain ⟨m, hF, hy⟩ := exists_polar_eq_one_of_basis (B := discForm P' b hβ)
    (T := 𝒜.coordinate i D) hw
    (E.exists_eq_baseHom_add hE) (E.exists_eq_pow_mul hE hw) (res := residue 𝒜 i D)
    (residue_map hi hD hone _ rfl) hu hu' hρ ⟨hB⟩ (two_mul_residueForm 𝒜 i P' b hβ) b₁ hβ' hb₁ l F
  refine ⟨𝒜.coordinate i D ^ m • b₀ l, ?_⟩
  rw [hj, hb₀]
  exact ⟨hF, hy⟩

/-- **Sections of a bundle with a frame are polarised** with any lattice of the same index. -/
theorem isPolarised_residueForm (hsymm : β.IsSymm) (hdet : IsUnit β.det) (hD : D.punctured = ∅)
    (hone : D.points.card = 1) (hi : 𝒜.mem i D)
    (e : MapOver (testHom (functionsFunctor.map (toPunctureAll D))) P' P)
    {s : testScheme (functionsFunctor.obj D) ⟶ P.tot} (hs : s ≫ P.proj = 𝟙 _)
    {j₀ : DiscSections D P →ₗ[D.algebra] DiscSections (punctureAll D) P'}
    (hj₀ : ∀ s, j₀ s = DiscSections.pullback (toPunctureAll D) e s)
    {N₁ : Type u} [AddCommGroup N₁] [Module (functionsFunctor.obj D) N₁] [Module D.algebra N₁]
    [IsScalarTower D.algebra (functionsFunctor.obj D) N₁]
    {j₁ : N₁ →ₗ[D.algebra] DiscSections (punctureAll D) P'} (hj₁ : Function.Injective j₁)
    {Γ : Submodule (functionsFunctor.obj D) (DiscSections D P × N₁)}
    (hΓ : ∀ p, p ∈ Γ ↔ j₀ p.1 = j₁ p.2)
    (hst : ∃ e₀, ∀ e, e₀ ≤ e →
      IsStage D.algebra (graphsFunctionsIdeal D) Γ (powerStage (graphsFunctionsIdeal D) Γ e)
          (e * d) ∧
        (powerStage (graphsFunctionsIdeal D) Γ e).map (LinearMap.fst _ _ _) =
          graphsFunctionsIdeal D ^ e • ⊤)
    (hle : ∀ s : Stage D.algebra (graphsFunctionsIdeal D) Γ,
      ∃ e₁, ∀ e, e₁ ≤ e → powerStage (graphsFunctionsIdeal D) Γ e ≤ s.1.1) :
    IsPolarised (residueForm 𝒜 i P' b hβ) j₀ j₁ (graphsFunctionsIdeal D) Γ :=
  (isPolarised_and_exists_polar b hβ hsymm hdet hD hone hi e hs hj₀ hj₁ rfl hΓ hst hle).1

end SatakeTheory
