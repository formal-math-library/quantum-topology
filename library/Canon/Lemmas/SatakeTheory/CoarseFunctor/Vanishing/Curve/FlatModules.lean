import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.KFlatPullback
import Canon.Lemmas.ClassicalLanglands.KFlatDegree
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Resolution.AffineResolution
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.PoleBundles

/-!
# Flat D-modules

A D-module is flat over the functions if it is, as a complex in degree zero, K-flat.  It is enough
that its sections over the members of an affine cover are projective modules.  So differential
operators are flat, also those with poles.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.flatDModules`: flat D-modules.
* `SatakeTheory.CoarseFunctor.flatDModules_of_cover`: they can be recognised on an affine cover.
* `SatakeTheory.CoarseFunctor.flatDModules_operatorModule`,
  `SatakeTheory.CoarseFunctor.flatDModules_extendOperators`,
  `SatakeTheory.CoarseFunctor.flatDModules_poleModules`: differential operators.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry Opposite
open ClassicalLanglands (extendFromOpen)
open DerivedGeometry.SmoothCrystals (isKFlatDModuleComplex_extend operatorsHom
  projective_operatorsOn)
open HomologicalComplex (single singleObjXSelf isZero_single_obj_X)

noncomputable section

namespace AlgebraicGeometry.Scheme

open Modules in
/-- **K-flatness is local**: the sections over the members of an affine cover decide. -/
theorem isKFlatQuasicoherent_of_cover {X : Scheme.{u}} {K : CochainComplex X.Modules ℤ}
    (hK : ∀ n, (K.X n).IsQuasicoherent) {ι : Type*} {W : ι → X.Opens} (hW : ∀ i, IsAffineOpen (W i))
    (hcover : ∀ x, ∃ i, x ∈ W i) (h : ∀ i, (sectionsComplex K (W i)).IsKFlat) :
    isKFlatQuasicoherent X K := by
  refine ⟨hK, fun V hV => isKFlat_sections_of_basicOpens K hK hV
    {g | ∃ i, X.basicOpen g ≤ W i} (hV.self_le_iSup_basicOpen_iff.1 fun x hx => ?_)
    fun g ⟨i, hg⟩ => ?_⟩
  · obtain ⟨i, hi⟩ := hcover x
    obtain ⟨g, hle, hxg⟩ := hV.exists_basicOpen_le ⟨x, hi⟩ hx
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨g, i, hle⟩, hxg⟩
  · obtain ⟨e⟩ := nonempty_sectionsExtendIso (𝟭 X.Modules)
      (fun M => (M.presheaf.map (homOfLE hg).op).hom) (fun M r x => M.map_smul (homOfLE hg) r x)
      (fun a x => res_app a hg x) K fun n => have : (K.X n).IsQuasicoherent := hK n;
        isBaseChangeMap_res _ (hW i) (hV.basicOpen g) hg
    exact ((h i).extendScalars _).of_iso e

/-- A complex with zero differential and projective sections over an open has K-flat sections. -/
theorem isKFlat_sectionsComplex_of_d_eq_zero {X : Scheme.{u}} {K : CochainComplex X.Modules ℤ}
    (hd : ∀ i j, K.d i j = 0) {U : X.Opens} (h : ∀ n, Module.Projective Γ(X, U) Γ(K.X n, U)) :
    (sectionsComplex K U).IsKFlat := by
  have : ∀ n, Projective ((sectionsComplex K U).X n) := fun n =>
    (IsProjective.iff_projective (R := Γ(X, U)) Γ(K.X n, U)).1 (h n)
  have := CochainComplex.isKProjective_of_d_eq_zero (sectionsComplex K U) fun i j =>
    (congrArg (Modules.toPresheafOfModules X ⋙ PresheafOfModules.evaluation _ (op U)).map
      (hd i j)).trans (Functor.map_zero _ _ _)
  exact CochainComplex.isKFlat_of_isKProjective _

end AlgebraicGeometry.Scheme

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

variable (X) in
/-- The quasi-coherent D-modules that are K-flat as complexes in degree zero. -/
def flatDModules : ObjectProperty (DModule X) := fun M =>
  isKFlatDModuleComplex X ((single _ (ComplexShape.up ℤ) 0).obj M.obj)

/-- **D-modules with projective sections over the members of an affine cover** are flat. -/
theorem flatDModules_of_cover {M : DModule X} {ι : Type*} {W : ι → X.left.Opens}
    (hW : ∀ i, IsAffineOpen (W i)) (hcover : ∀ x, ∃ i, x ∈ W i)
    (h : ∀ i, Module.Projective Γ(X.left, W i) Γ((forgetAction X).obj M.obj, W i)) :
    flatDModules X M := by
  refine Scheme.isKFlatQuasicoherent_of_cover (fun n => ?_) hW hcover fun i => ?_
  · by_cases hn : n = 0
    · subst hn
      exact (Scheme.Modules.qcProp X.left).prop_of_iso
        ((forgetAction X).mapIso (singleObjXSelf _ _ _).symm) M.property
    · exact (Scheme.Modules.qcProp X.left).prop_of_isZero
        ((forgetAction X).map_isZero (isZero_single_obj_X _ _ _ _ hn))
  · refine Scheme.isKFlat_sectionsComplex_of_d_eq_zero
      (fun _ _ => (forgetAction X).map_zero _ _) fun n => ?_
    by_cases hn : n = 0
    · subst hn
      have := h i
      exact Scheme.projective_sections_of_iso
        ((forgetAction X).mapIso (singleObjXSelf _ _ M.obj).symm) (W i)
    · exact Scheme.projective_sections_of_isZero
        ((forgetAction X).map_isZero (isZero_single_obj_X _ _ _ _ hn)) (W i)

variable [CharZero k] [Smooth X.hom]

variable (X) in
/-- **Differential operators are flat.** -/
theorem flatDModules_operatorModule : flatDModules X (operatorModule X) :=
  flatDModules_of_cover (W := fun U : X.left.affineOpens => U.1) (fun U => U.2)
    (fun x => (exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial).elim
      fun U h => ⟨⟨U, h.1⟩, h.2.1⟩) fun U => projective_operatorsOn U.2

omit [CharZero k] in
/-- A quasi-coherent D-module on which the operators act simply transitively from a section has
projective sections. -/
theorem projective_sections_of_bijective_smul {W : X.left.Opens} (hW : IsAffineOpen W)
    {M : DModule X} {g : M.obj.val.obj (op W)}
    (hg : Function.Bijective fun P : OperatorsOn W => P • g) :
    Module.Projective Γ(X.left, W) Γ((forgetAction X).obj M.obj, W) := by
  have := projective_operatorsOn (X := X) hW
  let f : (ModuleCat.restrictScalars (operatorsHom W)).obj (ModuleCat.of (OperatorsOn W)
      (OperatorsOn W)) →ₗ[Γ(X.left, W)] Γ((forgetAction X).obj M.obj, W) :=
    { toFun := fun P : OperatorsOn W => P • g
      map_add' := fun P Q => add_smul (R := OperatorsOn W) P Q g
      map_smul' := fun r P => mul_smul (α := OperatorsOn W) (operatorsHom W r) P g }
  exact Module.Projective.of_equiv (LinearEquiv.ofBijective f hg)

variable [X.left.IsSeparated]

/-- **Differential operators on an affine open are flat.** -/
theorem flatDModules_extendOperators {W : X.left.Opens} (hW : IsAffineOpen W) :
    flatDModules X (extendOperators hW) :=
  Scheme.isKFlatQuasicoherent_of_iso ((forgetActionComplex X).mapIso
    ((HomologicalComplex.singleMapHomologicalComplex (extendFromOpen W _) _ 0).app _))
    (isKFlatDModuleComplex_extend _ hW (flatDModules_operatorModule X))

/-- Operators on two affine opens, glued by an invertible one, form a flat D-module. -/
theorem flatDModules_glued {W₀ W₁ : X.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁)
    (hW : W₀ ⊔ W₁ = ⊤) {σ : OperatorsOn (W₀ ⊓ W₁)} (hσ : IsUnit σ) :
    flatDModules X (glued h₀ h₁ σ) := by
  obtain ⟨g₀, -, b₀⟩ := exists_bijective_smul h₀ _ (isIso_operatorSections_gluedFst h₀ h₁ σ)
  obtain ⟨g₁, -, b₁⟩ := exists_bijective_smul h₁ _ (isIso_operatorSections_gluedSnd h₀ h₁ hσ)
  refine flatDModules_of_cover (W := fun b : Bool => bif b then W₁ else W₀)
    (Bool.forall_bool.2 ⟨h₀, h₁⟩) (fun x => ?_) (Bool.forall_bool.2
      ⟨projective_sections_of_bijective_smul h₀ b₀, projective_sections_of_bijective_smul h₁ b₁⟩)
  obtain hx | hx : x ∈ W₀ ∨ x ∈ W₁ := (hW.ge trivial : x ∈ W₀ ⊔ W₁)
  exacts [⟨false, hx⟩, ⟨true, hx⟩]

/-- **Differential operators with poles are flat.** -/
theorem flatDModules_poleModules {W₀ W₁ : X.left.Opens} {s : Γ(X.left, W₁)}
    (hs : W₀ ⊓ W₁ ≤ X.left.basicOpen s) (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁)
    (hW : W₀ ⊔ W₁ = ⊤) (n : ℤ) : flatDModules X ((poleModules hs h₀ h₁).obj n) :=
  flatDModules_glued h₀ h₁ hW (Units.isUnit _)

end SatakeTheory.CoarseFunctor
