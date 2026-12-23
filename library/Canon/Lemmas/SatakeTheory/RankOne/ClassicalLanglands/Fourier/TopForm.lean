import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.InducedDeRham
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.MukaiTransform
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.Transform

/-!
# Top forms inside the total de Rham complex

With a global frame of `n` vector fields on `X` a section of a module on `Z` gives the top form
with that value on the frame. Applied to `p^* M ⊗ P`, this puts the complex of the `p^* Mⁱ ⊗ P`
in the top degree of `DR(p^* M ⊗ P)`, naturally in the complex `M` of quasi-coherent `D_X`-modules:
the differential of each de Rham complex ends there.

## Main definitions

* `ClassicalLanglands.topForm`: sections as top forms.
* `ClassicalLanglands.ConnectionAlong.deRhamTopInclusion`: the natural map of complexes.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne _root_.ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {n : ℕ}

section TopForm

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))}
  (F : Fin n → vectorFields X ⊤)
  (hF : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) =>
    ∑ j, a j • restrictVectorField (le_top : U ≤ ⊤) (F j))
  (p : Z ⟶ X)

/-- The values on the frame of the form given by a constant family. -/
theorem frameValues_ofFrame_const {N : Z.left.Modules} {W : Z.left.Opens} (x : Γ(N, W))
    (s : Set.powersetCard (Fin n) n) :
    (RelativeForm.ofFrame (p := p) F hF fun _ => x).frameValues F s = x :=
  congrFun ((RelativeForm.frameEquiv (p := p) F hF).apply_symm_apply fun _ => x) s

/-- Restriction of sections of the module of relative forms is restriction of forms. -/
theorem res_relativeForms {i : ℕ} {N : Z.left.Modules} {W V : Z.left.Opens} (h : V ≤ W)
    (η : RelativeForm p N i W) : ((relativeForms p i).obj N).res h η = η.restrict h :=
  rfl

/-- A map of modules maps relative forms value by value. -/
theorem app_map_relativeForms {i : ℕ} {N N' : Z.left.Modules} (φ : N ⟶ N') {W : Z.left.Opens}
    (η : RelativeForm p N i W) :
    (((relativeForms p i).map φ).app W).hom η = RelativeForm.mapValues φ η :=
  rfl

include hF in
/-- A top form that has the values of a restricted section on the frame is the restriction of a
form that has the values of the section. -/
theorem eq_res_of_frameValues {N : Z.left.Modules} {W V : Z.left.Opens} (h : V ≤ W)
    {η : RelativeForm p N n V} {θ : RelativeForm p N n W} {x : Γ(N, W)}
    (hη : ∀ s, η.frameValues F s = N.res h x) (hθ : ∀ s, θ.frameValues F s = x) :
    η = ((relativeForms p n).obj N).res h θ :=
  ((RelativeForm.frameEquiv F hF).injective (funext fun s => (hη s).trans
    ((RelativeForm.frameValues_restrict F h θ s).trans
      (congrArg (restrictModuleSection N h) (hθ s))).symm)).trans (res_relativeForms p h θ).symm

include hF in
/-- A top form that has the values of the image of a section on the frame is the image of a form
that has the values of the section. -/
theorem eq_map_of_frameValues {N N' : Z.left.Modules} (φ : N ⟶ N') {W : Z.left.Opens}
    {η : RelativeForm p N' n W} {θ : RelativeForm p N n W} {x : Γ(N, W)}
    (hη : ∀ s, η.frameValues F s = (φ.app W).hom x) (hθ : ∀ s, θ.frameValues F s = x) :
    η = (((relativeForms p n).map φ).app W).hom θ :=
  ((RelativeForm.frameEquiv F hF).injective (funext fun s => (hη s).trans
    ((RelativeForm.frameValues_mapValues F φ θ s).trans
      (congrArg (φ.app W).hom (hθ s))).symm)).trans (app_map_relativeForms p φ θ).symm

/-- The top form with the given value on the frame. -/
def topForm (N : Z.left.Modules) : N ⟶ (relativeForms p n).obj N :=
  Scheme.Modules.homOfSections (M := N) (N := (relativeForms p n).obj N)
    (fun W => AddMonoidHom.mk'
      (fun x => (RelativeForm.ofFrame F hF fun _ => x : RelativeForm p N n W))
      fun x y => (RelativeForm.frameEquiv F hF).symm.map_add (fun _ => x) fun _ => y)
    (fun h x => eq_res_of_frameValues F hF p h (frameValues_ofFrame_const F hF p _)
      (frameValues_ofFrame_const F hF p x))
    (fun W c x => (RelativeForm.frameEquiv F hF).injective (funext fun s => by
      change (RelativeForm.ofFrame (p := p) F hF fun _ => c • x).frameValues F s =
        (c • RelativeForm.ofFrame (p := p) F hF fun _ => x).frameValues F s
      rw [RelativeForm.frameValues_smul, frameValues_ofFrame_const, frameValues_ofFrame_const]))

/-- `topForm` is natural. -/
theorem topForm_naturality {N N' : Z.left.Modules} (φ : N ⟶ N') :
    φ ≫ topForm F hF p N' = topForm F hF p N ≫ (relativeForms p n).map φ :=
  Scheme.Modules.hom_ext _ _ fun _ => AddCommGrpCat.ext fun x =>
    eq_map_of_frameValues F hF p φ (frameValues_ofFrame_const F hF p _)
      (frameValues_ofFrame_const F hF p x)

end TopForm

namespace ConnectionAlong

variable {k : Type u} [Field k] {X Z S : Over (Spec (CommRingCat.of k))}
  (F : Fin n → vectorFields X ⊤)
  (hF : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) =>
    ∑ j, a j • restrictVectorField (le_top : U ≤ ⊤) (F j))
  {p : Z ⟶ X} {q : Z ⟶ S} {P : Z.left.Modules}

/-- `p^* M ⊗ P` over the functions pulled back from the base, for quasi-coherent `D_X`-modules. -/
abbrev restrictedTensor (p : Z ⟶ X) (q : Z ⟶ S) (P : Z.left.Modules) [P.IsQuasicoherent] :
    DModule X ⥤ SheafOfModules.{u} (pulledBackSheaf q.left) :=
  forgetQuasicoherent X ⋙ relativeTensorQuasicoherent p P ⋙ (Scheme.Modules.qcProp Z.left).ι ⋙
    SheafOfModules.restrictScalars (pulledBackInclusion q.left)

instance [P.IsQuasicoherent] : (restrictedTensor p q P).Additive where
  map_add {_ _ f g} := by
    exact congrArg (SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map
      (congrArg InducedCategory.Hom.hom
        ((relativeTensorQuasicoherent p P).map_add (f := (forgetQuasicoherent X).map f)
          (g := (forgetQuasicoherent X).map g)))

variable (C : ConnectionAlong p q P) [P.IsQuasicoherent]

/-- `p^* M ⊗ P` as the top degree of `DR(p^* M ⊗ P)`. -/
def deRhamTopMap : restrictedTensor p q P ⟶
    (isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n ⋙ HomologicalComplex.eval _ _ 0 :=
  SatakeTheory.RankOne.insertTransformation (F₁ := forgetQuasicoherent X)
    (F₂ := relativeTensorQuasicoherent p P) (F₃ := (Scheme.Modules.qcProp Z.left).ι)
    (R := SheafOfModules.restrictScalars (pulledBackInclusion q.left)) (topForm F hF p)
    (topForm_naturality F hF p) (C.deRhamFunctorEvalIso n n 0 (by simp)).inv

/-- The complex of the `p^* Mⁱ ⊗ P` maps to `DR(p^* M ⊗ P)` through the top forms, naturally
in `M`. -/
def deRhamTopInclusion : (restrictedTensor p q P).mapHomologicalComplex (ComplexShape.up ℤ) ⟶
    C.totalDeRham n :=
  SatakeTheory.RankOne.columnInclusion (C.deRhamTopMap F hF) fun M =>
    C.isZero_deRhamFunctor_obj_X_one F hF M.obj

end ConnectionAlong

end SatakeTheory.RankOne.ClassicalLanglands

end
