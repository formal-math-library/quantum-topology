import Canon.ClassicalLanglands.RelativeDeRham
import Canon.Lemmas.ClassicalLanglands.DeRham.Koszul
import Canon.Lemmas.ClassicalLanglands.Fourier.FormsFrame
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.VectorField.Instances

/-!
# Sections of the relative de Rham complex as a Koszul complex

For a global frame of vector fields on `X` commuting over `U` and an open `W` of `Z` over `U`,
forms on `W` with values in a module with connection are the Koszul complex of the covariant
derivatives along the frame, compatibly with the differentials.

## Main results

* `ClassicalLanglands.ConnectionAlong.formsKoszulEquiv`
* `ClassicalLanglands.ConnectionAlong.formsKoszulEquiv_formDiff`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne _root_.ClassicalLanglands

variable {k : Type u} [CommRing k] {X Z S : Over (Spec (CommRingCat.of k))} {n : ℕ}
  (F : Fin n → vectorFields X ⊤)
  (hF : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) =>
    ∑ j, a j • restrictVectorField (le_top : U ≤ ⊤) (F j))

attribute [local instance] sectionsAlgebra

variable {p : Z ⟶ X} {q : Z ⟶ S} {N : Z.left.Modules} {i : ℕ} {U : X.left.Opens}
  {W : Z.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U)

/-- The domain of an open over an open of `X`. -/
abbrev overDomain : FormDomain p W :=
  .mk U W le_rfl h

include hF in
/-- The value on a tuple of the frame over a smaller open is the value on the global one. -/
theorem eval_overDomain_frame (η : RelativeForm p N i W) (s : Set.powersetCard (Fin n) i) :
    η.eval (overDomain h) (⇑(frameBasis F hF U) ∘ Set.powersetCard.ofFinEmbEquiv.symm s) =
      η.frameValues F s := by
  refine (congrArg (η.eval (overDomain h)) (funext fun j => ?_)).trans
    (((η.res_eval (fullDomain p W) (overDomain h) le_top le_rfl (frameTuple F ⊤ s)).symm).trans
      (Scheme.Modules.res_self _))
  rw [Function.comp_apply, frameBasis_apply]
  exact (restrictVectorField_trans le_rfl le_top _).symm

/-- Forms on an open over `U` are alternating maps of the vector fields on `U`. -/
def formsEvalEquiv :
    RelativeForm p N i W ≃+
      (vectorFields X U [⋀^Fin i]→ₗ[Γ(X.left, U)] PullSections p N h) :=
  (RelativeForm.frameEquiv F hF).trans
    (DeRhamForm.formCoords (N := PullSections p N h) (frameBasis F hF U) i).toAddEquiv.symm

/-- The alternating map of a form is its value on the domain. -/
theorem formsEvalEquiv_apply (η : RelativeForm p N i W) :
    formsEvalEquiv F hF h η = η.eval (overDomain h) := by
  refine (DeRhamForm.formCoords (frameBasis F hF U) i).injective (funext fun s => ?_)
  refine (congrFun ((DeRhamForm.formCoords (frameBasis F hF U) i).apply_symm_apply _) s).trans ?_
  rw [DeRhamForm.formCoords_apply]
  exact (eval_overDomain_frame F hF h η s).symm

namespace ConnectionAlong

variable (C : ConnectionAlong p q N)
  (hb : ∀ a b, ⁅frameBasis F hF U a, frameBasis F hF U b⁆ = 0)

/-- The covariant derivatives along the frame on the sections over `W`. -/
def frameAct (j : Fin n) :
    AddCommGrpCat.of (PullSections p N h) ⟶ AddCommGrpCat.of (PullSections p N h) :=
  AddCommGrpCat.ofHom (C.act h (frameBasis F hF U j))

include hb in
/-- They commute. -/
theorem frameAct_comm (a b : Fin n) :
    C.frameAct F hF h a ≫ C.frameAct F hF h b = C.frameAct F hF h b ≫ C.frameAct F hF h a :=
  letI : LieRingModule (vectorFields X U) (PullSections p N h) := C.lieRingModule h
  DeRhamForm.frameEnd_comm (frameBasis F hF U) hb a b

/-- The Koszul complex of the covariant derivatives on the sections over `W`. -/
abbrev sectionsKoszul : CochainComplex AddCommGrpCat.{u} ℤ :=
  CochainComplex.koszulComplex n (C.frameAct F hF h) (C.frameAct_comm F hF h hb)

/-- Forms of degree `i` are the Koszul complex in degree `i - n`. -/
def formsKoszulEquiv {m : ℤ} (hm : (i : ℤ) = m + n) :
    RelativeForm p N i W ≃+ (C.sectionsKoszul F hF h hb).X m :=
  letI : LieRingModule (vectorFields X U) (PullSections p N h) := C.lieRingModule h
  haveI : IsFlatConnection Γ(X.left, U) (vectorFields X U) (PullSections p N h) :=
    C.isFlatConnection h
  (formsEvalEquiv F hF h).trans (DeRhamForm.formKoszulEquiv (frameBasis F hF U) hb hm)

/-- The coordinates of a form are its values on the frame. -/
theorem formsKoszulEquiv_proj {m : ℤ} (hm : (i : ℤ) = m + n) (η : RelativeForm p N i W)
    (s : Set.powersetCard (Fin n) i) :
    CochainComplex.koszulProj n (C.frameAct F hF h) (C.frameAct_comm F hF h hb) m s.1
        (C.formsKoszulEquiv F hF h hb hm η) = η.frameValues F s := by
  let : LieRingModule (vectorFields X U) (PullSections p N h) := C.lieRingModule h
  have : IsFlatConnection Γ(X.left, U) (vectorFields X U) (PullSections p N h) :=
    C.isFlatConnection h
  refine (DeRhamForm.formKoszulEquiv_proj (frameBasis F hF U) hb hm _ s).trans ?_
  exact (congrArg (fun θ : vectorFields X U [⋀^Fin i]→ₗ[Γ(X.left, U)] PullSections p N h =>
    θ (⇑(frameBasis F hF U) ∘ Set.powersetCard.ofFinEmbEquiv.symm s))
      (formsEvalEquiv_apply F hF h η)).trans (eval_overDomain_frame F hF h η s)

/-- The identification commutes with the differentials. -/
theorem formsKoszulEquiv_formDiff {m : ℤ} (hm : (i : ℤ) = m + n) (η : RelativeForm p N i W) :
    (C.sectionsKoszul F hF h hb).d m (m + 1) (C.formsKoszulEquiv F hF h hb hm η) =
      C.formsKoszulEquiv F hF h hb (by omega : ((i + 1 : ℕ) : ℤ) = m + 1 + n)
        (C.formDiff i W η) := by
  let : LieRingModule (vectorFields X U) (PullSections p N h) := C.lieRingModule h
  have : IsFlatConnection Γ(X.left, U) (vectorFields X U) (PullSections p N h) :=
    C.isFlatConnection h
  refine (DeRhamForm.formKoszulEquiv_diff (frameBasis F hF U) hb hm _).trans
    (congrArg (DeRhamForm.formKoszulEquiv (frameBasis F hF U) hb _) ?_)
  exact (congrArg (fun θ => DeRhamForm.diff i θ) (formsEvalEquiv_apply F hF h η)).trans
    ((C.eval_formDiff i η (overDomain h)).symm.trans
      (formsEvalEquiv_apply F hF h (C.formDiff i W η)).symm)

end ConnectionAlong

end SatakeTheory.RankOne.ClassicalLanglands

end
