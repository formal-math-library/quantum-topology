import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.Distribute
import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.Splitting

/-!
# `F(σ) ⊗ F(σ⁻¹) ≃ R ≃ F(σ⁻¹) ⊗ F(σ)`

For every complex of graded bimodules `X` the composites of the two crossing functors at one
position are homotopy equivalent to the identity.
-/

universe u

open CategoryTheory

noncomputable section

namespace Canon.Lemmas.LinkHomology

open Canon.LinkHomology Canon.LinkHomology.GradedBimodule

variable {k : Type u} [CommRing k] {n : ℕ} (m : Fin (n - 1))
  (X : CochainComplex (GradedBimodule k n) ℤ)

/-- The middle coordinate, term by term. -/
def middleChain : tensorComplex m (tensorComplex m X) ⟶ tensorComplex m (shiftComplex X 1) where
  f l := middleHom (X.X l) m
  comm' i j _ := (middleHom_naturality (X.d i j)).symm

/-- Insertion, term by term. -/
def insertChain : tensorComplex m (shiftComplex X (-1)) ⟶ tensorComplex m (tensorComplex m X) where
  f l := insertHom (X.X l) m
  comm' i j _ := (insertHom_naturality (X.d i j)).symm

/-- `B_m ⊗ X{s} ≅ (B_m ⊗ X){s}`, term by term. -/
def tensorShiftChain (s : ℤ) :
    tensorComplex m (shiftComplex X s) ≅ shiftComplex (tensorComplex m X) s :=
  HomologicalComplex.Hom.isoOfComponents (fun l ↦ tensorShiftIso (X.X l) m s)
    fun i j _ ↦ (tensorShiftHom_naturality (m := m) (X.d i j) s).symm

/-- `X{s}{-s} ≅ X`, term by term. -/
def unshiftChain {s s' : ℤ} (h : s + s' = 0) : shiftComplex (shiftComplex X s) s' ≅ X :=
  HomologicalComplex.Hom.isoOfComponents (fun l ↦ unshiftIso (X.X l) h) fun _ _ _ ↦ rfl

/-- `F(σ_m) ⊗ F(σ_m⁻¹) ⊗ X` is a split square around `X{1}{-1}`. -/
def positiveNegativeSquareEquiv :
    HomotopyEquiv (tensorPositiveCrossing m (cofiber (unitHom m X)))
      (shiftComplex (shiftComplex X 1) (-1)) :=
  (HomotopyEquiv.ofIso (positiveCrossingCofiberIso m (unitHom m X) ≪≫
    fiberCofiberIso (mulHom_naturality m (unitHom m X)))).trans
  (middleSquareEquiv _ _ _ _ _ (middleChain m X)
    ((tensorShiftChain m X (-1)).inv ≫ insertChain m X)
    (by ext l : 1; exact map_unit_middleHom (X.X l) m)
    (by ext l : 1; exact (Category.assoc _ _ _).trans (insertHom_mul (X.X l) m))
    (by
      ext l : 1
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (insertHom_middleHom (X.X l) m)).trans Limits.comp_zero))
    (by ext l : 1; exact splitting_map_unit (X.X l) m))

/-- `F(σ_m⁻¹) ⊗ F(σ_m) ⊗ X` is a split square around `X{-1}{1}`. -/
def negativePositiveSquareEquiv :
    HomotopyEquiv (tensorNegativeCrossing m (fiber (mulHom m X)))
      (shiftComplex (shiftComplex X (-1)) 1) :=
  (HomotopyEquiv.ofIso (negativeCrossingFiberIso m (mulHom m X) ≪≫
    cofiberFiberIso (unitHom_naturality m (mulHom m X)).symm)).trans
  (middleSquareEquiv _ _ _ _ _ (middleChain m X ≫ (tensorShiftChain m X 1).hom)
    (insertChain m X)
    (by ext l : 1; exact unit_middleHom (X.X l) m)
    (by ext l : 1; exact insertHom_map_mul (X.X l) m)
    (by
      ext l : 1
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (insertHom_middleHom (X.X l) m)).trans Limits.zero_comp))
    (by ext l : 1; exact splitting_unit (X.X l) m))

/-- `F(σ_m) ⊗ F(σ_m⁻¹) ⊗ X ≃ X`. -/
def positiveNegativeEquiv :
    HomotopyEquiv (tensorPositiveCrossing m (tensorNegativeCrossing m X)) X :=
  (positiveCrossingEquiv m (HomotopyEquiv.ofIso (negativeCrossingIso m X))).trans <|
    (positiveNegativeSquareEquiv m X).trans
      (HomotopyEquiv.ofIso (unshiftChain X (add_neg_cancel 1)))

/-- `F(σ_m⁻¹) ⊗ F(σ_m) ⊗ X ≃ X`. -/
def negativePositiveEquiv :
    HomotopyEquiv (tensorNegativeCrossing m (tensorPositiveCrossing m X)) X :=
  (negativeCrossingEquiv m (HomotopyEquiv.ofIso (positiveCrossingIso m X))).trans <|
    (negativePositiveSquareEquiv m X).trans
      (HomotopyEquiv.ofIso (unshiftChain X (neg_add_cancel 1)))

end Canon.Lemmas.LinkHomology
