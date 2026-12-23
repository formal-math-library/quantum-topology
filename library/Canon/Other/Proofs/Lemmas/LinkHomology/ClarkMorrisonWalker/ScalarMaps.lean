import Canon.Other.Proofs.Lemmas.Category.Mat.Diagonal
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ChainMaps

/-!
# Scalars acting on disoriented complexes

A scalar gives an endomorphism of each disoriented complex, diagonal with that scalar at every
state. Chain maps commute with these, their entries are multiplied, and degrees stay.

## Main definitions

* `Canon.ClarkMorrisonWalker.scalarMap`.

## Main results

* `Canon.ClarkMorrisonWalker.mapEntry_comp_scalarMap`, `Canon.ClarkMorrisonWalker.scalarMap_comm`;
* `Canon.ClarkMorrisonWalker.IsHomogeneous.comp_scalarMap`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory

variable {R : Type} [CommRing R] {ω : Rˣ} {D D' : LinkDiagram}

/-- Multiplication by `c` on a disoriented complex. -/
def scalarMap (h : IsSquareZero R ω D) (c : R) :
    disorientedComplex D h ⟶ disorientedComplex D h where
  f r := Mat_.diagonal fun B : StateLayer D r =>
    c • 𝟙 (⟨disorientedSmoothing D B.1, stateShift D B.1⟩ : UndottedDisorientedCob R ω)
  comm' := by
    rintro r _ (rfl : r + 1 = _)
    rw [disorientedComplex_d]
    refine Mat_.hom_ext _ _ fun (B : StateLayer D r) (B' : StateLayer D (r + 1)) => ?_
    refine (Mat_.diagonal_comp (N := bracketObj R ω D (r + 1)) (fun B : StateLayer D r =>
      c • 𝟙 (⟨disorientedSmoothing D B.1, stateShift D B.1⟩ : UndottedDisorientedCob R ω))
      (bracketHom R ω D r) B B').trans ?_
    refine Eq.trans ?_ (Mat_.comp_diagonal (M := bracketObj R ω D r)
      (fun B : StateLayer D (r + 1) =>
        c • 𝟙 (⟨disorientedSmoothing D B.1, stateShift D B.1⟩ : UndottedDisorientedCob R ω))
      (bracketHom R ω D r) B B').symm
    exact (Linear.smul_comp _ _ _ c _ _).trans ((congrArg (c • ·) (Category.id_comp _)).trans
      ((congrArg (c • ·) (Category.comp_id _)).symm.trans (Linear.comp_smul _ _ _ _ c _).symm))

variable {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}

/-- A scalar after a chain map multiplies its entries. -/
theorem f_comp_scalarMap (φ : disorientedComplex D h ⟶ disorientedComplex D' h') (c : R) (r : ℤ)
    (B : StateLayer D r) (B' : StateLayer D' r) :
    (φ ≫ scalarMap h' c).f r B B' = c • φ.f r B B' := by
  show (φ.f r ≫ Mat_.diagonal fun B : StateLayer D' r => c •
    𝟙 (⟨disorientedSmoothing D' B.1, stateShift D' B.1⟩ : UndottedDisorientedCob R ω)) B B' = _
  refine (Mat_.comp_diagonal (M := bracketObj R ω D r) (fun B : StateLayer D' r =>
    c • 𝟙 (⟨disorientedSmoothing D' B.1, stateShift D' B.1⟩ : UndottedDisorientedCob R ω))
    (φ.f r) B B').trans ?_
  exact (Linear.comp_smul _ _ _ _ c _).trans (congrArg (c • ·) (Category.comp_id _))

theorem f_scalarMap_comp (φ : disorientedComplex D h ⟶ disorientedComplex D' h') (c : R) (r : ℤ)
    (B : StateLayer D r) (B' : StateLayer D' r) :
    (scalarMap h c ≫ φ).f r B B' = c • φ.f r B B' := by
  show ((Mat_.diagonal fun B : StateLayer D r => c •
    𝟙 (⟨disorientedSmoothing D B.1, stateShift D B.1⟩ : UndottedDisorientedCob R ω)) ≫ φ.f r)
      B B' = _
  refine (Mat_.diagonal_comp (N := bracketObj R ω D' r) (fun B : StateLayer D r =>
    c • 𝟙 (⟨disorientedSmoothing D B.1, stateShift D B.1⟩ : UndottedDisorientedCob R ω))
    (φ.f r) B B').trans ?_
  exact (Linear.smul_comp _ _ _ c _ _).trans (congrArg (c • ·) (Category.id_comp _))

/-- A scalar after a chain map multiplies its entries. -/
theorem mapEntry_comp_scalarMap (φ : disorientedComplex D h ⟶ disorientedComplex D' h') (c : R)
    (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings)) :
    mapEntry (φ ≫ scalarMap h' c) B B' = c • mapEntry φ B B' := by
  by_cases hr : stateHeight D' B' = stateHeight D B
  · have e := f_comp_scalarMap φ c (stateHeight D B) ⟨B, rfl⟩ ⟨B', hr⟩
    rw [f_apply_eq_mapEntry, f_apply_eq_mapEntry] at e
    exact e
  · rw [mapEntry_eq_zero _ hr, mapEntry_eq_zero _ hr, smul_zero]

/-- Chain maps commute with scalars. -/
theorem scalarMap_comm (φ : disorientedComplex D h ⟶ disorientedComplex D' h') (c : R) :
    scalarMap h c ≫ φ = φ ≫ scalarMap h' c :=
  HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun B B' =>
    (f_scalarMap_comp φ c r B B').trans (f_comp_scalarMap φ c r B B').symm

/-- Scalars multiply. -/
theorem comp_scalarMap_scalarMap (φ : disorientedComplex D h ⟶ disorientedComplex D' h')
    (c d : R) : (φ ≫ scalarMap h' c) ≫ scalarMap h' d = φ ≫ scalarMap h' (d * c) :=
  HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun B B' =>
    ((f_comp_scalarMap _ d r B B').trans
      ((congrArg (d • ·) (f_comp_scalarMap φ c r B B')).trans (smul_smul d c _))).trans
      (f_comp_scalarMap φ (d * c) r B B').symm

theorem comp_scalarMap_one (φ : disorientedComplex D h ⟶ disorientedComplex D' h') :
    φ ≫ scalarMap h' 1 = φ :=
  HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun B B' =>
    (f_comp_scalarMap φ 1 r B B').trans (one_smul R _)

/-- A multiple of a homogeneous chain map is homogeneous of the same degree. -/
theorem IsHomogeneous.comp_scalarMap {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    {d : ℤ} (hφ : IsHomogeneous φ d) (c : R) : IsHomogeneous (φ ≫ scalarMap h' c) d :=
  fun r B B' => by
    rw [f_comp_scalarMap]
    exact Submodule.smul_mem _ c (hφ r B B')

end Canon.ClarkMorrisonWalker
