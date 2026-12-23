/-
Complexes whose generators are the classes of monopoles.
-/
import Canon.Lemmas.MonopoleFloer.Complex.Cancel
import Canon.Lemmas.MonopoleFloer.Levels.Datum

/-!
# The complex of the classes of monopoles

The generators of a complex of a datum correspond to its classes of monopoles. We take these classes
themselves as generators. Then the differential and the action are the known maps between them.

## Main definition

* `MonopoleFloer.LevelComplex.rename`: the same complex with other generators.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsComplex.rename`: the complex of the classes.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsComplex.differential_eq` and
  `FurtherProofs.MonopoleKnot.SliceDatum.IsComplex.action_eq`: its maps.
-/

open Finsupp FloerAnalysis MonopoleFloer

noncomputable section

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R]

/-- The complex `K` with the members of `G` as generators. -/
abbrev rename (K : LevelComplex N R) {G : Type} (i : K.Generator ≃ G) : LevelComplex N R where
  Generator := G
  degree g := K.degree (i.symm g)
  level g := K.level (i.symm g)
  differential := (Finsupp.domLCongr i).conj K.differential
  action := (Finsupp.domLCongr i).conj K.action
  differential_mem x y hy := K.differential_mem (i.symm x) (a := i.symm y) (by
    simpa [LinearEquiv.conj_apply_apply] using hy)
  action_mem x y hy := K.action_mem (i.symm x) (a := i.symm y) (by
    simpa [LinearEquiv.conj_apply_apply] using hy)
  differential_differential x := by
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
      K.differential_differential, map_zero]
  action_differential x := by
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, K.action_differential]

end MonopoleFloer.LevelComplex

namespace FurtherProofs.MonopoleKnot.SliceDatum.IsComplex

variable {D : SliceDatum} {d : D.OrientationData} {p : D.Slice}
  {σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ}} {κ c : ℝ} {N : ℕ}

/-- **The classes of monopoles** as generators. -/
protected theorem rename {R : Type*} [CommRing R] {K : LevelComplex N R}
    {i : K.Generator ≃ D.CriticalClass} (h : D.IsComplex d σ κ c K i) :
    D.IsComplex d σ κ c (K.rename i) (.refl D.CriticalClass) where
  differential_apply (a b : D.CriticalClass) := by
    have h1 := h.differential_apply (i.symm a) (i.symm b)
    simp only [Equiv.apply_symm_apply] at h1
    simpa [LinearEquiv.conj_apply_apply] using h1
  action_apply (a b : D.CriticalClass) := by
    have h1 := h.action_apply (i.symm a) (i.symm b)
    simp only [Equiv.apply_symm_apply] at h1
    simpa [LinearEquiv.conj_apply_apply] using h1
  degree_eq {a : D.CriticalClass} {x k} hx hk :=
    h.degree_eq (a := i.symm a) ((i.apply_symm_apply a).symm ▸ hx) hk
  level_eq {a : D.CriticalClass} {x k} hx hk :=
    h.level_eq (a := i.symm a) ((i.apply_symm_apply a).symm ▸ hx) hk

variable {K : LevelComplex N ℤ} {i : K.Generator ≃ D.CriticalClass} (h : D.IsComplex d σ κ c K i)
  [Finite D.CriticalClass]
include h

/-- The differential of a complex of the datum. -/
theorem differential_eq : (K.rename i).differential = D.differential d :=
  lhom_ext' fun x => LinearMap.ext_ring <| Finsupp.ext fun y =>
    (h.rename.differential_apply x y).trans (by
      simp [SliceDatum.differential, matrixEndomorphism_single_apply (Set.toFinite _)])

/-- The action on a complex of the datum. -/
theorem action_eq :
    (K.rename i).action = matrixEndomorphism fun x y : D.CriticalClass => integralCut d σ x y :=
  lhom_ext' fun x => LinearMap.ext_ring <| Finsupp.ext fun y =>
    (h.rename.action_apply x y).trans (by
      simp [matrixEndomorphism_single_apply (Set.toFinite _)])

end FurtherProofs.MonopoleKnot.SliceDatum.IsComplex
