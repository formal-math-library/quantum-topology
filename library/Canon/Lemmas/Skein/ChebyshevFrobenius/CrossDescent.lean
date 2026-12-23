/-
A map given over the cross, after the squeeze onto the cross, descends to the thickened
punctured torus.
-/
import Canon.Lemmas.Skein.Punctured.SpaceDescent
import Canon.Lemmas.Skein.Punctured.CrossSqueeze

/-!
# Maps of the thickened punctured torus given over the cross

An embedding of the thickened once-punctured torus in an oriented three-manifold `M` is given by
a map `G : ℝ³ → M` with the properties `Skein.Punctured.IsSpaceDescentData` at the points whose
first two coordinates are off the integer lattice.  In the construction of the cross model of
two crossing bands the map is only known over the cross: the points whose first two coordinates
are close to one of the lines `x ∈ ℤ + 1/2`, `y ∈ ℤ + 1/2`.  This file shows that it is enough:
the squeeze of the plane onto the cross (`Skein.Punctured.squeeze`), applied to the first two
coordinates, turns a map with these properties over the cross into one with these properties
off the lattice.

## Main definitions

* `Skein.KCF.spaceSplit`: the points of `ℝ³` as pairs of a point of the plane and a height.
* `Skein.KCF.spaceSqueeze`: the squeeze applied to the first two coordinates.

## Main results

* `Skein.KCF.contDiffAt_spaceSqueeze`, `Skein.KCF.preservesAt_spaceSqueeze`: it is smooth and
  orientation-preserving off the lattice.
* `Skein.KCF.isSpaceDescentData_comp_squeeze`: a map which over the cross is smooth,
  orientation-preserving, invariant under the lattice and injective modulo it gives, after the
  squeeze, the data of an embedding of the thickened punctured torus.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.KCF

open Skein.Punctured

/-- The points of `ℝ³` as pairs of a point of the plane and a height. -/
def spaceSplit : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (ℝ × ℝ) × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => ((p 0, p 1), p 2)
      invFun := fun x => !₂[x.1.1, x.1.2, x.2]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun p => by
        ext i
        fin_cases i <;> rfl
      right_inv := fun _ => rfl }

/-- The squeeze of the plane onto the cross of half-width `w`, applied to the first two
coordinates of the points of `ℝ³`. -/
def spaceSqueeze (w : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(squeeze w (p 0, p 1)).1, (squeeze w (p 0, p 1)).2, p 2]

/-- The squeeze `spaceSqueeze w` of `ℝ³` is the squeeze of the plane applied to the first factor of
the splitting `spaceSplit` of `ℝ³` into the plane and the heights. -/
theorem spaceSqueeze_eq (w : ℝ) :
    spaceSqueeze w = spaceSplit.symm ∘ Prod.map (squeeze w) id ∘ spaceSplit :=
  rfl

/-- Off the lattice, the squeezed points lie over the cross. -/
theorem spaceSqueeze_mem_cross {w : ℝ} (hw : 0 < w) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ((p 0, p 1) : ℝ × ℝ) ∉ lattice) :
    ((spaceSqueeze w p 0, spaceSqueeze w p 1) : ℝ × ℝ) ∈ cross w :=
  squeeze_mem_cross hw hp

/-- The squeeze of `ℝ³` is smooth at the points whose first two coordinates are off the
lattice. -/
theorem contDiffAt_spaceSqueeze {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 2)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ((p 0, p 1) : ℝ × ℝ) ∉ lattice) :
    ContDiffAt ℝ ∞ (spaceSqueeze w) p := by
  rw [spaceSqueeze_eq]
  have h1 : ContDiffAt ℝ ∞ (Prod.map (squeeze w) (id : ℝ → ℝ)) (spaceSplit p) :=
    ContDiffAt.prodMap (contDiffAt_squeeze hw hw' hp) contDiffAt_id
  exact spaceSplit.symm.contDiff.contDiffAt.comp p
    (h1.comp p spaceSplit.contDiff.contDiffAt)

/-- At the points whose first two coordinates are off the lattice, the squeeze of `ℝ³` has a
derivative of positive determinant. -/
theorem exists_hasFDerivAt_spaceSqueeze {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 2)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ((p 0, p 1) : ℝ × ℝ) ∉ lattice) :
    ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (spaceSqueeze w) L p ∧
        0 < LinearMap.det (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨D, hD, hdet⟩ := exists_hasFDerivAt_squeeze hw hw' hp
  have h1 : HasFDerivAt (Prod.map (squeeze w) (id : ℝ → ℝ))
      (D.prodMap (ContinuousLinearMap.id ℝ ℝ)) (spaceSplit p) :=
    HasFDerivAt.prodMap (spaceSplit p) hD (hasFDerivAt_id _)
  refine ⟨(spaceSplit.symm : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
      ((D.prodMap (ContinuousLinearMap.id ℝ ℝ)).comp
        (spaceSplit : EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ × ℝ) × ℝ)), ?_, ?_⟩
  · rw [spaceSqueeze_eq]
    exact spaceSplit.symm.hasFDerivAt.comp p (h1.comp p spaceSplit.hasFDerivAt)
  · have e : (((spaceSplit.symm : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
        ((D.prodMap (ContinuousLinearMap.id ℝ ℝ)).comp
          (spaceSplit : EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ × ℝ) × ℝ))) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        (spaceSplit.symm.toLinearEquiv : (ℝ × ℝ) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
          ((D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ).prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) ∘ₗ
            (spaceSplit.symm.toLinearEquiv.symm :
              EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (ℝ × ℝ) × ℝ) :=
      rfl
    rw [e, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
    exact hdet

/-- The squeeze of `ℝ³` preserves the orientation at the points whose first two coordinates are
off the lattice. -/
theorem preservesAt_spaceSqueeze {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 2)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ((p 0, p 1) : ℝ × ℝ) ∉ lattice) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (spaceSqueeze w) p := by
  obtain ⟨L, hL, hdet⟩ := exists_hasFDerivAt_spaceSqueeze hw hw' hp
  refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl ?_ hdet
  rw [mfderiv_eq_fderiv, hL.fderiv]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **A map given over the cross descends after the squeeze.**  A map `G` which over the cross
of half-width `w` is smooth, orientation-preserving, invariant under the lattice of the plane
and injective modulo it, gives after the squeeze onto the cross the data of an embedding of the
thickened punctured torus. -/
theorem isSpaceDescentData_comp_squeeze (o : Manifold.Orientation I M)
    {G : EuclideanSpace ℝ (Fin 3) → M} {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 2)
    (hsm : ∀ p : EuclideanSpace ℝ (Fin 3), ((p 0, p 1) : ℝ × ℝ) ∈ cross w →
      ContMDiffAt (𝓡 3) I ∞ G p)
    (hpres : ∀ p : EuclideanSpace ℝ (Fin 3), ((p 0, p 1) : ℝ × ℝ) ∈ cross w →
      (Manifold.Orientation.euclidean 3).PreservesAt o G p)
    (hinv : ∀ p p' : EuclideanSpace ℝ (Fin 3), ((p' 0, p' 1) : ℝ × ℝ) ∈ cross w →
      ((p 0 - p' 0, p 1 - p' 1) : ℝ × ℝ) ∈ lattice → p 2 = p' 2 → G p = G p')
    (hinj : ∀ p p' : EuclideanSpace ℝ (Fin 3), ((p 0, p 1) : ℝ × ℝ) ∈ cross w →
      ((p' 0, p' 1) : ℝ × ℝ) ∈ cross w → G p = G p' →
      ((p 0 - p' 0, p 1 - p' 1) : ℝ × ℝ) ∈ lattice ∧ p 2 = p' 2) :
    IsSpaceDescentData o fun p : EuclideanSpace ℝ (Fin 3) =>
      G !₂[(squeeze w (p 0, p 1)).1, (squeeze w (p 0, p 1)).2, p 2] := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p p' hp' hmem h2 => ?_, fun p p' hp hp' he => ?_⟩
  · exact (hsm _ (spaceSqueeze_mem_cross hw hp)).comp p
      (contDiffAt_spaceSqueeze hw hw' hp).contMDiffAt
  · exact Manifold.Orientation.PreservesAt.comp (hpres _ (spaceSqueeze_mem_cross hw hp))
      (preservesAt_spaceSqueeze hw hw' hp)
      ((hsm _ (spaceSqueeze_mem_cross hw hp)).mdifferentiableAt (by simp))
      ((contDiffAt_spaceSqueeze hw hw' hp).contMDiffAt.mdifferentiableAt (by simp))
  · refine hinv (spaceSqueeze w p) (spaceSqueeze w p') (spaceSqueeze_mem_cross hw hp') ?_ h2
    obtain ⟨⟨m, n⟩, hmn⟩ := hmem
    have e : ((p 0, p 1) : ℝ × ℝ) = (p' 0, p' 1) + ((m : ℝ), (n : ℝ)) := by
      have h3 : (((m : ℝ), (n : ℝ)) : ℝ × ℝ) = (p 0 - p' 0, p 1 - p' 1) := hmn
      rw [h3]
      ext <;> simp
    show squeeze w (p 0, p 1) - squeeze w (p' 0, p' 1) ∈ lattice
    rw [e, squeeze_add, add_sub_cancel_left]
    exact ⟨(m, n), rfl⟩
  · obtain ⟨h1, h2⟩ := hinj (spaceSqueeze w p) (spaceSqueeze w p')
      (spaceSqueeze_mem_cross hw hp) (spaceSqueeze_mem_cross hw hp') he
    have h3 : squeeze w (p 0, p 1) - squeeze w (p' 0, p' 1) ∈ lattice := h1
    exact ⟨sub_mem_lattice_of_squeeze_sub_mem hw hp hp' h3, h2⟩

end Skein.KCF
