/-
The complex structures of the moduli space of flat connections vary over Teichmüller space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Automorphism
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.Coordinates
import Canon.Lemmas.FurtherProofs.HitchinFlatness.TwistVector

/-!
# The complex structures vary

The complex structures that the points of Teichmüller space put on the moduli space are not all the
same: the derivative of the complex structure along some path is not zero.  Otherwise every Dehn
twist that fixes a class would act by an isometry on the tangent space there, but for some of them
the differential is unipotent and not the identity.

## Main result

* `Supplements.exists_complexStructureVariation_ne_zero`
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn FurtherProofs.HitchinFlatness
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace Supplements

variable {g n : ℕ} {d : ZMod n}

/-- When the derivative of the complex structure along all paths is zero, the complex structures of
all points of Teichmüller space are the same. -/
theorem complexStructure_eq_of_variation_eq_zero (Q : QuantumModuli g n d)
    (h0 : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t m Y, Q.complexStructureVariation c hc t m Y = 0)
    {h h' : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    (hh' : IsTeichmullerPoint h') (m : irreducibleModuli g n d)
    (Y : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    Q.complexStructure h hh m Y = Q.complexStructure h' hh' m Y := by
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  have hc := C.isSmoothMarkingCurve_line (C.coord h) (C.coord h' - C.coord h)
  have h1 := is_const_of_deriv_eq_zero
    (f := fun τ => Q.complexStructure (C.lift (C.coord h + τ • (C.coord h' - C.coord h)))
      (hc.1 τ) m Y)
    ((contDiff_complexStructure (hasHolomorphicFamilies_charted Q.toPrequantumModuli) hc.1 hc.2 m
      Y).differentiable (by simp)) (fun t => h0 _ hc t m Y) 0 1
  have e0 := Marking.sameMarkedStructure_symm (C.same_lift_coord h hh)
  have e1 := Marking.sameMarkedStructure_symm (C.same_lift_coord h' hh')
  rw [complexStructure_congr Q e0, complexStructure_congr Q e1]
  simpa using h1

/-- **The complex structures vary**, when some irreducible representation is trivial on the first
curve of a handle and commutes with a velocity on the second. -/
theorem exists_complexStructureVariation_ne_zero (Q : QuantumModuli g n d)
    {ρ : IrreducibleRep g n d} {i : Fin g} (h0 : tuple ρ (i, 0) = 1) {X : skewTraceFree n}
    (hX : adjointAction ρ (FreeGroup.of (i, 1)) X = X) (hne : X ≠ 0) :
    ∃ c, ∃ hc : IsSmoothMarkingCurve c, ∃ t m Y, Q.complexStructureVariation c hc t m Y ≠ 0 := by
  by_contra! hJ
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  obtain ⟨α, hm, v, w, hw, hv, hw'⟩ := exists_twist_eq_add Q h0 hX hne
  have hh := C.isTeichmullerPoint_lift 0
  have hh' := Marking.isTeichmullerPoint_comp hh α
  have h1 := form_dPrecomp Q α ρ.toModuli v (Q.complexStructure _ hh ρ.toModuli w)
  rw [dPrecomp_complexStructure Q α hh hh', hv, hw', hm,
    complexStructure_eq_of_variation_eq_zero Q hJ hh' hh] at h1
  have h2 : Q.form ρ.toModuli (v + w) (Q.complexStructure _ hh ρ.toModuli w) =
      Q.form ρ.toModuli v (Q.complexStructure _ hh ρ.toModuli w) +
        Q.form ρ.toModuli w (Q.complexStructure _ hh ρ.toModuli w) := by
    let := Q.charted
    exact congrArg (fun A : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ => A _)
      (map_add (Q.symplecticForm ρ.toModuli) v w)
  exact (form_complexStructure_pos Q _ hh ρ.toModuli hw).ne' (by linarith)

end Supplements

end
