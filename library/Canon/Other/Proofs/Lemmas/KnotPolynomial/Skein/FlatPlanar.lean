import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.EulerFormula
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Diagram
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Flat codes are planar

If every rational flow on the edges of an oriented code has a potential on the regions beside the
edges, then so has every real circulation, as these take their values in a finite-dimensional
rational space, and the code is planar by Euler's formula.
-/

noncomputable section

namespace Canon

namespace LinkDiagram

open Finset

variable {D : LinkDiagram}

/-- In a flat code a rational circulation has a potential on the faces. -/
theorem exists_potential_of_isFlat (hD : SkeinState.IsFlat D.visitPerm Finset.univ)
    {z : Fin D.numCrossings × Fin 4 → ℚ} (hz : ∀ x, z (D.edge x) = -z x)
    (hz' : ∀ c, ∑ s, z (c, s) = 0) :
    ∃ ψ : Fin D.numCrossings × Fin 4 → ℚ,
      (∀ x, ψ (D.turn (D.edge x)) = ψ x) ∧ ∀ x, ψ (D.edge x) - ψ x = z x := by
  let Z : Fin D.numCrossings × Bool → ℚ := fun w => -z (D.visitIn w)
  have hZ : ∀ w, Z (D.visitPerm w) = z (D.visitOut w) := fun w => by
    simp [Z, visitIn_visitPerm, hz]
  have hsum : ∀ c, z (D.visitIn (c, false)) + z (D.visitIn (c, true)) +
      z (D.visitOut (c, false)) + z (D.visitOut (c, true)) = 0 := fun c => by
    have h := hz' c
    rw [Fin.sum_univ_four] at h
    cases hp : D.isPositive c <;> simp [visitIn, visitOut, inSlot, outSlot, hp] <;> linarith
  obtain ⟨L, -, hL⟩ := hD Z ⟨fun v hv => absurd (mem_univ _) hv, fun c _ => by
    rw [hZ, hZ]
    simp only [Z]
    linarith [hsum c]⟩
  let ψ : Fin D.numCrossings × Fin 4 → ℚ := fun x =>
    if D.isOutgoing x then L (D.visitPerm (D.slotVisit x)) - Z (D.visitPerm (D.slotVisit x))
    else L (D.slotVisit x)
  have hout : ∀ w, ψ (D.visitOut w) = L (D.visitPerm w) - Z (D.visitPerm w) := fun w => by
    simp [ψ, isOutgoing_visitOut]
  have hin : ∀ w, ψ (D.visitIn w) = L w := fun w => by simp [ψ, isOutgoing_visitIn]
  have hedge : ∀ x, ψ (D.edge x) - ψ x = z x := fun x => by
    cases hx : D.isOutgoing x
    · obtain ⟨w, hw⟩ : ∃ w, D.visitPerm w = D.slotVisit x :=
        ⟨_, D.visitPerm.apply_symm_apply _⟩
      have h : x = D.edge (D.visitOut w) := by
        rw [← visitIn_visitPerm, hw, D.visitIn_slotVisit hx]
      rw [h, D.edge_edge, ← visitIn_visitPerm, hin, hout, hw]
      simp [Z]
    · rw [← D.visitOut_slotVisit hx, ← visitIn_visitPerm, hin, hout, hZ]
      ring
  refine ⟨ψ, fun x => ?_, hedge⟩
  suffices ∀ y, ψ (D.turn y) = ψ y + z y by
    rw [this, hz, ← hedge x]
    ring
  rintro ⟨c, s⟩
  obtain ⟨h₁, h₂, h₃⟩ := hL c (mem_univ c)
  have e₀ := hin (c, false)
  have e₁ := hin (c, true)
  have e₂ := hout (c, false)
  have e₃ := hout (c, true)
  have s₁ := hsum c
  rw [hZ] at h₃ e₂ e₃
  simp only [Z] at h₂
  cases hp : D.isPositive c <;>
    simp [visitIn, visitOut, inSlot, outSlot, hp] at h₂ h₃ e₀ e₁ e₂ e₃ s₁ <;>
    fin_cases s <;> simp [UnorientedDiagram.turn] <;> linarith

/-- A flat code is planar. -/
theorem isPlanar_of_isFlat (hD : SkeinState.IsFlat D.visitPerm Finset.univ) :
    D.IsPlanar := by
  classical
  refine UnorientedDiagram.isPlanar_of_exists_potential fun z hz hz' => ?_
  let V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range z)
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range z)
  let b := Module.finBasis ℚ V
  let q : Fin D.numCrossings × Fin 4 → V := fun x => ⟨z x, Submodule.subset_span ⟨x, rfl⟩⟩
  have hq : ∀ x, q (D.edge x) = -q x := fun x => Subtype.ext (hz x)
  have hq' : ∀ c, ∑ s, q (c, s) = 0 := fun c => Subtype.ext (by simpa [q] using hz' c)
  choose ψ hψ₁ hψ₂ using fun i => exists_potential_of_isFlat hD
    (z := fun x => b.repr (q x) i) (fun x => by simp [hq])
    fun c => by simpa using congrArg (fun v => b.repr v i) (hq' c)
  refine ⟨fun x => ∑ i, (ψ i x : ℝ) * (b i : ℝ), fun x => by simp [hψ₁], fun x => ?_⟩
  have h := congrArg Subtype.val (b.sum_repr (q x))
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  rw [show z x = (q x : ℝ) from rfl, ← h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : b.repr (q x) i = ψ i (D.edge x) - ψ i x := (hψ₂ i x).symm
  rw [e, Rat.smul_def]
  push_cast
  ring

end LinkDiagram

end Canon
