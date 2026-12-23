import Canon.Lemmas.Links3.RicciFlow.CylinderCloseness
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Closeness

/-!
# Closeness to the round cylinder

The condition `Riemannian.Neck.IsNearCylinder` of the proofs is that a metric is close to the round
cylinder together with its first two derivatives, on an open set that does not contain the origin.
It takes the derivatives in coordinates.

* `Published3.Links.CylinderCloseness.exists_isCloseToCylinder`
* `Published3.Links.CylinderCloseness.exists_isNearCylinder`
-/

open Riemannian.Neck

namespace Published3.Links.CylinderCloseness

variable {g : EuclideanSpace ℝ (Fin 3) →
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
  {U : Set (EuclideanSpace ℝ (Fin 3))} {ε : ℝ}

/-- The condition of the proofs in terms of the derivatives up to the order two. -/
private theorem isNearCylinder_iff : IsNearCylinder g U ε ↔
    Riemannian.IsMetricOn g U ∧ 0 ∉ U ∧ ∀ x ∈ U, x ≠ 0 → ContDiffAt ℝ (2 : ℕ) g x ∧ ∀ j ≤ 2,
      ‖x‖ ^ (j + 2) * ‖iteratedFDeriv ℝ j (fun z => g z - RicciFlow.roundCylinder z) x‖ ≤ ε := by
  have key (hg : Riemannian.IsMetricOn g U) (h0 : 0 ∉ U) {x} (hx : x ∈ U) :=
    norm_iteratedFDeriv_sub_eq_dist hg.isOpen hx (fun _ => hg.contDiffAt) fun w hw =>
      isMetricOn_cylinder.contDiffAt (ne_of_mem_of_not_mem hw h0)
  constructor
  · intro h
    have h0 : 0 ∉ U := fun h' => h.ne_zero 0 h' rfl
    refine ⟨h.isMetricOn, h0, fun x hx _ =>
      ⟨contDiffAt_infty.1 (h.isMetricOn.contDiffAt hx) 2, fun j hj => ?_⟩⟩
    obtain ⟨h₀, h₁, h₂⟩ := key h.isMetricOn h0 hx
    interval_cases j
    · exact h₀ ▸ h.close₀ x hx
    · exact h₁ ▸ h.close₁ x hx
    · exact h₂ ▸ h.close₂ x hx
  · rintro ⟨hg, h0, h⟩
    have hne (x) (hx : x ∈ U) : x ≠ 0 := ne_of_mem_of_not_mem hx h0
    exact ⟨hg, hne, fun x hx => (key hg h0 hx).1 ▸ (h x hx (hne x hx)).2 0 (by simp),
      fun x hx => (key hg h0 hx).2.1 ▸ (h x hx (hne x hx)).2 1 (by simp),
      fun x hx => (key hg h0 hx).2.2 ▸ (h x hx (hne x hx)).2 2 le_rfl⟩

/-- **Closeness to the cylinder.**  A metric that satisfies the condition of the proofs is close to
the cylinder with two derivatives, with an error that is larger by a constant factor. -/
theorem exists_isCloseToCylinder : ∃ C, 0 ≤ C ∧
    ∀ (g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) U ε,
      IsNearCylinder g U ε → RicciFlow.IsCloseToCylinder g U 2 (C * ε) := by
  obtain ⟨C, hC0, hC⟩ := RicciFlow.exists_isCloseToCylinder 3 2
  exact ⟨C, hC0, fun g U ε h => hC g U ε (isNearCylinder_iff.1 h).2.2⟩

/-- A smooth metric on an open set without the origin that is close to the cylinder with two
derivatives satisfies the condition of the proofs, with an error that is larger by a constant
factor. -/
theorem exists_isNearCylinder : ∃ C, 0 ≤ C ∧
    ∀ (g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) U ε,
      Riemannian.IsMetricOn g U → 0 ∉ U → RicciFlow.IsCloseToCylinder g U 2 ε →
        IsNearCylinder g U (C * ε) := by
  obtain ⟨C, hC0, hC⟩ := RicciFlow.exists_norm_iteratedFDeriv_le 3 2
  exact ⟨C, hC0, fun g U ε hg h0 h => isNearCylinder_iff.2 ⟨hg, h0, fun y hy hy0 =>
    ⟨(h y hy hy0).1, hC g U ε h y hy hy0⟩⟩⟩

end Published3.Links.CylinderCloseness
