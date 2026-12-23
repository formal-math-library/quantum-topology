/-
The degrees of signed counts of trajectories.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.EarlyEnds
import Canon.Lemmas.MonopoleFloer.Complex.Unfolding
import Canon.Lemmas.MonopoleFloer.Degree
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Datum

/-!
# Signed counts and degrees

The signed counts of the differentials of monopole Floer theory lower the degree by one, those of the
section of a basepoint by two.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.isGradedCount`: the counts lower the degree.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer

noncomputable section

namespace MonopoleFloer

/-- A signed count which is not zero has a member. -/
theorem nonempty_of_signedCount_ne_zero {α : Type*} {S : Set α} {R : α → ℤ → Prop}
    (h : signedCount S R ≠ 0) : S.Nonempty := by
  refine nonempty_iff_ne_empty.2 fun h0 => h ?_
  rw [h0, signedCount, if_pos finite_empty, finsum_mem_empty]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} (d : OrientationData he u q)
  {a b : CriticalClass he u q}

/-- A count of rigid trajectories in the boundary which is not zero has a member. -/
theorem nonempty_of_integralRigidReducible_ne_zero (h : integralRigidReducible d a b ≠ 0) :
    (rigidReducibleTrajectories he u q a b).Nonempty := by
  unfold integralRigidReducible at h
  split_ifs at h
  · exact nonempty_of_signedCount_ne_zero (right_ne_zero_of_mul h)
  · exact nonempty_of_signedCount_ne_zero h
  · exact nonempty_of_signedCount_ne_zero (neg_ne_zero.1 h)
  · exact nonempty_of_signedCount_ne_zero h

/-- A count of cut trajectories in the boundary which is not zero has a member. -/
theorem nonempty_of_integralCutReducible_ne_zero {p : Y}
    {σ : {σ : BlownUp Y → ℂ // IsGenericSection he u q p σ}}
    (h : integralCutReducible d σ a b ≠ 0) :
    (cutReducibleTrajectories he u q σ a b).Nonempty := by
  unfold integralCutReducible at h
  split_ifs at h
  · exact nonempty_of_signedCount_ne_zero (right_ne_zero_of_mul h)
  all_goals exact nonempty_of_signedCount_ne_zero h

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- **The signed counts lower the degree** by one and by two. -/
theorem isGradedCount {deg : D.BlownUpClass → ℤ}
    (hdeg : IsDegree D.isLocalFrameOn D.field D.perturbation deg) (d : D.OrientationData)
    {p : D.Slice} (σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ}) :
    IsGradedCount (irreducibleClasses D.isLocalFrameOn D.field D.perturbation) (stableClasses _ _ _)
      (unstableClasses _ _ _) deg 1 (integralRigid d) (integralRigidReducible d) ∧
    IsGradedCount (irreducibleClasses D.isLocalFrameOn D.field D.perturbation) (stableClasses _ _ _)
      (unstableClasses _ _ _) deg 2 (integralCut d σ) (integralCutReducible d σ) := by
  obtain ⟨hOS, -, hSU⟩ := disjoint_classes D
  rw [disjoint_left] at hOS hSU
  have hS {x : D.BlownUpClass} (hx : x ∈ irreducibleClasses _ _ _ ∪ unstableClasses _ _ _) :
      x ∉ stableClasses _ _ _ := hx.elim (hOS ·) fun h h' => hSU h' h
  have h0 {x y : D.BlownUpClass} (hx : x ∈ stableClasses _ _ _) {γ : ℝ → BlownUp D.Slice} {n : ℕ}
      (h1 : IsTrajectory _ _ _ x y γ) (h2 : ∀ t, (γ t).radius = 0)
      (h3 : HasReducibleDimension D.isLocalFrameOn D.field D.perturbation γ n) :
      deg x - deg y = n - boundaryShift _ _ _ y := by
    rw [hdeg.sub_eq_of_radius_eq_zero h1 h2 h3, boundaryShift, if_neg (hSU hx), add_zero]
  refine ⟨⟨fun x y hx hy h => ?_, fun x y hx hy h => ?_, fun x y hx hy h => ?_⟩,
    ⟨fun x y hx hy h => ?_, fun x y hx hy h => ?_, fun x y hx hy h => ?_⟩⟩
  · rw [integralRigid, if_neg fun h => hS hx h.1] at h
    obtain ⟨-, γ, h1, -, h2, -⟩ := nonempty_of_signedCount_ne_zero h
    have h3 := hdeg.sub_eq h1 (fun h => hS hx h.1) h2
    push_cast at h3
    omega
  · obtain ⟨-, γ, h1, -, h2, h3, -⟩ := nonempty_of_integralRigidReducible_ne_zero d h
    have h4 := h0 hx h1 h2 h3
    rw [boundaryShift, if_neg (hSU hy)] at h4
    push_cast at h4
    omega
  · obtain ⟨-, γ, h1, -, h2, h3, -⟩ := nonempty_of_integralRigidReducible_ne_zero d h
    have h4 := h0 hx h1 h2 h3
    rw [boundaryShift, if_pos hy] at h4
    push_cast at h4
    omega
  · rw [integralCut, if_neg fun h => hS hx h.1] at h
    obtain ⟨-, γ, h1, h2, -⟩ := nonempty_of_signedCount_ne_zero h
    have h3 := hdeg.sub_eq h1 (fun h => hS hx h.1) h2
    push_cast at h3
    omega
  · obtain ⟨-, γ, h1, h2, h3, -⟩ := nonempty_of_integralCutReducible_ne_zero d h
    have h4 := h0 hx h1 h2 h3
    rw [boundaryShift, if_neg (hSU hy)] at h4
    push_cast at h4
    omega
  · obtain ⟨-, γ, h1, h2, h3, -⟩ := nonempty_of_integralCutReducible_ne_zero d h
    have h4 := h0 hx h1 h2 h3
    rw [boundaryShift, if_pos hy] at h4
    push_cast at h4
    omega

end FurtherProofs.MonopoleKnot.SliceDatum
