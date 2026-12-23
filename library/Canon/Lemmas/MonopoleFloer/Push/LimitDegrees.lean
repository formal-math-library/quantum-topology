/-
Degrees along broken trajectories.
-/
import Canon.Lemmas.MonopoleFloer.GradedCounts
import Canon.Lemmas.MonopoleFloer.Push.Nearby
import Canon.Lemmas.MonopoleFloer.Push.TrajectoryEnds
import Canon.Lemmas.MonopoleFloer.Reducible.Nondegenerate
import Canon.Lemmas.MonopoleFloer.SectionDeriv
import Canon.Lemmas.MonopoleFloer.Signs.KernelBasis

/-!
# Degrees along broken trajectories

The degree falls along each part of a broken trajectory.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}
  (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  {deg : D.BlownUpClass → ℤ} (hdeg : IsDegree D.isLocalFrameOn D.field D.perturbation deg)
  {a b a' b' : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice}

include ha in
/-- Trajectories in the boundary start in the boundary. -/
theorem mem_unstableClasses_of_radius_eq_zero (h : IsTrajectory _ _ _ a b γ)
    (h0 : ∀ t, (γ t).radius = 0) (haS : a ∉ stableClasses _ _ _) : a ∈ unstableClasses _ _ _ := by
  obtain ⟨c, hc, h1⟩ := h.2.2.2.1
  have h2 : c.radius = 0 := tendsto_nhds_unique h1.2.1 (by simp only [h0, tendsto_const_nhds])
  have h3 : c = ⟨c.form, 0, c.spinor⟩ := BlownUp.ext rfl h2 rfl
  have h4 := ha.1 c hc.1
  have h5 := hc.1
  rw [h3] at h4 h5
  have h6 := ((isNondegenerate_reducible_iff D.contMDiff_field D.field_ne_zero D.isTame h5).1
    h4).2.1
  rw [← h3] at h6
  exact ⟨c, hc, h2, h6.lt_of_le (not_lt.1 fun h7 => haS ⟨c, hc, h2, h7⟩)⟩

include ha hdeg

/-- The degree along a trajectory in the boundary. -/
theorem exists_sub_eq_of_radius_eq_zero (h : IsTrajectory _ _ _ a b γ)
    (h0 : ∀ t, (γ t).radius = 0) :
    ∃ n : ℕ, HasReducibleDimension D.isLocalFrameOn D.field D.perturbation γ n ∧
      deg a - boundaryShift _ _ _ a - (deg b - boundaryShift _ _ _ b) = n ∧
      (¬ IsConstantModuloGauge D.isLocalFrameOn D.field γ → 1 ≤ n) := by
  obtain ⟨n, hn⟩ := (exists_hasDimension D.contMDiff_field D.field_ne_zero D.isTame h ha.1).2
  have h1 := hdeg.sub_eq_of_radius_eq_zero h h0 hn
  exact ⟨n, hn, by omega, fun hc => one_le_of_hasDimensionWithin ha h hc (.inr ⟨rfl, h0⟩) hn⟩

/-- The degree along a trajectory which is not from a stable to an unstable class. -/
theorem exists_sub_eq (h : IsTrajectory _ _ _ a b γ)
    (h0 : ¬ (a ∈ stableClasses _ _ _ ∧ b ∈ unstableClasses _ _ _)) :
    ∃ n : ℕ, HasDimension D.isLocalFrameOn D.field D.perturbation γ n ∧ deg a - deg b = n ∧
      (¬ IsConstantModuloGauge D.isLocalFrameOn D.field γ → 1 ≤ n) := by
  obtain ⟨n, hn⟩ := (exists_hasDimension D.contMDiff_field D.field_ne_zero D.isTame h ha.1).1
  exact ⟨n, hn, hdeg.sub_eq h h0 hn, fun hc => one_le_of_hasDimensionWithin ha h hc (.inl rfl) hn⟩

/-- The degree does not rise. -/
theorem degree_le (h : IsTrajectory _ _ _ a b γ)
    (hc : ¬ IsConstantModuloGauge D.isLocalFrameOn D.field γ) : deg b ≤ deg a ∧
      (a ∉ stableClasses _ _ _ ∨ b ∉ unstableClasses _ _ _ → deg b < deg a) := by
  by_cases h0 : a ∈ stableClasses _ _ _ ∧ b ∈ unstableClasses _ _ _
  · obtain ⟨n, -, h1, h2⟩ := exists_sub_eq_of_radius_eq_zero ha hdeg h
      fun t => radius_eq_zero_of_isTrajectory h (.inl h0.1) t
    rw [boundaryShift, if_neg (disjoint_left.1 (disjoint_classes D).2.2 h0.1), boundaryShift,
      if_pos h0.2] at h1
    have := h2 hc
    exact ⟨by omega, fun h3 => (h3.elim (· h0.1) (· h0.2)).elim⟩
  · obtain ⟨n, -, h1, h2⟩ := exists_sub_eq ha hdeg h h0
    have := h2 hc
    exact ⟨by omega, fun _ => by omega⟩

/-- The degree along broken trajectories. -/
theorem Reaches.degree_le {I : Set ℝ} (h : Reaches I a b) : deg b ≤ deg a ∧
    (a ≠ b → a ∉ stableClasses _ _ _ ∨ b ∉ unstableClasses _ _ _ → deg b < deg a) := by
  have key {a b : D.BlownUpClass} (h : Reaches I a b) : deg b ≤ deg a := by
    induction h with
    | refl => exact le_rfl
    | tail _ h h1 =>
      obtain ⟨γ, h, hc, -⟩ := h
      exact (SliceDatum.degree_le ha hdeg h hc).1.trans h1
  refine ⟨key h, fun h0 h1 => ?_⟩
  obtain h1 | h1 := h1
  · obtain rfl | ⟨c, ⟨γ, h2, hc, -⟩, h3⟩ := h.cases_head
    · exact absurd rfl h0
    · exact (key h3).trans_lt ((SliceDatum.degree_le ha hdeg h2 hc).2 (.inl h1))
  · obtain rfl | ⟨c, h3, γ, h2, hc, -⟩ := h.cases_tail
    · exact absurd rfl h0
    · exact ((SliceDatum.degree_le ha hdeg h2 hc).2 (.inr h1)).trans_le (key h3)

/-- The degree along broken trajectories in the boundary. -/
theorem Reaches.degree_le_of_boundary (h : Reaches {0} a b) :
    deg b - boundaryShift _ _ _ b ≤ deg a - boundaryShift _ _ _ a ∧
      (a ≠ b → deg b - boundaryShift _ _ _ b < deg a - boundaryShift _ _ _ a) := by
  have h1 {a b : D.BlownUpClass} {γ} (h : IsTrajectory _ _ _ a b γ)
      (hc : ¬ IsConstantModuloGauge D.isLocalFrameOn D.field γ)
      (h0 : ∀ t, (γ t).radius ∈ ({0} : Set ℝ)) :
      deg b - boundaryShift _ _ _ b < deg a - boundaryShift _ _ _ a := by
    obtain ⟨n, -, h1, h2⟩ := exists_sub_eq_of_radius_eq_zero ha hdeg h h0
    have := h2 hc
    omega
  have key {a b : D.BlownUpClass} (h : Reaches {0} a b) :
      deg b - boundaryShift _ _ _ b ≤ deg a - boundaryShift _ _ _ a := by
    induction h with
    | refl => exact le_rfl
    | tail _ h h2 =>
      obtain ⟨γ, h, hc, h0⟩ := h
      exact (h1 h hc h0).le.trans h2
  refine ⟨key h, fun h0 => ?_⟩
  obtain rfl | ⟨c, ⟨γ, h2, hc, h4⟩, h3⟩ := h.cases_head
  · exact absurd rfl h0
  · exact (key h3).trans_lt (h1 h2 hc h4)

/-- Limits of rigid trajectories off the boundary are not broken. -/
theorem unbroken_of_sub_le_one (haS : a ∉ stableClasses _ _ _) (hbU : b ∉ unstableClasses _ _ _)
    (hab : deg a - deg b ≤ 1) (h₁ : Reaches univ a a') (h : IsTrajectory _ _ _ a' b' γ)
    (hc : ¬ IsConstantModuloGauge D.isLocalFrameOn D.field γ) (h₂ : Reaches univ b' b) :
    a' = a ∧ b' = b ∧ HasDimension D.isLocalFrameOn D.field D.perturbation γ 1 ∧
      ∀ t, 0 < (γ t).radius := by
  have h3 := Reaches.degree_le ha hdeg h₁
  have h4 := Reaches.degree_le ha hdeg h₂
  have h5 := degree_le ha hdeg h hc
  obtain rfl | h6 := eq_or_ne a a'
  · have h7 := h5.2 (.inl haS)
    obtain rfl | h8 := eq_or_ne b' b
    · obtain ⟨n, hn, h9, h10⟩ := exists_sub_eq ha hdeg h fun h => haS h.1
      have h11 := h10 hc
      obtain rfl : n = 1 := by omega
      refine ⟨rfl, rfl, hn, ?_⟩
      by_contra h12
      have h0 (t : ℝ) : (γ t).radius = 0 := ((h.2.1 t).2.1.eq_of_not_lt fun h13 => h12 fun s =>
        h.radius_pos D.contMDiff_field D.field_ne_zero D.isTame h13 s).symm
      obtain ⟨m, -, h13, h14⟩ := exists_sub_eq_of_radius_eq_zero ha hdeg h h0
      have h15 := h14 hc
      rw [boundaryShift, if_pos (mem_unstableClasses_of_radius_eq_zero ha h h0 haS), boundaryShift,
        if_neg hbU] at h13
      omega
    · have := h4.2 h8 (.inr hbU)
      omega
  · have := h3.2 h6 (.inl haS)
    obtain rfl | h8 := eq_or_ne b' b
    · have := h5.2 (.inr hbU)
      omega
    · have := h4.2 h8 (.inr hbU)
      omega

/-- Limits of rigid trajectories in the boundary are not broken. -/
theorem unbroken_of_boundary {m : ℕ}
    (hab : deg a - boundaryShift _ _ _ a - (deg b - boundaryShift _ _ _ b) ≤ m)
    (h₁ : Reaches {0} a a') (h : IsTrajectory _ _ _ a' b' γ) (h0 : ∀ t, (γ t).radius = 0)
    (hm : ∀ n, HasReducibleDimension D.isLocalFrameOn D.field D.perturbation γ n → m ≤ n)
    (h₂ : Reaches {0} b' b) : a' = a ∧ b' = b ∧
      HasReducibleDimension D.isLocalFrameOn D.field D.perturbation γ m := by
  have h3 := Reaches.degree_le_of_boundary ha hdeg h₁
  have h4 := Reaches.degree_le_of_boundary ha hdeg h₂
  obtain ⟨n, hn, h5, -⟩ := exists_sub_eq_of_radius_eq_zero ha hdeg h h0
  have h6 := hm n hn
  obtain rfl : a = a' := by
    by_contra h7
    have := h3.2 h7
    omega
  obtain rfl : b' = b := by
    by_contra h7
    have := h4.2 h7
    omega
  obtain rfl : m = n := by omega
  exact ⟨rfl, rfl, hn⟩

/-- The degree along a broken trajectory to a class in the boundary. -/
theorem sub_boundaryShift_lt (haS : a ∉ stableClasses _ _ _) (h : Reaches univ a a')
    (h' : a' ∈ stableClasses _ _ _ ∨ a' ∈ unstableClasses _ _ _) :
    deg a' - boundaryShift _ _ _ a' < deg a := by
  have h1 := Reaches.degree_le ha hdeg h
  obtain h' | h' := h'
  · have := h1.2 (fun h => haS (h ▸ h')) (.inl haS)
    rw [boundaryShift, if_neg (disjoint_left.1 (disjoint_classes D).2.2 h')]
    omega
  · rw [boundaryShift, if_pos h']
    omega

/-- The degree along a broken trajectory from a class in the boundary. -/
theorem sub_boundaryShift_le (h : Reaches univ b' b) :
    deg b - boundaryShift _ _ _ b ≤ deg b' - boundaryShift _ _ _ b' := by
  have h1 := Reaches.degree_le ha hdeg h
  rw [boundaryShift, boundaryShift]
  split_ifs with h2 h3 h3
  · omega
  · omega
  · have := h1.2 (fun h => h2 (h ▸ h3)) (.inr h2)
    omega
  · omega

variable {p : D.Slice} {σ : BlownUp D.Slice → ℂ}
  (hσ : IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ)
include hσ

omit ha hdeg in
/-- The zeros of generic sections lie in dimension two at least. -/
theorem two_le_of_eq_zero (h : IsTrajectory _ _ _ a b γ) (h0 : σ (γ 0) = 0)
    {T : Set (ℝ → Tangent D.Slice)}
    (hT : T = univ ∧ (∃ t, 0 < (γ t).radius) ∨ T = boundaryVariations ∧ ∀ t, (γ t).radius = 0)
    {n : ℕ} (hn : HasDimensionWithin D.isLocalFrameOn D.field D.perturbation T γ n) : 2 ≤ n := by
  have h1 := hσ.2 a b γ h h0
  have h2 : IsTransverseAt D.isLocalFrameOn D.field D.perturbation σ T γ := by
    obtain ⟨rfl, -⟩ | ⟨rfl, hT⟩ := hT
    exacts [h1.1, h1.2 hT]
  by_contra h3
  exact hσ.1.not_isTransverseAt _ _ _ (h.2.1 0).1 hn (by omega) h0 h2

/-- The degree along a trajectory at whose time zero the section vanishes. -/
theorem degree_le_of_eq_zero (h : IsTrajectory _ _ _ a b γ) (h0 : σ (γ 0) = 0) :
    (∀ t, 0 < (γ t).radius) ∧ a ∉ stableClasses _ _ _ ∧ b ∉ unstableClasses _ _ _ ∧
        (∃ n : ℕ, 2 ≤ n ∧ deg a - deg b = n ∧
          HasDimension D.isLocalFrameOn D.field D.perturbation γ n) ∨
      (a ∈ stableClasses _ _ _ ∨ a ∈ unstableClasses _ _ _) ∧
        2 ≤ deg a - boundaryShift _ _ _ a - (deg b - boundaryShift _ _ _ b) := by
  by_cases h1 : ∃ t, 0 < (γ t).radius
  · obtain ⟨t, ht⟩ := h1
    have h2 : a ∉ stableClasses _ _ _ := fun h2 =>
      ht.ne' (radius_eq_zero_of_isTrajectory h (.inl h2) t)
    obtain ⟨n, hn, h3, -⟩ := exists_sub_eq ha hdeg h fun h => h2 h.1
    exact .inl ⟨h.radius_pos D.contMDiff_field D.field_ne_zero D.isTame ht, h2, fun h2 =>
      ht.ne' (radius_eq_zero_of_isTrajectory h (.inr h2) t), n,
      two_le_of_eq_zero hσ h h0 (.inl ⟨rfl, t, ht⟩) hn, h3, hn⟩
  · have h0' (t : ℝ) : (γ t).radius = 0 :=
      ((h.2.1 t).2.1.eq_of_not_lt fun h2 => h1 ⟨t, h2⟩).symm
    obtain ⟨n, hn, h3, -⟩ := exists_sub_eq_of_radius_eq_zero ha hdeg h h0'
    have := two_le_of_eq_zero hσ h h0 (.inr ⟨rfl, h0'⟩) hn
    exact .inr ⟨or_iff_not_imp_left.2 (mem_unstableClasses_of_radius_eq_zero ha h h0'), by omega⟩

/-- Limits of cut trajectories off the boundary are not broken. -/
theorem unbroken_of_eq_zero (haS : a ∉ stableClasses _ _ _) (hbU : b ∉ unstableClasses _ _ _)
    (hab : deg a - deg b ≤ 2) (h₁ : Reaches univ a a') (h : IsTrajectory _ _ _ a' b' γ)
    (h0 : σ (γ 0) = 0) (h₂ : Reaches univ b' b) :
    a' = a ∧ b' = b ∧ HasDimension D.isLocalFrameOn D.field D.perturbation γ 2 ∧
      ∀ t, 0 < (γ t).radius := by
  have h3 := Reaches.degree_le ha hdeg h₁
  have h4 := Reaches.degree_le ha hdeg h₂
  obtain ⟨h5, h6, h7, n, h8, h9, h10⟩ | ⟨h5, h6⟩ := degree_le_of_eq_zero ha hdeg hσ h h0
  · obtain rfl : a = a' := by
      by_contra h11
      have := h3.2 h11 (.inl haS)
      omega
    obtain rfl : b' = b := by
      by_contra h11
      have := h4.2 h11 (.inr hbU)
      omega
    obtain rfl : n = 2 := by omega
    exact ⟨rfl, rfl, h10, h5⟩
  · have h7 := sub_boundaryShift_lt ha hdeg haS h₁ h5
    have h8 := sub_boundaryShift_le ha hdeg h₂
    rw [boundaryShift, if_neg hbU] at h8
    omega

/-- Limits of trajectories to the second lift of a class have no zeros. -/
theorem ne_zero_of_sub_le_one (haS : a ∉ stableClasses _ _ _) (hab : deg a - deg b ≤ 1)
    (h₁ : Reaches univ a a') (h : IsTrajectory _ _ _ a' b' γ) (h₂ : Reaches univ b' b) :
    σ (γ 0) ≠ 0 := fun h0 => by
  have h3 := Reaches.degree_le ha hdeg h₁
  have h4 := Reaches.degree_le ha hdeg h₂
  obtain ⟨-, -, -, n, h8, h9, -⟩ | ⟨h5, h6⟩ := degree_le_of_eq_zero ha hdeg hσ h h0
  · omega
  · have h7 := sub_boundaryShift_lt ha hdeg haS h₁ h5
    have h8 := sub_boundaryShift_le ha hdeg h₂
    have h9 : boundaryShift _ _ _ b ≤ 1 := by rw [boundaryShift]; split_ifs <;> omega
    omega

omit hσ in
/-- Limits of rigid trajectories to the second lift of a class are constant. -/
theorem isConstantModuloGauge_of_sub_le_zero (haS : a ∉ stableClasses _ _ _)
    (hab : deg a - deg b ≤ 0) (h₁ : Reaches univ a a') (h : IsTrajectory _ _ _ a' b' γ)
    (h₂ : Reaches univ b' b) : IsConstantModuloGauge D.isLocalFrameOn D.field γ ∧ a' = a := by
  have h3 := Reaches.degree_le ha hdeg h₁
  have h4 := Reaches.degree_le ha hdeg h₂
  by_cases hc : IsConstantModuloGauge D.isLocalFrameOn D.field γ
  · refine ⟨hc, ?_⟩
    obtain ⟨rfl, -⟩ := exists_eq_const h hc
    by_contra h5
    have := h3.2 (Ne.symm h5) (.inl haS)
    omega
  · have h5 := degree_le ha hdeg h hc
    obtain rfl | h6 := eq_or_ne a a'
    · have := h5.2 (.inl haS)
      omega
    · have := h3.2 h6 (.inl haS)
      omega

end FurtherProofs.MonopoleKnot.SliceDatum
