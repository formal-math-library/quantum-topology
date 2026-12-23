/-
Collars of the boundary circles of the annulus with holes.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold3.HoledAnnulus
import Canon.Lemmas.FurtherProofs.GraphManifold.Collar

/-!
# Collars of the boundary circles

Each boundary circle of the annulus with holes has a collar of concentric circles in it.

## Main definitions

* `Published3.collarCircle n i s`: the circle of the collar with the parameter `s`, between `1` and
  `5/4`; for `s = 1` it is the boundary circle.
-/

open Metric Set Manifold3
open scoped Manifold

noncomputable section

namespace Published3

/-- The circles of the collars of the boundary circles of the annulus with `n` holes, `1 ≤ s ≤ 5/4`:
they are concentric to the boundary circle and lie in the annulus with holes. -/
def collarCircle (n : ℕ) : Fin (n + 2) → ℝ → Circle → ℂ :=
  Fin.cases (fun s u => ((2 * (2 - s) : ℝ) : ℂ) * u)
    (Fin.cases (fun s u => ((1 / 4 * s : ℝ) : ℂ) * (u⁻¹ : Circle))
      fun j s u => holeCentre n j + ((HoledAnnulus.radius n * s : ℝ) : ℂ) * (u⁻¹ : Circle))

/-- The collar starts at the boundary circle. -/
theorem collarCircle_one (n : ℕ) (i : Fin (n + 2)) (u : Circle) :
    collarCircle n i 1 u = boundaryCircle n i u := by
  induction i using Fin.cases with
  | zero =>
    show ((2 * (2 - 1) : ℝ) : ℂ) * u = ((2 : ℝ) : ℂ) * u
    norm_num
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      show ((1 / 4 * 1 : ℝ) : ℂ) * (u⁻¹ : Circle) = ((1 / 4 : ℝ) : ℂ) * (u⁻¹ : Circle)
      norm_num
    | succ j =>
      show holeCentre n j + ((HoledAnnulus.radius n * 1 : ℝ) : ℂ) * (u⁻¹ : Circle) =
        holeCentre n j + ((1 / (4 * n) : ℝ) : ℂ) * (u⁻¹ : Circle)
      rw [mul_one, HoledAnnulus.radius]

/-- The circles are continuous, also in the parameter of the collar. -/
theorem continuous_collarCircle (n : ℕ) (i : Fin (n + 2)) :
    Continuous fun x : ℝ × Circle => collarCircle n i x.1 x.2 := by
  induction i using Fin.cases with
  | zero =>
    show Continuous fun x : ℝ × Circle => ((2 * (2 - x.1) : ℝ) : ℂ) * x.2
    fun_prop
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      show Continuous fun x : ℝ × Circle => ((1 / 4 * x.1 : ℝ) : ℂ) * (x.2⁻¹ : Circle)
      fun_prop
    | succ j =>
      show Continuous fun x : ℝ × Circle =>
        holeCentre n j + ((HoledAnnulus.radius n * x.1 : ℝ) : ℂ) * (x.2⁻¹ : Circle)
      fun_prop

/-- The circles of a collar are disjoint simple closed curves. -/
theorem collarCircle_inj {n : ℕ} {i : Fin (n + 2)} {s s' : ℝ} {u u' : Circle}
    (hs : s ∈ Icc (1 : ℝ) (5 / 4)) (hs' : s' ∈ Icc (1 : ℝ) (5 / 4))
    (h : collarCircle n i s u = collarCircle n i s' u') : s = s' ∧ u = u' := by
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨h3, h4⟩ := hs'
  induction i using Fin.cases with
  | zero =>
    obtain ⟨e, e'⟩ := FurtherProofs.GraphManifold.eq_of_mul_circle_eq (by linarith)
      (by linarith) (show ((2 * (2 - s) : ℝ) : ℂ) * u = ((2 * (2 - s') : ℝ) : ℂ) * u' from h)
    exact ⟨by linarith, e'⟩
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      obtain ⟨e, e'⟩ := FurtherProofs.GraphManifold.eq_of_mul_circle_eq (by linarith)
        (by linarith) (show ((1 / 4 * s : ℝ) : ℂ) * (u⁻¹ : Circle) =
          ((1 / 4 * s' : ℝ) : ℂ) * (u'⁻¹ : Circle) from h)
      exact ⟨by linarith, inv_injective e'⟩
    | succ j =>
      have hr := HoledAnnulus.radius_pos j
      obtain ⟨e, e'⟩ := FurtherProofs.GraphManifold.eq_of_mul_circle_eq (by nlinarith)
        (by nlinarith) (add_left_cancel (show holeCentre n j +
          ((HoledAnnulus.radius n * s : ℝ) : ℂ) * (u⁻¹ : Circle) =
          holeCentre n j + ((HoledAnnulus.radius n * s' : ℝ) : ℂ) * (u'⁻¹ : Circle) from h))
      exact ⟨mul_left_cancel₀ hr.ne' e, inv_injective e'⟩

/-- The norm of a real multiple of a unit complex number. -/
private theorem norm_mul_circle {r : ℝ} (hr : 0 ≤ r) (u : Circle) : ‖(r : ℂ) * u‖ = r := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

/-- The interior points of the annulus with holes. -/
theorem mem_interior_holedAnnulus_iff {n : ℕ} {z : ℂ} : z ∈ interior (holedAnnulus n) ↔
    (1 / 4 < ‖z‖ ∧ ‖z‖ < 2) ∧ ∀ j : Fin n, HoledAnnulus.radius n < ‖z - holeCentre n j‖ := by
  have h1 : ∀ (c : ℂ) {r : ℝ}, 0 < r → interior (ball c r)ᶜ = (closedBall c r)ᶜ := fun c r hr => by
    rw [interior_compl, closure_ball c hr.ne']
  have h2 : holedAnnulus n = closedBall 0 2 ∩ (ball 0 (1 / 4))ᶜ ∩
      ⋂ j : Fin n, (ball (holeCentre n j) (HoledAnnulus.radius n))ᶜ := by
    rw [holedAnnulus, sdiff_eq, sdiff_eq, compl_iUnion]
    rfl
  rw [h2, interior_inter, interior_inter, interior_iInter_of_finite,
    interior_closedBall _ two_ne_zero, h1 _ (by norm_num),
    iInter_congr fun j : Fin n => h1 (holeCentre n j) (HoledAnnulus.radius_pos j)]
  simp only [mem_inter_iff, mem_ball_zero_iff, mem_compl_iff, not_le, mem_iInter, mem_closedBall,
    dist_eq_norm, sub_zero]
  rw [and_comm (a := ‖z‖ < 2)]

/-- The circles of the collars other than the boundary circles lie in the interior. -/
theorem collarCircle_mem_interior {n : ℕ} (i : Fin (n + 2)) {s : ℝ} (hs : s ∈ Ioc (1 : ℝ) (5 / 4))
    (u : Circle) : collarCircle n i s u ∈ interior (holedAnnulus n) := by
  obtain ⟨h1, h2⟩ := hs
  rw [mem_interior_holedAnnulus_iff]
  induction i using Fin.cases with
  | zero =>
    show (1 / 4 < ‖((2 * (2 - s) : ℝ) : ℂ) * u‖ ∧ ‖((2 * (2 - s) : ℝ) : ℂ) * u‖ < 2) ∧ ∀ j : Fin n,
      HoledAnnulus.radius n < ‖((2 * (2 - s) : ℝ) : ℂ) * u - holeCentre n j‖
    have h3 := norm_mul_circle (r := 2 * (2 - s)) (by linarith) u
    refine ⟨⟨by rw [h3]; linarith, by rw [h3]; linarith⟩, fun j => ?_⟩
    have h4 := norm_sub_norm_le (((2 * (2 - s) : ℝ) : ℂ) * u) (holeCentre n j)
    have h5 := (norm_holeCentre_bounds n j).2
    have h6 := HoledAnnulus.radius_le j
    rw [h3] at h4
    linarith
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      show (1 / 4 < ‖((1 / 4 * s : ℝ) : ℂ) * (u⁻¹ : Circle)‖ ∧
        ‖((1 / 4 * s : ℝ) : ℂ) * (u⁻¹ : Circle)‖ < 2) ∧ ∀ j : Fin n,
        HoledAnnulus.radius n < ‖((1 / 4 * s : ℝ) : ℂ) * (u⁻¹ : Circle) - holeCentre n j‖
      have h3 := norm_mul_circle (r := 1 / 4 * s) (by linarith) u⁻¹
      refine ⟨⟨by rw [h3]; linarith, by rw [h3]; linarith⟩, fun j => ?_⟩
      have h4 := norm_sub_norm_le (holeCentre n j) (((1 / 4 * s : ℝ) : ℂ) * (u⁻¹ : Circle))
      have h5 := (norm_holeCentre_bounds n j).1
      have h6 := HoledAnnulus.radius_le j
      rw [h3, norm_sub_rev] at h4
      have h7 : HoledAnnulus.radius n = 1 / (4 * (n : ℝ)) := rfl
      linarith
    | succ j =>
      have hr := HoledAnnulus.radius_pos j
      set z : ℂ := holeCentre n j + ((HoledAnnulus.radius n * s : ℝ) : ℂ) * (u⁻¹ : Circle) with hz
      show (1 / 4 < ‖z‖ ∧ ‖z‖ < 2) ∧ ∀ k : Fin n, HoledAnnulus.radius n < ‖z - holeCentre n k‖
      have h3 : ‖z - holeCentre n j‖ = HoledAnnulus.radius n * s := by
        rw [hz, add_sub_cancel_left]
        exact norm_mul_circle (by positivity) _
      refine ⟨HoledAnnulus.norm_bounds_of_near (j := j) (z := z) (by rw [h3]; nlinarith),
        fun k => ?_⟩
      rcases eq_or_ne k j with rfl | hk
      · rw [h3]
        nlinarith
      · have h5 := HoledAnnulus.five_halves_radius_lt hk
        have h6 := norm_sub_le_norm_sub_add_norm_sub (holeCentre n k) z (holeCentre n j)
        rw [norm_sub_rev (holeCentre n k) z] at h6
        nlinarith

/-- The collars lie in the annulus with holes. -/
theorem collarCircle_mem {n : ℕ} (i : Fin (n + 2)) {s : ℝ} (hs : s ∈ Icc (1 : ℝ) (5 / 4))
    (u : Circle) : collarCircle n i s u ∈ holedAnnulus n := by
  rcases hs.1.eq_or_lt with rfl | h
  · exact collarCircle_one n i u ▸ (boundaryCircle n i u).2
  · exact interior_subset (collarCircle_mem_interior i ⟨h, hs.2⟩ u)

/-- A point of the annulus with holes off the boundary circles is an interior point. -/
theorem exists_boundaryCircle_of_notMem_interior {n : ℕ} {z : ℂ} (hz : z ∈ holedAnnulus n)
    (hz' : z ∉ interior (holedAnnulus n)) : ∃ i u, (boundaryCircle n i u : ℂ) = z := by
  by_contra! hne
  obtain ⟨⟨h1, h2⟩, h3⟩ := HoledAnnulus.mem_iff.1 hz
  refine hz' (mem_interior_holedAnnulus_iff.2 ⟨⟨lt_of_le_of_ne h1 fun h => ?_,
    lt_of_le_of_ne h2 fun h => ?_⟩, fun j => lt_of_le_of_ne (h3 j) fun h => ?_⟩)
  · obtain ⟨u, hu⟩ := FurtherProofs.GraphManifold.exists_circle_mul z
    refine hne 1 u⁻¹ ?_
    show ((1 / 4 : ℝ) : ℂ) * (u⁻¹⁻¹ : Circle) = z
    rw [inv_inv, h, ← hu]
  · obtain ⟨u, hu⟩ := FurtherProofs.GraphManifold.exists_circle_mul z
    refine hne 0 u ?_
    show ((2 : ℝ) : ℂ) * (u : Circle) = z
    rw [← h, ← hu]
  · obtain ⟨u, hu⟩ := FurtherProofs.GraphManifold.exists_circle_mul (z - holeCentre n j)
    refine hne j.succ.succ u⁻¹ ?_
    show holeCentre n j + ((HoledAnnulus.radius n : ℝ) : ℂ) * (u⁻¹⁻¹ : Circle) = z
    rw [inv_inv, h, ← hu, add_sub_cancel]

/-- The interior of the annulus with holes is connected. -/
theorem isPreconnected_interior_holedAnnulus (n : ℕ) :
    IsPreconnected (interior (holedAnnulus n)) := by
  have h1 : IsPreconnected {z : ℂ | 1 / 4 < ‖z‖ ∧ ‖z‖ < 2} := by
    have h : {z : ℂ | 1 / 4 < ‖z‖ ∧ ‖z‖ < 2} =
        (fun x : ℝ × Circle => (x.1 : ℂ) * x.2) '' (Ioo (1 / 4) 2 ×ˢ univ) := by
      ext z
      constructor
      · intro hz
        obtain ⟨u, hu⟩ := FurtherProofs.GraphManifold.exists_circle_mul z
        exact ⟨(‖z‖, u), ⟨hz, mem_univ _⟩, hu.symm⟩
      · rintro ⟨⟨r, u⟩, ⟨hr, -⟩, rfl⟩
        have := norm_mul_circle (r := r) (by linarith [hr.1]) u
        exact ⟨this.symm ▸ hr.1, this.symm ▸ hr.2⟩
    rw [h]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
  have h2 : IsOpen {z : ℂ | 1 / 4 < ‖z‖ ∧ ‖z‖ < 2} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have h3 := Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) (by simp) h2 h1
    (fun x _ => BoundarylessManifold.isInteriorPoint) (finite_range (holeCentre n))
  have h4 : interior (holedAnnulus n) = HoledAnnulus.push n ''
      ({z : ℂ | 1 / 4 < ‖z‖ ∧ ‖z‖ < 2} \ range (holeCentre n)) := by
    ext z
    rw [mem_interior_holedAnnulus_iff]
    constructor
    · rintro ⟨hz, hz'⟩
      obtain ⟨h5, h6⟩ := HoledAnnulus.pull_spec hz'
      obtain ⟨h7, h8⟩ := HoledAnnulus.pull_mem_annulus hz' ⟨hz.1.le, hz.2.le⟩
      have h9 : ¬ (‖HoledAnnulus.pull n z‖ ≤ 1 / 4 ∨ 2 ≤ ‖HoledAnnulus.pull n z‖) := fun h => by
        rw [← (HoledAnnulus.push_pull_fix h).1, h6] at h
        exact h.elim hz.1.not_ge hz.2.not_ge
      push Not at h9
      exact ⟨_, ⟨h9, fun ⟨j, hj⟩ => h5 j hj.symm⟩, h6⟩
    · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
      have hc : ∀ j, w ≠ holeCentre n j := fun j h => hw' ⟨j, h.symm⟩
      obtain ⟨h5, h6⟩ := HoledAnnulus.push_spec hc
      refine ⟨?_, h5⟩
      have h9 : ¬ (‖HoledAnnulus.push n w‖ ≤ 1 / 4 ∨ 2 ≤ ‖HoledAnnulus.push n w‖) := fun h => by
        rw [← (HoledAnnulus.push_pull_fix h).2, h6] at h
        exact h.elim hw.1.not_ge hw.2.not_ge
      push Not at h9
      exact h9
  rw [h4]
  exact h3.image _ ((HoledAnnulus.continuousOn_push n).mono fun z hz j h => hz.2 ⟨j, h.symm⟩)

end Published3
