/-
The annulus with evenly spaced holes, and the collapse of its holes to their centres.
-/
import Canon.Manifold3.SeifertManifold
import Canon.Lemmas.Manifold3.AnnulusOuterFilling
import Canon.Lemmas.TopManifold.PlanarDomain

/-!
# The annulus with holes and the annulus with punctures

* `Manifold3.HoledAnnulus.isTopologicalManifold_prod_circle`,
  `Manifold3.HoledAnnulus.boundary_prod_circle`: the product of `holedAnnulus b` and the circle
  is a 3-manifold, whose boundary lies over the two round circles and the circles of the holes.
* `Manifold3.HoledAnnulus.push`, `Manifold3.HoledAnnulus.pull`: inverse maps between the plane
  minus the centres of the holes and the plane minus their closed discs. Both move only the points
  at distance less than `5/4` of the radius from a centre, along the rays from this centre.
-/

namespace Manifold3.HoledAnnulus

open Set Metric Topology

/-- The radius `1/(4b)` of the holes. -/
noncomputable def radius (b : ℕ) : ℝ := 1 / (4 * (b : ℝ))

/-- The radius of the holes is positive if there is a hole. -/
theorem radius_pos {b : ℕ} (j : Fin b) : 0 < radius b := by
  have hb : (0 : ℝ) < b := by exact_mod_cast Fin.pos j
  unfold radius
  positivity

/-- The radius of the holes is at most `1/4`. -/
theorem radius_le {b : ℕ} (j : Fin b) : radius b ≤ 1 / 4 := holeRadius_le b j

/-- Two different centres are further apart than `5/2` of the radius. -/
theorem five_halves_radius_lt {b : ℕ} {j k : Fin b} (hjk : j ≠ k) :
    5 / 2 * radius b < ‖holeCentre b j - holeCentre b k‖ := by
  have hb : (0 : ℝ) < b := by exact_mod_cast Fin.pos j
  have hs : (7 : ℝ) / 10 < √(1 / 2 + (1 / (4 * (b : ℝ))) ^ 2) := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith [sq_nonneg (1 / (4 * (b : ℝ)))]
  have h3 := Circle.one_div_le_norm_exp_sub hjk
  have h4 : 5 / 2 * radius b = 5 / 8 * (1 / b) := by
    unfold radius
    ring
  have h5 : (0 : ℝ) < 1 / b := by positivity
  rw [h4, holeCentre, holeCentre, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith

/-- The points at distance at most `5/4` of the radius from a centre lie well inside the round
annulus `1/4 ≤ |z| ≤ 2`. -/
theorem norm_bounds_of_near {b : ℕ} {j : Fin b} {z : ℂ}
    (hz : ‖z - holeCentre b j‖ ≤ 5 / 4 * radius b) : 1 / 4 < ‖z‖ ∧ ‖z‖ < 2 := by
  have hr := radius_le j
  obtain ⟨h1, h2⟩ := norm_holeCentre_bounds b j
  have hrad : radius b = 1 / (4 * (b : ℝ)) := rfl
  have h3 := norm_sub_norm_le z (holeCentre b j)
  have h4 := norm_sub_norm_le (holeCentre b j) z
  rw [norm_sub_rev] at h4
  rw [← hrad] at h1
  constructor <;> linarith

/-- The points of the annulus with holes. -/
theorem mem_iff {b : ℕ} {z : ℂ} : z ∈ holedAnnulus b ↔
    (1 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 2) ∧ ∀ j : Fin b, radius b ≤ ‖z - holeCentre b j‖ := by
  simp only [holedAnnulus, mem_sdiff, mem_closedBall_zero_iff, not_lt, mem_iUnion, mem_ball,
    not_exists, dist_eq_norm, sub_zero, radius]
  rw [and_comm (a := ‖z‖ ≤ 2)]

/-- The annulus with holes is compact. -/
theorem isCompact (b : ℕ) : IsCompact (holedAnnulus b) :=
  ((isCompact_closedBall (0 : ℂ) 2).diff isOpen_ball).diff (isOpen_iUnion fun _ => isOpen_ball)

/-- The centres of the holes of the annulus with holes, seen as a disc with holes. -/
noncomputable def discCentre (b : ℕ) (j : Option (Fin b)) : ℂ := j.elim 0 (holeCentre b)

/-- The radii of the holes of the annulus with holes, seen as a disc with holes. -/
noncomputable def discRadius (b : ℕ) (j : Option (Fin b)) : ℝ :=
  j.elim (1 / 4) fun _ => radius b

/-- The radii of the holes of the disc are positive. -/
theorem discRadius_pos (b : ℕ) : ∀ j : Option (Fin b), 0 < discRadius b j
  | none => by norm_num [discRadius]
  | some j => radius_pos j

/-- The annulus with holes as a disc with holes. -/
theorem mem_iff_forall_disc {b : ℕ} (z : ℂ) : z ∈ holedAnnulus b ↔
    ‖z - 0‖ ≤ 2 ∧ ∀ j, discRadius b j ≤ ‖z - discCentre b j‖ := by
  rw [mem_iff, Option.forall]
  simp only [discRadius, discCentre, Option.elim_none, Option.elim_some, sub_zero]
  tauto

/-- The holes lie in the open disc of radius `2`. -/
theorem discCentre_add_lt (b : ℕ) : ∀ j : Option (Fin b), ‖discCentre b j - 0‖ + discRadius b j < 2
  | none => by norm_num [discRadius, discCentre]
  | some j => by
      show ‖holeCentre b j - 0‖ + radius b < 2
      rw [sub_zero]
      linarith [(norm_holeCentre_bounds b j).2, radius_le j]

/-- The closed discs of the holes are pairwise disjoint. -/
theorem discRadius_add_lt {b : ℕ} {j k : Option (Fin b)} (hjk : j ≠ k) :
    discRadius b j + discRadius b k < ‖discCentre b j - discCentre b k‖ := by
  have hc : ∀ l : Fin b, 1 / 4 + radius b < ‖holeCentre b l‖ := fun l => by
    have h := (norm_holeCentre_bounds b l).1
    have hrad : radius b = 1 / (4 * (b : ℝ)) := rfl
    linarith
  match j, k with
  | none, none => exact absurd rfl hjk
  | none, some k =>
      show 1 / 4 + radius b < ‖(0 : ℂ) - holeCentre b k‖
      rw [zero_sub, norm_neg]
      exact hc k
  | some j, none =>
      show radius b + 1 / 4 < ‖holeCentre b j - 0‖
      rw [sub_zero, add_comm]
      exact hc j
  | some j, some k =>
      show radius b + radius b < ‖holeCentre b j - holeCentre b k‖
      have h := five_halves_radius_lt (fun h => hjk (congrArg some h))
      linarith [radius_pos j]

/-- The product of the annulus with holes and the circle is a 3-manifold with boundary. -/
theorem isTopologicalManifold_prod_circle (b : ℕ) :
    TopManifold.IsTopologicalManifold 3 (holedAnnulus b × Circle) :=
  TopManifold.isTopologicalManifold_prod_circle_of_roundHoles two_pos (discRadius_pos b)
    mem_iff_forall_disc (discCentre_add_lt b) fun _ _ hjk => discRadius_add_lt hjk

/-- The boundary of the product of the annulus with holes and the circle. -/
theorem boundary_prod_circle (b : ℕ) :
    TopManifold.boundary 3 (holedAnnulus b × Circle) =
      {x | ‖(x.1 : ℂ)‖ = 2 ∨ ‖(x.1 : ℂ)‖ = 1 / 4 ∨
        ∃ j : Fin b, ‖(x.1 : ℂ) - holeCentre b j‖ = radius b} := by
  rw [TopManifold.boundary_prod_circle_of_roundHoles two_pos (discRadius_pos b)
    mem_iff_forall_disc (discCentre_add_lt b) fun _ _ hjk => discRadius_add_lt hjk]
  ext x
  simp only [mem_ofPred_eq, sub_zero, Option.exists, discRadius, discCentre, Option.elim_none,
    Option.elim_some]

/-- The torus over the outer circle. -/
theorem boundaryTorus_outer (b : ℕ) : boundaryTorus b 0 = {x | ‖(x.1 : ℂ)‖ = 2} := by
  ext x
  constructor
  · rintro ⟨u, hu⟩
    show ‖(x.1 : ℂ)‖ = 2
    rw [← hu]
    show ‖((2 : ℝ) : ℂ) * (u : ℂ)‖ = 2
    rw [norm_mul, Circle.norm_coe, Complex.norm_real]
    norm_num
  · intro hx
    have h0 : (x.1 : ℂ) ≠ 0 := fun h => by
      have hx' : ‖(x.1 : ℂ)‖ = 2 := hx
      rw [h, norm_zero] at hx'
      norm_num at hx'
    refine ⟨AnnulusOuterFilling.dir x.1, Subtype.ext ?_⟩
    show ((2 : ℝ) : ℂ) * _ = _
    rw [← show ‖(x.1 : ℂ)‖ = 2 from hx]
    exact AnnulusOuterFilling.norm_mul_coe_dir h0

/-- The torus over the inner circle. -/
theorem boundaryTorus_inner (b : ℕ) : boundaryTorus b 1 = {x | ‖(x.1 : ℂ)‖ = 1 / 4} := by
  ext x
  constructor
  · rintro ⟨u, hu⟩
    show ‖(x.1 : ℂ)‖ = 1 / 4
    rw [← hu]
    show ‖((1 / 4 : ℝ) : ℂ) * ((u⁻¹ : Circle) : ℂ)‖ = 1 / 4
    rw [norm_mul, Circle.norm_coe, Complex.norm_real]
    norm_num
  · intro hx
    have h0 : (x.1 : ℂ) ≠ 0 := fun h => by
      have hx' : ‖(x.1 : ℂ)‖ = 1 / 4 := hx
      rw [h, norm_zero] at hx'
      norm_num at hx'
    refine ⟨(AnnulusOuterFilling.dir x.1)⁻¹, Subtype.ext ?_⟩
    show ((1 / 4 : ℝ) : ℂ) * _ = _
    rw [inv_inv, ← show ‖(x.1 : ℂ)‖ = 1 / 4 from hx]
    exact AnnulusOuterFilling.norm_mul_coe_dir h0

/-- The weight `max 0 (1 - |z - c|/(5r/4))` of the `j`-th hole at `z`. -/
noncomputable def weight (b : ℕ) (j : Fin b) (z : ℂ) : ℝ :=
  max 0 (1 - ‖z - holeCentre b j‖ / (5 / 4 * radius b))

/-- The map that opens every puncture to a hole: a point at distance `s ≤ 5r/4` from a centre
goes to distance `r + s/5` on the same ray, the other points stay. -/
noncomputable def push (b : ℕ) (z : ℂ) : ℂ :=
  z + ∑ j : Fin b, ((weight b j z * radius b / ‖z - holeCentre b j‖ : ℝ) : ℂ) *
    (z - holeCentre b j)

/-- The map that closes every hole to a puncture: a point at distance `s ≤ 5r/4` from a centre
goes to distance `5 (s - r)` on the same ray, the other points stay. -/
noncomputable def pull (b : ℕ) (z : ℂ) : ℂ :=
  z - ∑ j : Fin b, ((5 * weight b j z * radius b / ‖z - holeCentre b j‖ : ℝ) : ℂ) *
    (z - holeCentre b j)

/-- Far from a centre its weight vanishes. -/
theorem weight_of_le {b : ℕ} {j : Fin b} {z : ℂ}
    (h : 5 / 4 * radius b ≤ ‖z - holeCentre b j‖) : weight b j z = 0 := by
  have := radius_pos j
  refine max_eq_left ?_
  rw [sub_nonpos, le_div_iff₀ (by linarith), one_mul]
  exact h

/-- Near one centre only its weight counts. -/
theorem weight_eq_zero_of_ne {b : ℕ} {j k : Fin b} (hkj : k ≠ j) {z : ℂ}
    (h : ‖z - holeCentre b j‖ ≤ 5 / 4 * radius b) : weight b k z = 0 := by
  apply weight_of_le
  have h1 := five_halves_radius_lt hkj
  have h2 := norm_sub_le_norm_sub_add_norm_sub (holeCentre b k) z (holeCentre b j)
  rw [norm_sub_rev (holeCentre b k) z] at h2
  linarith

/-- Away from all centres `push` fixes the point. -/
theorem push_of_far {b : ℕ} {z : ℂ} (h : ∀ j, 5 / 4 * radius b ≤ ‖z - holeCentre b j‖) :
    push b z = z := by
  simp [push, fun j => weight_of_le (h j)]

/-- Away from all centres `pull` fixes the point. -/
theorem pull_of_far {b : ℕ} {z : ℂ} (h : ∀ j, 5 / 4 * radius b ≤ ‖z - holeCentre b j‖) :
    pull b z = z := by
  simp [pull, fun j => weight_of_le (h j)]

/-- A multiple of a vector by `t / |w|` has norm `t`. -/
theorem norm_div_norm_mul {w : ℂ} (hw : w ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖((t / ‖w‖ : ℝ) : ℂ) * w‖ = t := by
  have : (0 : ℝ) < ‖w‖ := norm_pos_iff.2 hw
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg ht this.le),
    div_mul_cancel₀ _ this.ne']

/-- Near a centre `push` moves along the ray to the distance `r + s/5`. -/
theorem push_of_near {b : ℕ} {j : Fin b} {z : ℂ} (hne : z ≠ holeCentre b j)
    (h : ‖z - holeCentre b j‖ ≤ 5 / 4 * radius b) :
    push b z = holeCentre b j +
      (((radius b + ‖z - holeCentre b j‖ / 5) / ‖z - holeCentre b j‖ : ℝ) : ℂ) *
        (z - holeCentre b j) := by
  have hr := radius_pos j
  have hs : (0 : ℝ) < ‖z - holeCentre b j‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hw : weight b j z = 1 - ‖z - holeCentre b j‖ / (5 / 4 * radius b) :=
    max_eq_right (by rw [sub_nonneg, div_le_one (by linarith)]; exact h)
  rw [push, Finset.sum_eq_single j
    (fun k _ hk => by rw [weight_eq_zero_of_ne hk h]; simp)
    (fun hj => absurd (Finset.mem_univ j) hj), hw]
  have e : (radius b + ‖z - holeCentre b j‖ / 5) / ‖z - holeCentre b j‖ =
      1 + (1 - ‖z - holeCentre b j‖ / (5 / 4 * radius b)) * radius b / ‖z - holeCentre b j‖ := by
    field_simp
    ring
  rw [e]
  push_cast
  ring

/-- Near a hole `pull` moves along the ray to the distance `5 (s - r)`. -/
theorem pull_of_near {b : ℕ} {j : Fin b} {z : ℂ} (hne : z ≠ holeCentre b j)
    (h : ‖z - holeCentre b j‖ ≤ 5 / 4 * radius b) :
    pull b z = holeCentre b j +
      ((5 * (‖z - holeCentre b j‖ - radius b) / ‖z - holeCentre b j‖ : ℝ) : ℂ) *
        (z - holeCentre b j) := by
  have hr := radius_pos j
  have hs : (0 : ℝ) < ‖z - holeCentre b j‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hw : weight b j z = 1 - ‖z - holeCentre b j‖ / (5 / 4 * radius b) :=
    max_eq_right (by rw [sub_nonneg, div_le_one (by linarith)]; exact h)
  rw [pull, Finset.sum_eq_single j
    (fun k _ hk => by rw [weight_eq_zero_of_ne hk h]; simp)
    (fun hj => absurd (Finset.mem_univ j) hj), hw]
  have e : 5 * (‖z - holeCentre b j‖ - radius b) / ‖z - holeCentre b j‖ =
      1 - 5 * (1 - ‖z - holeCentre b j‖ / (5 / 4 * radius b)) * radius b /
        ‖z - holeCentre b j‖ := by
    field_simp
    ring
  rw [e]
  push_cast
  ring

/-- Either a point is far from all centres or near one of them. -/
theorem far_or_near (b : ℕ) (z : ℂ) :
    (∀ j, 5 / 4 * radius b ≤ ‖z - holeCentre b j‖) ∨
      ∃ j, ‖z - holeCentre b j‖ < 5 / 4 * radius b := by
  by_cases h : ∀ j, 5 / 4 * radius b ≤ ‖z - holeCentre b j‖
  · exact Or.inl h
  · push Not at h
    exact Or.inr h

/-- Near a centre, the point is outside the other closed discs. -/
theorem radius_lt_of_ne {b : ℕ} {j k : Fin b} (hkj : k ≠ j) {z : ℂ}
    (h : ‖z - holeCentre b j‖ ≤ 5 / 4 * radius b) : radius b < ‖z - holeCentre b k‖ := by
  have h1 := five_halves_radius_lt hkj
  have h2 := norm_sub_le_norm_sub_add_norm_sub (holeCentre b k) z (holeCentre b j)
  rw [norm_sub_rev (holeCentre b k) z] at h2
  linarith [radius_pos j]

/-- `push` takes the punctured plane off the closed discs and `pull` brings it back. -/
theorem push_spec {b : ℕ} {z : ℂ} (hz : ∀ j, z ≠ holeCentre b j) :
    (∀ j, radius b < ‖push b z - holeCentre b j‖) ∧ pull b (push b z) = z := by
  rcases far_or_near b z with h | ⟨j, hj⟩
  · rw [push_of_far h, pull_of_far h]
    exact ⟨fun j => by linarith [h j, radius_pos j], rfl⟩
  · have hr := radius_pos j
    have hs : (0 : ℝ) < ‖z - holeCentre b j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hz j))
    have he := push_of_near (hz j) hj.le
    have hn : ‖push b z - holeCentre b j‖ = radius b + ‖z - holeCentre b j‖ / 5 := by
      rw [he, add_sub_cancel_left, norm_div_norm_mul (sub_ne_zero.2 (hz j)) (by positivity)]
    have hne : push b z ≠ holeCentre b j := fun h => by
      rw [h, sub_self, norm_zero] at hn
      linarith
    have hle : ‖push b z - holeCentre b j‖ ≤ 5 / 4 * radius b := by rw [hn]; linarith
    refine ⟨fun k => ?_, ?_⟩
    · rcases eq_or_ne k j with rfl | hk
      · rw [hn]
        linarith
      · exact radius_lt_of_ne hk hle
    · rw [pull_of_near hne hle, hn, he, add_sub_cancel_left (holeCentre b j),
      ← mul_assoc, ← Complex.ofReal_mul]
      have e : 5 * (radius b + ‖z - holeCentre b j‖ / 5 - radius b) /
          (radius b + ‖z - holeCentre b j‖ / 5) *
            ((radius b + ‖z - holeCentre b j‖ / 5) / ‖z - holeCentre b j‖) = 1 := by
        field_simp
        ring
      rw [e, Complex.ofReal_one, one_mul, add_sub_cancel]

/-- `pull` takes the plane off the closed discs to the punctured plane and `push` brings it
back. -/
theorem pull_spec {b : ℕ} {z : ℂ} (hz : ∀ j, radius b < ‖z - holeCentre b j‖) :
    (∀ j, pull b z ≠ holeCentre b j) ∧ push b (pull b z) = z := by
  rcases far_or_near b z with h | ⟨j, hj⟩
  · rw [pull_of_far h, push_of_far h]
    refine ⟨fun j hzj => ?_, rfl⟩
    have := h j
    rw [hzj, sub_self, norm_zero] at this
    linarith [radius_pos j]
  · have hr := radius_pos j
    have hs : (0 : ℝ) < ‖z - holeCentre b j‖ := hr.trans (hz j)
    have hzne : z ≠ holeCentre b j := fun h => by simp [h] at hs
    have he := pull_of_near hzne hj.le
    have h5 : (0 : ℝ) < 5 * (‖z - holeCentre b j‖ - radius b) := by linarith [hz j]
    have hn : ‖pull b z - holeCentre b j‖ = 5 * (‖z - holeCentre b j‖ - radius b) := by
      rw [he, add_sub_cancel_left, norm_div_norm_mul (sub_ne_zero.2 hzne) h5.le]
    have hne : pull b z ≠ holeCentre b j := fun h => by
      rw [h, sub_self, norm_zero] at hn
      linarith
    have hle : ‖pull b z - holeCentre b j‖ ≤ 5 / 4 * radius b := by rw [hn]; linarith
    refine ⟨fun k hk => ?_, ?_⟩
    · rcases eq_or_ne k j with rfl | hkj
      · exact hne hk
      · have := radius_lt_of_ne hkj hle
        rw [hk, sub_self, norm_zero] at this
        linarith
    · rw [push_of_near hne hle, hn, he, add_sub_cancel_left (holeCentre b j),
      ← mul_assoc, ← Complex.ofReal_mul]
      have e : (radius b + 5 * (‖z - holeCentre b j‖ - radius b) / 5) /
          (5 * (‖z - holeCentre b j‖ - radius b)) *
            (5 * (‖z - holeCentre b j‖ - radius b) / ‖z - holeCentre b j‖) = 1 := by
        have hd : ‖z - holeCentre b j‖ - radius b ≠ 0 := by linarith
        field_simp
        ring
      rw [e, Complex.ofReal_one, one_mul, add_sub_cancel]

/-- Both maps fix the two round circles of the annulus and keep the round annulus. -/
theorem push_pull_fix {b : ℕ} {z : ℂ} (hz : ‖z‖ ≤ 1 / 4 ∨ 2 ≤ ‖z‖) :
    push b z = z ∧ pull b z = z := by
  have h : ∀ j, 5 / 4 * radius b ≤ ‖z - holeCentre b j‖ := fun j => by
    by_contra hlt
    have := norm_bounds_of_near (not_le.1 hlt).le
    rcases hz with h | h <;> linarith [this.1, this.2]
  exact ⟨push_of_far h, pull_of_far h⟩

/-- `push` keeps the round annulus. -/
theorem push_mem_annulus {b : ℕ} {z : ℂ} (hc : ∀ j, z ≠ holeCentre b j)
    (hz : 1 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 2) : 1 / 4 ≤ ‖push b z‖ ∧ ‖push b z‖ ≤ 2 := by
  rcases far_or_near b z with h | ⟨j, hj⟩
  · rwa [push_of_far h]
  · have hr := radius_pos j
    have hn : ‖push b z - holeCentre b j‖ ≤ 5 / 4 * radius b := by
      rw [push_of_near (hc j) hj.le, add_sub_cancel_left,
        norm_div_norm_mul (sub_ne_zero.2 (hc j)) (by positivity)]
      linarith
    exact ⟨(norm_bounds_of_near hn).1.le, (norm_bounds_of_near hn).2.le⟩

/-- `pull` keeps the round annulus. -/
theorem pull_mem_annulus {b : ℕ} {z : ℂ} (hc : ∀ j, radius b < ‖z - holeCentre b j‖)
    (hz : 1 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 2) : 1 / 4 ≤ ‖pull b z‖ ∧ ‖pull b z‖ ≤ 2 := by
  rcases far_or_near b z with h | ⟨j, hj⟩
  · rwa [pull_of_far h]
  · have hzne : z ≠ holeCentre b j := fun h => by
      have := hc j
      rw [h, sub_self, norm_zero] at this
      linarith [radius_pos j]
    have hn : ‖pull b z - holeCentre b j‖ ≤ 5 / 4 * radius b := by
      rw [pull_of_near hzne hj.le, add_sub_cancel_left,
        norm_div_norm_mul (sub_ne_zero.2 hzne) (by linarith [hc j])]
      linarith [hc j]
    exact ⟨(norm_bounds_of_near hn).1.le, (norm_bounds_of_near hn).2.le⟩

/-- `push` is continuous off the centres. -/
theorem continuousOn_push (b : ℕ) : ContinuousOn (push b) {z | ∀ j, z ≠ holeCentre b j} := by
  refine continuousOn_id.add (continuousOn_finsetSum _ fun j _ => ?_)
  refine (Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.div ?_ ?_ ?_)).mul ?_
  · exact (by unfold weight; fun_prop : Continuous fun z => weight b j z * radius b).continuousOn
  · exact (by fun_prop : Continuous fun z : ℂ => ‖z - holeCentre b j‖).continuousOn
  · exact fun z hz => norm_ne_zero_iff.2 (sub_ne_zero.2 (hz j))
  · exact (by fun_prop : Continuous fun z : ℂ => z - holeCentre b j).continuousOn

/-- `pull` is continuous off the centres. -/
theorem continuousOn_pull (b : ℕ) : ContinuousOn (pull b) {z | ∀ j, z ≠ holeCentre b j} := by
  refine continuousOn_id.sub (continuousOn_finsetSum _ fun j _ => ?_)
  refine (Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.div ?_ ?_ ?_)).mul ?_
  · exact (by unfold weight; fun_prop :
      Continuous fun z => 5 * weight b j z * radius b).continuousOn
  · exact (by fun_prop : Continuous fun z : ℂ => ‖z - holeCentre b j‖).continuousOn
  · exact fun z hz => norm_ne_zero_iff.2 (sub_ne_zero.2 (hz j))
  · exact (by fun_prop : Continuous fun z : ℂ => z - holeCentre b j).continuousOn

end Manifold3.HoledAnnulus
