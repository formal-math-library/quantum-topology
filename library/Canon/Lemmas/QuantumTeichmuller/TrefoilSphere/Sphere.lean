/-
The homeomorphism of the glued tetrahedron with the 3-sphere.
-/
import Canon.Lemmas.QuantumTeichmuller.TrefoilSphere.Gluing

/-!
# The glued tetrahedron is the 3-sphere

The folded prism is continuous and onto, so the glued space is homeomorphic to the sphere.

## Main definitions

* `QuantumTeichmuller.TrefoilSphere.triangulation`: the triangulation of the 3-sphere by one
  tetrahedron with one vertex.
-/

open Filter Metric TuraevViro
open scoped Topology

noncomputable section

namespace QuantumTeichmuller.TrefoilSphere

theorem continuous_size : Continuous size := by unfold size; fun_prop

theorem continuous_rad : Continuous rad := by unfold rad; fun_prop

/-- The angle is continuous away from the centre, as a point of the circle. -/
theorem continuousOn_turn_ang :
    ContinuousOn (fun p => turn (ang p)) {p | p ∈ stdSimplex ℝ (Fin 3) ∧ size p ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : ∀ i : Fin 3, Continuous fun p :
      {p : Fin 3 → ℝ | p ∈ stdSimplex ℝ (Fin 3) ∧ size p ≠ 0} => p.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hs : Continuous fun p : {p : Fin 3 → ℝ | p ∈ stdSimplex ℝ (Fin 3) ∧ size p ≠ 0} =>
      size p.1 := continuous_size.comp continuous_subtype_val
  have h : Continuous fun p : {p : Fin 3 → ℝ | p ∈ stdSimplex ℝ (Fin 3) ∧ size p ≠ 0} =>
      if min (p.1 1) (p.1 2) ≤ p.1 0 then turn ((p.1 1 - p.1 2) / (3 * size p.1))
      else turn (1 / 2 - (p.1 1 - p.1 2) / (6 * size p.1)) := by
    refine Continuous.if_le (continuous_turn.comp ?_) (continuous_turn.comp ?_)
      ((hc 1).min (hc 2)) (hc 0) ?_
    · exact ((hc 1).sub (hc 2)).div (continuous_const.mul hs) fun p =>
        mul_ne_zero (by norm_num) p.2.2
    · exact continuous_const.sub (((hc 1).sub (hc 2)).div (continuous_const.mul hs) fun p =>
        mul_ne_zero (by norm_num) p.2.2)
    rintro ⟨p, hp, hp0⟩ he
    have hsum := hp.2
    rw [Fin.sum_univ_three] at hsum
    simp only at he ⊢
    have hρ : size p = 1 - 3 * p 0 := by rw [size, he, min_self]
    rw [turn_eq_iff]
    rcases le_total (p 1) (p 2) with h | h
    · rw [min_eq_left h] at he
      exact ⟨-1, by field_simp; push_cast; linarith⟩
    · rw [min_eq_right h] at he
      exact ⟨0, by field_simp; push_cast; linarith⟩
  refine h.congr fun p => ?_
  simp only [Set.domRestrict_apply, ang]
  split_ifs <;> rfl

/-- A vanishing continuous factor makes a product with a bounded one continuous. -/
theorem continuousAt_mul_of_zero {X : Type*} [TopologicalSpace X] {g u : X → ℂ} {x : X}
    (hg : ContinuousAt g x) (h0 : g x = 0) (hu : ∀ y, ‖u y‖ ≤ 1) :
    ContinuousAt (fun y => g y * u y) x := by
  rw [ContinuousAt, h0, zero_mul]
  refine squeeze_zero_norm (fun y => ?_) (by simpa [h0] using hg.norm.tendsto)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hu y)

/-- The image is a continuous function of the point. -/
theorem continuous_image : Continuous image := by
  have hj : ∀ j, Continuous fun x : Point => x.1 j := fun j =>
    (continuous_apply j).comp continuous_subtype_val
  have hp : Continuous fun x : Point => prism x.1 := continuous_pi fun i => by
    fin_cases i
    exacts [(hj 0).add (hj 3), hj 1, hj 2]
  have hh : Continuous fun x : Point => height x.1 :=
    ((hj 1).add (continuous_const.mul (hj 2))).add (continuous_const.mul (hj 3))
  have hr : Continuous fun x : Point => rad (prism x.1) := continuous_rad.comp hp
  have hD : ∀ x : Point, size (prism x.1) ≠ 0 →
      ContinuousAt (fun y : Point => turn (ang (prism y.1))) x := fun x hx =>
    (continuousOn_turn_ang.comp hp.continuousOn
      (s := {y : Point | size (prism y.1) ≠ 0}) fun y hy => ⟨prism_mem y.2.1, hy⟩).continuousAt
      ((isOpen_ne.preimage (continuous_size.comp hp)).mem_nhds hx)
  have centre : ∀ x : Point, size (prism x.1) = 0 → rad (prism x.1) = 0 := fun x hx => by
    rw [eq_centre_of_size_eq_zero (prism_mem x.2.1) hx]; norm_num [rad]
  have h3 : ∀ a, turn (3 * a) = turn a * turn a * turn a := fun a => by
    rw [← turn_add, ← turn_add]; ring_nf
  have hw : Continuous fun x : Point => wPart (prism x.1) (height x.1) := by
    unfold wPart
    refine (continuous_turn.comp hh).mul (Continuous.add
      (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul hr))) ?_)
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases eq_or_ne (size (prism x.1)) 0 with hx | hx
    · exact continuousAt_mul_of_zero (Complex.continuous_ofReal.comp (hr.div_const 4)).continuousAt
        (by simp [centre x hx]) fun y =>
        (norm_turn _).le
    · simp only [h3]
      exact (Complex.continuous_ofReal.comp (hr.div_const 4)).continuousAt.mul
        (((hD x hx).mul (hD x hx)).mul (hD x hx))
  have hz : Continuous fun x : Point => zPart (prism x.1) (height x.1) := by
    unfold zPart
    refine continuous_iff_continuousAt.2 fun x => ?_
    have hR : Continuous fun y : Point =>
        (Real.sqrt (1 - ‖wPart (prism y.1) (height y.1)‖ ^ 2) : ℂ) := by fun_prop
    rcases eq_or_ne (size (prism x.1)) 0 with hx | hx
    · refine continuousAt_mul_of_zero hR.continuousAt ?_ fun y => (norm_turn _).le
      simp [wPart, centre x hx, norm_turn]
    · simp only [turn_add]
      exact hR.continuousAt.mul ((hD x hx).mul (continuous_turn.comp (by fun_prop)).continuousAt)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  exacts [Complex.continuous_re.comp hz, Complex.continuous_im.comp hz,
    Complex.continuous_re.comp hw, Complex.continuous_im.comp hw]

theorem continuous_toSphere : Continuous toSphere :=
  continuous_quot_lift _ (continuous_sigma fun _ => continuous_image.subtype_mk _)

/-- Every value of the folded prism is taken on the tetrahedron. -/
theorem exists_image_eq {p : Fin 3 → ℝ} (hp : p ∈ stdSimplex ℝ (Fin 3)) (ψ : ℝ) :
    ∃ x : Point, image x = spherePoint p ψ := by
  have hs := hp.2
  rw [Fin.sum_univ_three] at hs
  have build : ∀ (q : Fin 3 → ℝ) (k : ℕ) (n : ℤ) (e : ℝ), rot^[k] p = q → 0 ≤ e → e ≤ 3 * q 0 →
      q 1 + 2 * q 2 + e = ψ + k + 3 * n → ∃ x : Point, image x = spherePoint p ψ := by
    intro q k n e hq he0 he1 heq
    have hqm : q ∈ stdSimplex ℝ (Fin 3) := by
      subst hq
      clear he1 heq
      induction k with
      | zero => exact hp
      | succ k ih => rw [Function.iterate_succ_apply']; exact rot_mem ih
    have hqs := hqm.2
    rw [Fin.sum_univ_three] at hqs
    refine ⟨point (q 0 - e / 3) (q 1) (q 2) (e / 3)
      ⟨by linarith, hqm.1 1, hqm.1 2, by linarith⟩ (by linarith), ?_⟩
    have e1 : prism (point (q 0 - e / 3) (q 1) (q 2) (e / 3)
        ⟨by linarith, hqm.1 1, hqm.1 2, by linarith⟩ (by linarith)).1 = q := by
      funext i; fin_cases i <;> simp [prism, point]
    rw [image, e1]
    rw [show height (point (q 0 - e / 3) (q 1) (q 2) (e / 3)
        ⟨by linarith, hqm.1 1, hqm.1 2, by linarith⟩ (by linarith)).1 = ψ + k + 3 * n by
      simp [height, point]; linarith, spherePoint_add_three, ← hq, spherePoint_rot_iterate hp]
  set n := ⌊(ψ - (p 1 + 2 * p 2)) / 3⌋ with hn
  have h1 : (n : ℝ) ≤ _ := Int.floor_le ((ψ - (p 1 + 2 * p 2)) / 3)
  have h2 : _ < (n : ℝ) + 1 := Int.lt_floor_add_one ((ψ - (p 1 + 2 * p 2)) / 3)
  set δ := ψ - 3 * n - (p 1 + 2 * p 2) with hδ
  have d0 : 0 ≤ δ := by linarith
  have d3 : δ < 3 := by linarith
  rcases le_or_gt δ (3 * p 0) with a | a
  · exact build p 0 (-n) δ rfl d0 a (by push_cast; linarith)
  rcases le_or_gt δ (3 * p 0 + 3 * p 1) with b | b
  · refine build _ 2 (-n - 1) (δ - 3 * p 0) rfl (by linarith) ?_ ?_
    · simp [rot]; linarith
    · simp [rot]; linarith
  · refine build _ 1 (-n - 1) (δ - 3 * p 0 - 3 * p 1) rfl (by linarith) ?_ ?_
    · simp [rot]; linarith
    · simp [rot]; linarith

/-- The map to the sphere is surjective. -/
theorem surjective_toSphere : Function.Surjective toSphere := by
  rintro ⟨v, hv⟩
  suffices ∃ p ∈ stdSimplex ℝ (Fin 3), ∃ ψ,
      zPart p ψ = ⟨v 0, v 1⟩ ∧ wPart p ψ = ⟨v 2, v 3⟩ by
    obtain ⟨p, hp, ψ, hz, hw⟩ := this
    obtain ⟨x, hx⟩ := exists_image_eq hp ψ
    refine ⟨mk x, Subtype.ext ?_⟩
    show image x = v
    rw [hx]
    ext i
    fin_cases i <;> simp [spherePoint, hz, hw]
  set z : ℂ := ⟨v 0, v 1⟩
  set w : ℂ := ⟨v 2, v 3⟩
  have hsum : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 := by
    have h1 : ‖v‖ = 1 := by simpa using hv
    have := EuclideanSpace.norm_sq_eq v
    simp only [h1, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at this
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [z, w]
    linarith
  rcases eq_or_ne z 0 with hz | hz
  · obtain ⟨ψ, hψ⟩ := exists_turn_eq (z := w) (by
      have : ‖w‖ ^ 2 = 1 := by simpa [hz] using hsum
      simpa [pow_eq_one_iff_of_nonneg] using this)
    have hr : rad (fun _ : Fin 3 => (1 / 3 : ℝ)) = 0 := by norm_num [rad]
    refine ⟨fun _ => 1 / 3, ⟨fun _ => by norm_num, by norm_num⟩, ψ, ?_, ?_⟩
    · rw [zPart, wPart, hr]; simp [norm_turn, hz]
    · rw [wPart, hr]; simpa using hψ
  obtain ⟨θ, hθ⟩ := exists_turn_eq (z := z / (‖z‖ : ℂ)) (by simp [norm_ne_zero_iff.2 hz])
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  obtain ⟨r, a, r0, r1, hra⟩ := exists_ellipse_eq (w := w) (by nlinarith [norm_nonneg w]) (3 * θ)
  set n := ⌊3 * θ - 2 * a⌋ with hn
  set t := Int.fract (3 * θ - 2 * a) with ht
  have t0 : 0 ≤ t := Int.fract_nonneg _
  have t1 : t ≤ 1 := (Int.fract_lt_one _).le
  have et : t = 3 * θ - 2 * a - n := rfl
  obtain ⟨ρ, ρ0, ρ1, hρ⟩ := exists_rad_std_eq r0.le r1 t
  have ρpos : 0 < ρ := ρ0.lt_of_ne fun e => by rw [← e, rad_std_zero] at hρ; linarith
  refine ⟨std ρ t, std_mem ρ0 ρ1 t0 t1, a - n, ?_⟩
  obtain ⟨-, hang, -⟩ := std_values ρpos t0 t1
  have hw : wPart (std ρ t) (a - n) = w := by
    rw [← hra, wPart, hρ, hang, ellipse, conj_turn,
      show turn (a - n) = turn a from turn_eq_iff.2 ⟨-n, by push_cast; ring⟩, ← turn_add,
      mul_add, mul_comm (turn a), mul_left_comm, ← turn_add,
      show turn (a + 3 * (t / 3)) = turn (3 * θ + -a) from
        turn_eq_iff.2 ⟨-n, by rw [et]; push_cast; ring⟩]
  refine ⟨?_, hw⟩
  rw [zPart, hw, hang, show turn (t / 3 + 2 * (a - n) / 3) = turn θ from
      turn_eq_iff.2 ⟨-n, by rw [et]; push_cast; ring⟩,
    show 1 - ‖w‖ ^ 2 = ‖z‖ ^ 2 by linarith, Real.sqrt_sq hzpos.le, hθ,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hzpos.ne')]

/-- The triangulation of the sphere by one tetrahedron. -/
@[reducible] def triangulation :
    GluedTetrahedra ↥(Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) where
  Tet := Unit
  Face := Fin 2
  side := side
  perm := perm
  perm_apex := by decide
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo :=
    haveI : CompactSpace Point :=
      isCompact_iff_compactSpace.1 (by
        simpa [truncatedTetrahedron] using isCompact_stdSimplex ℝ (Fin 4))
    haveI : CompactSpace Glued := inferInstanceAs (CompactSpace (Quot _))
    (Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective toSphere ⟨injective_toSphere, surjective_toSphere⟩)
      continuous_toSphere).trans (Homeomorph.Set.univ _).symm

/-- The triangulation has one vertex. -/
theorem card_vertex : Nat.card triangulation.Vertex = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨Quot.mk _ ⟨((), 0), not_false⟩, ?_⟩
  have step : ∀ a : Fin 4, a ≠ 3 →
      (Quot.mk _ ⟨((), a), not_false⟩ : triangulation.Vertex) =
        Quot.mk _ ⟨((), a + 1), not_false⟩ := fun a ha =>
    Quot.sound ⟨(0 : Fin 2), rfl, ha, by simp [perm]⟩
  have h1 := step 0 (by decide)
  have h2 := step 1 (by decide)
  have h3 := step 2 (by decide)
  intro P
  obtain ⟨⟨⟨⟨⟩, a⟩, _⟩, rfl⟩ := Quot.exists_rep P
  fin_cases a
  exacts [rfl, h1.symm, (h1.trans h2).symm, (h1.trans (h2.trans h3)).symm]

end QuantumTeichmuller.TrefoilSphere

end
