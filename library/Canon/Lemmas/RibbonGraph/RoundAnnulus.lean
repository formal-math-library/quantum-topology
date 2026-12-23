/-
A round annulus in the cube: the diagram of an unknotted annulus with its flat framing.
-/
import Canon.RibbonGraph.Monoidal
import Canon.Lemmas.RibbonGraph.Examples
import Canon.Lemmas.RibbonGraph.Witness
import Canon.Lemmas.RibbonGraph.Det3
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A round annulus in the cube

The closed ribbon diagram of one annulus: its core is the horizontal circle of radius `1/4`
around the centre of the cube, run counterclockwise when seen from above, and its framing is
vertical, so that the band lies flat in the horizontal plane.

* `RibbonGraphB.roundStrand`: the core `s ↦ (1/2 + cos (2πs) / 4, 1/2 + sin (2πs) / 4, 1/2)`.
* `RibbonGraphB.Diagram.roundAnnulus X d`: the diagram, coloured by `X`, directed as its
  parametrization when `d = true` and against it when `d = false`.
* `RibbonGraphB.Diagram.roundAnnulus_support`: its points are the points of the round circle.
* `RibbonGraphB.roundDisc_inter`, `RibbonGraphB.det3_roundDisc_pos`: the vertical disc of radius
  `1/8` centred at the point `(1/4, 1/2, 1/2)` of the circle meets the circle in its centre only,
  and there it is crossed by the circle in the positive sense.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The horizontal circle of radius `1/4` around the centre of the cube, of period `1`. -/
def roundStrand (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * s), 1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * s), 1 / 2)

theorem contDiff_roundStrand : ContDiff ℝ ∞ roundStrand := by
  unfold roundStrand
  fun_prop

theorem periodic_roundStrand : Function.Periodic roundStrand 1 := by
  intro s
  simp only [roundStrand, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem hasDerivAt_roundStrand (s : ℝ) :
    HasDerivAt roundStrand (-(Real.pi / 2 * Real.sin (2 * Real.pi * s)),
      Real.pi / 2 * Real.cos (2 * Real.pi * s), 0) s := by
  have hc : HasDerivAt (fun s : ℝ => Real.cos (2 * Real.pi * s))
      (-Real.sin (2 * Real.pi * s) * (2 * Real.pi)) s := by
    simpa using ((hasDerivAt_id s).const_mul (2 * Real.pi)).cos
  have hs : HasDerivAt (fun s : ℝ => Real.sin (2 * Real.pi * s))
      (Real.cos (2 * Real.pi * s) * (2 * Real.pi)) s := by
    simpa using ((hasDerivAt_id s).const_mul (2 * Real.pi)).sin
  have h : HasDerivAt roundStrand (1 / 4 * (-Real.sin (2 * Real.pi * s) * (2 * Real.pi)),
      1 / 4 * (Real.cos (2 * Real.pi * s) * (2 * Real.pi)), 0) s :=
    ((hc.const_mul (1 / 4)).const_add (1 / 2)).prodMk
      (((hs.const_mul (1 / 4)).const_add (1 / 2)).prodMk (hasDerivAt_const s (1 / 2 : ℝ)))
  have e : ((-(Real.pi / 2 * Real.sin (2 * Real.pi * s)),
      Real.pi / 2 * Real.cos (2 * Real.pi * s), 0) : ℝ × ℝ × ℝ) =
      (1 / 4 * (-Real.sin (2 * Real.pi * s) * (2 * Real.pi)),
        1 / 4 * (Real.cos (2 * Real.pi * s) * (2 * Real.pi)), 0) := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show -(Real.pi / 2 * Real.sin (2 * Real.pi * s)) = _
      ring
    · show Real.pi / 2 * Real.cos (2 * Real.pi * s) = _
      ring
  rw [e]
  exact h

theorem deriv_roundStrand (s : ℝ) :
    deriv roundStrand s = (-(Real.pi / 2 * Real.sin (2 * Real.pi * s)),
      Real.pi / 2 * Real.cos (2 * Real.pi * s), 0) :=
  (hasDerivAt_roundStrand s).deriv

/-- Two parameters of the round circle give the same point only if they differ by an
integer. -/
theorem roundStrand_eq_iff {s s' : ℝ} :
    roundStrand s = roundStrand s' ↔ ∃ k : ℤ, s - s' = k := by
  constructor
  · intro h
    simp only [roundStrand, Prod.mk.injEq, and_true] at h
    have hc : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * s') := by linarith [h.1]
    have hs : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * s') := by linarith [h.2]
    have := Real.Angle.cos_sin_inj hc hs
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 this
    refine ⟨k, ?_⟩
    have hpi := Real.pi_pos
    have : 2 * Real.pi * (s - s') = 2 * Real.pi * k := by linarith
    exact mul_left_cancel₀ (by positivity) this
  · rintro ⟨k, hk⟩
    have : s = s' + k := by linarith
    rw [this]
    have h := periodic_roundStrand.int_mul k s'
    rw [mul_one] at h
    exact h

theorem roundStrand_mem_openCube (s : ℝ) : roundStrand s ∈ openCube := by
  have h1 := Real.neg_one_le_cos (2 * Real.pi * s)
  have h2 := Real.cos_le_one (2 * Real.pi * s)
  have h3 := Real.neg_one_le_sin (2 * Real.pi * s)
  have h4 := Real.sin_le_one (2 * Real.pi * s)
  simp only [roundStrand, openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
  refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, by norm_num, by norm_num⟩

theorem range_roundStrand_eq_image : range roundStrand = roundStrand '' Icc (0 : ℝ) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨s, rfl⟩
    refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    exact roundStrand_eq_iff.2 ⟨-⌊s⌋, by rw [Int.fract]; push_cast; ring⟩
  · exact image_subset_range _ _

/-- The point of parameter `1/2` of the round circle. -/
theorem roundStrand_half : roundStrand (1 / 2) = (1 / 4, 1 / 2, 1 / 2) := by
  have h : 2 * Real.pi * (1 / 2) = Real.pi := by ring
  simp only [roundStrand, h, Real.cos_pi, Real.sin_pi]
  norm_num

/-- The point of parameter `0` of the round circle. -/
theorem roundStrand_zero : roundStrand 0 = (3 / 4, 1 / 2, 1 / 2) := by
  simp only [roundStrand, mul_zero, Real.cos_zero, Real.sin_zero]
  norm_num

/-- The centre of the round circle is not a point of the circle. -/
theorem centre_notMem_range_roundStrand :
    ((1 / 2, 1 / 2, 1 / 2) : ℝ × ℝ × ℝ) ∉ range roundStrand := by
  rintro ⟨s, hs⟩
  simp only [roundStrand, Prod.mk.injEq, and_true] at hs
  have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have h1 : Real.cos (2 * Real.pi * s) = 0 := by linarith [hs.1]
  have h2 : Real.sin (2 * Real.pi * s) = 0 := by linarith [hs.2]
  rw [h1, h2] at hcs
  norm_num at hcs

/-- The round circle lies in the horizontal plane through the centre of the cube. -/
theorem roundStrand_snd_snd (s : ℝ) : (roundStrand s).2.2 = 1 / 2 :=
  rfl

/-- The vertical disc of radius `1/8` centred at the point `(1/4, 1/2, 1/2)` of the round circle,
in the plane through the axis of the circle, meets the circle in its centre only. -/
theorem roundDisc_inter {c : ℝ} (hc : c ≠ 0) {x y : ℝ} (hxy : x ^ 2 + y ^ 2 ≤ 1)
    (h : ((1 / 4, 1 / 2, 1 / 2) : ℝ × ℝ × ℝ) + x • (1 / 8, 0, 0) + y • (0, 0, c) ∈
      range roundStrand) : x = 0 ∧ y = 0 := by
  obtain ⟨s, hs⟩ := h
  simp only [roundStrand, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, add_zero,
    Prod.mk.injEq] at hs
  obtain ⟨h1, h2, h3⟩ := hs
  have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have hsin : Real.sin (2 * Real.pi * s) = 0 := by linarith
  have hcos : Real.cos (2 * Real.pi * s) = x / 2 - 1 := by linarith
  rw [hsin, hcos] at hcs
  have hx1 : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
  have hx2 : -1 ≤ x ∧ x ≤ 1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))
  have hx0 : x = 0 := by nlinarith [hx2.1, hx2.2]
  refine ⟨hx0, ?_⟩
  have hy : y * c = 0 := by linarith
  rcases mul_eq_zero.1 hy with h | h
  · exact h
  · exact absurd h hc

/-- At the point `(1/4, 1/2, 1/2)`, the radii `(1/8, 0, 0)` and `(0, 0, 1/8)` of the vertical disc
and the velocity of the round circle form a right-handed basis. -/
theorem det3_roundDisc_pos :
    0 < det3 (1 / 8, 0, 0) (0, 0, 1 / 8) (deriv roundStrand (1 / 2)) := by
  have hpi := Real.pi_pos
  rw [deriv_roundStrand]
  have h : 2 * Real.pi * (1 / 2) = Real.pi := by ring
  simp only [h, Real.cos_pi, Real.sin_pi, det3]
  norm_num
  positivity

/-- The radii `(1/8, 0, 0)` and `(0, 0, ± 1/8)` of the vertical disc and the velocity of the round
circle run in the direction `d`, at the point `(1/4, 1/2, 1/2)`, form a right-handed basis when
the sign is that of `d`. -/
theorem det3_roundDisc_outward_pos (d : Bool) :
    0 < det3 (1 / 8, 0, 0) (0, 0, outward d * (1 / 8)) (outward d • deriv roundStrand (1 / 2)) := by
  have h := det3_roundDisc_pos
  have e : det3 (1 / 8, 0, 0) (0, 0, outward d * (1 / 8)) (outward d • deriv roundStrand (1 / 2)) =
      outward d ^ 2 * det3 (1 / 8, 0, 0) (0, 0, 1 / 8) (deriv roundStrand (1 / 2)) := by
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e]
  cases d <;> simpa [outward] using h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

/-- The diagram of one round annulus in the cube, coloured by `X`: the core is the horizontal
circle `RibbonGraphB.roundStrand`, the framing is vertical, and the annulus is directed as the
parametrization of the circle when `d = true`, against it when `d = false`. -/
def roundAnnulus (X : C) (d : Bool) : Diagram (Boundary.empty : Boundary C) Boundary.empty where
  graph := annulusGraph d
  colouring := ⟨fun _ => X, fun c => c.elim0⟩
  strand := fun _ => roundStrand
  framing := fun _ _ => (0, 0, 1)
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top a ha
    cases top <;> simp [Boundary.empty] at ha
  plaque_upward := fun c => c.elim0
  strand_contDiff := fun _ => contDiff_roundStrand
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun c => c.elim0
  framing_independent := by
    intro r s _
    rw [deriv_roundStrand]
    rw [LinearIndependent.pair_iff]
    intro a b h
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, mul_one, add_zero, zero_add,
      Prod.mk_eq_zero, mul_neg, neg_eq_zero] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, h3⟩
    have hpi := Real.pi_pos
    have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    have : a * (Real.pi / 2) = 0 := by
      have e : a * (Real.pi / 2) = a * (Real.pi / 2 * Real.sin (2 * Real.pi * s)) *
          Real.sin (2 * Real.pi * s) + a * (Real.pi / 2 * Real.cos (2 * Real.pi * s)) *
          Real.cos (2 * Real.pi * s) := by
        linear_combination -(a * (Real.pi / 2)) * hcs
      rw [e, h1, h2]
      ring
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h (by positivity)
  plaque_immersion := fun c => c.elim0
  annular_periodic := fun _ _ => ⟨periodic_roundStrand, fun _ => rfl⟩
  strand_injective := by
    intro r r' s s' hs hs' h
    refine ⟨Subsingleton.elim (α := Fin 1) r r', ?_⟩
    obtain ⟨k, hk⟩ := roundStrand_eq_iff.1 h
    have h1 : |s - s'| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩
    rw [hk] at h1
    have h2 : |k| ≤ 1 := by exact_mod_cast h1
    have h3 := abs_le.1 h2
    have h4 : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases h4 with rfl | rfl | rfl
    · right
      exact ⟨rfl, by rw [hk]; norm_num⟩
    · left
      have : s - s' = 0 := by simpa using hk
      linarith
    · right
      exact ⟨rfl, by rw [hk]; norm_num⟩
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem_openCube := fun _ s _ _ => roundStrand_mem_openCube s
  plaque_mem_openCube := fun c => c.elim0
  free_end := by
    rintro ⟨r, e⟩ hb
    exact absurd hb.1 (by simp [annulusGraph])

/-- The points of the round annulus are the points of the round circle. -/
theorem roundAnnulus_support (X : C) (d : Bool) :
    (roundAnnulus X d).support = range roundStrand := by
  rw [range_roundStrand_eq_image]
  ext q
  simp only [support, mem_union, mem_iUnion]
  constructor
  · rintro (⟨r, hr⟩ | ⟨c, -⟩)
    · exact hr
    · exact c.elim0
  · intro hq
    exact Or.inl ⟨(0 : Fin 1), hq⟩

end Diagram

end RibbonGraphB
