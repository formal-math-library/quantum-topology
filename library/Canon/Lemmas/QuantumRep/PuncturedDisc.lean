/-
A topological disc around a point of the plane, and the plane with a fat hole.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# A topological disc around a point of the plane

Let `e` be a continuous injective map of the closed unit disc into the plane, as the discs
around the marked points of a surface are in a chart.  Nothing is known about the circle
`e (S¹)` beyond continuity.  Two facts about it are proved here.

* By invariance of domain the image of the open disc is a neighbourhood of the centre `e 0`
  (`QuantumRep.exists_closedBall_subset_image_ball`).
* A small round circle about `e 0` is homotopic, in the complement of `e 0`, to the circle
  `e (S¹)` run through a map `u` of the circle to itself
  (`QuantumRep.exists_homotopy_circle_image`): the preimage under `e` of the round circle is a
  loop of the punctured disc, and it is pushed radially onto the unit circle.  The same holds for
  every loop in the image of the open disc that misses the centre, and for a disc in any
  Hausdorff space (`QuantumRep.exists_homotopy_sphere_image`).  When `e 0 = 0`,
  the unit circle is therefore homotopic in the punctured plane to `e (S¹)` run through `u`
  (`QuantumRep.exists_homotopic_comp_of_disc`).  So an integer invariant of free homotopy
  classes of loops of the punctured plane that is multiplicative under maps of the circle and
  takes the value `1` or `-1` on the unit circle takes the value `1` or `-1` on `e (S¹)`.

The map `QuantumRep.fatCollar` sends the punctured plane onto the complement of the closed disc
of radius `1 / 2`, and `QuantumRep.fatCollarFill η` agrees with it outside the disc of radius `η`
and is linear inside, so that it is a continuous injective map of the whole plane.  For a
continuous injective map `J` of `ℂ × ℝ`, the map `(ζ, t) ↦ J (fatCollarFill η (e ζ), t)` is a
solid cylinder over the disc `e`: on its side it is `(ζ, t) ↦ J (fatCollar (e ζ), t)`, the
cylinder over the circle `e (S¹)` in the plane with the fat hole, and it does not meet the
points `J (fatCollar z, t)` with `z` off the disc.
-/

open Set Metric Function

open scoped unitInterval

namespace QuantumRep

/-- The radial map `z ↦ z (1 + 1 / |z|) / 2` of the punctured plane onto the complement of the
closed disc of radius `1 / 2`; its value at `0` is `0`. -/
noncomputable def fatCollar (z : ℂ) : ℂ :=
  (((1 + ‖z‖⁻¹) / 2 : ℝ) : ℂ) * z

/-- The map `fatCollar` with the hole filled: `z ↦ z (1 + 1 / max η |z|) / 2`, which is `fatCollar`
on `η ≤ |z|` and the linear map `z ↦ z (1 + 1 / η) / 2` on `|z| ≤ η`. -/
noncomputable def fatCollarFill (η : ℝ) (z : ℂ) : ℂ :=
  (((1 + (max η ‖z‖)⁻¹) / 2 : ℝ) : ℂ) * z

/-- Outside the disc of radius `η` the filled map is `fatCollar`. -/
theorem fatCollarFill_of_le {η : ℝ} {z : ℂ} (h : η ≤ ‖z‖) : fatCollarFill η z = fatCollar z := by
  rw [fatCollarFill, fatCollar, max_eq_right h]

/-- The map `fatCollar` sends the circle of radius `ρ` to the circle of radius `(ρ + 1) / 2`. -/
theorem norm_fatCollar {z : ℂ} (hz : z ≠ 0) : ‖fatCollar z‖ = (‖z‖ + 1) / 2 := by
  have h : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [fatCollar, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- The map `fatCollar` takes its values outside the closed disc of radius `1 / 2`. -/
theorem half_lt_norm_fatCollar {z : ℂ} (hz : z ≠ 0) : 1 / 2 < ‖fatCollar z‖ := by
  have h : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [norm_fatCollar hz]
  linarith

/-- The map `fatCollar` fixes the unit circle. -/
theorem fatCollar_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : fatCollar z = z := by
  rw [fatCollar, hz]
  norm_num

/-- The radius function of `fatCollarFill η`. -/
theorem norm_fatCollarFill {η : ℝ} (hη : 0 < η) (z : ℂ) :
    ‖fatCollarFill η z‖ = (‖z‖ + ‖z‖ / max η ‖z‖) / 2 := by
  have h : 0 < max η ‖z‖ := lt_max_of_lt_left hη
  rw [fatCollarFill, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  ring

/-- The map `fatCollarFill η` is continuous. -/
theorem continuous_fatCollarFill {η : ℝ} (hη : 0 < η) : Continuous (fatCollarFill η) := by
  have h : ∀ z : ℂ, max η ‖z‖ ≠ 0 := fun z => (lt_max_of_lt_left hη).ne'
  unfold fatCollarFill
  exact (Complex.continuous_ofReal.comp
    ((continuous_const.add ((continuous_const.max continuous_norm).inv₀ h)).div_const 2)).mul
    continuous_id

/-- The map `fatCollar` is continuous on the punctured plane. -/
theorem continuousOn_fatCollar : ContinuousOn fatCollar {0}ᶜ := by
  unfold fatCollar
  refine (Complex.continuous_ofReal.comp_continuousOn
    ((continuousOn_const.add (continuous_norm.continuousOn.inv₀ fun z hz => ?_)).div_const
      2)).mul continuousOn_id
  exact norm_ne_zero_iff.2 hz

/-- The radius function of `fatCollarFill η` is strictly increasing. -/
theorem norm_fatCollarFill_lt {η : ℝ} (hη : 0 < η) {z w : ℂ} (h : ‖z‖ < ‖w‖) :
    ‖fatCollarFill η z‖ < ‖fatCollarFill η w‖ := by
  rw [norm_fatCollarFill hη, norm_fatCollarFill hη]
  have hz : 0 < max η ‖z‖ := lt_max_of_lt_left hη
  have hw : 0 < max η ‖w‖ := lt_max_of_lt_left hη
  have key : ‖z‖ / max η ‖z‖ ≤ ‖w‖ / max η ‖w‖ := by
    rw [div_le_div_iff₀ hz hw]
    rcases le_total η ‖z‖ with h1 | h1
    · rw [max_eq_right h1, max_eq_right (h1.trans h.le), mul_comm]
    · rw [max_eq_left h1]
      rcases le_total η ‖w‖ with h2 | h2
      · rw [max_eq_right h2, mul_comm]
        exact mul_le_mul_of_nonneg_left h1 (norm_nonneg w)
      · rw [max_eq_left h2]
        exact mul_le_mul_of_nonneg_right h.le hη.le
  linarith

/-- The map `fatCollarFill η` is injective. -/
theorem injective_fatCollarFill {η : ℝ} (hη : 0 < η) : Injective (fatCollarFill η) := by
  intro z w h
  have hn : ‖z‖ = ‖w‖ := by
    rcases lt_trichotomy ‖z‖ ‖w‖ with h1 | h1 | h1
    · exact absurd (congrArg norm h) (norm_fatCollarFill_lt hη h1).ne
    · exact h1
    · exact absurd (congrArg norm h) (norm_fatCollarFill_lt hη h1).ne'
  have hpos : 0 < (1 + (max η ‖w‖)⁻¹) / 2 := by
    have : 0 < max η ‖w‖ := lt_max_of_lt_left hη
    positivity
  rw [fatCollarFill, fatCollarFill, hn] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hpos.ne') h

/-- **Invariance of domain for a disc.**  A continuous injective map of the closed unit disc
into the plane sends the open disc onto a neighbourhood of the image of the centre. -/
theorem exists_closedBall_subset_image_ball {e : ℂ → ℂ}
    (hec : ContinuousOn e (closedBall 0 1)) (hei : InjOn e (closedBall 0 1)) :
    ∃ η > 0, closedBall (e 0) η ⊆ e '' ball 0 1 := by
  have hU : IsOpen (e '' ball 0 1) :=
    Brouwer.isOpen_image_of_injOn isOpen_ball (hec.mono ball_subset_closedBall)
      (hei.mono ball_subset_closedBall)
  exact Metric.nhds_basis_closedBall.mem_iff.mp
    (hU.mem_nhds ⟨0, mem_ball_self one_pos, rfl⟩)

/-- **A loop in a topological disc.**  Let `e` be a continuous injective map of the closed unit
disc into a Hausdorff space and let `g` be a loop in the image of the open disc that misses
`e 0`.  Then `g` is homotopic, through loops that miss `e 0`, to the loop `ζ ↦ e (u ζ)` for a
continuous map `u` of the circle to itself: `u` is the direction of the preimage of `g` under
`e`, and the homotopy pushes that preimage radially onto the unit circle. -/
theorem exists_homotopy_sphere_image {Y : Type*} [TopologicalSpace Y] [T2Space Y] {e : ℂ → Y}
    (hec : ContinuousOn e (closedBall 0 1)) (hei : InjOn e (closedBall 0 1)) (g : C(Circle, Y))
    (hg : ∀ ζ, g ζ ∈ e '' ball 0 1) (hg0 : ∀ ζ, g ζ ≠ e 0) :
    ∃ (u : C(Circle, Circle)) (H : C(I × Circle, Y)), (∀ p, H p ≠ e 0) ∧
      (∀ ζ : Circle, H (0, ζ) = g ζ) ∧ ∀ ζ : Circle, H (1, ζ) = e (u ζ) := by
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  -- the preimage of the loop
  choose z hz hze using hg
  have hzD : ∀ ζ, z ζ ∈ closedBall (0 : ℂ) 1 := fun ζ => ball_subset_closedBall (hz ζ)
  have hzn : ∀ ζ, ‖z ζ‖ < 1 := fun ζ => mem_ball_zero_iff.1 (hz ζ)
  have hz0 : ∀ ζ, z ζ ≠ 0 := fun ζ h => hg0 ζ (by rw [← hze ζ, h])
  have hzpos : ∀ ζ, 0 < ‖z ζ‖ := fun ζ => norm_pos_iff.2 (hz0 ζ)
  -- it is continuous, because `e` is an embedding of the closed disc
  have hcomp : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hemb : Topology.IsEmbedding ((closedBall (0 : ℂ) 1).domRestrict e) :=
    ((continuousOn_iff_continuous_domRestrict.1 hec).isClosedEmbedding
      (injOn_iff_injective.1 hei)).isEmbedding
  have hzc : Continuous z := by
    have h1 : Continuous fun ζ : Circle => (⟨z ζ, hzD ζ⟩ : closedBall (0 : ℂ) 1) := by
      rw [hemb.continuous_iff]
      have h2 : ((closedBall (0 : ℂ) 1).domRestrict e ∘ fun ζ : Circle =>
          (⟨z ζ, hzD ζ⟩ : closedBall (0 : ℂ) 1)) = g :=
        funext fun ζ => hze ζ
      rw [h2]
      exact g.continuous
    exact continuous_subtype_val.comp h1
  have hnc : Continuous fun ζ : Circle => ‖z ζ‖⁻¹ :=
    (continuous_norm.comp hzc).inv₀ fun ζ => (hzpos ζ).ne'
  -- the direction of the preimage
  have hu : ∀ ζ, ((‖z ζ‖⁻¹ : ℝ) : ℂ) * z ζ ∈ Submonoid.unitSphere ℂ := fun ζ => by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (hzpos ζ).ne']
  let u : C(Circle, Circle) :=
    ⟨fun ζ => ⟨((‖z ζ‖⁻¹ : ℝ) : ℂ) * z ζ, hu ζ⟩,
      ((Complex.continuous_ofReal.comp hnc).mul hzc).subtype_mk _⟩
  -- the radial push
  set q : I × Circle → ℂ :=
    fun p => (((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖z p.2‖⁻¹ : ℝ) : ℂ) * z p.2 with hq
  have hqc : Continuous q := by
    refine (Complex.continuous_ofReal.comp ?_).mul (hzc.comp continuous_snd)
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul (hnc.comp continuous_snd))
  have hqn : ∀ p : I × Circle, ‖q p‖ = (1 - (p.1 : ℝ)) * ‖z p.2‖ + p.1 := by
    rintro ⟨s, ζ⟩
    have h1 : 0 ≤ (1 - (s : ℝ)) + (s : ℝ) * ‖z ζ‖⁻¹ :=
      add_nonneg (sub_nonneg.2 s.2.2) (mul_nonneg s.2.1 (inv_nonneg.2 (norm_nonneg _)))
    rw [hq, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1, add_mul, mul_assoc,
      inv_mul_cancel₀ (hzpos ζ).ne', mul_one]
  have hqD : ∀ p : I × Circle, q p ∈ closedBall (0 : ℂ) 1 := by
    rintro ⟨s, ζ⟩
    rw [mem_closedBall_zero_iff, hqn]
    have h1 := hzn ζ
    have h2 := s.2.1
    have h3 := s.2.2
    nlinarith
  have hq0 : ∀ p : I × Circle, q p ≠ 0 := by
    rintro ⟨s, ζ⟩ h
    have h1 := hqn (s, ζ)
    rw [h, norm_zero] at h1
    have h2 := hzpos ζ
    have h3 := s.2.1
    have h4 := s.2.2
    rcases eq_or_lt_of_le h3 with h5 | h5
    · simp only [← h5, sub_zero, one_mul, add_zero] at h1
      exact h2.ne h1
    · have : 0 ≤ (1 - (s : ℝ)) * ‖z ζ‖ := mul_nonneg (sub_nonneg.2 h4) h2.le
      linarith
  refine ⟨u, ⟨fun p => e (q p), hec.comp_continuous hqc hqD⟩, fun p => ?_, fun ζ => ?_,
    fun ζ => ?_⟩
  · exact fun h => hq0 p (hei (hqD p) h0 h)
  · show e (q (0, ζ)) = _
    rw [← hze ζ, hq]
    simp
  · show e (q (1, ζ)) = e (((‖z ζ‖⁻¹ : ℝ) : ℂ) * z ζ)
    rw [hq]
    simp

/-- **The circle around a topological disc.**  Let `e` be a continuous injective map of the
closed unit disc into the plane, and let the closed round disc of radius `η` about `e 0` lie in
the image of the open disc.  Then the round circle `ζ ↦ e 0 + η ζ` is homotopic, through loops
that miss `e 0`, to the loop `ζ ↦ e (u ζ)` for a continuous map `u` of the circle to itself:
`u` is the direction of the preimage of the round circle under `e`, and the homotopy pushes
that preimage radially onto the unit circle. -/
theorem exists_homotopy_circle_image {e : ℂ → ℂ} (hec : ContinuousOn e (closedBall 0 1))
    (hei : InjOn e (closedBall 0 1)) {η : ℝ} (hη : 0 < η)
    (hsub : closedBall (e 0) η ⊆ e '' ball 0 1) :
    ∃ (u : C(Circle, Circle)) (H : C(I × Circle, ℂ)), (∀ p, H p ≠ e 0) ∧
      (∀ ζ : Circle, H (0, ζ) = e 0 + η * ζ) ∧ ∀ ζ : Circle, H (1, ζ) = e (u ζ) :=
  exists_homotopy_sphere_image hec hei
    ⟨fun ζ => e 0 + η * ζ, by fun_prop⟩
    (fun ζ => hsub (by
      rw [mem_closedBall, dist_eq_norm]
      simp [abs_of_pos hη, Circle.norm_coe]))
    (fun ζ h => mul_ne_zero (Complex.ofReal_ne_zero.2 hη.ne') (Circle.coe_ne_zero ζ)
      (add_eq_left.1 h))

/-- **The unit circle and the circle around a topological disc.**  Let `e` be a continuous
injective map of the closed unit disc into the plane with `e 0 = 0`.  In the punctured plane
the unit circle `ℓ₀` is homotopic to the circle `ℓ₁ = e (S¹)` run through a continuous map `u`
of the circle to itself: the unit circle shrinks to a small round circle inside the image of
the disc, and that circle is moved to `e (S¹)` by `QuantumRep.exists_homotopy_circle_image`. -/
theorem exists_homotopic_comp_of_disc {e : ℂ → ℂ} (hec : ContinuousOn e (closedBall 0 1))
    (hei : InjOn e (closedBall 0 1)) (he0 : e 0 = 0) :
    ∃ (u : C(Circle, Circle)) (ℓ₀ ℓ₁ : C(Circle, ({0}ᶜ : Set ℂ))),
      (∀ ζ : Circle, (ℓ₀ ζ : ℂ) = ζ) ∧ (∀ ζ : Circle, (ℓ₁ ζ : ℂ) = e ζ) ∧
        ℓ₀.Homotopic (ℓ₁.comp u) := by
  obtain ⟨η, hη, hsub⟩ := exists_closedBall_subset_image_ball hec hei
  obtain ⟨u, H, hH, hH0, hH1⟩ := exists_homotopy_circle_image hec hei hη hsub
  rw [he0] at hH hH0
  have hD : ∀ ζ : Circle, (ζ : ℂ) ∈ closedBall (0 : ℂ) 1 := fun ζ => by
    rw [mem_closedBall_zero_iff, Circle.norm_coe]
  have he : ∀ ζ : Circle, e ζ ∈ ({0}ᶜ : Set ℂ) := fun ζ h =>
    Circle.coe_ne_zero ζ (hei (hD ζ) (mem_closedBall_self zero_le_one) (h.trans he0.symm))
  -- the radial homotopy from the unit circle to the round circle of radius `η`
  have hR : ∀ p : I × Circle, (((1 - (p.1 : ℝ)) + (p.1 : ℝ) * η : ℝ) : ℂ) * (p.2 : ℂ) ∈
      ({0}ᶜ : Set ℂ) := by
    rintro ⟨s, ζ⟩ h
    rcases mul_eq_zero.1 h with h1 | h1
    · have h2 : (1 - (s : ℝ)) + (s : ℝ) * η = 0 := Complex.ofReal_eq_zero.1 h1
      have h3 := s.2.1
      have h4 := s.2.2
      rcases eq_or_lt_of_le h3 with h5 | h5
      · simp only [← h5, sub_zero, zero_mul, add_zero] at h2
        exact one_ne_zero h2
      · have : 0 < (s : ℝ) * η := mul_pos h5 hη
        linarith
    · exact Circle.coe_ne_zero ζ h1
  have hRc : Continuous fun p : I × Circle =>
      (((1 - (p.1 : ℝ)) + (p.1 : ℝ) * η : ℝ) : ℂ) * (p.2 : ℂ) := by
    refine (Complex.continuous_ofReal.comp ?_).mul (continuous_subtype_val.comp continuous_snd)
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  let ℓ₀ : C(Circle, ({0}ᶜ : Set ℂ)) :=
    ⟨fun ζ => ⟨ζ, Circle.coe_ne_zero ζ⟩, continuous_subtype_val.subtype_mk _⟩
  let ℓ₁ : C(Circle, ({0}ᶜ : Set ℂ)) :=
    ⟨fun ζ => ⟨e ζ, he ζ⟩, (hec.comp_continuous continuous_subtype_val hD).subtype_mk _⟩
  let ℓη : C(Circle, ({0}ᶜ : Set ℂ)) :=
    ⟨fun ζ => ⟨η * ζ, mul_ne_zero (Complex.ofReal_ne_zero.2 hη.ne') (Circle.coe_ne_zero ζ)⟩,
      (continuous_const.mul continuous_subtype_val).subtype_mk _⟩
  have h₁ : ℓ₀.Homotopic ℓη :=
    ⟨{ toContinuousMap := ⟨fun p => ⟨_, hR p⟩, hRc.subtype_mk _⟩
       map_zero_left := fun ζ => Subtype.ext (by
        show (((1 - ((0 : I) : ℝ)) + ((0 : I) : ℝ) * η : ℝ) : ℂ) * (ζ : ℂ) = (ζ : ℂ)
        simp)
       map_one_left := fun ζ => Subtype.ext (by
        show (((1 - ((1 : I) : ℝ)) + ((1 : I) : ℝ) * η : ℝ) : ℂ) * (ζ : ℂ) = (η : ℂ) * ζ
        simp) }⟩
  have h₂ : ℓη.Homotopic (ℓ₁.comp u) :=
    ⟨{ toContinuousMap := ⟨fun p => ⟨H p, hH p⟩, H.continuous.subtype_mk _⟩
       map_zero_left := fun ζ => Subtype.ext (by
        show H (0, ζ) = (η : ℂ) * ζ
        rw [hH0, zero_add])
       map_one_left := fun ζ => Subtype.ext (hH1 ζ) }⟩
  exact ⟨u, ℓ₀, ℓ₁, fun _ => rfl, fun _ => rfl, h₁.trans h₂⟩

/-! ### The solid cylinder over the disc in the plane with a fat hole -/

section Cylinder

variable {e : ℂ → ℂ} {η : ℝ}

/-- A point off the image of the open disc is at distance more than `η` from `0`, so that
`fatCollarFill η` is `fatCollar` there. -/
theorem fatCollarFill_of_notMem (hsub : closedBall (0 : ℂ) η ⊆ e '' ball 0 1) {z : ℂ}
    (hz : z ∉ e '' ball 0 1) : fatCollarFill η z = fatCollar z := by
  refine fatCollarFill_of_le (le_of_not_gt fun h => hz (hsub ?_))
  rw [mem_closedBall_zero_iff]
  exact h.le

/-- The circle `e (S¹)` does not meet the image of the open disc. -/
theorem notMem_image_ball_of_mem_sphere (hei : InjOn e (closedBall 0 1)) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) : e ζ ∉ e '' ball 0 1 := by
  rintro ⟨z, hz, h⟩
  have h1 := hei (ball_subset_closedBall hz) (sphere_subset_closedBall hζ) h
  rw [h1, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hζ] at hz
  exact lt_irrefl _ hz

/-- On the circle `e (S¹)` the filled map is `fatCollar`. -/
theorem fatCollarFill_of_mem_sphere (hei : InjOn e (closedBall 0 1))
    (hsub : closedBall (0 : ℂ) η ⊆ e '' ball 0 1) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    fatCollarFill η (e ζ) = fatCollar (e ζ) :=
  fatCollarFill_of_notMem hsub (notMem_image_ball_of_mem_sphere hei hζ)

variable {Y : Type*} {J : ℂ × ℝ → Y}

/-- The solid cylinder `(ζ, t) ↦ J (fatCollarFill η (e ζ), t)` over the disc `e` is
continuous. -/
theorem continuousOn_fatCollarFill_cylinder [TopologicalSpace Y] (hJ : Continuous J)
    (hec : ContinuousOn e (closedBall 0 1)) (hη : 0 < η) :
    ContinuousOn (fun p : ℂ × ℝ => J (fatCollarFill η (e p.1), p.2))
      (closedBall (0 : ℂ) 1 ×ˢ univ) :=
  hJ.comp_continuousOn
    (((continuous_fatCollarFill hη).comp_continuousOn
      (hec.comp continuousOn_fst fun _ hp => hp.1)).prodMk continuousOn_snd)

/-- The solid cylinder `(ζ, t) ↦ J (fatCollarFill η (e ζ), t)` over the disc `e` is
injective. -/
theorem injOn_fatCollarFill_cylinder (hJ : Injective J) (hei : InjOn e (closedBall 0 1))
    (hη : 0 < η) :
    InjOn (fun p : ℂ × ℝ => J (fatCollarFill η (e p.1), p.2)) (closedBall (0 : ℂ) 1 ×ˢ univ) := by
  rintro ⟨z, t⟩ ⟨hz, -⟩ ⟨z', t'⟩ ⟨hz', -⟩ h
  have h' := hJ h
  rw [Prod.mk.injEq] at h'
  exact Prod.ext (hei hz hz' (injective_fatCollarFill hη h'.1)) h'.2

/-- The side of the solid cylinder over the disc `e` is the cylinder over the circle `e (S¹)`
in the plane with the fat hole. -/
theorem image_sphere_fatCollarFill_cylinder (hei : InjOn e (closedBall 0 1))
    (hsub : closedBall (0 : ℂ) η ⊆ e '' ball 0 1) (T : Set ℝ) :
    (fun p : ℂ × ℝ => J (fatCollarFill η (e p.1), p.2)) '' (sphere (0 : ℂ) 1 ×ˢ T) =
      (fun q : ℂ × ℝ => J (fatCollar q.1, q.2)) '' ((e '' sphere (0 : ℂ) 1) ×ˢ T) := by
  ext y
  constructor
  · rintro ⟨⟨ζ, t⟩, ⟨hζ, ht⟩, rfl⟩
    exact ⟨(e ζ, t), ⟨⟨ζ, hζ, rfl⟩, ht⟩, by
      simp only [fatCollarFill_of_mem_sphere hei hsub hζ]⟩
  · rintro ⟨⟨_, t⟩, ⟨⟨ζ, hζ, rfl⟩, ht⟩, rfl⟩
    exact ⟨(ζ, t), ⟨hζ, ht⟩, by simp only [fatCollarFill_of_mem_sphere hei hsub hζ]⟩

/-- The solid cylinder over the disc `e` does not meet the points `J (fatCollar z, t)` of the
plane with the fat hole that lie over points `z` off the disc. -/
theorem fatCollar_notMem_image_fatCollarFill_cylinder (hJ : Injective J) (hη : 0 < η)
    (hsub : closedBall (0 : ℂ) η ⊆ e '' ball 0 1) {z : ℂ} (hz : z ∉ e '' closedBall 0 1)
    (t : ℝ) :
    J (fatCollar z, t) ∉
      (fun p : ℂ × ℝ => J (fatCollarFill η (e p.1), p.2)) '' (closedBall (0 : ℂ) 1 ×ˢ univ) := by
  rintro ⟨⟨ζ, s⟩, ⟨hζ, -⟩, h⟩
  have h' := hJ h
  rw [Prod.mk.injEq] at h'
  have hz' : z ∉ e '' ball 0 1 := fun hc => hz (image_mono ball_subset_closedBall hc)
  rw [← fatCollarFill_of_notMem hsub hz'] at h'
  exact hz ⟨ζ, hζ, injective_fatCollarFill hη h'.1⟩

end Cylinder

end QuantumRep
