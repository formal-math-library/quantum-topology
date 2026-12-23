import Canon.Geometry.Manifold.RiemannSurface.OpenClosed
import Canon.Lemmas.RiemannSurface.HalfDiscMap
import Canon.Lemmas.RiemannSurface.SphereCharts
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Discs with open boundaries

The closed unit disc of the Riemann sphere, with disjoint arcs of the unit circle as its open
boundaries.  Near its ends an open boundary of any capped surface is continued by free boundary, so
with a single brane every capped surface is a surface with D-branes.
-/

open Set Topology Filter OnePoint
open scoped Manifold ContDiff
open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace SphereDisc

/-- Two angles that differ by less than a full turn give different points of the circle. -/
theorem exp_ne {a b : ℝ} (h : a ≠ b) (h' : |a - b| < 2 * Real.pi) :
    Circle.exp a ≠ Circle.exp b := by
  intro he
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at h'
  have h1 : |(m : ℝ)| < 1 := by nlinarith [Real.two_pi_pos, abs_nonneg (m : ℝ)]
  have h2 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  exact h (by simpa [h2] using hm)

section General

variable {a b c d : ℕ} (S : CappedOpenClosedSurface a b c d)

/-- Near an end an open boundary is continued by free boundary. -/
theorem eventually_mem_freeBoundary (o : Fin c ⊕ Fin d) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    {L : Filter ℝ} (hL : L ≤ 𝓝 t₀) (hLo : ∀ᶠ t in L, t ∉ Icc (0 : ℝ) 1) :
    ∀ᶠ t in L, S.arcParam o t ∈ S.freeBoundary := by
  have hcont (o : Fin c ⊕ Fin d) : Continuous fun t : ℝ =>
      circleArc (S.openStart o) (Sum.elim 1 (-1) o) (S.openLength o) t :=
    continuous_const.mul (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
  have h : ∀ᶠ t in L, ∀ o', ∀ t' ∈ Icc (0 : ℝ) 1, S.openHole o' = S.openHole o →
      circleArc (S.openStart o') (Sum.elim 1 (-1) o') (S.openLength o') t' ≠
        circleArc (S.openStart o) (Sum.elim 1 (-1) o) (S.openLength o) t := by
    refine eventually_all.2 fun o' => ?_
    by_cases ho : o' = o
    · subst ho
      obtain ⟨hl, hl'⟩ := S.openLength_mem o'
      have hsmall : ∀ᶠ t in L, S.openLength o' * (|t - t₀| + 1) < 2 * Real.pi := by
        have h1 : Continuous fun t : ℝ => S.openLength o' * (|t - t₀| + 1) := by fun_prop
        refine (h1.tendsto t₀).mono_left hL |>.eventually (gt_mem_nhds ?_)
        simpa using hl'
      filter_upwards [hsmall, hLo] with t ht ht1 t' ht' _ he
      have hne : t' ≠ t := fun h => ht1 (h ▸ ht')
      have habs : |t' - t| ≤ |t - t₀| + 1 := by
        calc |t' - t| = |(t₀ - t) + (t' - t₀)| := by congr 1; ring
          _ ≤ |t₀ - t| + |t' - t₀| := abs_add_le _ _
          _ ≤ |t - t₀| + 1 := by
            rw [abs_sub_comm t₀ t]
            have : |t' - t₀| ≤ 1 :=
              abs_le.2 ⟨by linarith [ht'.1, ht₀.2], by linarith [ht'.2, ht₀.1]⟩
            linarith
      have hs : |(Sum.elim 1 (-1) o' : ℝ)| = 1 := by rcases o' with o' | o' <;> simp
      have hs0 : (Sum.elim 1 (-1) o' : ℝ) ≠ 0 := fun h => by simp [h] at hs
      refine exp_ne ?_ ?_ (mul_left_cancel he)
      · exact fun h => hne (mul_left_cancel₀ (mul_ne_zero hs0 hl.ne') h)
      · rw [← mul_sub, abs_mul, abs_mul, hs, one_mul, abs_of_pos hl]
        exact (mul_le_mul_of_nonneg_left habs hl.le).trans_lt ht
    · by_cases hh : S.openHole o' = S.openHole o
      · have hK : IsClosed ((fun t : ℝ => circleArc (S.openStart o') (Sum.elim 1 (-1) o')
            (S.openLength o') t) '' Icc 0 1) := (isCompact_Icc.image (hcont o')).isClosed
        have hmem := hK.isOpen_compl.mem_nhds (x := circleArc (S.openStart o) (Sum.elim 1 (-1) o)
          (S.openLength o) t₀) (by
            rintro ⟨t', ht', he⟩
            exact S.disjoint_open ho hh t' ht' t₀ ht₀ he)
        filter_upwards [(((hcont o).tendsto t₀).mono_left hL).eventually hmem] with t ht t' ht' _ he
        exact ht ⟨t', ht', he⟩
      · exact Eventually.of_forall fun t t' _ h => absurd h hh
  filter_upwards [h] with t ht
  exact ⟨S.openHole o, _, ⟨S.openHole_not_mem o, fun o' t' ht' h => ht o' t' ht' h⟩, rfl⟩

/-- A capped surface as a surface with D-branes, when there is one brane only. -/
def oneBrane : CappedDBraneSurface (⟨a, c, fun _ => (), fun _ => ()⟩ : OpenClosedBoundary Unit)
    ⟨b, d, fun _ => (), fun _ => ()⟩ where
  surface := S
  label _ := ()
  isLocallyConstant_label := IsLocallyConstant.const ()
  label_start o := (eventually_mem_freeBoundary S o ⟨le_rfl, zero_le_one⟩ nhdsWithin_le_nhds
    (eventually_mem_nhdsWithin.mono fun _ ht h => not_lt.2 h.1 ht)).mono fun _ h => ⟨h, rfl⟩
  label_end o := (eventually_mem_freeBoundary S o ⟨zero_le_one, le_rfl⟩ nhdsWithin_le_nhds
    (eventually_mem_nhdsWithin.mono fun _ ht h => not_lt.2 h.2 ht)).mono fun _ h => ⟨h, rfl⟩

end General

/-- The hole `|z| > 1` of the sphere, with the coordinate `1 / z`. -/
def hole : BoundaryCoordinates (OnePoint ℂ) 1 where
  point _ := ∞
  coord _ := chartInfty
  coord_mem _ := IsManifold.subset_maximalAtlas chartInfty_mem_atlas
  point_mem _ := by simp [chartInfty_source]
  coord_point _ := by simp [chartInfty_apply]
  closedBall_subset _ := by simp [chartInfty_target]
  pairwise_disjoint a b h := absurd (Subsingleton.elim a b) h

/-- Its boundary circle is parametrised by `ζ ↦ ζ`. -/
theorem boundaryParam_hole (i : Fin 1) (ζ : Circle) :
    hole.boundaryParam i ζ = ((ζ : ℂ) : OnePoint ℂ) := by
  refine (chartInfty_symm_apply _).trans ?_
  rw [sphereInv_coe_of_ne (inv_ne_zero (Circle.coe_ne_zero ζ)), inv_inv]

/-- Outside the hole is the closed unit disc. -/
theorem surface_hole : hole.surface = (↑) '' {z : ℂ | ‖z‖ ≤ 1} := by
  ext x
  constructor
  · intro h
    induction x using OnePoint.rec with
    | infty =>
      refine (h 0 ⟨0, Metric.mem_ball_self one_pos, ?_⟩).elim
      exact sphereInv_zero
    | coe z =>
      refine ⟨z, show ‖z‖ ≤ 1 from not_lt.1 fun hz => h 0 ⟨z⁻¹, ?_, ?_⟩, rfl⟩
      · rw [mem_ball_zero_iff, norm_inv]
        exact inv_lt_one_of_one_lt₀ hz
      · have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans hz)
        change sphereInv ((z⁻¹ : ℂ) : OnePoint ℂ) = z
        rw [sphereInv_coe_of_ne (inv_ne_zero hz0), inv_inv]
  · rintro ⟨z, hz, rfl⟩ i ⟨w, hw, h⟩
    rw [mem_ball_zero_iff] at hw
    change sphereInv (w : OnePoint ℂ) = z at h
    rcases eq_or_ne w 0 with rfl | hw0
    · simp at h
    · rw [sphereInv_coe_of_ne hw0, OnePoint.coe_eq_coe] at h
      rw [← h, mem_ofPred_eq, norm_inv] at hz
      exact absurd hz (not_le.2 ((one_lt_inv₀ (norm_pos_iff.2 hw0)).2 hw))

/-- Its interior is inside the unit circle. -/
theorem exists_of_mem_interior {x : OnePoint ℂ} (hx : x ∈ interior hole.surface) :
    ∃ z : ℂ, ‖z‖ < 1 ∧ (z : OnePoint ℂ) = x := by
  obtain ⟨z, hz, rfl⟩ := surface_hole ▸ interior_subset hx
  refine ⟨z, lt_of_le_of_ne hz fun h1 => ?_, rfl⟩
  have h2 : z ∈ interior {z : ℂ | ‖z‖ ≤ 1} := by
    refine mem_interior.2 ⟨((↑) : ℂ → OnePoint ℂ) ⁻¹' interior hole.surface, fun w hw => ?_,
      isOpen_interior.preimage continuous_coe, hx⟩
    obtain ⟨v, hv, h⟩ := surface_hole ▸ interior_subset (show (w : OnePoint ℂ) ∈ _ from hw)
    exact OnePoint.coe_injective h ▸ hv
  have h3 : {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall 0 1 := by ext; simp
  rw [h3, interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at h2
  exact h2.ne h1

/-- A map of the plane as a map of the sphere. -/
def extend (f : ℂ → ℂ) (x : OnePoint ℂ) : OnePoint ℂ := (f (chartZero x) : ℂ)

/-- Its value at a point of the plane. -/
@[simp] theorem extend_coe (f : ℂ → ℂ) (z : ℂ) : extend f z = (f z : OnePoint ℂ) := by
  rw [extend, chartZero_coe]

/-- The image of the closed disc. -/
theorem image_extend (f : ℂ → ℂ) :
    extend f '' hole.surface = (↑) '' (f '' {z | ‖z‖ ≤ 1}) := by
  rw [surface_hole, image_image, image_image]
  exact image_congr fun z _ => extend_coe f z

/-- A map injective on the closed disc. -/
theorem injOn_extend {f : ℂ → ℂ} (hf : InjOn f {z | ‖z‖ ≤ 1}) : InjOn (extend f) hole.surface := by
  rw [surface_hole]
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
  rw [extend_coe, extend_coe, OnePoint.coe_eq_coe] at h
  rw [hf hz hw h]

/-- A map continuous on the closed disc. -/
theorem continuousOn_extend {f : ℂ → ℂ} (hf : ContinuousOn f {z | ‖z‖ ≤ 1}) :
    ContinuousOn (extend f) hole.surface := by
  refine continuous_coe.comp_continuousOn (hf.comp (chartZero.continuousOn.mono ?_) ?_)
  · rw [surface_hole, chartZero_source]
    exact image_subset_range _ _
  · rw [surface_hole]
    rintro _ ⟨z, hz, rfl⟩
    rwa [chartZero_coe]

/-- A map holomorphic in the open disc. -/
theorem mdifferentiableOn_extend {f : ℂ → ℂ} (hf : ∀ z, ‖z‖ < 1 → DifferentiableAt ℂ f z) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (extend f) (interior hole.surface) := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := exists_of_mem_interior hx
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) chartZero (z : OnePoint ℂ) :=
    mdifferentiableAt_atlas chartZero_mem_atlas (by simp [chartZero_source])
  have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (chartZero (z : OnePoint ℂ)) := by
    rw [chartZero_coe]
    exact (hf z hz).mdifferentiableAt
  have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) chartZero.symm (f (chartZero (z : OnePoint ℂ))) :=
    mdifferentiableAt_atlas_symm chartZero_mem_atlas (by simp [chartZero_target])
  exact (h3.comp (z : OnePoint ℂ) (h2.comp (z : OnePoint ℂ) h1)).mdifferentiableWithinAt

open HalfDisc in
/-- The upper and the lower half of the disc cover it. -/
theorem image_toHalf_union :
    extend toHalf '' hole.surface ∪ extend toLower '' hole.surface = hole.surface := by
  rw [image_extend, image_extend, surface_hole, ← image_union, image_toHalf, image_toLower]
  congr 1
  ext z
  simp only [mem_union, mem_ofPred_eq]
  have := le_total 0 z.im
  tauto

open HalfDisc in
/-- The upper and the lower half of the disc meet in the diameter. -/
theorem image_toHalf_inter :
    extend toHalf '' hole.surface ∩ extend toLower '' hole.surface =
      (↑) '' {z : ℂ | ‖z‖ ≤ 1 ∧ z.im = 0} := by
  rw [image_extend, image_extend, ← image_inter OnePoint.coe_injective, image_toHalf,
    image_toLower]
  congr 1
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · exact fun h => ⟨h.1.1, h.2.2.antisymm h.1.2⟩
  · exact fun h => ⟨⟨h.1, h.2.ge⟩, h.1, h.2.le⟩

/-- The closed unit disc with open boundaries: arcs of the unit circle that do not cover it. -/
def disc {c d : ℕ} (start : Fin c ⊕ Fin d → Circle) (length : Fin c ⊕ Fin d → ℝ)
    (hl : ∀ o, length o ∈ Ioo 0 (2 * Real.pi))
    (hd : Pairwise fun o o' => ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      circleArc (start o) (Sum.elim 1 (-1) o) (length o) t ≠
        circleArc (start o') (Sum.elim 1 (-1) o') (length o') t')
    (hf : ∃ ζ, ∀ o, ∀ t ∈ Icc (0 : ℝ) 1,
      circleArc (start o) (Sum.elim 1 (-1) o) (length o) t ≠ ζ) :
    CappedOpenClosedSurface 0 0 c d where
  carrier := OnePoint ℂ
  holes := 1
  coords := hole
  closed := ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  openHole _ := 0
  openStart := start
  openLength := length
  openLength_mem := hl
  openHole_not_mem _ := fun ⟨i, _⟩ => isEmptyElim i
  disjoint_open _ _ h _ := hd h
  standing x := ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _,
    .inr (hf.imp fun _ h => ⟨fun ⟨i, _⟩ => isEmptyElim i, fun o t ht _ => h o t ht⟩)⟩

end SphereDisc
