/-
The ends of the space of holomorphic rectangles that are sectors with a slit.
-/
import Canon.Lemmas.Published5.BrokenProducts
import Canon.Lemmas.Published5.BrokenRectangles
import Canon.Lemmas.Published5.FamilyEnds
import Canon.Lemmas.Published5.SlitSector

/-!
# Ends of the slit sectors

When the slit of a sector becomes longer, it reaches the circle and cuts the sector into two
triangles; when it becomes shorter, it shrinks to the centre and leaves one triangle and a constant
one.

## Main result

* `Published5.SlitSector.exists_isRectangleEnd_slitClass`: the two ends.
-/

open Complex Metric Set Filter
open HeegaardFloer hiding stripPoint
open FloerAnalysis FloerAnalysis.StripPath
open scoped Topology Manifold ContDiff

noncomputable section

namespace Published5

namespace SlitSector

/-- Between two edges there is no holomorphic disk that is not constant. -/
theorem breakingDisks_eq_empty {i j : Fin 4} (hij : i < j) (x y : ℂ) :
    breakingDisks 𝓘(ℝ, ℂ) (fun _ => rotation) (edges i) (edges j) x y = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro u ⟨⟨φ, -, ⟨hx, -, hi, hj⟩, -, hu⟩, z, hz⟩
  have hb : ‖(bottomPoint : ℂ)‖ = 1 ∧ (bottomPoint : ℂ).re = 0 := by simp [bottomPoint]
  have h0 : u bottomPoint ∈ edges i ∧ u bottomPoint ∈ edges j :=
    ⟨hi _ hb.1 hb.2.ge, hj _ hb.1 hb.2.le⟩
  have hu' := isHolomorphic_rotation_iff.1 hu
  refine hz ?_
  rcases eq_or_ne i 0 with rfl | hi0
  · have he : diskExtension (ContinuousMap.const (closedBall (0 : ℂ) 1) (u bottomPoint)) =
        fun _ => u bottomPoint := funext fun z => by unfold diskExtension; split_ifs <;> rfl
    have hn : u bottomPoint ≠ 0 := norm_ne_zero_iff.1 (h0.1.1.symm ▸ one_ne_zero)
    rw [eq_of_edges (v := ContinuousMap.const _ (u bottomPoint)) hu' (he ▸ diffContOnCl_const)
      (fun z _ => he ▸ hn) (fun z hz => ?_) hn rfl]
    · rfl
    · rcases le_total 0 (z : ℂ).re with hr | hr
      exacts [⟨0, hi z hz hr, h0.1⟩, ⟨j, hj z hz hr, h0.2⟩]
  · rw [eq_zero_of_rays hu' (fun z hz => ?_) ((eq_of_mem_edges hij h0 h0).2 hi0)]
    · rfl
    · rcases le_total 0 (z : ℂ).re with hr | hr
      exacts [⟨i, hi0, hi z hz hr⟩, ⟨j, (hij.trans_le' (Fin.zero_le _)).ne', hj z hz hr⟩]

variable {a b : C(closedBall (0 : ℂ) 1, ℂ)}

/-- The triangles with an edge on the circle are products of two factors. -/
theorem holomorphicTriangles_subset {j l : Fin 4} (hj : 0 < j) (ha : IsFactor a) (hb : IsFactor b)
    (h : (a * b) bottomPoint ∈ edges j ∧ (a * b) topPoint ∈ edges l)
    (h1 : ∀ t ≤ 0, stripArc (a * b) t 0 ∈ edges j) (h2 : ∀ t ≥ 0, stripArc (a * b) t 0 ∈ edges l) :
    a * b ∈ holomorphicTriangles 𝓘(ℝ, ℂ) (fun _ => rotation) (edges 0) (edges j) (edges l)
      ((a * b) bottomPoint) (stripArc (a * b) 0 0) ((a * b) topPoint) ∧
    ∀ x y v, holomorphicTriangles 𝓘(ℝ, ℂ) (fun _ => rotation) (edges 0) (edges j) (edges l) x y v ⊆
      {a * b} := by
  obtain ⟨f1, f2, ⟨f3, f4⟩, f5⟩ := ha.mul hb
  have hv := isWhitneyTriangle_iff_stripArc.2 ⟨⟨rfl, rfl, rfl⟩, ⟨⟨f3, h.1⟩, f4, h.2⟩, f5, h1, h2⟩
  refine ⟨⟨Quot.mk _ ⟨_, hv⟩, hv, rfl, isHolomorphic_rotation_iff.2 f1⟩, ?_⟩
  rintro x y v f ⟨ψ, hf, -, hs⟩
  have hbot : ‖(bottomPoint : ℂ)‖ = 1 ∧ (bottomPoint : ℂ).re = 0 ∧ (bottomPoint : ℂ).im ≤ 0 := by
    simp [bottomPoint]
  have hn : (a * b) bottomPoint ≠ 0 := norm_ne_zero_iff.1 (f3.1.symm ▸ one_ne_zero)
  refine eq_of_edges (isHolomorphic_rotation_iff.1 hs) f1 f2 (fun z hz => ?_) hn
    (eq_of_mem_edges hj ⟨hf.2.2.2.1 _ hbot.1 hbot.2.1.ge,
      hf.2.2.2.2.1 _ hbot.1 hbot.2.1.le hbot.2.2⟩ ⟨f3, h.1⟩).1
  rcases le_total 0 (z : ℂ).re with hr | hr
  · exact ⟨0, hf.2.2.2.1 z hz hr, hv.2.2.2.1 z hz hr⟩
  rcases le_total (z : ℂ).im 0 with hi | hi
  · exact ⟨j, hf.2.2.2.2.1 z hz hr hi, hv.2.2.2.2.1 z hz hr hi⟩
  · exact ⟨l, hf.2.2.2.2.2 z hz hr hi, hv.2.2.2.2.2 z hz hr hi⟩

/-- The triangle between the rays is constant. -/
theorem holomorphicTriangles_rays_subset : (0 : C(closedBall (0 : ℂ) 1, ℂ)) ∈
      holomorphicTriangles 𝓘(ℝ, ℂ) (fun _ => rotation) (edges 1) (edges 2) (edges 3) 0 0 0 ∧
    ∀ x y v, holomorphicTriangles 𝓘(ℝ, ℂ) (fun _ => rotation) (edges 1) (edges 2) (edges 3) x y v ⊆
      {0} := by
  have h0 : ∀ θ, (0 : ℂ) ∈ ray θ := fun θ => by simp [ray]
  have hv : IsWhitneyTriangle (edges 1) (edges 2) (edges 3) (0 : ℂ) 0 0 0 :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => h0 _, fun _ _ _ _ => h0 _,
      fun _ _ _ _ => h0 _⟩
  refine ⟨⟨Quot.mk _ ⟨_, hv⟩, hv, rfl, isHolomorphic_const _ 0⟩, ?_⟩
  rintro x y v f ⟨ψ, hf, -, hs⟩
  have hbot : ‖(bottomPoint : ℂ)‖ = 1 ∧ (bottomPoint : ℂ).re = 0 ∧ (bottomPoint : ℂ).im ≤ 0 := by
    simp [bottomPoint]
  have h1 : f bottomPoint ∈ edges 1 ∧ f bottomPoint ∈ edges 2 :=
    ⟨hf.2.2.2.1 _ hbot.1 hbot.2.1.ge, hf.2.2.2.2.1 _ hbot.1 hbot.2.1.le hbot.2.2⟩
  refine eq_zero_of_rays (isHolomorphic_rotation_iff.1 hs) (fun z hz => ?_)
    ((eq_of_mem_edges (by decide) h1 h1).2 (by decide))
  rcases le_total 0 (z : ℂ).re with hr | hr
  · exact ⟨1, by decide, hf.2.2.2.1 z hz hr⟩
  rcases le_total (z : ℂ).im 0 with hi | hi
  · exact ⟨2, by decide, hf.2.2.2.2.1 z hz hr hi⟩
  · exact ⟨3, by decide, hf.2.2.2.2.2 z hz hr hi⟩

/-- The rectangles break into two triangles when they become tall and into two others when they
become flat, and there are no other triangles. -/
theorem exists_breaks : ∃ (z z' : ℂ)
    (f : ↥(holomorphicTriangles 𝓘(ℝ, ℂ) (fun _ => rotation) (edges 0) (edges 1) (edges 2)
      (Complex.exp ((-(Real.pi / 3) : ℝ) * I)) 0 z))
    (g : ↥(holomorphicTriangles 𝓘(ℝ, ℂ) (fun _ => rotation) (edges 0) (edges 2) (edges 3) z 0
      (Complex.exp ((Real.pi / 3 : ℝ) * I))))
    (f' : ↥(holomorphicTriangles 𝓘(ℝ, ℂ) (fun _ => rotation) (edges 1) (edges 2) (edges 3) 0 0 z'))
    (g' : ↥(holomorphicTriangles 𝓘(ℝ, ℂ) (fun _ => rotation) (edges 0) (edges 1) (edges 3)
      (Complex.exp ((-(Real.pi / 3) : ℝ) * I)) z' (Complex.exp ((Real.pi / 3 : ℝ) * I)))),
    (∀ h : ℕ → ℝ, Tendsto h atTop atTop → BreaksTall f.1 g.1 fun n => (h n, slit (h n))) ∧
      (∀ h : ℕ → ℝ, (∀ n, 0 < h n) → Tendsto h atTop (𝓝 0) →
        BreaksFlat f'.1 g'.1 fun n => (h n, slit (h n))) ∧ ∀ x y v,
      (holomorphicTriangles 𝓘(ℝ, ℂ) (fun _ => rotation) (edges 0) (edges 1) (edges 2) x y v ⊆
          {f.1} ∧
        holomorphicTriangles 𝓘(ℝ, ℂ) (fun _ => rotation) (edges 0) (edges 2) (edges 3) x y v ⊆
          {g.1}) ∧
      holomorphicTriangles 𝓘(ℝ, ℂ) (fun _ => rotation) (edges 1) (edges 2) (edges 3) x y v ⊆
          {f'.1} ∧
        holomorphicTriangles 𝓘(ℝ, ℂ) (fun _ => rotation) (edges 0) (edges 1) (edges 3) x y v ⊆
          {g'.1} := by
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4, c5⟩ := corner_left
  have hθ : |-(Real.pi / 6)| ≤ Real.pi / 6 ∧ |Real.pi / 6| ≤ Real.pi / 6 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact ⟨le_rfl, le_rfl⟩
  have e1 : -(Real.pi / 6) + -(Real.pi / 6) = -(Real.pi / 3) := by ring
  have e2 : Real.pi / 6 + Real.pi / 6 = Real.pi / 3 := by ring
  have hb := eq_exp_of_mem_ray c1 isFactor_corner.norm_eq_one.1.1
  have ht := eq_exp_of_mem_ray c2 isFactor_corner.norm_eq_one.1.2
  have hB := isFactor_const hθ.1
  have hT := isFactor_const hθ.2
  rw [← hb] at hB
  rw [← ht] at hT
  have m1 : ∀ {z w : ℂ}, z ∈ ray (-(Real.pi / 6)) → w ∈ ray (-(Real.pi / 6)) → z * w ∈ edges 1 :=
    fun h h' => by have := mul_mem_ray h h'; rwa [e1] at this
  have m2 : ∀ {z w : ℂ}, z ∈ ray (Real.pi / 6) → w ∈ ray (-(Real.pi / 6)) → z * w ∈ edges 2 :=
    fun h h' => by have := mul_mem_ray h h'; rwa [add_neg_cancel] at this
  have m3 : ∀ {z w : ℂ}, z ∈ ray (Real.pi / 6) → w ∈ ray (Real.pi / 6) → z * w ∈ edges 3 :=
    fun h h' => by have := mul_mem_ray h h'; rwa [e2] at this
  have k1 := holomorphicTriangles_subset (by decide) isFactor_corner hB ⟨m1 c1 c1, m2 c2 c1⟩
    (fun t h => m1 (c4 t h) c1) fun t h => m2 (c5 t h) c1
  have k2 := holomorphicTriangles_subset (by decide) hT isFactor_corner ⟨m2 c2 c1, m3 c2 c2⟩
    (fun t h => m2 c2 (c4 t h)) fun t h => m3 c2 (c5 t h)
  have k3 := holomorphicTriangles_subset (by decide) isFactor_corner isFactor_corner
    ⟨m1 c1 c1, m3 c2 c2⟩ (fun t h => m1 (c4 t h) (c4 t h)) fun t h => m3 (c5 t h) (c5 t h)
  have hx : corner bottomPoint * corner bottomPoint = Complex.exp ((-(Real.pi / 3) : ℝ) * I) :=
    eq_exp_of_mem_ray (m1 c1 c1) (by rw [norm_mul, isFactor_corner.norm_eq_one.1.1, one_mul])
  have hw : corner topPoint * corner topPoint = Complex.exp ((Real.pi / 3 : ℝ) * I) :=
    eq_exp_of_mem_ray (m3 c2 c2) (by rw [norm_mul, isFactor_corner.norm_eq_one.1.2, one_mul])
  have h0 : ∀ c, stripArc (corner * c) 0 0 = 0 ∧ stripArc (c * corner) 0 0 = 0 := fun c =>
    ⟨mul_eq_zero_of_left c3 _, mul_eq_zero_of_right _ c3⟩
  have f1 := k1.1
  have f2 := k2.1
  have f3 := k3.1
  simp only [h0, ContinuousMap.mul_apply, ContinuousMap.const_apply, hx, hw] at f1 f2 f3
  refine ⟨_, _, ⟨_, f1⟩, ⟨_, f2⟩, ⟨_, holomorphicTriangles_rays_subset.1⟩, ⟨_, f3⟩, fun h hh => ?_,
    fun h hp hh => ?_, fun x y v => ⟨⟨k1.2 x y v, k2.2 x y v⟩,
      holomorphicTriangles_rays_subset.2 x y v, k3.2 x y v⟩⟩
  · exact ((isBroken_const corner hh).1.mul (isBroken_const corner hh).2).breaksInto
  · have hr := (tendsto_dualHeight_iff hp).2 hh
    have hq : Continuous fun u : C(closedBall (0 : ℂ) 1, ℂ) => quarterTurn u :=
      ContinuousMap.continuous_precomp _
    have h1 : slit 0 = corner * corner := by
      rw [slit, neg_zero, translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id]
    have h2 : quarterTurn (corner * corner) bottomPoint = 0 := by
      refine (congrArg (corner * corner) (Subtype.ext ?_)).trans (h0 corner).1
      rw [coe_stripPoint_zero_zero]
      simp [bottomPoint]
    have h3 := isBroken_of_tendsto (((hq.comp continuous_slit).tendsto 0).comp hh) hr
    rw [Function.comp_apply, h1, h2] at h3
    exact h3.breaksInto

/-- **The slit sector**: the two ends of this space of rectangles are modelled on the only two
broken rectangles. -/
theorem exists_isRectangleEnd_slitClass :
    ∃ (b b' : BrokenRectangle 𝓘(ℝ, ℂ) (fun _ _ _ => rotation) (fun _ _ _ _ => rotation)
        (fun _ _ => rotation) edges (Complex.exp ((-(Real.pi / 3) : ℝ) * I)) 0 0
        (Complex.exp ((Real.pi / 3 : ℝ) * I)))
      (γ : ℝ ≃ₜ ↥(rectangleModuli 𝓘(ℝ, ℂ) (fun _ _ => rotation) slitClass)),
      IsRectangleEnd b γ ∧ IsRectangleEnd b' (γ ∘ Neg.neg) ∧ ∀ c, c = b ∨ c = b' := by
  obtain ⟨z, z', f, g, f', g', hT, hF, h⟩ := exists_breaks
  exact exists_isRectangleEnd_of_family continuous_slit rectangleModuli_slitClass
    (fun i j x y h => breakingDisks_eq_empty h x y) (fun _ => (h _ _ _).1.1) (h _ _ _).1.2
    (fun _ => (h _ _ _).2.1) (h _ _ _).2.2 hT hF

end SlitSector

end Published5

end
