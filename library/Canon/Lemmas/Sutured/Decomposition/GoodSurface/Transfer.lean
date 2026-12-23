/-
Outer classes carried along a motion of a window.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Normalise

/-!
# Outer classes carried by a motion in a window

A motion in a window keeps the vertical lines, starts at the identity, rests outside a box and
does not tilt next to the boundary.  A surface which is a graph near the boundary and its image,
again such a graph, have the classes of the first among those of the second: the field standard
next to the boundary is carried along, and in the thin collar, where it points up or is a rotated
model field, it is blended with itself.

## Main definitions

* `Sutured.GoodSurface.Motion`: a motion of the coordinates with its differentials.
* `Sutured.GoodSurface.Window.Carries`: the motion carries one surface to the other.

## Main results

* `Sutured.GoodSurface.Window.Carries.isOuter`: outer classes are carried.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Filter

noncomputable section

namespace Sutured.GoodSurface

/-- A motion of the half-space along vertical lines: where each point comes from, and the last row
of the differential there. -/
structure Motion where
  /-- The point carried to a given one. -/
  src : ℝ → EuclideanHalfSpace 3 → EuclideanHalfSpace 3
  /-- The tilt by depth. -/
  tiltDepth : ℝ → EuclideanHalfSpace 3 → ℝ
  /-- The tilt by position. -/
  tiltPosition : ℝ → EuclideanHalfSpace 3 → ℝ
  /-- The stretch of the height. -/
  stretch : ℝ → EuclideanHalfSpace 3 → ℝ
  continuous_src : Continuous (uncurry src)
  continuous_tiltDepth : Continuous (uncurry tiltDepth)
  continuous_tiltPosition : Continuous (uncurry tiltPosition)
  continuous_stretch : Continuous (uncurry stretch)
  stretch_pos : ∀ s y, 0 < stretch s y
  src_depth : ∀ s y, (src s y).1 0 = y.1 0
  src_position : ∀ s y, (src s y).1 1 = y.1 1
  src_mem : ∀ s y, |y.1 2| ≤ radius → |(src s y).1 2| ≤ radius
  tiltDepth_eq_zero : ∀ s y, |3 * y.1 0| ≤ 1 → tiltDepth s y = 0
  start : ∀ y, src 0 y = y ∧ tiltDepth 0 y = 0 ∧ tiltPosition 0 y = 0 ∧ stretch 0 y = 1
  rest : ∀ s y, (1 ≤ y.1 0 ∨ 1 ≤ |y.1 1| ∨ radius - 1 ≤ |y.1 2|) →
    src s y = y ∧ tiltDepth s y = 0 ∧ tiltPosition s y = 0 ∧ stretch s y = 1

/-- The carried vector. -/
def Motion.carry (μ : Motion) (s : ℝ) (y : EuclideanHalfSpace 3)
    (a : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a 0, a 1, μ.tiltDepth s y * a 0 + μ.tiltPosition s y * a 1 + μ.stretch s y * a 2]

theorem Motion.carry_smul (μ : Motion) (s : ℝ) (y : EuclideanHalfSpace 3) (c : ℝ)
    (a : EuclideanSpace ℝ (Fin 3)) : μ.carry s y (c • a) = c • μ.carry s y a := by
  ext i
  fin_cases i <;> simp [Motion.carry]
  ring

theorem Motion.carry_neg (μ : Motion) (s : ℝ) (y : EuclideanHalfSpace 3)
    (a : EuclideanSpace ℝ (Fin 3)) : μ.carry s y (-a) = -μ.carry s y a := by
  simpa using μ.carry_smul s y (-1) a

theorem Motion.carry_injective (μ : Motion) (s : ℝ) (y : EuclideanHalfSpace 3) :
    Injective (μ.carry s y) := fun a b h => by
  have h0 : a 0 = b 0 := by
    simpa [Motion.carry] using congrArg (fun c : EuclideanSpace ℝ (Fin 3) => c 0) h
  have h1 : a 1 = b 1 := by
    simpa [Motion.carry] using congrArg (fun c : EuclideanSpace ℝ (Fin 3) => c 1) h
  have h2 := congrArg (fun c : EuclideanSpace ℝ (Fin 3) => c 2) h
  simp [Motion.carry, h0, h1, (μ.stretch_pos s y).ne'] at h2
  ext i
  fin_cases i
  exacts [h0, h1, h2]

theorem Motion.carry_rest (μ : Motion) {s : ℝ} {y : EuclideanHalfSpace 3}
    (h : 1 ≤ y.1 0 ∨ 1 ≤ |y.1 1| ∨ radius - 1 ≤ |y.1 2|) (a : EuclideanSpace ℝ (Fin 3)) :
    μ.carry s y a = a := by
  obtain ⟨-, h0, h1, h2⟩ := μ.rest s y h
  ext i
  fin_cases i <;> simp [Motion.carry, h0, h1, h2]

theorem Motion.nonOpposite_carry (μ : Motion) (s : ℝ) (y : EuclideanHalfSpace 3)
    {a b : EuclideanSpace ℝ (Fin 3)} (ha : a ≠ 0) (hb : b ≠ 0) (h : NonOpposite a b) :
    NonOpposite (μ.carry s y a) (μ.carry s y b) := by
  have h0 : μ.carry s y 0 = 0 := by simpa using μ.carry_smul s y 0 0
  have hne : ∀ c, c ≠ 0 → μ.carry s y c ≠ 0 := fun c hc hc' =>
    hc (μ.carry_injective s y (hc'.trans h0.symm))
  rw [nonOpposite_iff (hne a ha) (hne b hb)]
  rintro ⟨c, hc, he⟩
  rw [← μ.carry_neg, ← μ.carry_smul] at he
  exact (nonOpposite_iff ha hb).1 h ⟨c, hc, μ.carry_injective s y he⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ}

/-- A height function of compact support has derivative zero outside its support. -/
theorem deriv_eq_zero_of_one_le_abs {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (h0 : ∀ u, 1 ≤ |u| → G u = 0) {u : ℝ} (hu : 1 ≤ |u|) : deriv G u = 0 := by
  have hd := (hG.differentiable (by simp) u).hasDerivAt
  rcases le_abs.1 hu with h | h
  · exact (uniqueDiffWithinAt_Ici u).eq_deriv _ hd.hasDerivWithinAt
      ((hasDerivWithinAt_const u (Ici u) (0 : ℝ)).congr
        (fun t (ht : u ≤ t) => h0 t ((h.trans ht).trans (le_abs_self _))) (h0 u hu))
  · exact (uniqueDiffWithinAt_Iic u).eq_deriv _ hd.hasDerivWithinAt
      ((hasDerivWithinAt_const u (Iic u) (0 : ℝ)).congr
        (fun t (ht : t ≤ u) => h0 t (le_abs.2 (Or.inr (by linarith)))) (h0 u hu))

namespace Window

variable (W : Window S) {S₁ S₂ : DecomposingSurface γ} {G₁ G₂ : ℝ → ℝ} {θ : ℝ → ℝ → ℝ}

/-- The motion carries the surface `S₁` to `S₂`, the points corresponding by `e`. -/
structure Carries (μ : Motion) (S₁ S₂ : DecomposingSurface γ) (e : S₂.Surface → S₁.Surface) :
    Prop where
  continuous : Continuous e
  inside : ∀ p y, W.chart y = S₂.tube (p, 0) → S₁.tube (e p, 0) = W.chart (μ.src 1 y)
  inside_positive : ∀ p y, W.chart y = S₂.tube (p, 0) → ∀ a,
    (∃ b : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (e p, (0 : ℝ)),
      (show EuclideanSpace ℝ (Fin 2) × ℝ from b) ∈ positiveSide ∧
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S₁.tube (e p, 0) b : EuclideanSpace ℝ (Fin 3)) =
          W.write (W.chart (μ.src 1 y)) a) →
    ∃ b : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (p, (0 : ℝ)),
      (show EuclideanSpace ℝ (Fin 2) × ℝ from b) ∈ positiveSide ∧
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S₂.tube (p, 0) b : EuclideanSpace ℝ (Fin 3)) =
          W.write (W.chart y) (μ.carry 1 y a)
  outside : ∀ p, S₂.tube (p, 0) ∉ W.chart '' box radius → S₁.tube (e p, 0) = S₂.tube (p, 0)
  outside_positive : ∀ p, S₂.tube (p, 0) ∉ W.chart '' box radius →
    ∀ a : EuclideanSpace ℝ (Fin 3),
    (∃ b : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (e p, (0 : ℝ)),
      (show EuclideanSpace ℝ (Fin 2) × ℝ from b) ∈ positiveSide ∧
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S₁.tube (e p, 0) b : EuclideanSpace ℝ (Fin 3)) =
          a) →
    ∃ b : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (p, (0 : ℝ)),
      (show EuclideanSpace ℝ (Fin 2) × ℝ from b) ∈ positiveSide ∧
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S₂.tube (p, 0) b : EuclideanSpace ℝ (Fin 3)) = a
  boundary : ∀ p ∈ (𝓡∂ 2).boundary S₂.Surface, e p ∈ (𝓡∂ 2).boundary S₁.Surface

variable {μ : Motion}

/-- The blend of a field with its image is continuous. -/
theorem continuous_blendField (μ : Motion) {w : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3)}
    (hw : Continuous w) (r₀ : ℝ) :
    Continuous fun z : ℝ × EuclideanHalfSpace 3 => ramp (r₀ / 2) r₀ (z.2.1 0) • w z.2 +
      (1 - ramp (r₀ / 2) r₀ (z.2.1 0)) • μ.carry z.1 z.2 (w (μ.src z.1 z.2)) := by
  have hs : Continuous fun z : ℝ × EuclideanHalfSpace 3 => w (μ.src z.1 z.2) :=
    hw.comp μ.continuous_src
  have hc : ∀ j : Fin 3, Continuous fun z : ℝ × EuclideanHalfSpace 3 =>
      (w (μ.src z.1 z.2)) j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp hs
  have hl : Continuous fun z : ℝ × EuclideanHalfSpace 3 =>
      μ.carry z.1 z.2 (w (μ.src z.1 z.2)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      exacts [hc 0, hc 1, (((show Continuous fun z : ℝ × EuclideanHalfSpace 3 =>
        μ.tiltDepth z.1 z.2 from μ.continuous_tiltDepth).mul (hc 0)).add
          ((show Continuous fun z : ℝ × EuclideanHalfSpace 3 =>
            μ.tiltPosition z.1 z.2 from μ.continuous_tiltPosition).mul (hc 1))).add
          ((show Continuous fun z : ℝ × EuclideanHalfSpace 3 =>
            μ.stretch z.1 z.2 from μ.continuous_stretch).mul (hc 2))])
  have hramp : Continuous fun z : ℝ × EuclideanHalfSpace 3 => ramp (r₀ / 2) r₀ (z.2.1 0) :=
    (continuous_ramp _ _).comp ((EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
        (continuous_subtype_val.comp continuous_snd))
  exact (hramp.smul (hw.comp continuous_snd)).add ((continuous_const.sub hramp).smul hl)

/-- **The blended field:** a standard field carried by the motion, left alone next to the
boundary. -/
theorem exists_blended_field (hθ : W.IsAngle θ) (μ : Motion)
    {v : ∀ p : M, TangentSpace (𝓡∂ 3) p} (hv : γ.IsBoundaryCompatible v) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀' : 3 * r₀ ≤ 1)
    (hstd : ∀ x, x.1 0 ≤ r₀ → x ∈ box radius → W.read (W.chart x) (v (W.chart x)) =
      modelField (ramp (r₀ / 4) (r₀ / 2) (x.1 0) * θ (x.1 1) (x.1 2)) (x.1 2)) :
    ∃ v' : ∀ p : M, TangentSpace (𝓡∂ 3) p, γ.IsBoundaryCompatible v' ∧
      γ.AreHomologousFields v v' ∧
      (∀ y, W.read (W.chart y) (v' (W.chart y)) =
        ramp (r₀ / 2) r₀ (y.1 0) • W.read (W.chart y) (v (W.chart y)) +
          (1 - ramp (r₀ / 2) r₀ (y.1 0)) •
            μ.carry 1 y (W.read (W.chart (μ.src 1 y)) (v (W.chart (μ.src 1 y))))) ∧
      ∀ p ∉ W.chart '' box radius, v' p = v p := by
  set w : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3) :=
    fun x => W.read (W.chart x) (v (W.chart x)) with hw
  have hwc : Continuous w := continuousOn_univ.1 (W.continuousOn_read (σ := fun x => v (W.chart x))
    (hv.1.comp W.isOpenEmbedding.continuous).continuousOn fun x _ => mem_range_self x)
  have hw0 : ∀ x, w x ≠ 0 := fun x h => hv.2.1 (W.chart x) (by
    rw [← W.write_read (W.chart x) (v (W.chart x))]
    exact (congrArg _ h).trans (map_zero (W.frame _)))
  set f : ℝ → EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3) := fun s y =>
    ramp (r₀ / 2) r₀ (y.1 0) • w y +
      (1 - ramp (r₀ / 2) r₀ (y.1 0)) • μ.carry s y (w (μ.src s y)) with hf
  have hrest : ∀ s y, (1 ≤ y.1 0 ∨ 1 ≤ |y.1 1| ∨ radius - 1 ≤ |y.1 2|) → f s y = w y :=
    fun s y h => by
      simp only [hf, μ.carry_rest h, (μ.rest s y h).1]
      module
  have hne : ∀ s y, f s y ≠ 0 := fun s y => by
    by_cases hr : 1 ≤ y.1 0 ∨ 1 ≤ |y.1 1| ∨ radius - 1 ≤ |y.1 2|
    · exact hrest s y hr ▸ hw0 y
    simp only [not_or, not_le] at hr
    obtain ⟨hr0, hr1, hr2⟩ := hr
    rcases le_or_gt r₀ (y.1 0) with h | h
    · have : ramp (r₀ / 2) r₀ (y.1 0) = 0 :=
        ramp_eq_zero (by linarith) (h.trans (le_abs_self _))
      simp only [hf, this, zero_smul, zero_add, sub_zero, one_smul]
      have h0 : μ.carry s y 0 = 0 := by simpa using μ.carry_smul s y 0 0
      exact fun hz => hw0 _ (μ.carry_injective s y (hz.trans h0.symm))
    rcases le_or_gt (y.1 0) (r₀ / 2) with h' | h'
    · have : ramp (r₀ / 2) r₀ (y.1 0) = 1 :=
        ramp_eq_one (by linarith) (by rwa [abs_of_nonneg y.2])
      simpa [hf, this] using hw0 y
    have hbox : y ∈ box radius := ⟨hr0.le, hr1.le.trans (by unfold radius; linarith [ten_le_reach]),
      (hr2.le).trans (by linarith)⟩
    have hsrc : μ.src s y ∈ box radius := ⟨(μ.src_depth s y).trans_le hr0.le,
      (μ.src_position s y).symm ▸ hbox.2.1, μ.src_mem s y hbox.2.2⟩
    have hzero : ramp (r₀ / 4) (r₀ / 2) (y.1 0) = 0 :=
      ramp_eq_zero (by linarith) (h'.le.trans (le_abs_self _))
    have hy : w y = modelField 0 (y.1 2) := by
      rw [hw]
      simp only
      rw [hstd y h.le hbox, hzero, zero_mul]
    have hy' : w (μ.src s y) = modelField 0 ((μ.src s y).1 2) := by
      rw [hw]
      simp only
      rw [hstd _ ((μ.src_depth s y).trans_le h.le) hsrc, μ.src_depth, hzero, zero_mul]
    intro hz
    have h2 := congrArg (fun a : EuclideanSpace ℝ (Fin 3) => a 2) hz
    have htd := μ.tiltDepth_eq_zero s y (abs_le.2 ⟨by linarith [y.2], by linarith⟩)
    simp [hf, hy, hy', modelField, Motion.carry, htd] at h2
    obtain ⟨ht0, ht1⟩ := ramp_mem (r₀ / 2) r₀ (y.1 0)
    have := convex_Ioi (0 : ℝ) (μ.stretch_pos s y) (show (0 : ℝ) < 1 by norm_num)
      (sub_nonneg.2 ht1) ht0 (sub_add_cancel 1 _)
    simp only [mem_Ioi, smul_eq_mul] at this
    linarith
  obtain ⟨v', hv', hhom, hread, hout⟩ := W.exists_modify hv f
    (continuous_blendField μ hwc r₀)
    (fun y => by
      obtain ⟨h0, h1, h2, h3⟩ := μ.start y
      have : μ.carry 0 y (w y) = w y := by
        ext i
        fin_cases i <;> simp [Motion.carry, h1, h2, h3]
      simp only [hf, h0, this]
      module)
    (isCompact_box radius)
    (fun s y hy => hrest s y (by
      by_contra h
      simp only [not_or, not_le] at h
      exact hy ⟨h.1.le, h.2.1.le.trans (by unfold radius; linarith [ten_le_reach]),
        h.2.2.le.trans (by linarith)⟩))
    (fun s _ y => hne s y) fun s _ y => by
      refine (W.isBoundaryVector_write_iff hθ _).2 fun h0 => ?_
      have : ramp (r₀ / 2) r₀ (y.1 0) = 1 :=
        ramp_eq_one (by linarith) (by rw [h0, abs_zero]; linarith)
      simp only [hf, this, sub_self, zero_smul, add_zero, one_smul]
      refine (W.isBoundaryVector_write_iff hθ (w y)).1 ?_ h0
      rw [hw]
      exact (W.write_read _ _).symm ▸ hv.2.2.1 _
  exact ⟨v', hv', hhom, hread, hout⟩

/-- The weight with which the carried normal gives way to the normal of the graph. -/
def normalWeight (r₀ : ℝ) (y : EuclideanHalfSpace 3) : ℝ :=
  ramp (r₀ / 2) r₀ (y.1 0) *
    (ramp 1 2 (y.1 1) * ramp (radius - 1) (radius - 1 / 2) (y.1 2))

theorem continuous_normalWeight (r₀ : ℝ) : Continuous (normalWeight r₀) := by
  have h : ∀ j : Fin 3, Continuous fun x : EuclideanHalfSpace 3 => x.1 j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      continuous_subtype_val
  exact ((continuous_ramp _ _).comp (h 0)).mul
    (((continuous_ramp _ _).comp (h 1)).mul ((continuous_ramp _ _).comp (h 2)))

theorem normalWeight_mem (r₀ : ℝ) (y : EuclideanHalfSpace 3) :
    normalWeight r₀ y ∈ Icc (0 : ℝ) 1 :=
  unitInterval.mul_mem (ramp_mem _ _ _) (unitInterval.mul_mem (ramp_mem _ _ _) (ramp_mem _ _ _))

/-- The weight is supported in a thin part of the box. -/
theorem normalWeight_pos_mem {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀' : 3 * r₀ ≤ 1)
    {y : EuclideanHalfSpace 3} (h : normalWeight r₀ y ≠ 0) : y.1 0 < r₀ ∧ y ∈ box radius := by
  simp only [normalWeight, ne_eq, mul_eq_zero, not_or] at h
  have h0 : y.1 0 < r₀ := not_le.1 fun hle =>
    h.1 (ramp_eq_zero (by linarith) (hle.trans (le_abs_self _)))
  refine ⟨h0, by linarith, le_of_not_ge fun hle => h.2.1 (ramp_eq_zero (by norm_num) ?_),
    le_of_not_ge fun hle => h.2.2 (ramp_eq_zero (by norm_num) ?_)⟩
  · unfold radius at hle
    linarith [ten_le_reach]
  · linarith

/-- Away from the box a motion rests. -/
theorem rest_of_not_mem_box {y : EuclideanHalfSpace 3} (hy : y ∉ box radius) :
    1 ≤ y.1 0 ∨ 1 ≤ |y.1 1| ∨ radius - 1 ≤ |y.1 2| := by
  by_contra h
  simp only [not_or, not_le] at h
  exact hy ⟨h.1.le, h.2.1.le.trans (by unfold radius; linarith [ten_le_reach]),
    h.2.2.le.trans (by linarith)⟩

/-- The reading of the new normal: the carried one giving way to the normal of the graph. -/
def normalBlend (μ : Motion) (G : ℝ → ℝ) (r₀ : ℝ) (y : EuclideanHalfSpace 3)
    (b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 - normalWeight r₀ y) • μ.carry 1 y b + normalWeight r₀ y • graphNormal G (y.1 1) (y.1 2)

theorem normalBlend_of_not_mem_box {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀' : 3 * r₀ ≤ 1)
    {y : EuclideanHalfSpace 3} (hy : y ∉ box radius) (b : EuclideanSpace ℝ (Fin 3)) :
    normalBlend μ G₂ r₀ y b = b := by
  have h0 : normalWeight r₀ y = 0 :=
    by_contra fun h => hy (normalWeight_pos_mem hr₀ hr₀' h).2
  simp [normalBlend, h0, μ.carry_rest (rest_of_not_mem_box hy)]

/-- The blend depends continuously on the place and the vector. -/
theorem continuousOn_normalBlend {X : Type*} [TopologicalSpace X] (μ : Motion) {G : ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) (r₀ : ℝ) {co : X → EuclideanHalfSpace 3}
    {b : X → EuclideanSpace ℝ (Fin 3)} {s : Set X} (hco : ContinuousOn co s)
    (hb : ContinuousOn b s) : ContinuousOn (fun p => normalBlend μ G r₀ (co p) (b p)) s := by
  have hj : ∀ j : Fin 3, ContinuousOn (fun p => (co p).1 j) s :=
    fun j => ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      continuous_subtype_val).comp_continuousOn hco
  have hbj : ∀ j : Fin 3, ContinuousOn (fun p => b p j) s :=
    fun j => (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
      |>.comp_continuousOn hb
  have h1 : ∀ {F : ℝ → EuclideanHalfSpace 3 → ℝ}, Continuous (uncurry F) →
      ContinuousOn (fun p => F 1 (co p)) s := fun {F} hF =>
    (hF.comp (f := fun y : EuclideanHalfSpace 3 => ((1 : ℝ), y))
      (continuous_const.prodMk continuous_id)).comp_continuousOn hco
  have hcarry : ContinuousOn (fun p => μ.carry 1 (co p) (b p)) s :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => by
      fin_cases i
      exacts [hbj 0, hbj 1, (((h1 μ.continuous_tiltDepth).mul (hbj 0)).add
        ((h1 μ.continuous_tiltPosition).mul (hbj 1))).add
          ((h1 μ.continuous_stretch).mul (hbj 2))])
  have hwc := (continuous_normalWeight r₀).comp_continuousOn hco
  exact ((continuousOn_const.sub hwc).smul hcarry).add
    (hwc.smul (continuousOn_graphNormal hG (hj 1) (hj 2)))

/-- The blend of a carried normal is positive. -/
theorem Carries.exists_positive_normalBlend (h₂ : W.Graph S₂ G₂) {e : S₂.Surface → S₁.Surface}
    (he : W.Carries μ S₁ S₂ e)
    {ν : ∀ p : S₁.Surface, TangentSpace (𝓡∂ 3) (S₁.tube (p, 0))} (hν : S₁.IsPositiveNormal ν)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀' : 3 * r₀ ≤ 1) {p : S₂.Surface} {y : EuclideanHalfSpace 3}
    (hy : W.chart y = S₂.tube (p, 0)) :
    ∃ c : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (p, (0 : ℝ)),
      (show EuclideanSpace ℝ (Fin 2) × ℝ from c) ∈ positiveSide ∧
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S₂.tube (p, 0) c : EuclideanSpace ℝ (Fin 3)) =
          W.write (W.chart y)
            (normalBlend μ G₂ r₀ y (W.read (S₁.tube (e p, 0)) (ν (e p)))) := by
  obtain ⟨a, ha, hae⟩ := hν.2.1 (e p)
  have h1 := he.inside p y hy
  set b := W.read (S₁.tube (e p, 0)) (ν (e p)) with hb
  have hP := he.inside_positive p y hy b ⟨a, ha, hae.trans (by
    rw [hb, ← h1]
    exact (W.write_read _ _).symm)⟩
  by_cases h0 : normalWeight r₀ y = 0
  · simpa [normalBlend, h0] using hP
  obtain ⟨hlt, -⟩ := normalWeight_pos_mem hr₀ hr₀' h0
  have h3 : |3 * y.1 0| ≤ 1 := abs_le.2 ⟨by linarith [y.2], by linarith⟩
  refine (h₂.positive_iff p y h3 hy _).2 ?_
  have hc1 := (h₂.positive_iff p y h3 hy _).1 hP
  have hc2 := (isModelNormal_graphNormal (v := y.1 2)
    (h₂.edge_deriv_ne_zero W h3 (hy ▸ ⟨(p, 0), rfl, rfl⟩))).1
  obtain ⟨ht0, ht1⟩ := normalWeight_mem r₀ y
  have := convex_Ioi (0 : ℝ) hc1 hc2 (sub_nonneg.2 ht1) ht0 (sub_add_cancel 1 _)
  simp only [mem_Ioi, smul_eq_mul] at this
  simp only [normalBlend, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

/-- Over the boundary the blend of a carried normal satisfies the model conditions. -/
theorem Carries.isModelNormal_normalBlend (h₁ : W.Graph S₁ G₁) (h₂ : W.Graph S₂ G₂)
    {e : S₂.Surface → S₁.Surface} (he : W.Carries μ S₁ S₂ e)
    (hG₂ : ∀ c ∈ W.levels, ∀ u, |c + G₂ u| < radius - 1)
    {ν : ∀ p : S₁.Surface, TangentSpace (𝓡∂ 3) (S₁.tube (p, 0))} (hν : S₁.IsPositiveNormal ν)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {p : S₂.Surface} {y : EuclideanHalfSpace 3}
    (hy : W.chart y = S₂.tube (p, 0)) (h0 : y.1 0 = 0) :
    IsModelNormal G₂ (y.1 1) (y.1 2)
      (normalBlend μ G₂ r₀ y (W.read (S₁.tube (e p, 0)) (ν (e p)))) := by
  have h3 : |3 * y.1 0| ≤ 1 := by simp [h0]
  have hcar : W.chart y ∈ S₂.carrier := hy ▸ ⟨(p, 0), rfl, rfl⟩
  have hm2 := isModelNormal_graphNormal (v := y.1 2) (h₂.edge_deriv_ne_zero W h3 hcar)
  by_cases hr : 1 ≤ y.1 0 ∨ 1 ≤ |y.1 1| ∨ radius - 1 ≤ |y.1 2|
  · have hu : 1 ≤ |y.1 1| := by
      rcases hr with h | h | h
      · linarith [h0 ▸ h]
      · exact h
      · have hl := hG₂ _ ((h₂.carrier_iff y h3).1 hcar) (y.1 1)
        rw [sub_add_cancel] at hl
        linarith
    have hx : W.chart y = S₁.tube (e p, 0) := by rw [he.inside p y hy, (μ.rest 1 y hr).1]
    have hm1 := W.isModelNormal_read h₁ hν hx h0
    have hd : deriv G₁ (y.1 1) = deriv G₂ (y.1 1) := by
      rw [deriv_eq_zero_of_one_le_abs h₁.contDiff h₁.eq_zero hu,
        deriv_eq_zero_of_one_le_abs h₂.contDiff h₂.eq_zero hu]
    have hm1' : IsModelNormal G₂ (y.1 1) (y.1 2) (W.read (S₁.tube (e p, 0)) (ν (e p))) :=
      ⟨hd ▸ hm1.1, hm1.2⟩
    simp only [normalBlend, μ.carry_rest hr]
    exact hm1'.segment hm2 (normalWeight_mem r₀ y)
  · simp only [not_or, not_le] at hr
    have hw1 : normalWeight r₀ y = 1 := by
      rw [normalWeight, ramp_eq_one (by linarith) (by rw [h0, abs_zero]; linarith),
        ramp_eq_one (by norm_num) hr.2.1.le, ramp_eq_one (by norm_num) hr.2.2.le,
        one_mul, one_mul]
    simpa [normalBlend, hw1] using hm2

/-- The blended field is nowhere opposite to the blended normal. -/
theorem Carries.nonOpposite_normalBlend (hθ : W.IsAngle θ) (h₁ : W.Graph S₁ G₁)
    (h₂ : W.Graph S₂ G₂) {e : S₂.Surface → S₁.Surface} (he : W.Carries μ S₁ S₂ e)
    (hG₂ : ∀ c ∈ W.levels, ∀ u, |c + G₂ u| < radius - 1)
    {v : ∀ p : M, TangentSpace (𝓡∂ 3) p} (hv : γ.IsBoundaryCompatible v)
    {ν : ∀ p : S₁.Surface, TangentSpace (𝓡∂ 3) (S₁.tube (p, 0))} (hν : S₁.IsPositiveNormal ν)
    (hop : ∀ p, ¬ SuturedManifold.IsPositiveMultiple (v (S₁.tube (p, 0))) (-ν p))
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀' : 3 * r₀ ≤ 1)
    (hstd : ∀ x, x.1 0 ≤ r₀ → x ∈ box radius → W.read (W.chart x) (v (W.chart x)) =
      modelField (ramp (r₀ / 4) (r₀ / 2) (x.1 0) * θ (x.1 1) (x.1 2)) (x.1 2))
    (hN : ∀ p x, W.chart x = S₁.tube (p, 0) → x.1 0 ≤ r₀ → x ∈ box radius →
      W.read (S₁.tube (p, 0)) (ν p) = graphNormal G₁ (x.1 1) (x.1 2))
    {p : S₂.Surface} {y : EuclideanHalfSpace 3} (hy : W.chart y = S₂.tube (p, 0)) :
    NonOpposite (ramp (r₀ / 2) r₀ (y.1 0) • W.read (W.chart y) (v (W.chart y)) +
        (1 - ramp (r₀ / 2) r₀ (y.1 0)) •
          μ.carry 1 y (W.read (W.chart (μ.src 1 y)) (v (W.chart (μ.src 1 y)))))
      (normalBlend μ G₂ r₀ y (W.read (S₁.tube (e p, 0)) (ν (e p)))) := by
  set x := μ.src 1 y with hx
  have h1 : S₁.tube (e p, 0) = W.chart x := he.inside p y hy
  set b := W.read (S₁.tube (e p, 0)) (ν (e p)) with hb
  have hb0 : b ≠ 0 := fun h => normal_ne_zero hν (e p) (by
    rw [← W.write_read (S₁.tube (e p, 0)) (ν (e p)), ← hb, h]
    exact map_zero (W.frame _))
  have hw0 : ∀ z, W.read (W.chart z) (v (W.chart z)) ≠ 0 := fun z h => hv.2.1 (W.chart z) (by
    rw [← W.write_read (W.chart z) (v (W.chart z))]
    exact (congrArg _ h).trans (map_zero (W.frame _)))
  have hold : NonOpposite (W.read (W.chart x) (v (W.chart x))) b := by
    have := (W.isPositiveMultiple_iff_nonOpposite (hv.2.1 _) (normal_ne_zero hν (e p))).1
      (hop (e p))
    rwa [show W.read (S₁.tube (e p, 0)) (v (S₁.tube (e p, 0))) = _ from
      congrArg (fun P => W.read P (v P)) h1] at this
  have hcar : W.chart y ∈ S₂.carrier := hy ▸ ⟨(p, 0), rfl, rfl⟩
  by_cases hr : 1 ≤ y.1 0 ∨ 1 ≤ |y.1 1| ∨ radius - 1 ≤ |y.1 2|
  · have hxy : x = y := (μ.rest 1 y hr).1
    rw [hxy] at hold h1 ⊢
    simp only [normalBlend, μ.carry_rest hr]
    rw [show ∀ (t : ℝ) (a : EuclideanSpace ℝ (Fin 3)), t • a + (1 - t) • a = a from
      fun t a => by module]
    by_cases h0 : normalWeight r₀ y = 0
    · simpa [h0] using hold
    obtain ⟨hlt, hbox⟩ := normalWeight_pos_mem hr₀ hr₀' h0
    have h3 : |3 * y.1 0| ≤ 1 := abs_le.2 ⟨by linarith [y.2], by linarith⟩
    have hu : 1 ≤ |y.1 1| := by
      rcases hr with h | h | h
      · linarith
      · exact h
      · have hl := hG₂ _ ((h₂.carrier_iff y h3).1 hcar) (y.1 1)
        rw [sub_add_cancel] at hl
        linarith
    have hbN : b = graphNormal G₂ (y.1 1) (y.1 2) := by
      have := hN (e p) y h1.symm hlt.le hbox
      simpa [hb, graphNormal, deriv_eq_zero_of_one_le_abs h₁.contDiff h₁.eq_zero hu,
        deriv_eq_zero_of_one_le_abs h₂.contDiff h₂.eq_zero hu] using this
    rw [← hbN, show ∀ (t : ℝ) (a : EuclideanSpace ℝ (Fin 3)), (1 - t) • a + t • a = a from
      fun t a => by module]
    exact hold
  simp only [not_or, not_le] at hr
  have hbox : y ∈ box radius := ⟨hr.1.le,
    hr.2.1.le.trans (by unfold radius; linarith [ten_le_reach]), hr.2.2.le.trans (by linarith)⟩
  have hwE : normalWeight r₀ y = ramp (r₀ / 2) r₀ (y.1 0) := by
    rw [normalWeight, ramp_eq_one (by norm_num) hr.2.1.le, ramp_eq_one (by norm_num) hr.2.2.le,
      one_mul, mul_one]
  simp only [normalBlend, hwE]
  rcases le_or_gt r₀ (y.1 0) with h | h
  · have hl0 : ramp (r₀ / 2) r₀ (y.1 0) = 0 :=
      ramp_eq_zero (by linarith) (h.trans (le_abs_self _))
    simp only [hl0, zero_smul, zero_add, sub_zero, one_smul, add_zero]
    exact μ.nonOpposite_carry 1 y (hw0 x) hb0 hold
  have h3 : |3 * y.1 0| ≤ 1 := abs_le.2 ⟨by linarith [y.2], by linarith⟩
  have hedge := h₂.edge_deriv_ne_zero W h3 hcar
  rcases le_or_gt (y.1 0) (r₀ / 2) with h' | h'
  · have hl1 : ramp (r₀ / 2) r₀ (y.1 0) = 1 :=
      ramp_eq_one (by linarith) (by rwa [abs_of_nonneg y.2])
    simp only [hl1, sub_self, zero_smul, add_zero, zero_add, one_smul]
    rw [hstd y h.le hbox]
    exact nonOpposite_modelField (fun hv1 => hθ.cos_pos W _ hv1.ge (ramp_mem _ _ _)) hedge
  have hzero : ramp (r₀ / 4) (r₀ / 2) (y.1 0) = 0 :=
    ramp_eq_zero (by linarith) (h'.le.trans (le_abs_self _))
  have hxbox : x ∈ box radius := ⟨(μ.src_depth 1 y).trans_le hr.1.le,
    (μ.src_position 1 y).symm ▸ hbox.2.1, μ.src_mem 1 y hbox.2.2⟩
  have hxd : x.1 0 = y.1 0 := μ.src_depth 1 y
  rw [hstd y h.le hbox, hstd x (hxd.trans_le h.le) hxbox, hxd, hzero, zero_mul, zero_mul]
  obtain ⟨ht0, ht1⟩ := ramp_mem (r₀ / 2) r₀ (y.1 0)
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap -
      deriv G₂ (y.1 1) • (EuclideanSpace.proj (1 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap
  have hLv : 0 < L (ramp (r₀ / 2) r₀ (y.1 0) • modelField 0 (y.1 2) +
      (1 - ramp (r₀ / 2) r₀ (y.1 0)) • μ.carry 1 y (modelField 0 (x.1 2))) := by
    have := convex_Ioi (0 : ℝ) (μ.stretch_pos 1 y) (show (0 : ℝ) < 1 by norm_num)
      (sub_nonneg.2 ht1) ht0 (sub_add_cancel 1 _)
    simp only [mem_Ioi, smul_eq_mul] at this
    simp [L, modelField, Motion.carry, μ.tiltDepth_eq_zero 1 y h3]
    linarith
  refine nonOpposite_of_pos ?_ ?_ hLv.le
  · intro hz
    rw [hz, map_zero] at hLv
    exact lt_irrefl _ hLv
  · obtain ⟨a, ha, hae⟩ := hν.2.1 (e p)
    have hP := (h₂.positive_iff p y h3 hy _).1 (he.inside_positive p y hy b ⟨a, ha,
      hae.trans (by rw [hb, ← he.inside p y hy]; exact (W.write_read _ _).symm)⟩)
    have hN2 := (isModelNormal_graphNormal (v := y.1 2) hedge).1
    have := convex_Ioi (0 : ℝ) hP hN2 (sub_nonneg.2 ht1) ht0 (sub_add_cancel 1 _)
    simp only [mem_Ioi, smul_eq_mul] at this
    simp [L]
    linarith

/-- The conditions on a positive normal at a point depend on the point and the vector alone. -/
theorem boundary_conditions_congr {P Q : M} {a : TangentSpace (𝓡∂ 3) P}
    {c : TangentSpace (𝓡∂ 3) Q} (hPQ : P = Q)
    (hac : (show EuclideanSpace ℝ (Fin 3) from a) = c)
    (h : ¬ Manifold.IsOutwardPointing (𝓡∂ 3) P a ∧
      (P ∈ γ.surfaceR \ γ.annuli → ¬ Manifold.IsOutwardPointing (𝓡∂ 3) P (-a)) ∧
      ∀ (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ), t = 1 ∨ t = -1 → γ.collar i (z, t) = P →
        ∃ k : ℝ, (show EuclideanSpace ℝ (Fin 3) from a) = k • (show EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun r : ℝ => γ.collar i (z * Circle.exp r, t)) 0 (1 : ℝ))) :
    ¬ Manifold.IsOutwardPointing (𝓡∂ 3) Q c ∧
      (Q ∈ γ.surfaceR \ γ.annuli → ¬ Manifold.IsOutwardPointing (𝓡∂ 3) Q (-c)) ∧
      ∀ (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ), t = 1 ∨ t = -1 → γ.collar i (z, t) = Q →
        ∃ k : ℝ, (show EuclideanSpace ℝ (Fin 3) from c) = k • (show EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun r : ℝ => γ.collar i (z * Circle.exp r, t)) 0 (1 : ℝ)) := by
  subst hPQ hac
  exact h

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- Two fields and two vectors which agree point in opposite directions together. -/
theorem not_isPositiveMultiple_congr {P Q : M} {a b : TangentSpace (𝓡∂ 3) P}
    {c d : TangentSpace (𝓡∂ 3) Q} (hac : (show EuclideanSpace ℝ (Fin 3) from a) = c)
    (hbd : (show EuclideanSpace ℝ (Fin 3) from b) = d)
    (h : ¬ SuturedManifold.IsPositiveMultiple a (-b)) :
    ¬ SuturedManifold.IsPositiveMultiple c (-d) := by
  subst hac hbd
  exact h

/-- **Outer classes are carried by a motion.** -/
theorem Carries.isOuter (hT : γ.tori = ∅) (hθ : W.IsAngle θ) (h₁ : W.Graph S₁ G₁)
    (h₂ : W.Graph S₂ G₂) {e : S₂.Surface → S₁.Surface} (he : W.Carries μ S₁ S₂ e)
    (hG₂ : ∀ c ∈ W.levels, ∀ u, |c + G₂ u| < radius - 1) {s : γ.Spinc} (hs : S₁.IsOuter s) :
    S₂.IsOuter s := by
  obtain ⟨v, hv, ν, r₀, hmk, hν, hop, hr₀, hr₀', hstd, hN⟩ := W.exists_standard hT hθ h₁ hs
  obtain ⟨v', hv', hhom, hread, hout⟩ := W.exists_blended_field hθ μ hv hr₀ hr₀' hstd
  have hq₁c : Continuous fun p : S₂.Surface => S₁.tube (e p, 0) :=
    S₁.isDecomposingTube.1.continuous.comp (he.continuous.prodMk continuous_const)
  have hq₂c : Continuous fun p : S₂.Surface => S₂.tube (p, 0) :=
    S₂.isDecomposingTube.1.continuous.comp (continuous_id.prodMk continuous_const)
  let q₂ : S₂.Surface → M := fun p => S₂.tube (p, 0)
  let σ : ∀ p : S₂.Surface, TangentSpace (𝓡∂ 3) (q₂ p) :=
    fun p => (ν (e p) : EuclideanSpace ℝ (Fin 3))
  let g : S₂.Surface → EuclideanSpace ℝ (Fin 3) := fun p =>
    normalBlend μ G₂ r₀ (W.coords (q₂ p)) (W.read (S₁.tube (e p, 0)) (ν (e p)))
  let ν' : ∀ p : S₂.Surface, TangentSpace (𝓡∂ 3) (S₂.tube (p, 0)) := W.change q₂ σ g
  have hgy : ∀ p y, W.chart y = q₂ p →
      g p = normalBlend μ G₂ r₀ y (W.read (S₁.tube (e p, 0)) (ν (e p))) := fun p y hy => by
    simp only [g, ← hy, W.coords_chart]
  have hmem : ∀ p y, W.chart y = q₂ p →
      (show EuclideanSpace ℝ (Fin 3) from ν' p) = W.write (q₂ p)
        (normalBlend μ G₂ r₀ y (W.read (S₁.tube (e p, 0)) (ν (e p)))) := fun p y hy => by
    rw [← hgy p y hy]
    exact W.change_of_mem ⟨y, hy⟩
  have houtside : ∀ p, q₂ p ∉ W.chart '' box radius →
      (show EuclideanSpace ℝ (Fin 3) from ν (e p)) = ν' p := fun p hp => by
    refine (W.change_of_read (σ := σ) (f := g) fun hr => ?_).symm
    obtain ⟨y, hy⟩ := hr
    rw [hgy p y hy, normalBlend_of_not_mem_box hr₀ hr₀' fun h => hp ⟨y, h, hy⟩]
    show W.read (S₁.tube (e p, 0)) (ν (e p)) = W.read (q₂ p) (σ p)
    rw [show q₂ p = S₁.tube (e p, 0) from (he.outside p hp).symm]
  refine ⟨v', hv', ?_, ν', ⟨?_, fun p => ?_, fun p hp => ?_⟩, fun p => ?_⟩
  · rw [← hmk, SuturedManifold.Spinc.mk_eq_mk_iff hv' hv]
    exact hhom.symm
  · refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : q₂ p ∈ W.chart '' box radius
    · have ho := (W.isOpenEmbedding.isOpen_range.preimage hq₂c).mem_nhds
        (image_subset_range _ _ hp : q₂ p ∈ range W.chart)
      have hm : MapsTo (fun p => S₁.tube (e p, 0)) (q₂ ⁻¹' range W.chart) (range W.chart) :=
        fun p ⟨y, hy⟩ => ⟨μ.src 1 y, (he.inside p y hy).symm⟩
      have hg : ContinuousOn g (q₂ ⁻¹' range W.chart) :=
        continuousOn_normalBlend μ h₂.contDiff r₀
          (W.continuousOn_coords.comp hq₂c.continuousOn fun _ h => h)
          (W.continuousOn_read (σ := fun p => ν (e p)) (hν.1.comp he.continuous).continuousOn hm)
      refine ((W.continuousOn_write hq₂c.continuousOn (fun _ h => h) hg).continuousAt
        ho).congr_of_eventuallyEq ?_
      filter_upwards [ho] with a ha
      exact Bundle.TotalSpace.ext rfl (heq_of_eq (W.change_of_mem (p := q₂) (σ := σ) (f := g) ha))
    · refine (hν.1.comp he.continuous).continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [(((isCompact_box _).image
        W.isOpenEmbedding.continuous).isClosed.isOpen_compl.preimage hq₂c).mem_nhds hp] with a ha
      exact Bundle.TotalSpace.ext (he.outside a ha).symm (heq_of_eq (houtside a ha).symm)
  · by_cases hp : q₂ p ∈ range W.chart
    · obtain ⟨y, hy⟩ := hp
      obtain ⟨c, hc, hce⟩ := he.exists_positive_normalBlend W h₂ hν hr₀ hr₀' hy
      refine ⟨c, hc, hce.trans ?_⟩
      rw [hy]
      exact (hmem p y hy).symm
    · have hp' : q₂ p ∉ W.chart '' box radius := fun h => hp (image_subset_range _ _ h)
      obtain ⟨a, ha, hae⟩ := hν.2.1 (e p)
      obtain ⟨c, hc, hce⟩ := he.outside_positive p hp' (ν (e p)) ⟨a, ha, hae⟩
      exact ⟨c, hc, hce.trans (houtside p hp')⟩
  · by_cases hpr : q₂ p ∈ range W.chart
    · obtain ⟨y, hy⟩ := hpr
      have h0 : y.1 0 = 0 :=
        (W.mem_boundary_chart_iff hT y).1 (hy ▸ (S₂.isDecomposingTube.2.2.2.1 (p, 0)).2 hp)
      exact boundary_conditions_congr rfl (hmem p y hy).symm
        (W.boundary_conditions_write h0
          (he.isModelNormal_normalBlend W h₁ h₂ hG₂ hν hr₀ hy h0) hy)
    · have hp' : q₂ p ∉ W.chart '' box radius := fun h => hpr (image_subset_range _ _ h)
      exact boundary_conditions_congr (he.outside p hp') (houtside p hp')
        (hν.2.2 (e p) (he.boundary p hp))
  · by_cases hpr : q₂ p ∈ range W.chart
    swap
    · have hp' : q₂ p ∉ W.chart '' box radius := fun h => hpr (image_subset_range _ _ h)
      refine not_isPositiveMultiple_congr ?_ (houtside p hp') (hop (e p))
      rw [hout _ hp']
      exact congrArg (fun P => (show EuclideanSpace ℝ (Fin 3) from v P)) (he.outside p hp')
    obtain ⟨y, hy⟩ := hpr
    obtain ⟨c, hc, hce⟩ := he.exists_positive_normalBlend W h₂ hν hr₀ hr₀' hy
    have hν'0 : ν' p ≠ 0 := fun hzero => by
      have hz : (show EuclideanSpace ℝ (Fin 3) from ν' p) = 0 := hzero
      rw [hy, ← hmem p y hy, hz] at hce
      have : (show EuclideanSpace ℝ (Fin 2) × ℝ from c) = 0 :=
        (S₂.isDecomposingTube.2.2.1 (p, 0)).1 (hce.trans (map_zero _).symm)
      have hc2 : (0 : ℝ) < (show EuclideanSpace ℝ (Fin 2) × ℝ from c).2 := hc
      simp [this] at hc2
    refine (W.isPositiveMultiple_iff_nonOpposite (hv'.2.1 _) hν'0).2 ?_
    rw [show W.read (S₂.tube (p, 0)) (v' (S₂.tube (p, 0))) = _ from
      (congrArg (fun P => W.read P (v' P)) hy).symm.trans (hread y),
      show W.read (S₂.tube (p, 0)) (ν' p) = _ from
        (congrArg (W.read (q₂ p)) (hmem p y hy)).trans (W.read_write _ _)]
    exact he.nonOpposite_normalBlend W hθ h₁ h₂ hG₂ hv hν hop hr₀ hr₀' hstd hN hy

end Window

end Sutured.GoodSurface
