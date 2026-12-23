/-
The Maslov index of classes of Whitney rectangles.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.FloerAnalysis.TRI.PolygonAngles
import Canon.Lemmas.HeegaardFloer.MaslovTransport
import Canon.Lemmas.Published5.RectangleMultiplicity
import Canon.Lemmas.SymmetricProduct.ContinuouslyDifferentiable

/-!
# The index of a class of rectangles

A Whitney rectangle of a given height is a polygon with four edges, and its index is one more than
the index of this polygon.  The maps of the disk that change the height do not change the index.  So
for families of curves that cross in the order of the edges every class of Whitney rectangles has
exactly one Maslov index.

## Main results

* `Published5.HasRectangleIndex.slide`: rectangles of two heights.
* `Published5.existsUnique_isRectangleIndex`: the index of a class.
* `Published5.isRectangleIndex_mk_iff`: it is that of each representative.
* `Published5.hasRectangleIndex_comp`: diffeomorphisms keep the index.
-/

noncomputable section

open Complex Metric Set Filter
open HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk FloerAnalysis.Polygon
open scoped Manifold Topology Real ContDiff

namespace Published5

/-! ### The rectangle as a polygon -/

/-- The angles of the vertices of the rectangle, counterclockwise from `-i` back to it. -/
def rectangleTimes (h : ℝ) : ℕ → ℝ
  | 0 => -(π / 2)
  | 1 => π / 2
  | 2 => (fourthVertex h).arg
  | 3 => π
  | _ => 3 * π / 2

/-- The families of the edges of a rectangle, counterclockwise from the vertex `-i`. -/
def rectangleFamilies {α : Type*} (a b c e : α) : ℕ → α
  | 0 => a
  | 1 => e
  | 2 => c
  | 3 => b
  | _ => a

/-- The vertices of a rectangle, counterclockwise from `-i` back to it. -/
def rectangleVertices {α : Type*} (x y v w : α) : ℕ → α
  | 0 => x
  | 1 => w
  | 2 => v
  | 3 => y
  | _ => x

/-- The turns at the vertices after the four edges of a rectangle, from the corner angles. -/
def rectangleAngles (Θx Θy Θv Θw : ℝ) : ℕ → ℝ
  | 0 => 2 * Θw
  | 1 => -(2 * Θv)
  | 2 => -(2 * Θy)
  | _ => -(2 * Θx)

/-- The fourth vertex has norm one, negative real part and positive imaginary part. -/
theorem fourthVertex_mem {h : ℝ} (hh : 0 < h) :
    ‖fourthVertex h‖ = 1 ∧ (fourthVertex h).re < 0 ∧ 0 < (fourthVertex h).im :=
  stripPoint_zero_mem hh

/-- The fourth vertex lies on the upper left arc. -/
theorem arg_fourthVertex_mem {h : ℝ} (hh : 0 < h) : (fourthVertex h).arg ∈ Ioo (π / 2) π :=
  arg_mem_of_neg_of_pos (fourthVertex_mem hh).2.1 (fourthVertex_mem hh).2.2

/-- The fourth vertex is the exponential of its angle, and the imaginary part is the sine. -/
theorem exp_arg_fourthVertex {h : ℝ} (hh : 0 < h) :
    Complex.exp ((fourthVertex h).arg * I) = fourthVertex h ∧
      Real.sin (fourthVertex h).arg = (fourthVertex h).im :=
  exp_arg_of_norm_eq_one (fourthVertex_mem hh).1

theorem rectangleTimes_le {h : ℝ} (hh : 0 < h) :
    ∀ i < 4, rectangleTimes h i ≤ rectangleTimes h (i + 1)
  | 0, _ => by simp only [rectangleTimes]; linarith [Real.pi_pos]
  | 1, _ => (arg_fourthVertex_mem hh).1.le
  | 2, _ => (arg_fourthVertex_mem hh).2.le
  | 3, _ => by simp only [rectangleTimes]; linarith [Real.pi_pos]
  | n + 4, h => by omega

theorem rectangleTimes_four (h : ℝ) : rectangleTimes h 4 = rectangleTimes h 0 + 2 * π := by
  simp only [rectangleTimes]
  ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {q : (Fin d → S) → X}
  {a b c e : Fin d → Circle → S} {x y v w : X} {u : C(closedBall (0 : ℂ) 1, X)} {h : ℝ}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [ChartedSpace (Fin d → ℂ) X] in
/-- A Whitney rectangle is a polygon with four edges. -/
theorem isPolygonMap_of_isWhitneyRectangle
    (hu : IsWhitneyRectangle h (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k))
      (torus.model q fun k => range (e k)) x y v w u) :
    IsPolygonMap q 4 (rectangleTimes h) (rectangleFamilies a b c e) (rectangleVertices x y v w)
      u := by
  obtain ⟨hh, ⟨hx, hy, hv, hw⟩, ha, hr⟩ := hu
  obtain ⟨t1, t2⟩ := arg_fourthVertex_mem hh
  obtain ⟨e1, e2⟩ := exp_arg_fourthVertex hh
  have hmem : ∀ s : ℝ, Complex.exp (s * I) ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le
  have heq : ∀ s : ℝ, diskExtension u (Complex.exp (s * I)) = u ⟨_, hmem s⟩ := fun s =>
    dif_pos (hmem s)
  have hre : ∀ s : ℝ, (Complex.exp (s * I)).re = Real.cos s := Complex.exp_ofReal_mul_I_re
  have him : ∀ s : ℝ, (Complex.exp (s * I)).im = Real.sin s := Complex.exp_ofReal_mul_I_im
  have hn : ∀ s : ℝ, ‖Complex.exp (s * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have hleft : ∀ s ∈ Icc (π / 2) (3 * π / 2), (Complex.exp (s * I)).re ≤ 0 := fun s hs => by
    rw [hre]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hs.1 (by linarith [hs.2])
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [heq]
    match i, hi with
    | 0, _ =>
      refine hx _ ?_
      apply Complex.ext <;> simp [rectangleTimes, Complex.exp_re, Complex.exp_im]
    | 1, _ =>
      refine hw _ ?_
      apply Complex.ext <;> simp [rectangleTimes]
    | 2, _ => exact hv _ e1
    | 3, _ =>
      refine hy _ ?_
      apply Complex.ext <;> simp [rectangleTimes]
    | 4, _ =>
      refine hx _ ?_
      have e : (3 * π / 2 : ℝ) = -(π / 2) + 2 * π := by ring
      simp only [rectangleTimes, e]
      apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]
  · intro i hi s hs
    rw [heq]
    match i, hi with
    | 0, _ =>
      exact ha ⟨_, hmem s⟩ (hn s) (by rw [hre]; exact Real.cos_nonneg_of_mem_Icc hs)
    | 1, _ =>
      simp only [rectangleTimes, mem_Icc] at hs
      exact (hr ⟨_, hmem s⟩ (hn s) (hleft s ⟨hs.1, by linarith [Real.pi_pos]⟩)).2.2
        (by rw [him, ← e2]; exact sin_le_sin_of_le hs.1 hs.2 t2.le)
    | 2, _ =>
      simp only [rectangleTimes, mem_Icc] at hs
      exact (hr ⟨_, hmem s⟩ (hn s) (hleft s ⟨by linarith, by linarith [Real.pi_pos]⟩)).2.1
        (by rw [him]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hs.2)
        (by rw [him, ← e2]; exact sin_le_sin_of_le t1.le hs.1 hs.2)
    | 3, _ =>
      simp only [rectangleTimes, mem_Icc] at hs
      refine (hr ⟨_, hmem s⟩ (hn s) (hleft s ⟨by linarith [Real.pi_pos], hs.2⟩)).1 ?_
      rw [him, ← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)

/-! ### Changing the height -/

omit [TopologicalSpace S] [ChartedSpace ℂ S] [ChartedSpace (Fin d → ℂ) X] in
/-- The values of a rectangle moved to another height. -/
theorem diskExtension_comp_slide {h k : Ioi (0 : ℝ)} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension (u.comp (slide h k)) z =
      diskExtension u (diskTranslationFun (slideAt h k z) z) := by
  have hz' := mem_closedBall_zero_iff.2 (norm_diskTranslationFun_le
    (abs_slideAt_lt h k (mem_closedBall_zero_iff.1 hz)) (mem_closedBall_zero_iff.1 hz))
  unfold diskExtension
  rw [dif_pos hz, dif_pos hz']
  rfl

/-- A trivialisation moves to another height. -/
theorem isTrivialization_comp_slide [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] {h k : Ioi (0 : ℝ)}
    {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hΨ : IsTrivialization u Ψ) :
    IsTrivialization (u.comp (slide h k))
      fun z => Ψ (diskTranslationFun (slideAt h k z) z) := by
  refine isTrivialization_iff_isFrameOn.2 ((isTrivialization_iff_isFrameOn.1 hΨ).pullback
    (continuousOn_iff_continuous_domRestrict.2 ?_) (fun z hz => ?_) fun z hz => ?_)
  · exact (continuous_subtype_val.comp (slide h k).continuous).congr fun z => coe_slide h k z
  · exact mem_closedBall_zero_iff.2 (norm_diskTranslationFun_le
      (abs_slideAt_lt h k (mem_closedBall_zero_iff.1 hz)) (mem_closedBall_zero_iff.1 hz))
  · exact diskExtension_comp_slide hz

/-- A boundary angle moves to another height, when the angles of the boundary points do. -/
theorem isBoundaryAngle_comp_slide {h k : Ioi (0 : ℝ)} {c : Fin d → Set S}
    {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {s₀ s₁ t₀ t₁ : ℝ} {ϑ g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc s₀ s₁)) (hm : MapsTo g (Icc s₀ s₁) (Icc t₀ t₁))
    (he : ∀ s ∈ Icc s₀ s₁, (slide h k (circlePt s) : ℂ) = Complex.exp (g s * I))
    (hϑ : IsBoundaryAngle q c u Ψ t₀ t₁ ϑ) :
    IsBoundaryAngle q c (u.comp (slide h k))
      (fun z => Ψ (diskTranslationFun (slideAt h k z) z)) s₀ s₁ (ϑ ∘ g) := by
  obtain ⟨hc, P, τ, D, hD⟩ := hϑ
  refine ⟨hc.comp hg hm, P ∘ g, τ ∘ g, D ∘ g, fun s hs => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hD (g s) (hm hs)
  have he' := he s hs
  rw [coe_slide, coe_circlePt] at he'
  refine ⟨?_, h2, ?_, h4, h5⟩
  · rw [diskExtension_comp_slide (mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I s).le),
      he']
    exact h1
  · simp only [Function.comp_apply]
    rw [he']
    exact h3

/-- A point of the unit circle is the exponential of an angle read off from the imaginary part. -/
theorem eq_exp_arcsin {z : ℂ} (hz : ‖z‖ = 1) :
    (0 ≤ z.re → z = Complex.exp ((Real.arcsin z.im : ℝ) * I)) ∧
      (z.re ≤ 0 → z = Complex.exp ((π - Real.arcsin z.im : ℝ) * I)) := by
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans hz.le)
  have h3 := Real.sin_arcsin h2.1 h2.2
  have h4 := Real.cos_arcsin z.im
  rw [show 1 - z.im ^ 2 = z.re ^ 2 by linarith, Real.sqrt_sq_eq_abs] at h4
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, h4, abs_of_nonneg h]
  · rw [Complex.exp_ofReal_mul_I_im, h3]
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub, h4, abs_of_nonpos h, neg_neg]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub, h3]

/-- The angle of the fourth vertex from its imaginary part. -/
theorem arg_fourthVertex_eq {h : ℝ} (hh : 0 < h) :
    (fourthVertex h).arg = π - Real.arcsin (fourthVertex h).im := by
  obtain ⟨h1, h2⟩ := arg_fourthVertex_mem hh
  rw [← (exp_arg_fourthVertex hh).2, ← Real.sin_pi_sub,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)]
  ring

/-- The index of a rectangle does not change with the height. -/
theorem HasRectangleIndex.slide [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] {h k : Ioi (0 : ℝ)}
    {a b c e : Fin d → Set S} {μ : ℤ} (hμ : HasRectangleIndex q a b c e k x y v w u μ) :
    HasRectangleIndex q a b c e h x y v w (u.comp (Published5.slide h k)) μ := by
  obtain ⟨Ψ, ϑa, ϑb, ϑc, ϑe, Θx, Θy, Θv, Θw, hΨ, ha, he, hc, hb, hx, hy, hv, hw, h0⟩ := hμ
  obtain ⟨t1, t2⟩ := arg_fourthVertex_mem h.2
  set f : ℝ → ℝ := fun s => Real.arcsin (Published5.slide h k (circlePt s) : ℂ).im with hf
  have hfc : Continuous f := Real.continuous_arcsin.comp (continuous_im.comp
    (continuous_subtype_val.comp ((Published5.slide h k).continuous.comp continuous_circlePt)))
  have hright : ∀ s ∈ Icc (-(π / 2)) (π / 2),
      (Published5.slide h k (circlePt s) : ℂ) = Complex.exp (f s * I) := fun s hs =>
    (eq_exp_arcsin (norm_slide (norm_circlePt s))).1 ((re_slide h k _).1 (by
      rw [re_circlePt]; exact Real.cos_nonneg_of_mem_Icc hs))
  have hleft : ∀ s ∈ Icc (π / 2) (3 * π / 2),
      (Published5.slide h k (circlePt s) : ℂ) = Complex.exp ((π - f s : ℝ) * I) := fun s hs =>
    (eq_exp_arcsin (norm_slide (norm_circlePt s))).2 ((re_slide h k _).2 (by
      rw [re_circlePt]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hs.1 (by linarith [hs.2])))
  have f1 : f (-(π / 2)) = -(π / 2) := by
    simp only [hf]
    rw [slide_of_im_nonpos (by rw [coe_circlePt_neg_pi_div_two]; simp), coe_circlePt_neg_pi_div_two]
    simp
  have f2 : f (π / 2) = π / 2 := by
    simp only [hf]
    rw [(slide_vertices _).1 coe_circlePt_pi_div_two]
    simp
  have f3 : π - f (fourthVertex h).arg = (fourthVertex k).arg := by
    simp only [hf]
    rw [(slide_vertices _).2 ((coe_circlePt _).trans (exp_arg_fourthVertex h.2).1),
      arg_fourthVertex_eq k.2]
    rfl
  have f4 : f π = 0 := by
    simp only [hf]
    rw [slide_of_im_nonpos (by rw [im_circlePt, Real.sin_pi]), im_circlePt, Real.sin_pi,
      Real.arcsin_zero]
  have hlow : ∀ s ∈ Icc π (3 * π / 2), f s = Real.arcsin (Real.sin s) ∧ Real.sin s ≤ 0 := by
    intro s hs
    have h1 : Real.sin s ≤ 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hs.2]) (by linarith [hs.1])
    exact ⟨by simp only [hf]; rw [slide_of_im_nonpos (by rwa [im_circlePt]), im_circlePt], h1⟩
  have f5 : f (3 * π / 2) = -(π / 2) := by
    rw [(hlow _ ⟨by linarith [Real.pi_pos], le_rfl⟩).1, ← Real.sin_sub_two_pi,
      show 3 * π / 2 - 2 * π = -(π / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
    simp
  have hfI : ∀ s, f s ∈ Icc (-(π / 2)) (π / 2) := fun s => Real.arcsin_mem_Icc _
  have hup : ∀ s ∈ Icc (π / 2) π, 0 ≤ f s ∧
      (s ≤ (fourthVertex h).arg → π - f s ≤ (fourthVertex k).arg) ∧
      ((fourthVertex h).arg ≤ s → (fourthVertex k).arg ≤ π - f s) := by
    intro s hs
    obtain ⟨i1, i2, i3⟩ := im_slide_fourthVertex (h := h) (k := k) (norm_circlePt s)
      (by rw [re_circlePt]; exact Real.cos_nonpos_of_pi_div_two_le_of_le hs.1
            (by linarith [hs.2, Real.pi_pos]))
      (by rw [im_circlePt]; exact Real.sin_nonneg_of_nonneg_of_le_pi
            (by linarith [hs.1, Real.pi_pos]) hs.2)
    rw [im_circlePt, ← (exp_arg_fourthVertex h.2).2] at i2 i3
    refine ⟨Real.arcsin_nonneg.2 i1, fun hle => ?_, fun hle => ?_⟩ <;>
      rw [arg_fourthVertex_eq k.2] <;> refine sub_le_sub_left (Real.monotone_arcsin ?_) _
    · exact i3 (sin_le_sin_of_le hs.1 hle t2.le)
    · exact i2 (sin_le_sin_of_le t1.le hle hs.2)
  refine ⟨fun z => Ψ (diskTranslationFun (slideAt h k z) z), ϑa ∘ f, ϑb ∘ fun s => π - f s,
    ϑc ∘ fun s => π - f s, ϑe ∘ fun s => π - f s, Θx, Θy, Θv, Θw, isTrivialization_comp_slide hΨ,
    isBoundaryAngle_comp_slide hfc.continuousOn (fun s _ => hfI s) hright ha,
    isBoundaryAngle_comp_slide (continuous_const.sub hfc).continuousOn (fun s hs => ?_)
      (fun s hs => hleft s ?_) he,
    isBoundaryAngle_comp_slide (continuous_const.sub hfc).continuousOn (fun s hs => ?_)
      (fun s hs => hleft s ?_) hc,
    isBoundaryAngle_comp_slide (continuous_const.sub hfc).continuousOn (fun s hs => ?_)
      (fun s hs => hleft s ?_) hb, hx, hy, hv, hw, ?_⟩
  · exact ⟨by linarith [(hfI s).2], (hup s ⟨hs.1, hs.2.trans t2.le⟩).2.1 hs.2⟩
  · exact ⟨hs.1, by linarith [hs.2, Real.pi_pos]⟩
  · exact ⟨(hup s ⟨t1.le.trans hs.1, hs.2⟩).2.2 hs.1,
      by linarith [(hup s ⟨t1.le.trans hs.1, hs.2⟩).1]⟩
  · exact ⟨t1.le.trans hs.1, by linarith [hs.2, Real.pi_pos]⟩
  · obtain ⟨e1, e2⟩ := hlow s hs
    have e3 := Real.arcsin_nonpos.2 e2
    exact ⟨by rw [e1]; linarith, by linarith [(hfI s).1]⟩
  · exact ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
  · simp only [Function.comp_apply]
    rw [f1, f2, f3, f4, f5, h0, show π - π / 2 = π / 2 by ring, sub_zero,
      show π - -(π / 2) = 3 * π / 2 by ring]

/-! ### The index of a class -/

section Polygon

variable [RiemannSurface S] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [T2Space X]
  (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
  (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
  (hbij : ∀ p : Fin d → S, Function.Injective p →
    Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p))

include hq hfib in
omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
/-- A Whitney rectangle has corner angles, and they turn the lines of the edges into one another
in the order of the edges. -/
theorem exists_rectangleAngles (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (he : IsCurveFamily e)
    (hu : IsWhitneyRectangle h (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k))
      (torus.model q fun k => range (e k)) x y v w u) :
    ∃ Θx Θy Θv Θw : ℝ, IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) x Θx ∧
      IsCornerAngle q (fun k => range (b k)) (fun k => range (c k)) y Θy ∧
      IsCornerAngle q (fun k => range (c k)) (fun k => range (e k)) v Θv ∧
      IsCornerAngle q (fun k => range (a k)) (fun k => range (e k)) w Θw ∧
      ∀ i < 4, IsCornerTurn q (rectangleFamilies a b c e i) (rectangleFamilies a b c e (i + 1))
        (rectangleVertices x y v w (i + 1)) (rectangleAngles Θx Θy Θv Θw i) := by
  have hle := rectangleTimes_le hu.1
  obtain ⟨hvert, hedge⟩ := isPolygonMap_of_isWhitneyRectangle hu
  have hl : ∀ i < 4, rectangleVertices x y v w i ∈
      torus.model q fun k => range (rectangleFamilies a b c e i k) := fun i hi =>
    hvert i hi.le ▸ hedge i hi _ (left_mem_Icc.2 (hle i hi))
  have hr : ∀ i < 4, rectangleVertices x y v w (i + 1) ∈
      torus.model q fun k => range (rectangleFamilies a b c e i k) := fun i hi =>
    hvert (i + 1) hi ▸ hedge i hi _ (right_mem_Icc.2 (hle i hi))
  obtain ⟨Θx, hΘx, -, hx'⟩ := exists_cornerAngle_turn hq hfib ha hb (hl 0 (by omega))
    (hr 3 (by omega))
  obtain ⟨Θy, hΘy, -, hy'⟩ := exists_cornerAngle_turn hq hfib hb hc (hl 3 (by omega))
    (hr 2 (by omega))
  obtain ⟨Θv, hΘv, -, hv'⟩ := exists_cornerAngle_turn hq hfib hc he (hl 2 (by omega))
    (hr 1 (by omega))
  obtain ⟨Θw, hΘw, hw', -⟩ := exists_cornerAngle_turn hq hfib ha he (hr 0 (by omega))
    (hl 1 (by omega))
  refine ⟨Θx, Θy, Θv, Θw, hΘx, hΘy, hΘv, hΘw, fun i hi => ?_⟩
  match i, hi with
  | 0, _ => exact hw'
  | 1, _ => exact hv'
  | 2, _ => exact hy'
  | 3, _ => exact hx'

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [T2Space X] in
/-- The index of the polygon of a rectangle is one less than its index as a rectangle. -/
theorem hasRectangleIndex_of_hasPolygonIndex (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (he : IsCurveFamily e) {Θx Θy Θv Θw : ℝ}
    (hΘx : IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) x Θx)
    (hΘy : IsCornerAngle q (fun k => range (b k)) (fun k => range (c k)) y Θy)
    (hΘv : IsCornerAngle q (fun k => range (c k)) (fun k => range (e k)) v Θv)
    (hΘw : IsCornerAngle q (fun k => range (a k)) (fun k => range (e k)) w Θw) {μ : ℤ}
    (hμ : HasPolygonIndex q 4 (rectangleTimes h) (rectangleFamilies a b c e)
      (rectangleAngles Θx Θy Θv Θw) u μ) :
    HasRectangleIndex q (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      (fun k => range (e k)) h x y v w u (μ + 1) := by
  obtain ⟨Ψ, δ, hΨ, hδ, hμ⟩ := hμ
  obtain ⟨ϑa, hϑa, ea⟩ := (hδ 0 (by omega)).exists_isBoundaryAngle ha
  obtain ⟨ϑe, hϑe, ee⟩ := (hδ 1 (by omega)).exists_isBoundaryAngle he
  obtain ⟨ϑc, hϑc, ec⟩ := (hδ 2 (by omega)).exists_isBoundaryAngle hc
  obtain ⟨ϑb, hϑb, eb⟩ := (hδ 3 (by omega)).exists_isBoundaryAngle hb
  refine ⟨Ψ, ϑa, ϑb, ϑc, ϑe, Θx, Θy, Θv, Θw, hΨ, hϑa, hϑe, hϑc, hϑb, hΘx, hΘy, hΘv, hΘw, ?_⟩
  simp only [rectangleTimes, Nat.reduceAdd] at ea ee ec eb
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rectangleAngles] at hμ
  push_cast
  rw [add_sub_cancel_right, hμ, ea, ee, ec, eb]
  ring

include hq hfib hbij in
/-- For families that cross in the order of the edges the index of a rectangle is one more than
that of its polygon. -/
theorem hasPolygonIndex_of_hasRectangleIndex (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (he : IsCurveFamily e) (hab : Crosses a b) (hbc : Crosses b c)
    (hce : Crosses c e) (hae : Crosses a e)
    (hu : IsWhitneyRectangle h (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k))
      (torus.model q fun k => range (e k)) x y v w u)
    {Θx Θy Θv Θw : ℝ}
    (hΘx : IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) x Θx)
    (hΘy : IsCornerAngle q (fun k => range (b k)) (fun k => range (c k)) y Θy)
    (hΘv : IsCornerAngle q (fun k => range (c k)) (fun k => range (e k)) v Θv)
    (hΘw : IsCornerAngle q (fun k => range (a k)) (fun k => range (e k)) w Θw) {μ : ℤ}
    (hμ : HasRectangleIndex q (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      (fun k => range (e k)) h x y v w u μ) :
    HasPolygonIndex q 4 (rectangleTimes h) (rectangleFamilies a b c e)
      (rectangleAngles Θx Θy Θv Θw) u (μ - 1) := by
  obtain ⟨Ψ, ϑa, ϑb, ϑc, ϑe, Θx', Θy', Θv', Θw', hΨ, hϑa, hϑe, hϑc, hϑb, hx', hy', hv', hw', hμ⟩ :=
    hμ
  have hfam : ∀ i, IsCurveFamily (rectangleFamilies a b c e i)
    | 0 => ha
    | 1 => he
    | 2 => hc
    | 3 => hb
    | _ + 4 => ha
  have hle := rectangleTimes_le hu.1
  have hedge := (isPolygonMap_of_isWhitneyRectangle hu).2
  have hex : ∀ i, i < 4 → ∃ δ, HasEdgeTurn q (rectangleFamilies a b c e i)
      (fun s => diskExtension u (Complex.exp (s * I))) (fun s => Ψ (Complex.exp (s * I)))
      (rectangleTimes h i) (rectangleTimes h (i + 1)) δ := fun i hi =>
    exists_edgeTurn hq hfib hbij (hfam i) hΨ (hedge i hi)
  choose! δ hδ using hex
  refine ⟨Ψ, δ, hΨ, hδ, ?_⟩
  have ea := (hδ 0 (by omega)).eq_of_isBoundaryAngle hfib ha hΨ (hle 0 (by omega)) hϑa
  have ee := (hδ 1 (by omega)).eq_of_isBoundaryAngle hfib he hΨ (hle 1 (by omega)) hϑe
  have ec := (hδ 2 (by omega)).eq_of_isBoundaryAngle hfib hc hΨ (hle 2 (by omega)) hϑc
  have eb := (hδ 3 (by omega)).eq_of_isBoundaryAngle hfib hb hΨ (hle 3 (by omega)) hϑb
  have hf : ∀ p p' : Fin d → S, q p = q p' → ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ :=
    fun p p' => (hfib p p').1
  obtain ⟨t1, t2, t3⟩ := HeegaardFloer.ClassMaslov.tangentLines ha hb hab
  obtain ⟨s1, s2, s3⟩ := HeegaardFloer.ClassMaslov.tangentLines hb hc hbc
  obtain ⟨r1, r2, r3⟩ := HeegaardFloer.ClassMaslov.tangentLines hc he hce
  obtain ⟨o1, o2, o3⟩ := HeegaardFloer.ClassMaslov.tangentLines ha he hae
  have gx := MaslovUnique.isCornerAngle_unique hf ha.disjoint t1 t2 t3 hΘx hx'
  have gy := MaslovUnique.isCornerAngle_unique hf hb.disjoint s1 s2 s3 hΘy hy'
  have gv := MaslovUnique.isCornerAngle_unique hf hc.disjoint r1 r2 r3 hΘv hv'
  have gw := MaslovUnique.isCornerAngle_unique hf ha.disjoint o1 o2 o3 hΘw hw'
  simp only [rectangleTimes, Nat.reduceAdd] at ea ee ec eb
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rectangleAngles]
  push_cast
  rw [hμ, ea, ee, ec, eb, gx, gy, gv, gw]
  ring

include hq hfib hbij in
/-- Rectangles of one height that are homotopic through such rectangles have a common index, and it
is the only index of each. -/
theorem exists_rectangleIndex_family (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (he : IsCurveFamily e) (hab : Crosses a b) (hbc : Crosses b c)
    (hce : Crosses c e) (hae : Crosses a e) {u' : C(closedBall (0 : ℂ) 1, X)}
    (huv : ContinuousMap.HomotopicWith u u' (IsWhitneyRectangle h
      (torus.model q fun k => range (a k)) (torus.model q fun k => range (b k))
      (torus.model q fun k => range (c k)) (torus.model q fun k => range (e k)) x y v w)) :
    ∃ μ : ℤ, HasRectangleIndex q (fun k => range (a k)) (fun k => range (b k))
        (fun k => range (c k)) (fun k => range (e k)) h x y v w u μ ∧
      ∀ μ', HasRectangleIndex q (fun k => range (a k)) (fun k => range (b k))
        (fun k => range (c k)) (fun k => range (e k)) h x y v w u' μ' → μ' = μ := by
  obtain ⟨H⟩ := huv
  have hu : IsWhitneyRectangle h (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k))
      (torus.model q fun k => range (e k)) x y v w u := by
    have := H.prop 0
    rwa [show H.toHomotopy.curry 0 = u from ContinuousMap.ext fun z => H.apply_zero z] at this
  have hu' : IsWhitneyRectangle h (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k))
      (torus.model q fun k => range (e k)) x y v w u' := by
    have := H.prop 1
    rwa [show H.toHomotopy.curry 1 = u' from ContinuousMap.ext fun z => H.apply_one z] at this
  obtain ⟨Θx, Θy, Θv, Θw, hΘx, hΘy, hΘv, hΘw, hθ⟩ :=
    exists_rectangleAngles hq hfib ha hb hc he hu
  have hfam : ∀ i, IsCurveFamily (rectangleFamilies a b c e i)
    | 0 => ha
    | 1 => he
    | 2 => hc
    | 3 => hb
    | _ + 4 => ha
  obtain ⟨μ, hμ, hμ'⟩ := exists_polygonIndex_family hq hfib hbij (rectangleTimes_le hu.1)
    (rectangleTimes_four h) (fun i _ => hfam i) rfl hθ
    ⟨⟨H.toHomotopy, fun s => isPolygonMap_of_isWhitneyRectangle (H.prop s)⟩⟩
  refine ⟨μ + 1, hasRectangleIndex_of_hasPolygonIndex ha hb hc he hΘx hΘy hΘv hΘw hμ,
    fun μ' h' => ?_⟩
  have := (hasPolygonIndex_of_hasRectangleIndex hq hfib hbij ha hb hc he hab hbc hce hae hu' hΘx hΘy
    hΘv hΘw h').unique hq hfib (rectangleTimes_le hu.1) (rectangleTimes_four h)
      (fun i _ => hfam i) hμ'
  omega

end Polygon

variable [RiemannSurface S] [Nonempty S] {x y v w : SymmetricProductSpace S d} {μ : ℤ}

/-- For families of curves that cross in the order of the edges, the index of a class of Whitney
rectangles is that of each of its representatives. -/
theorem isRectangleIndex_mk_iff (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (he : IsCurveFamily e) (hab : Crosses a b) (hbc : Crosses b c)
    (hce : Crosses c e) (hae : Crosses a e)
    (r : WhitneyRectangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) x y v w) :
    IsRectangleIndex (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
        (fun k => range (e k)) (Quotient.mk _ r) μ ↔
      HasRectangleIndex SymmetricProductSpace.mk (fun k => range (a k)) (fun k => range (b k))
        (fun k => range (c k)) (fun k => range (e k)) r.1.1 x y v w r.1.2 μ := by
  refine ⟨?_, fun h => ⟨r, rfl, h⟩⟩
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  rintro ⟨r', h', hμ⟩
  obtain ⟨⟨h, u⟩, hu⟩ := r
  obtain ⟨⟨k, u'⟩, hu'⟩ := r'
  have hk : 0 < k := hu'.1
  have hh : 0 < h := hu.1
  have hc' := (rectangleClass_mk_eq_iff (h := ⟨h, hh⟩) hu
    (IsWhitneyRectangle.slide (k := ⟨k, hk⟩) hu')).1
      (h'.symm.trans (mk_slide (k := ⟨k, hk⟩) hu').symm)
  obtain ⟨ν, hν, hν'⟩ := exists_rectangleIndex_family SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    ha hb hc he hab hbc hce hae hc'
  rw [hν' μ (HasRectangleIndex.slide (k := ⟨k, hk⟩) hμ)]
  exact hν

/-- For families of curves that cross in the order of the edges, every class of Whitney rectangles
in the symmetric product has exactly one Maslov index. -/
theorem existsUnique_isRectangleIndex (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (he : IsCurveFamily e) (hab : Crosses a b) (hbc : Crosses b c)
    (hce : Crosses c e) (hae : Crosses a e)
    (φ : RectangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) x y v w) :
    ∃! μ, IsRectangleIndex (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      (fun k => range (e k)) φ μ := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  induction φ using Quotient.ind with
  | _ r =>
    have key := fun μ => isRectangleIndex_mk_iff (μ := μ) ha hb hc he hab hbc hce hae r
    obtain ⟨μ, hμ, hμ'⟩ := exists_rectangleIndex_family SymmetricProductSpace.contMDiff_mk
      SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
      ha hb hc he hab hbc hce hae (ContinuousMap.HomotopicWith.refl r.1.2 r.2)
    exact ⟨μ, (key μ).2 hμ, fun μ' h => hμ' μ' ((key μ').1 h)⟩

section Transport

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X']

/-- A diffeomorphism of two models carries the indices of a rectangle to those of its image. -/
theorem hasRectangleIndex_comp (Φ : X ≃ₘ^1⟮𝓘(ℂ, Fin d → ℂ), 𝓘(ℂ, Fin d → ℂ)⟯ X')
    {q : (Fin d → S) → X} {a b c e : Fin d → Set S} {h : ℝ} {x y v w : X}
    {u : C(closedBall (0 : ℂ) 1, X)} {μ : ℤ} (hμ : HasRectangleIndex q a b c e h x y v w u μ) :
    HasRectangleIndex (Φ ∘ q) a b c e h (Φ x) (Φ y) (Φ v) (Φ w)
      ((Φ.toHomeomorph : C(X, X')).comp u) μ := by
  obtain ⟨Ψ, ϑa, ϑb, ϑc, ϑe, Θx, Θy, Θv, Θw, hΨ, ha, he, hc, hb, hx, hy, hv, hw, hμ⟩ := hμ
  exact ⟨_, ϑa, ϑb, ϑc, ϑe, Θx, Θy, Θv, Θw, MaslovTransport.isTrivialization_comp Φ hΨ,
    MaslovTransport.isBoundaryAngle_comp Φ ha, MaslovTransport.isBoundaryAngle_comp Φ he,
    MaslovTransport.isBoundaryAngle_comp Φ hc, MaslovTransport.isBoundaryAngle_comp Φ hb,
    MaslovTransport.isCornerAngle_comp Φ hx, MaslovTransport.isCornerAngle_comp Φ hy,
    MaslovTransport.isCornerAngle_comp Φ hv, MaslovTransport.isCornerAngle_comp Φ hw, hμ⟩

end Transport

end Published5
