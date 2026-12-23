/-
The relative Kauffman skein module of the cylinder: moving framed points on the lateral surface
to standard position.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Fin.Tuple
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Defs

/-!
# Moving framed points on the lateral surface of the cylinder to standard position

Every system of framed points of the cylinder `D² × I` that lies on its lateral surface is joined
by a motion of framed points (`Skein.RelKauffmanCylinder.IsMotion`) to a system of standard framed
points, short horizontal arcs at mid-height, up to the numbering
(`Skein.RelKauffmanCylinder.exists_motion`).

The motion is the concatenation of four stages, each a family of systems of arcs on the lateral
surface (`Motion.IsStage`), read backwards:

* `Motion.shorten`: the arcs are shortened until each lies in the half of the surface about its
  centre, where it is given in the chart `Motion.sidePt` (angle, height) of the lateral surface
  (`Motion.exists_chart`);
* `Motion.shear`: in the chart, a shear about the axis after which the angles of the centres are
  pairwise different up to full turns (`Motion.exists_shear`), a compression of the heights away
  from the rims, and a further shortening, after which the arcs lie in pairwise disjoint windows
  of angles about their centres and their velocities have a positive component along the
  velocities at the centres;
* `Motion.straighten`: the straight-line homotopy, in the chart, to the tangent segments at the
  centres;
* `Motion.turn`: the segments are turned to the horizontal anticlockwise direction and given the
  standard length, while their centres move to mid-height.

Stages are concatenated by `Motion.concat`, which reads each stage with a time change that is
constant near its ends, so that the concatenation is smooth.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

namespace Motion

/-! ### The chart of the lateral surface -/

/-- The point of the lateral surface of the cylinder with angle `a` and height `z`. -/
def sidePt (a z : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[Real.cos a, Real.sin a, z]

/-- The first coordinate of a point given in the chart. -/
@[simp] theorem sidePt_apply_zero (a z : ℝ) : sidePt a z 0 = Real.cos a := rfl

/-- The second coordinate of a point given in the chart. -/
@[simp] theorem sidePt_apply_one (a z : ℝ) : sidePt a z 1 = Real.sin a := rfl

/-- The height of a point given in the chart. -/
@[simp] theorem sidePt_apply_two (a z : ℝ) : sidePt a z 2 = z := rfl

/-- A point of Euclidean 3-space is determined by its three coordinates. -/
theorem ext3 {p q : EuclideanSpace ℝ (Fin 3)} (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The chart of the lateral surface is periodic in the angle. -/
theorem sidePt_add_int_mul (a z : ℝ) (m : ℤ) : sidePt (a + 2 * Real.pi * m) z = sidePt a z := by
  have h : a + 2 * Real.pi * m = a + m * (2 * Real.pi) := by ring
  apply ext3
  · simp only [sidePt_apply_zero, h, Real.cos_add_int_mul_two_pi]
  · simp only [sidePt_apply_one, h, Real.sin_add_int_mul_two_pi]
  · rfl

/-- Two points of the chart agree only if the heights agree and the angles differ by a multiple of
the full turn. -/
theorem sidePt_eq_iff {a z a' z' : ℝ} (h : sidePt a z = sidePt a' z') :
    z = z' ∧ ∃ m : ℤ, a = a' + 2 * Real.pi * m := by
  have h0 : Real.cos a = Real.cos a' := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h1 : Real.sin a = Real.sin a' := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have h2 : z = z' := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h0 h1)
  exact ⟨h2, m, by linarith⟩

/-- Smoothness of a map into the lateral surface given in the chart. -/
theorem contDiffOn_sidePt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set F}
    {a z : F → ℝ} (ha : ContDiffOn ℝ ∞ a S) (hz : ContDiffOn ℝ ∞ z S) :
    ContDiffOn ℝ ∞ (fun q => sidePt (a q) (z q)) S := by
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos.comp_contDiffOn ha
  · exact Real.contDiff_sin.comp_contDiffOn ha
  · exact hz

/-- The velocity of a curve given in the chart. -/
theorem hasDerivWithinAt_sidePt {a z : ℝ → ℝ} {a' z' : ℝ} {s : Set ℝ} {t : ℝ}
    (ha : HasDerivWithinAt a a' s t) (hz : HasDerivWithinAt z z' s t) :
    HasDerivWithinAt (fun t => sidePt (a t) (z t))
      (!₂[-Real.sin (a t) * a', Real.cos (a t) * a', z'] : EuclideanSpace ℝ (Fin 3)) s t := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  intro i
  have key : ∀ v : ℝ, HasDerivWithinAt (fun t => sidePt (a t) (z t) i) v s t →
      (!₂[-Real.sin (a t) * a', Real.cos (a t) * a', z'] : EuclideanSpace ℝ (Fin 3)) i = v →
      HasFDerivWithinAt (fun t => sidePt (a t) (z t) i)
        ((EuclideanSpace.proj i).comp (ContinuousLinearMap.toSpanSingleton ℝ
          (!₂[-Real.sin (a t) * a', Real.cos (a t) * a', z'] : EuclideanSpace ℝ (Fin 3)))) s t := by
    intro v hv hvi
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt] at hv
    have hL : (EuclideanSpace.proj i).comp (ContinuousLinearMap.toSpanSingleton ℝ
        (!₂[-Real.sin (a t) * a', Real.cos (a t) * a', z'] : EuclideanSpace ℝ (Fin 3))) =
        ContinuousLinearMap.toSpanSingleton ℝ v := by
      refine ContinuousLinearMap.ext fun x => ?_
      simp [← hvi]
    rw [hL]
    exact hv
  fin_cases i
  · exact key _ ((Real.hasDerivAt_cos (a t)).comp_hasDerivWithinAt t ha) rfl
  · exact key _ ((Real.hasDerivAt_sin (a t)).comp_hasDerivWithinAt t ha) rfl
  · exact key _ hz rfl

/-- A curve given in the chart with nonzero velocity in the chart has nonzero velocity. -/
theorem derivWithin_sidePt_ne_zero {a z : ℝ → ℝ} {a' z' : ℝ} {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (ha : HasDerivWithinAt a a' (Icc (-1) 1) t) (hz : HasDerivWithinAt z z' (Icc (-1) 1) t)
    (hne : a' ≠ 0 ∨ z' ≠ 0) :
    derivWithin (fun t => sidePt (a t) (z t)) (Icc (-1) 1) t ≠ 0 := by
  rw [(hasDerivWithinAt_sidePt ha hz).derivWithin (uniqueDiffOn_Icc (by norm_num) t ht)]
  intro h
  have h0 : -Real.sin (a t) * a' = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h1 : Real.cos (a t) * a' = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have h2 : z' = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  have h3 : a' = 0 := by
    have := Real.sin_sq_add_cos_sq (a t)
    nlinarith [mul_self_nonneg a']
  tauto

/-! ### Systems of arcs on the lateral surface -/

/-- A system of arcs on the lateral surface of the cylinder: nowhere vanishing velocity on
`[-1, 1]`, embedded and pairwise disjoint, on the lateral surface. -/
structure IsGood {k : ℕ} (ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The velocity does not vanish. -/
  deriv_ne : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, derivWithin (ξ i) (Icc (-1) 1) t ≠ 0
  /-- The arcs are embedded and pairwise disjoint. -/
  inj : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1, ξ i t = ξ j t' → i = j ∧ t = t'
  /-- The arcs lie on the lateral surface. -/
  side : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1 ∧ 0 ≤ ξ i t 2 ∧ ξ i t 2 ≤ 1

/-- The cylinder is closed. -/
theorem isClosed_cyl : IsClosed cyl := by
  have h1 : IsClosed {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {p : EuclideanSpace ℝ (Fin 3) | 0 ≤ p 2} :=
    isClosed_le continuous_const (by fun_prop)
  have h3 : IsClosed {p : EuclideanSpace ℝ (Fin 3) | p 2 ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  exact h1.and (h2.and h3)

/-- The points of the lateral surface lie on the frontier of the cylinder. -/
theorem mem_frontier_cyl {p : EuclideanSpace ℝ (Fin 3)} (h : p 0 ^ 2 + p 1 ^ 2 = 1)
    (h0 : 0 ≤ p 2) (h1 : p 2 ≤ 1) : p ∈ frontier cyl := by
  refine ⟨subset_closure ⟨h.le, h0, h1⟩, fun hint => ?_⟩
  have hcont : Continuous fun s : ℝ => p + s • (!₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3)) := by
    fun_prop
  have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), p + s • (!₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈ cyl := by
    have h3 : (fun s : ℝ => p + s • (!₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3))) ⁻¹'
        interior cyl ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hint)
    filter_upwards [h3] with s hs using (interior_subset : interior cyl ⊆ cyl) hs
  obtain ⟨s, hs, hspos⟩ := ((hmem.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  have h2 := hs.1
  have hs0 : (0 : ℝ) < s := hspos
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h2
  nlinarith [mul_pos hs0 hs0]

/-- A system of arcs on the lateral surface that is smooth is a system of framed points of the
cylinder. -/
theorem IsGood.isFramedPoints {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsGood ξ)
    (hsm : ∀ i, ContDiffOn ℝ ∞ (ξ i) (Icc (-1) 1)) :
    IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cyl ξ := by
  refine ⟨fun i => (hsm i).contMDiffOn, fun i t ht h0 => h.deriv_ne i t ht ?_, h.inj,
    fun i t ht => Or.inl (mem_frontier_cyl (h.side i t ht).1 (h.side i t ht).2.1
      (h.side i t ht).2.2)⟩
  rw [← fderivWithin_derivWithin, ← mfderivWithin_eq_fderivWithin, h0]
  rfl

/-- Framed points of the cylinder on its lateral surface form a system of arcs. -/
theorem IsGood.of_isFramedPoints {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hξ : IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) : IsGood ξ := by
  refine ⟨fun i t ht h0 => hξ.2.1 i t ht ?_, hξ.2.2.1, fun i t ht => ?_⟩
  · have h1 : fderivWithin ℝ (ξ i) (Icc (-1) 1) t = 0 := by
      rw [← toSpanSingleton_derivWithin, h0]
      simp
    rw [mfderivWithin_eq_fderivWithin, h1]
    rfl
  · have hmem : ξ i t ∈ cyl := by
      rcases hξ.2.2.2 i t ht with h | h
      · exact isClosed_cyl.closure_subset (frontier_subset_closure h)
      · exact h.1
    exact ⟨hside i t ht, hmem.2.1, hmem.2.2⟩

/-- Framed points are smooth on `[-1, 1]`. -/
theorem contDiffOn_of_isFramedPoints {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hξ : IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cyl ξ) (i : Fin k) :
    ContDiffOn ℝ ∞ (ξ i) (Icc (-1) 1) :=
  (hξ.1 i).contDiffOn

/-- A system of curves given in the chart of the lateral surface, with nowhere vanishing velocity
in the chart, injective up to full turns, at heights in `[0, 1]`, is a system of arcs on the
lateral surface. -/
theorem isGood_sidePt {k : ℕ} {a z : Fin k → ℝ → ℝ}
    (hd : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∃ a' z' : ℝ, HasDerivWithinAt (a i) a' (Icc (-1) 1) t ∧
      HasDerivWithinAt (z i) z' (Icc (-1) 1) t ∧ (a' ≠ 0 ∨ z' ≠ 0))
    (hinj : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1, ∀ m : ℤ,
      a i t = a j t' + 2 * Real.pi * m → z i t = z j t' → i = j ∧ t = t')
    (hz : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ z i t ∧ z i t ≤ 1) :
    IsGood fun i t => sidePt (a i t) (z i t) := by
  refine ⟨fun i t ht => ?_, fun i j t ht t' ht' h => ?_, fun i t ht => ⟨?_, hz i t ht⟩⟩
  · obtain ⟨a', z', ha, hz', hne⟩ := hd i t ht
    exact derivWithin_sidePt_ne_zero ht ha hz' hne
  · obtain ⟨h2, m, hm⟩ := sidePt_eq_iff h
    exact hinj i j t ht t' ht' m hm h2
  · simp only [sidePt_apply_zero, sidePt_apply_one]
    nlinarith [Real.sin_sq_add_cos_sq (a i t)]

/-! ### Stages of a motion and their concatenation -/

/-- A stage of a motion: a family of systems of arcs on the lateral surface, for the times in
`[0, 1]`, smooth in the time jointly with the parameter of the arcs. -/
structure IsStage {k : ℕ} (Q : ℝ → Fin k → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- Smooth in the time jointly with the parameter. -/
  contDiffOn : ∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Q q.1 i q.2) (Icc 0 1 ×ˢ Icc (-1) 1)
  /-- A system of arcs at every time. -/
  good : ∀ h ∈ Icc (0 : ℝ) 1, IsGood (Q h)

/-- A smooth step: `0` up to `1/3`, `1` from `2/3` on. -/
def step (x : ℝ) : ℝ := Real.smoothTransition (3 * x - 1)

/-- The values of the step lie in `[0, 1]`. -/
theorem step_mem (x : ℝ) : step x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The step vanishes up to `1/3`. -/
theorem step_eq_zero {x : ℝ} (h : x ≤ 1 / 3) : step x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The step is `1` from `2/3` on. -/
theorem step_eq_one {x : ℝ} (h : 2 / 3 ≤ x) : step x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The step is smooth. -/
theorem contDiff_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- A stage read with a smooth time change with values in `[0, 1]` is smooth for all times. -/
theorem IsStage.contDiffOn_comp {k : ℕ} {Q : ℝ → Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hQ : IsStage Q) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hmem : ∀ h, g h ∈ Icc (0 : ℝ) 1) (i : Fin k) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Q (g q.1) i q.2) (univ ×ˢ Icc (-1) 1) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (g q.1, q.2) := by fun_prop
  exact (hQ.contDiffOn i).comp h1.contDiffOn fun q hq => ⟨hmem q.1, hq.2⟩

/-- The concatenation of two stages: the first one during the first half of the time, the second
one during the second half, each read with a time change that is constant near its ends. -/
def concat {k : ℕ} (Q₁ Q₂ : ℝ → Fin k → ℝ → EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    Fin k → ℝ → EuclideanSpace ℝ (Fin 3) :=
  if h ≤ 1 / 2 then Q₁ (step (2 * h)) else Q₂ (step (2 * h - 1))

/-- The concatenation begins where its first stage begins. -/
theorem concat_zero {k : ℕ} (Q₁ Q₂ : ℝ → Fin k → ℝ → EuclideanSpace ℝ (Fin 3)) :
    concat Q₁ Q₂ 0 = Q₁ 0 := by
  rw [concat, if_pos (by norm_num), step_eq_zero (by norm_num)]

/-- The concatenation ends where its second stage ends. -/
theorem concat_one {k : ℕ} (Q₁ Q₂ : ℝ → Fin k → ℝ → EuclideanSpace ℝ (Fin 3)) :
    concat Q₁ Q₂ 1 = Q₂ 1 := by
  rw [concat, if_neg (by norm_num), step_eq_one (by norm_num)]

/-- The concatenation of two stages that fit is a stage. -/
theorem isStage_concat {k : ℕ} {Q₁ Q₂ : ℝ → Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : IsStage Q₁) (h₂ : IsStage Q₂)
    (hfit : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Q₁ 1 i t = Q₂ 0 i t) : IsStage (concat Q₁ Q₂) := by
  refine ⟨fun i => ?_, fun h _ => ?_⟩
  · have hF₁ := h₁.contDiffOn_comp (g := fun h => step (2 * h))
      (contDiff_step.comp (by fun_prop)) (fun h => step_mem _) i
    have hF₂ := h₂.contDiffOn_comp (g := fun h => step (2 * h - 1))
      (contDiff_step.comp (by fun_prop)) (fun h => step_mem _) i
    have key : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => concat Q₁ Q₂ q.1 i q.2)
        (univ ×ˢ Icc (-1) 1) := by
      intro q₀ hq₀
      rcases lt_or_ge q₀.1 (2 / 3) with hlt | hge
      · refine (hF₁ q₀ hq₀).congr_of_eventuallyEq ?_ ?_
        · have hU : {q : ℝ × ℝ | q.1 < 2 / 3} ∈ 𝓝 q₀ :=
            (isOpen_lt continuous_fst continuous_const).mem_nhds hlt
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU] with q hq hqU
          simp only [concat]
          split_ifs with hc
          · rfl
          · have hqU' : q.1 < 2 / 3 := hqU
            rw [step_eq_zero (x := 2 * q.1 - 1) (by linarith),
              step_eq_one (x := 2 * q.1) (by linarith)]
            exact (hfit i q.2 hq.2).symm
        · simp only [concat]
          split_ifs with hc
          · rfl
          · rw [step_eq_zero (x := 2 * q₀.1 - 1) (by linarith),
              step_eq_one (x := 2 * q₀.1) (by linarith)]
            exact (hfit i q₀.2 hq₀.2).symm
      · refine (hF₂ q₀ hq₀).congr_of_eventuallyEq ?_ ?_
        · have hU : {q : ℝ × ℝ | 1 / 3 < q.1} ∈ 𝓝 q₀ :=
            (isOpen_lt continuous_const continuous_fst).mem_nhds (by
              show 1 / 3 < q₀.1
              linarith)
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU] with q hq hqU
          simp only [concat]
          split_ifs with hc
          · have hqU' : 1 / 3 < q.1 := hqU
            rw [step_eq_zero (x := 2 * q.1 - 1) (by linarith),
              step_eq_one (x := 2 * q.1) (by linarith)]
            exact hfit i q.2 hq.2
          · rfl
        · simp only [concat]
          rw [if_neg (by linarith)]
    exact key.mono (prod_mono (subset_univ _) subset_rfl)
  · unfold concat
    split_ifs
    · exact h₁.good _ (step_mem _)
    · exact h₂.good _ (step_mem _)

/-- A stage, read backwards with a time change, is a motion of framed points. -/
theorem IsStage.isMotion {k : ℕ} {Q : ℝ → Fin k → ℝ → EuclideanSpace ℝ (Fin 3)} (hQ : IsStage Q) :
    IsMotion fun h => Q (Real.smoothTransition (1 - h)) := by
  have hmem : ∀ h : ℝ, Real.smoothTransition (1 - h) ∈ Icc (0 : ℝ) 1 := fun h =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hsm : ∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Q (Real.smoothTransition (1 - q.1)) i q.2)
      (univ ×ˢ Icc (-1) 1) := fun i =>
    hQ.contDiffOn_comp (g := fun h => Real.smoothTransition (1 - h))
      (Real.smoothTransition.contDiff.comp (by fun_prop)) hmem i
  refine ⟨hsm, fun h _ => (hQ.good _ (hmem h)).isFramedPoints fun i => ?_,
    fun h _ i t ht => ((hQ.good _ (hmem h)).side i t ht).1⟩
  have h1 : ContDiff ℝ ∞ fun t : ℝ => (h, t) := by fun_prop
  exact (hsm i).comp h1.contDiffOn fun t ht => ⟨mem_univ _, ht⟩

/-! ### Small tools -/

/-- Multiplication by a factor in `(0, 1]` maps `[-1, 1]` into itself. -/
theorem mapsTo_mul_Icc {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    MapsTo (fun t : ℝ => w * t) (Icc (-1) 1) (Icc (-1) 1) := by
  intro t ht
  constructor <;> nlinarith [ht.1, ht.2]

/-- A property that holds near `0` in `[-1, 1]` holds on a closed interval about `0`. -/
theorem exists_pos_forall_abs_le {P : ℝ → Prop} (h : ∀ᶠ τ in 𝓝[Icc (-1 : ℝ) 1] 0, P τ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ τ, |τ| ≤ ε → P τ := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun τ hτ => hsub ⟨?_, ?_⟩⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (hτ.trans (min_le_left _ _)) (by linarith)
  · exact abs_le.1 (hτ.trans (min_le_right _ _))

/-- Finitely many positive numbers have a common positive lower bound, at most `1`. -/
theorem exists_pos_le_of_pos {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i, δ ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, le_rfl, fun i => (IsEmpty.false i).elim⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨min (f i₀) 1, lt_min (hf i₀) one_pos, min_le_right _ _,
      fun i => (min_le_left _ _).trans (hi₀ i)⟩

/-- Polar coordinates of a nonzero vector of the plane. -/
theorem exists_polar {p q : ℝ} (h : p ≠ 0 ∨ q ≠ 0) :
    ∃ ρ ψ : ℝ, 0 < ρ ∧ p = ρ * Real.cos ψ ∧ q = ρ * Real.sin ψ := by
  have hz : (⟨p, q⟩ : ℂ) ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp only [Complex.zero_re, Complex.zero_im] at h1 h2
    tauto
  have hn : ‖(⟨p, q⟩ : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 hz
  refine ⟨‖(⟨p, q⟩ : ℂ)‖, Complex.arg ⟨p, q⟩, norm_pos_iff.2 hz, ?_, ?_⟩
  · rw [Complex.cos_arg hz]
    field_simp
  · rw [Complex.sin_arg]
    field_simp

/-- A point of the unit circle has an angle. -/
theorem exists_angle {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ α : ℝ, Real.cos α = x ∧ Real.sin α = y := by
  have hne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [hcon.1, hcon.2] at h
    norm_num at h
  obtain ⟨ρ, ψ, hρ, hx, hy⟩ := exists_polar hne
  have h1 : ρ = 1 := by
    have h2 : ρ ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq ψ
      rw [hx, hy] at h
      nlinarith
    nlinarith
  subst h1
  exact ⟨ψ, by linarith, by linarith⟩

/-- Every angle has a representative in `[0, 2π)`. -/
theorem exists_normalised (α : ℝ) :
    ∃ α' : ℝ, ∃ m : ℤ, 0 ≤ α' ∧ α' < 2 * Real.pi ∧ α = α' + 2 * Real.pi * m := by
  have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hmem := toIcoMod_mem_Ico hp 0 α
  refine ⟨toIcoMod hp 0 α, toIcoDiv hp 0 α, hmem.1, by simpa using hmem.2, ?_⟩
  have h := toIcoMod_add_toIcoDiv_zsmul hp 0 α
  rw [zsmul_eq_mul] at h
  linarith

/-! ### Shortening -/

/-- Shorter arcs of a system of arcs form a system of arcs. -/
theorem IsGood.scale {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)} (hξ : IsGood ξ)
    (hsm : ∀ i, ContDiffOn ℝ ∞ (ξ i) (Icc (-1) 1)) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    IsGood fun i t => ξ i (w * t) := by
  have hm := mapsTo_mul_Icc hw hw1
  refine ⟨fun i t ht => ?_, fun i j t ht t' ht' h => ?_, fun i t ht => hξ.side i _ (hm ht)⟩
  · have hd : HasDerivWithinAt (ξ i) (derivWithin (ξ i) (Icc (-1) 1) (w * t)) (Icc (-1) 1)
        (w * t) := ((hsm i).differentiableOn (by simp) _ (hm ht)).hasDerivWithinAt
    have hin : HasDerivWithinAt (fun t : ℝ => w * t) w (Icc (-1) 1) t := by
      simpa using ((hasDerivAt_id t).const_mul w).hasDerivWithinAt
    have h3 := hd.scomp t hin hm
    rw [show (fun t => ξ i (w * t)) = ξ i ∘ fun t => w * t from rfl,
      h3.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht)]
    exact smul_ne_zero hw.ne' (hξ.deriv_ne i _ (hm ht))
  · obtain ⟨hij, htt⟩ := hξ.inj i j _ (hm ht) _ (hm ht') h
    exact ⟨hij, mul_left_cancel₀ hw.ne' htt⟩

/-- Stage A of the motion: the arcs are shortened to the fraction `ε` of their length. -/
def shorten {k : ℕ} (ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (h : ℝ) (i : Fin k)
    (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ξ i ((1 - h * (1 - ε)) * t)

/-- Shortening is a stage. -/
theorem isStage_shorten {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)} (hξ : IsGood ξ)
    (hsm : ∀ i, ContDiffOn ℝ ∞ (ξ i) (Icc (-1) 1)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IsStage (shorten ξ ε) := by
  have hw : ∀ h ∈ Icc (0 : ℝ) 1, 0 < 1 - h * (1 - ε) ∧ 1 - h * (1 - ε) ≤ 1 := fun h hh =>
    ⟨by nlinarith [hh.1, hh.2], by nlinarith [hh.1, hh.2]⟩
  refine ⟨fun i => ?_, fun h hh => hξ.scale hsm (hw h hh).1 (hw h hh).2⟩
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1 * (1 - ε)) * q.2 := by fun_prop
  exact (hsm i).comp h1.contDiffOn fun q hq =>
    mapsTo_mul_Icc (hw q.1 hq.1).1 (hw q.1 hq.1).2 hq.2

/-! ### Lifting a short arc to the chart -/

/-- An arc on the lateral surface that stays in the half of the surface about the angle `α` of
its centre is given in the chart by a smooth angle function about `α`. -/
theorem exists_lift {f : ℝ → EuclideanSpace ℝ (Fin 3)} (hf : ContDiffOn ℝ ∞ f (Icc (-1) 1))
    (hside : ∀ t ∈ Icc (-1 : ℝ) 1, f t 0 ^ 2 + f t 1 ^ 2 = 1) {α : ℝ}
    (h0 : Real.cos α = f 0 0 ∧ Real.sin α = f 0 1)
    (hpos : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < Real.cos α * f t 0 + Real.sin α * f t 1) :
    ∃ B : ℝ → ℝ, ContDiffOn ℝ ∞ B (Icc (-1) 1) ∧ B 0 = 0 ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, f t = sidePt (α + B t) (f t 2) := by
  have hcs := Real.sin_sq_add_cos_sq α
  have hf0 : ContDiffOn ℝ ∞ (fun t => f t 0) (Icc (-1) 1) := contDiffOn_euclidean.1 hf 0
  have hf1 : ContDiffOn ℝ ∞ (fun t => f t 1) (Icc (-1) 1) := contDiffOn_euclidean.1 hf 1
  have hY : ContDiffOn ℝ ∞ (fun t => -Real.sin α * f t 0 + Real.cos α * f t 1) (Icc (-1) 1) :=
    (contDiffOn_const.mul hf0).add (contDiffOn_const.mul hf1)
  have hXY : ∀ t ∈ Icc (-1 : ℝ) 1,
      (Real.cos α * f t 0 + Real.sin α * f t 1) ^ 2 +
        (-Real.sin α * f t 0 + Real.cos α * f t 1) ^ 2 = 1 := by
    intro t ht
    have h1 := hside t ht
    have e : (Real.cos α * f t 0 + Real.sin α * f t 1) ^ 2 +
        (-Real.sin α * f t 0 + Real.cos α * f t 1) ^ 2 =
        (Real.sin α ^ 2 + Real.cos α ^ 2) * (f t 0 ^ 2 + f t 1 ^ 2) := by ring
    rw [e, hcs, h1, one_mul]
  have hYlt : ∀ t ∈ Icc (-1 : ℝ) 1, -1 < -Real.sin α * f t 0 + Real.cos α * f t 1 ∧
      -Real.sin α * f t 0 + Real.cos α * f t 1 < 1 := by
    intro t ht
    have h1 := hXY t ht
    have h2 := hpos t ht
    constructor <;> nlinarith
  refine ⟨fun t => Real.arcsin (-Real.sin α * f t 0 + Real.cos α * f t 1), fun t ht => ?_, ?_,
    fun t ht => ?_⟩
  · have harc : ContDiffAt ℝ ∞ Real.arcsin (-Real.sin α * f t 0 + Real.cos α * f t 1) :=
      Real.contDiffAt_arcsin (hYlt t ht).1.ne' (hYlt t ht).2.ne
    have h3 : ContDiffWithinAt ℝ ∞
        (Real.arcsin ∘ fun t => -Real.sin α * f t 0 + Real.cos α * f t 1) (Icc (-1) 1) t :=
      ContDiffAt.comp_contDiffWithinAt (g := Real.arcsin) t harc (hY t ht)
    exact h3
  · show Real.arcsin (-Real.sin α * f 0 0 + Real.cos α * f 0 1) = 0
    rw [← h0.1, ← h0.2]
    have e : -Real.sin α * Real.cos α + Real.cos α * Real.sin α = 0 := by ring
    rw [e, Real.arcsin_zero]
  · have h1 := hXY t ht
    have h2 := hpos t ht
    have hsq : √(1 - (-Real.sin α * f t 0 + Real.cos α * f t 1) ^ 2) =
        Real.cos α * f t 0 + Real.sin α * f t 1 := by
      rw [show 1 - (-Real.sin α * f t 0 + Real.cos α * f t 1) ^ 2 =
        (Real.cos α * f t 0 + Real.sin α * f t 1) ^ 2 by linarith, Real.sqrt_sq h2.le]
    apply ext3
    · rw [sidePt_apply_zero, Real.cos_add, Real.cos_arcsin,
        Real.sin_arcsin (hYlt t ht).1.le (hYlt t ht).2.le, hsq]
      linear_combination (-(f t 0)) * hcs
    · rw [sidePt_apply_one, Real.sin_add, Real.cos_arcsin,
        Real.sin_arcsin (hYlt t ht).1.le (hYlt t ht).2.le, hsq]
      linear_combination (-(f t 1)) * hcs
    · rfl

/-- A curve on the lateral surface with nonzero velocity has nonzero velocity in the chart. -/
theorem ne_zero_of_eq_sidePt {f : ℝ → EuclideanSpace ℝ (Fin 3)} {a z : ℝ → ℝ} {a' z' t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (hf : derivWithin f (Icc (-1) 1) t ≠ 0)
    (heq : ∀ t ∈ Icc (-1 : ℝ) 1, f t = sidePt (a t) (z t))
    (ha : HasDerivWithinAt a a' (Icc (-1) 1) t) (hz : HasDerivWithinAt z z' (Icc (-1) 1) t) :
    a' ≠ 0 ∨ z' ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨rfl, rfl⟩ := hcon
  have h := (hasDerivWithinAt_sidePt ha hz).congr heq (heq t ht)
  apply hf
  rw [h.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht)]
  apply ext3 <;> simp

/-- A system of curves in the chart of the lateral surface: smooth angle and height functions on
`[-1, 1]` with nowhere vanishing velocity, injective up to full turns, at heights in `[0, 1]`. -/
structure IsChartSystem {k : ℕ} (a z : Fin k → ℝ → ℝ) : Prop where
  /-- The angle functions are smooth. -/
  contDiffOn_a : ∀ i, ContDiffOn ℝ ∞ (a i) (Icc (-1) 1)
  /-- The height functions are smooth. -/
  contDiffOn_z : ∀ i, ContDiffOn ℝ ∞ (z i) (Icc (-1) 1)
  /-- The velocity in the chart does not vanish. -/
  deriv_ne : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
    derivWithin (a i) (Icc (-1) 1) t ≠ 0 ∨ derivWithin (z i) (Icc (-1) 1) t ≠ 0
  /-- Injective up to full turns. -/
  inj : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1, ∀ m : ℤ,
    a i t = a j t' + 2 * Real.pi * m → z i t = z j t' → i = j ∧ t = t'
  /-- The heights lie in `[0, 1]`. -/
  mem : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ z i t ∧ z i t ≤ 1

/-- The derivatives of the functions of a system of curves in the chart. -/
theorem IsChartSystem.hasDerivWithinAt {k : ℕ} {a z : Fin k → ℝ → ℝ} (h : IsChartSystem a z)
    (i : Fin k) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    HasDerivWithinAt (a i) (derivWithin (a i) (Icc (-1) 1) t) (Icc (-1) 1) t ∧
      HasDerivWithinAt (z i) (derivWithin (z i) (Icc (-1) 1) t) (Icc (-1) 1) t :=
  ⟨((h.contDiffOn_a i).differentiableOn (by simp) t ht).hasDerivWithinAt,
    ((h.contDiffOn_z i).differentiableOn (by simp) t ht).hasDerivWithinAt⟩

/-- After shortening, a system of arcs on the lateral surface is given in the chart. -/
theorem exists_chart {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)} (hξ : IsGood ξ)
    (hsm : ∀ i, ContDiffOn ℝ ∞ (ξ i) (Icc (-1) 1)) :
    ∃ (ε : ℝ) (a z : Fin k → ℝ → ℝ), 0 < ε ∧ ε ≤ 1 ∧ IsChartSystem a z ∧
      ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i (ε * t) = sidePt (a i t) (z i t) := by
  have h0mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  choose α hα using fun i => exists_angle (hξ.side i 0 h0mem).1
  -- near its centre each arc stays in the half of the surface about its centre
  have hev : ∀ᶠ τ in 𝓝[Icc (-1 : ℝ) 1] 0,
      ∀ i, 0 < Real.cos (α i) * ξ i τ 0 + Real.sin (α i) * ξ i τ 1 := by
    refine Filter.eventually_all.2 fun i => ?_
    have hg : Continuous fun p : EuclideanSpace ℝ (Fin 3) =>
        Real.cos (α i) * p 0 + Real.sin (α i) * p 1 := by
      fun_prop
    have hc : ContinuousWithinAt (fun τ => Real.cos (α i) * ξ i τ 0 + Real.sin (α i) * ξ i τ 1)
        (Icc (-1) 1) 0 :=
      hg.continuousAt.comp_continuousWithinAt ((hsm i).continuousOn 0 h0mem)
    refine hc.eventually (lt_mem_nhds ?_)
    show 0 < Real.cos (α i) * ξ i 0 0 + Real.sin (α i) * ξ i 0 1
    rw [← (hα i).1, ← (hα i).2]
    nlinarith [Real.sin_sq_add_cos_sq (α i)]
  obtain ⟨ε, hε, hε1, hpos⟩ := exists_pos_forall_abs_le hev
  have hm := mapsTo_mul_Icc hε hε1
  have hsc := hξ.scale hsm hε hε1
  have hf : ∀ i, ContDiffOn ℝ ∞ (fun t => ξ i (ε * t)) (Icc (-1) 1) := fun i =>
    (hsm i).comp (contDiff_const.mul contDiff_id).contDiffOn hm
  have hlift : ∀ i, ∃ B : ℝ → ℝ, ContDiffOn ℝ ∞ B (Icc (-1) 1) ∧ B 0 = 0 ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, ξ i (ε * t) = sidePt (α i + B t) (ξ i (ε * t) 2) := by
    intro i
    refine exists_lift (f := fun t => ξ i (ε * t)) (hf i) (fun t ht => (hξ.side i _ (hm ht)).1)
      ?_ fun t ht => hpos _ ?_ i
    · simp only [mul_zero]
      exact hα i
    · rw [abs_mul, abs_of_pos hε]
      exact mul_le_of_le_one_right hε.le (abs_le.2 ht)
  choose B hB hB0 hBeq using hlift
  have hsys : IsChartSystem (fun i t => α i + B i t) (fun i t => ξ i (ε * t) 2) := by
    refine ⟨fun i => contDiffOn_const.add (hB i), fun i => contDiffOn_euclidean.1 (hf i) 2,
      fun i t ht => ?_, fun i j t ht t' ht' m h1 h2 => ?_, fun i t ht => (hξ.side i _ (hm ht)).2⟩
    · exact ne_zero_of_eq_sidePt ht (hsc.deriv_ne i t ht) (hBeq i)
        ((contDiffOn_const.add (hB i)).differentiableOn (by simp) t ht).hasDerivWithinAt
        ((contDiffOn_euclidean.1 (hf i) 2).differentiableOn (by simp) t ht).hasDerivWithinAt
    · refine hsc.inj i j t ht t' ht' ?_
      rw [hBeq i t ht, hBeq j t' ht']
      simp only at h1 h2
      rw [h1, h2, sidePt_add_int_mul]
  exact ⟨ε, _, _, hε, hε1, hsys, hBeq⟩

/-! ### The shear constant -/

/-- For finitely many points of the cylinder surface, given by angles and heights, that are
pairwise different, there is a shear about the axis after which their angles are pairwise
different up to full turns. -/
theorem exists_shear {k : ℕ} (α ζ : Fin k → ℝ)
    (hne : ∀ i j, i ≠ j → ∀ m : ℤ, ¬ (α i = α j + 2 * Real.pi * m ∧ ζ i = ζ j)) :
    ∃ c : ℝ, ∀ i j, i ≠ j → ∀ m : ℤ,
      α i + c * (ζ i - 1 / 2) ≠ α j + c * (ζ j - 1 / 2) + 2 * Real.pi * m := by
  by_contra hcon
  have hall : ∀ c : ℝ, ∃ i j, i ≠ j ∧ ∃ m : ℤ,
      α i + c * (ζ i - 1 / 2) = α j + c * (ζ j - 1 / 2) + 2 * Real.pi * m := by
    intro c
    by_contra hc
    refine hcon ⟨c, fun i j hij m hm => hc ⟨i, j, hij, m, hm⟩⟩
  have hsub : ∀ i j : Fin k, ∀ m : ℤ, ({c : ℝ | i ≠ j ∧
      α i + c * (ζ i - 1 / 2) = α j + c * (ζ j - 1 / 2) + 2 * Real.pi * m}).Subsingleton := by
    intro i j m c hc c' hc'
    obtain ⟨hij, e⟩ := hc
    obtain ⟨-, e'⟩ := hc'
    by_cases hz : ζ i = ζ j
    · exfalso
      refine hne i j hij m ⟨?_, hz⟩
      rw [hz] at e
      linarith
    · have h1 : (c - c') * (ζ i - ζ j) = 0 := by linarith
      rcases mul_eq_zero.1 h1 with h | h
      · linarith
      · exact absurd (sub_eq_zero.1 h) hz
  have hcount : (⋃ (i : Fin k) (j : Fin k) (m : ℤ), {c : ℝ | i ≠ j ∧
      α i + c * (ζ i - 1 / 2) = α j + c * (ζ j - 1 / 2) + 2 * Real.pi * m}).Countable :=
    countable_iUnion fun i => countable_iUnion fun j => countable_iUnion fun m =>
      (hsub i j m).countable
  refine Cardinal.not_countable_real (hcount.mono fun c _ => ?_)
  obtain ⟨i, j, hij, m, hm⟩ := hall c
  exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨m, hij, hm⟩⟩⟩

/-! ### Windows -/

/-- Curves in the chart that stay in pairwise disjoint windows of angles about their centres,
each of them injective, are injective up to full turns. -/
theorem inj_of_windows {k : ℕ} {α : Fin k → ℝ} {R : ℝ} (hR : R ≤ 1)
    (hsep : ∀ i j, i ≠ j → ∀ m : ℤ, 2 * R ≤ |α i - α j - 2 * Real.pi * m|)
    {A z : Fin k → ℝ → ℝ} (hA : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, |A i t| < R)
    (hinj : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      A i t = A i t' → z i t = z i t' → t = t')
    (i j : Fin k) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) (t' : ℝ) (ht' : t' ∈ Icc (-1 : ℝ) 1) (m : ℤ)
    (h1 : α i + A i t = α j + A j t' + 2 * Real.pi * m) (h2 : z i t = z j t') :
    i = j ∧ t = t' := by
  have hA1 := abs_lt.1 (hA i t ht)
  have hA2 := abs_lt.1 (hA j t' ht')
  by_cases hij : i = j
  · subst hij
    have hm : m = 0 := by
      by_contra hm0
      have h3 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      have h4 : 2 * Real.pi * m = A i t - A i t' := by linarith
      have h5 : |2 * Real.pi * (m : ℝ)| < 2 * R := by
        rw [h4, abs_lt]
        constructor <;> linarith
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at h5
      nlinarith [Real.two_le_pi]
    subst hm
    exact ⟨rfl, hinj i t ht t' ht' (by simpa using h1) h2⟩
  · exfalso
    have h3 := hsep i j hij m
    have h4 : α i - α j - 2 * Real.pi * m = A j t' - A i t := by linarith
    rw [h4] at h3
    have h5 : |A j t' - A i t| < 2 * R := by
      rw [abs_lt]
      constructor <;> linarith
    linarith

/-- Finitely many angles in `[0, 2π)` that are pairwise different are separated, up to full
turns, by a positive distance. -/
theorem exists_separation {k : ℕ} (α : Fin k → ℝ) (h0 : ∀ i, 0 ≤ α i)
    (h1 : ∀ i, α i < 2 * Real.pi) (hinj : Function.Injective α) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i j, i ≠ j → ∀ m : ℤ, δ ≤ |α i - α j - 2 * Real.pi * m| := by
  obtain ⟨δ, hδ, hδ1, hle⟩ := exists_pos_le_of_pos
    (fun p : {p : Fin k × Fin k // p.1 ≠ p.2} =>
      min |α p.1.1 - α p.1.2| (2 * Real.pi - |α p.1.1 - α p.1.2|)) (fun p => by
      have h2 : α p.1.1 ≠ α p.1.2 := fun h => p.2 (hinj h)
      have h3 : 0 < |α p.1.1 - α p.1.2| := abs_pos.2 (sub_ne_zero.2 h2)
      have h4 : |α p.1.1 - α p.1.2| < 2 * Real.pi := by
        rw [abs_lt]
        constructor <;> linarith [h0 p.1.1, h0 p.1.2, h1 p.1.1, h1 p.1.2]
      exact lt_min h3 (by linarith))
  refine ⟨δ, hδ, hδ1, fun i j hij m => ?_⟩
  have h2 := hle ⟨(i, j), hij⟩
  simp only at h2
  have h3 := le_min_iff.1 h2
  have h5 := le_abs_self (α i - α j)
  have h6 := neg_abs_le (α i - α j)
  rcases lt_trichotomy m 0 with hm | hm | hm
  · have h4 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
    have h7 : α i - α j - 2 * Real.pi * m ≤ |α i - α j - 2 * Real.pi * m| := le_abs_self _
    nlinarith [Real.pi_pos]
  · subst hm
    simpa using h3.1
  · have h4 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h7 : -(α i - α j - 2 * Real.pi * m) ≤ |α i - α j - 2 * Real.pi * m| := neg_le_abs _
    nlinarith [Real.pi_pos]

/-! ### Stage B: shear, compression and shortening in the chart -/

/-- Stage B of the motion, for a system of curves in the chart: a shear about the axis by the
angle `c h (z - 1/2)`, a compression of the heights towards mid-height, and a shortening of the
arcs to the fraction `ε`. -/
def shear {k : ℕ} (a z : Fin k → ℝ → ℝ) (c ε : ℝ) (h : ℝ) (i : Fin k) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  sidePt (a i ((1 - h * (1 - ε)) * t) + c * h * (z i ((1 - h * (1 - ε)) * t) - 1 / 2))
    ((1 - h / 2) * z i ((1 - h * (1 - ε)) * t) + h / 4)

/-- Stage B is a stage. -/
theorem isStage_shear {k : ℕ} {a z : Fin k → ℝ → ℝ} (hs : IsChartSystem a z) (c : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) : IsStage (shear a z c ε) := by
  have hw : ∀ h ∈ Icc (0 : ℝ) 1, 0 < 1 - h * (1 - ε) ∧ 1 - h * (1 - ε) ≤ 1 := fun h hh =>
    ⟨by nlinarith [hh.1, hh.2], by nlinarith [hh.1, hh.2]⟩
  refine ⟨fun i => ?_, fun h hh => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1 * (1 - ε)) * q.2 := by fun_prop
    have hm : MapsTo (fun q : ℝ × ℝ => (1 - q.1 * (1 - ε)) * q.2) (Icc 0 1 ×ˢ Icc (-1) 1)
        (Icc (-1) 1) := fun q hq => mapsTo_mul_Icc (hw q.1 hq.1).1 (hw q.1 hq.1).2 hq.2
    have ha : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => a i ((1 - q.1 * (1 - ε)) * q.2))
        (Icc 0 1 ×ˢ Icc (-1) 1) := (hs.contDiffOn_a i).comp h1.contDiffOn hm
    have hz : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => z i ((1 - q.1 * (1 - ε)) * q.2))
        (Icc 0 1 ×ˢ Icc (-1) 1) := (hs.contDiffOn_z i).comp h1.contDiffOn hm
    exact contDiffOn_sidePt
      (ha.add ((contDiffOn_const.mul contDiffOn_fst).mul (hz.sub contDiffOn_const)))
      (((contDiffOn_const.sub (contDiffOn_fst.div_const 2)).mul hz).add
        (contDiffOn_fst.div_const 4))
  · obtain ⟨hw0, hw1⟩ := hw h hh
    have hm := mapsTo_mul_Icc hw0 hw1
    have hh2 : 0 < 1 - h / 2 := by linarith [hh.2]
    refine isGood_sidePt (fun i t ht => ?_) (fun i j t ht t' ht' m e1 e2 => ?_)
      fun i t ht => ?_
    · obtain ⟨ha, hz⟩ := hs.hasDerivWithinAt i (hm ht)
      have hin : HasDerivWithinAt (fun t : ℝ => (1 - h * (1 - ε)) * t) (1 - h * (1 - ε))
          (Icc (-1) 1) t := by
        simpa using ((hasDerivAt_id t).const_mul (1 - h * (1 - ε))).hasDerivWithinAt
      have ha' := ha.scomp t hin hm
      have hz' := hz.scomp t hin hm
      refine ⟨_, _, ha'.add ((hz'.sub_const (1 / 2)).const_mul (c * h)),
        (hz'.const_mul (1 - h / 2)).add_const (h / 4), ?_⟩
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      obtain ⟨e1, e2⟩ := hcon
      simp only [smul_eq_mul] at e1 e2
      have hz0 : derivWithin (z i) (Icc (-1) 1) ((1 - h * (1 - ε)) * t) = 0 := by
        rcases mul_eq_zero.1 e2 with h3 | h3
        · linarith
        · rcases mul_eq_zero.1 h3 with h4 | h4
          · linarith
          · exact h4
      rw [hz0] at e1
      have ha0 : derivWithin (a i) (Icc (-1) 1) ((1 - h * (1 - ε)) * t) = 0 := by
        have h3 : (1 - h * (1 - ε)) * derivWithin (a i) (Icc (-1) 1) ((1 - h * (1 - ε)) * t) =
            0 := by linarith
        rcases mul_eq_zero.1 h3 with h4 | h4
        · linarith
        · exact h4
      rcases hs.deriv_ne i _ (hm ht) with h3 | h3
      · exact h3 ha0
      · exact h3 hz0
    · have e3 : z i ((1 - h * (1 - ε)) * t) = z j ((1 - h * (1 - ε)) * t') := by
        have h3 : (1 - h / 2) * (z i ((1 - h * (1 - ε)) * t) - z j ((1 - h * (1 - ε)) * t')) =
            0 := by linarith
        rcases mul_eq_zero.1 h3 with h4 | h4
        · linarith
        · linarith
      have e4 : a i ((1 - h * (1 - ε)) * t) = a j ((1 - h * (1 - ε)) * t') + 2 * Real.pi * m := by
        rw [e3] at e1
        linarith
      obtain ⟨hij, htt⟩ := hs.inj i j _ (hm ht) _ (hm ht') m e4 e3
      exact ⟨hij, mul_left_cancel₀ hw0.ne' htt⟩
    · obtain ⟨hz0, hz1⟩ := hs.mem i _ (hm ht)
      constructor
      · nlinarith [hh.1]
      · nlinarith [hh.1, hh.2]

/-! ### Convex combinations -/

/-- A convex combination of two positive numbers is positive. -/
theorem convex_pos {h x y : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y) :
    0 < (1 - h) * x + h * y := by
  rcases hh.2.lt_or_eq with h1 | h1
  · have h2 : 0 < (1 - h) * x := mul_pos (by linarith) hx
    have h3 : 0 ≤ h * y := mul_nonneg hh.1 hy.le
    linarith
  · rw [h1]
    linarith

/-- A convex combination of two numbers of absolute value less than `r` has absolute value less
than `r`. -/
theorem abs_convex_lt {h x y r : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) (hx : |x| < r) (hy : |y| < r) :
    |(1 - h) * x + h * y| < r := by
  rw [abs_lt] at hx hy ⊢
  have h1 := convex_pos hh (sub_pos.2 hx.2) (sub_pos.2 hy.2)
  have h2 := convex_pos hh (show 0 < x + r by linarith) (show 0 < y + r by linarith)
  constructor <;> nlinarith

/-- A bound for a product of three factors. -/
theorem abs_mul_mul_le {t ϱ c : ℝ} (ht : |t| ≤ 1) (hϱ : 0 ≤ ϱ) (hc : |c| ≤ 1) :
    |t * (ϱ * c)| ≤ ϱ := by
  rw [abs_mul, abs_mul, abs_of_nonneg hϱ]
  have h1 : ϱ * |c| ≤ ϱ := mul_le_of_le_one_right hϱ hc
  have h2 : |t| * (ϱ * |c|) ≤ 1 * (ϱ * |c|) :=
    mul_le_mul_of_nonneg_right ht (mul_nonneg hϱ (abs_nonneg c))
  linarith

/-- A curve in the plane whose velocity has a positive component in a fixed direction is
injective. -/
theorem eq_of_deriv_pos {A Z : ℝ → ℝ} {P Q : ℝ}
    (h : ∀ t ∈ Icc (-1 : ℝ) 1, ∃ A' Z' : ℝ, HasDerivWithinAt A A' (Icc (-1) 1) t ∧
      HasDerivWithinAt Z Z' (Icc (-1) 1) t ∧ 0 < P * A' + Q * Z')
    {t t' : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (ht' : t' ∈ Icc (-1 : ℝ) 1) (hA : A t = A t')
    (hZ : Z t = Z t') : t = t' := by
  have hmono : StrictMonoOn (fun t => P * A t + Q * Z t) (Icc (-1 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨A', Z', hA', hZ', -⟩ := h x hx
      exact ((hA'.const_mul P).add (hZ'.const_mul Q)).continuousWithinAt
    · rw [interior_Icc] at hx
      obtain ⟨A', Z', hA', hZ', hp⟩ := h x (Ioo_subset_Icc_self hx)
      have hd : HasDerivAt (fun t => P * A t + Q * Z t) (P * A' + Q * Z') x :=
        ((hA'.const_mul P).add (hZ'.const_mul Q)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
      rw [hd.deriv]
      exact hp
  exact hmono.injOn ht ht' (by simp only [hA, hZ])

/-! ### Stage C: straightening -/

/-- Stage C of the motion: in the chart, the straight-line homotopy from arcs about the centres
`(α i, ζ i)` with offsets `(β i, δ i)` to the segments with the offsets `t (P i, Q i)`. -/
def straighten {k : ℕ} (α ζ P Q : Fin k → ℝ) (β δ : Fin k → ℝ → ℝ) (h : ℝ) (i : Fin k)
    (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  sidePt (α i + ((1 - h) * β i t + h * (t * P i))) (ζ i + ((1 - h) * δ i t + h * (t * Q i)))

/-- Stage C is a stage, when the arcs stay in disjoint windows about their centres and their
velocities have a positive component along `(P i, Q i)`. -/
theorem isStage_straighten {k : ℕ} {α ζ P Q : Fin k → ℝ} {β δ : Fin k → ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hr8 : r ≤ 1 / 8)
    (hsep : ∀ i j, i ≠ j → ∀ m : ℤ, 8 * r ≤ |α i - α j - 2 * Real.pi * m|)
    (hζ : ∀ i, 1 / 4 ≤ ζ i ∧ ζ i ≤ 3 / 4)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (β i) (Icc (-1) 1)) (hδ : ∀ i, ContDiffOn ℝ ∞ (δ i) (Icc (-1) 1))
    (hβr : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, |β i t| < r)
    (hδr : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, |δ i t| < r)
    (hP : ∀ i, |P i| < r) (hQ : ∀ i, |Q i| < r) (hPQ : ∀ i, P i ≠ 0 ∨ Q i ≠ 0)
    (hpos : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∃ β' δ' : ℝ, HasDerivWithinAt (β i) β' (Icc (-1) 1) t ∧
      HasDerivWithinAt (δ i) δ' (Icc (-1) 1) t ∧ 0 < P i * β' + Q i * δ') :
    IsStage (straighten α ζ P Q β δ) := by
  refine ⟨fun i => ?_, fun h hh => ?_⟩
  · have hβ' : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => β i q.2) (Icc 0 1 ×ˢ Icc (-1) 1) :=
      (hβ i).comp contDiffOn_snd fun q hq => hq.2
    have hδ' : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => δ i q.2) (Icc 0 1 ×ˢ Icc (-1) 1) :=
      (hδ i).comp contDiffOn_snd fun q hq => hq.2
    exact contDiffOn_sidePt
      (contDiffOn_const.add (((contDiffOn_const.sub contDiffOn_fst).mul hβ').add
        (contDiffOn_fst.mul (contDiffOn_snd.mul contDiffOn_const))))
      (contDiffOn_const.add (((contDiffOn_const.sub contDiffOn_fst).mul hδ').add
        (contDiffOn_fst.mul (contDiffOn_snd.mul contDiffOn_const))))
  · have hsq : ∀ i, 0 < P i * P i + Q i * Q i := fun i => by
      rcases hPQ i with h1 | h1
      · nlinarith [mul_self_pos.2 h1, mul_self_nonneg (Q i)]
      · nlinarith [mul_self_pos.2 h1, mul_self_nonneg (P i)]
    -- the velocity in the chart has a positive component along `(P i, Q i)`
    have key : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∃ A' Z' : ℝ,
        HasDerivWithinAt (fun t => (1 - h) * β i t + h * (t * P i)) A' (Icc (-1) 1) t ∧
        HasDerivWithinAt (fun t => ζ i + ((1 - h) * δ i t + h * (t * Q i))) Z' (Icc (-1) 1) t ∧
        0 < P i * A' + Q i * Z' := by
      intro i t ht
      obtain ⟨β', δ', hβ', hδ', hp⟩ := hpos i t ht
      refine ⟨_, _, (hβ'.const_mul (1 - h)).add
        (((hasDerivWithinAt_id t _).mul_const (P i)).const_mul h),
        ((hδ'.const_mul (1 - h)).add
          (((hasDerivWithinAt_id t _).mul_const (Q i)).const_mul h)).const_add (ζ i), ?_⟩
      have h1 := convex_pos hh hp (hsq i)
      have e : P i * ((1 - h) * β' + h * (1 * P i)) + Q i * ((1 - h) * δ' + h * (1 * Q i)) =
          (1 - h) * (P i * β' + Q i * δ') + h * (P i * P i + Q i * Q i) := by ring
      rw [e]
      exact h1
    have hwin : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, |(1 - h) * β i t + h * (t * P i)| < r := by
      intro i t ht
      refine abs_convex_lt hh (hβr i t ht) ?_
      rw [abs_mul]
      have h1 : |t| * |P i| ≤ 1 * |P i| :=
        mul_le_mul_of_nonneg_right (abs_le.2 ht) (abs_nonneg _)
      linarith [hP i]
    have hwin' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, |(1 - h) * δ i t + h * (t * Q i)| < r := by
      intro i t ht
      refine abs_convex_lt hh (hδr i t ht) ?_
      rw [abs_mul]
      have h1 : |t| * |Q i| ≤ 1 * |Q i| :=
        mul_le_mul_of_nonneg_right (abs_le.2 ht) (abs_nonneg _)
      linarith [hQ i]
    refine isGood_sidePt (fun i t ht => ?_) ?_ fun i t ht => ?_
    · obtain ⟨A', Z', hA', hZ', hp⟩ := key i t ht
      refine ⟨A', Z', hA'.const_add (α i), hZ', ?_⟩
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      rw [hcon.1, hcon.2] at hp
      simp at hp
    · exact inj_of_windows (R := r) (by linarith)
        (fun i j hij m => by linarith [hsep i j hij m]) hwin
        fun i t ht t' ht' e1 e2 => eq_of_deriv_pos (key i) ht ht' e1 e2
    · have h1 := abs_lt.1 (hwin' i t ht)
      have h2 := hζ i
      constructor <;> linarith

/-! ### Stage D: turning and moving to mid-height -/

/-- Stage D of the motion: in the chart, the segments with the offsets `t ρ (cos ψ, sin ψ)` about
the centres `(α i, ζ i)` are turned to the horizontal segments with the offsets `t (w, 0)`, while
the centres move to mid-height. -/
def turn {k : ℕ} (α ζ ρ ψ : Fin k → ℝ) (w : ℝ) (h : ℝ) (i : Fin k) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  sidePt (α i + t * (((1 - h) * ρ i + h * w) * Real.cos ((1 - h) * ψ i)))
    ((1 - h) * ζ i + h / 2 + t * (((1 - h) * ρ i + h * w) * Real.sin ((1 - h) * ψ i)))

/-- Stage D is a stage, when the segments are shorter than the windows about their centres. -/
theorem isStage_turn {k : ℕ} {α ζ ρ ψ : Fin k → ℝ} {w r : ℝ} (hr : 0 < r) (hr8 : r ≤ 1 / 8)
    (hsep : ∀ i j, i ≠ j → ∀ m : ℤ, 8 * r ≤ |α i - α j - 2 * Real.pi * m|)
    (hζ : ∀ i, 1 / 4 ≤ ζ i ∧ ζ i ≤ 3 / 4) (hρ : ∀ i, 0 < ρ i ∧ ρ i < 2 * r) (hw : 0 < w)
    (hw2 : w < 2 * r) : IsStage (turn α ζ ρ ψ w) := by
  refine ⟨fun i => ?_, fun h hh => ?_⟩
  · exact contDiffOn_sidePt
      (ContDiff.contDiffOn (by fun_prop)) (ContDiff.contDiffOn (by fun_prop))
  · have hϱ : ∀ i, 0 < (1 - h) * ρ i + h * w ∧ (1 - h) * ρ i + h * w < 2 * r := fun i => by
      have h1 := convex_pos hh (hρ i).1 hw
      have h2 := convex_pos hh (sub_pos.2 (hρ i).2) (sub_pos.2 hw2)
      exact ⟨h1, by nlinarith⟩
    have hcs : ∀ i, Real.sin ((1 - h) * ψ i) ^ 2 + Real.cos ((1 - h) * ψ i) ^ 2 = 1 := fun i =>
      Real.sin_sq_add_cos_sq _
    have hne : ∀ i, ((1 - h) * ρ i + h * w) * Real.cos ((1 - h) * ψ i) ≠ 0 ∨
        ((1 - h) * ρ i + h * w) * Real.sin ((1 - h) * ψ i) ≠ 0 := by
      intro i
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      have h1 := (mul_eq_zero.1 hcon.1).resolve_left (hϱ i).1.ne'
      have h2 := (mul_eq_zero.1 hcon.2).resolve_left (hϱ i).1.ne'
      have h3 := hcs i
      rw [h1, h2] at h3
      norm_num at h3
    refine isGood_sidePt (fun i t ht => ?_) ?_ fun i t ht => ?_
    · exact ⟨_, _, ((hasDerivWithinAt_id t _).mul_const _).const_add (α i),
        ((hasDerivWithinAt_id t _).mul_const _).const_add _, by simpa using hne i⟩
    · refine inj_of_windows (R := 2 * r) (by linarith)
        (fun i j hij m => by linarith [hsep i j hij m])
        (fun i t ht => lt_of_le_of_lt (abs_mul_mul_le (abs_le.2 ht) (hϱ i).1.le
          (Real.abs_cos_le_one _)) (hϱ i).2) fun i t ht t' ht' e1 e2 => ?_
      by_contra htt
      have h0 : t - t' ≠ 0 := sub_ne_zero.2 htt
      rcases hne i with h1 | h1
      · apply h1
        have h2 : (t - t') * (((1 - h) * ρ i + h * w) * Real.cos ((1 - h) * ψ i)) = 0 := by
          linarith
        exact (mul_eq_zero.1 h2).resolve_left h0
      · apply h1
        have h2 : (t - t') * (((1 - h) * ρ i + h * w) * Real.sin ((1 - h) * ψ i)) = 0 := by
          linarith
        exact (mul_eq_zero.1 h2).resolve_left h0
    · have h1 := abs_le.1 (abs_mul_mul_le (abs_le.2 ht) (hϱ i).1.le
        (Real.abs_sin_le_one ((1 - h) * ψ i)))
      have h2 := (hϱ i).2
      have h3 := hζ i
      have h4 : 1 / 4 ≤ (1 - h) * ζ i + h / 2 ∧ (1 - h) * ζ i + h / 2 ≤ 3 / 4 := by
        constructor <;> nlinarith [hh.1, hh.2]
      constructor <;> linarith

/-- A system of arcs on the lateral surface is joined by a stage to a system of short horizontal
arcs at mid-height, about angles in `[0, 2π)` that are pairwise separated. -/
theorem exists_stage {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)} (hξ : IsGood ξ)
    (hsm : ∀ i, ContDiffOn ℝ ∞ (ξ i) (Icc (-1) 1)) :
    ∃ (α : Fin k → ℝ) (r : ℝ) (Q : ℝ → Fin k → ℝ → EuclideanSpace ℝ (Fin 3)), 0 < r ∧ r ≤ 1 / 8 ∧
      (∀ i, 0 ≤ α i ∧ α i < 2 * Real.pi) ∧
      (∀ i j, i ≠ j → ∀ m : ℤ, 8 * r ≤ |α i - α j - 2 * Real.pi * m|) ∧ IsStage Q ∧ Q 0 = ξ ∧
      Q 1 = fun i t => sidePt (α i + t * r) (1 / 2) := by
  have h0mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨ε₁, a, z, hε₁, hε₁1, hs, hlift⟩ := exists_chart hξ hsm
  -- the shear
  obtain ⟨c, hc⟩ := exists_shear (fun i => a i 0) (fun i => z i 0)
    (fun i j hij m h => hij (hs.inj i j 0 h0mem 0 h0mem m h.1 h.2).1)
  choose α m hα0 hα1 hαeq using fun i => exists_normalised (a i 0 + c * (z i 0 - 1 / 2))
  have hαinj : Function.Injective α := by
    intro i j hij
    by_contra hne
    refine hc i j hne (m i - m j) ?_
    have e1 := hαeq i
    have e2 := hαeq j
    rw [hij] at e1
    push_cast
    linarith
  obtain ⟨δ, hδ, hδ1, hsepδ⟩ := exists_separation α hα0 hα1 hαinj
  have hr : 0 < δ / 8 := by positivity
  have hr8 : δ / 8 ≤ 1 / 8 := by linarith
  have hsep : ∀ i j, i ≠ j → ∀ m : ℤ, 8 * (δ / 8) ≤ |α i - α j - 2 * Real.pi * m| :=
    fun i j hij m => by linarith [hsepδ i j hij m]
  -- the offsets of the sheared arcs from their centres, and their derivatives
  have hζ : ∀ i, 1 / 4 ≤ z i 0 / 2 + 1 / 4 ∧ z i 0 / 2 + 1 / 4 ≤ 3 / 4 := fun i => by
    have := hs.mem i 0 h0mem
    constructor <;> linarith
  have hb : ∀ i, ContDiffOn ℝ ∞ (fun τ => a i τ - a i 0 + c * (z i τ - z i 0)) (Icc (-1) 1) :=
    fun i => ((hs.contDiffOn_a i).sub contDiffOn_const).add
      (contDiffOn_const.mul ((hs.contDiffOn_z i).sub contDiffOn_const))
  have hd : ∀ i, ContDiffOn ℝ ∞ (fun τ => (z i τ - z i 0) / 2) (Icc (-1) 1) :=
    fun i => ((hs.contDiffOn_z i).sub contDiffOn_const).div_const 2
  have hbd : ∀ i, ∀ τ ∈ Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun τ => a i τ - a i 0 + c * (z i τ - z i 0))
        (derivWithin (a i) (Icc (-1) 1) τ + c * derivWithin (z i) (Icc (-1) 1) τ)
        (Icc (-1) 1) τ ∧
      HasDerivWithinAt (fun τ => (z i τ - z i 0) / 2) (derivWithin (z i) (Icc (-1) 1) τ / 2)
        (Icc (-1) 1) τ := by
    intro i τ hτ
    obtain ⟨ha, hz⟩ := hs.hasDerivWithinAt i hτ
    exact ⟨(ha.sub_const _).add ((hz.sub_const _).const_mul c), (hz.sub_const _).div_const 2⟩
  have hca : ∀ i, ContinuousOn (fun τ => derivWithin (a i) (Icc (-1) 1) τ) (Icc (-1) 1) :=
    fun i => (hs.contDiffOn_a i).continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num))
      (by simp)
  have hcz : ∀ i, ContinuousOn (fun τ => derivWithin (z i) (Icc (-1) 1) τ) (Icc (-1) 1) :=
    fun i => (hs.contDiffOn_z i).continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num))
      (by simp)
  have hpq : ∀ i, derivWithin (a i) (Icc (-1) 1) 0 + c * derivWithin (z i) (Icc (-1) 1) 0 ≠ 0 ∨
      derivWithin (z i) (Icc (-1) 1) 0 / 2 ≠ 0 := by
    intro i
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    have h1 : derivWithin (z i) (Icc (-1) 1) 0 = 0 := by linarith [hcon.2]
    have h2 : derivWithin (a i) (Icc (-1) 1) 0 = 0 := by
      have := hcon.1
      rw [h1] at this
      linarith
    rcases hs.deriv_ne i 0 h0mem with h3 | h3
    · exact h3 h2
    · exact h3 h1
  -- the second shortening
  have hev : ∀ᶠ τ in 𝓝[Icc (-1 : ℝ) 1] 0, ∀ i,
      |a i τ - a i 0 + c * (z i τ - z i 0)| < δ / 8 ∧ |(z i τ - z i 0) / 2| < δ / 8 ∧
      0 < (derivWithin (a i) (Icc (-1) 1) 0 + c * derivWithin (z i) (Icc (-1) 1) 0) *
          (derivWithin (a i) (Icc (-1) 1) τ + c * derivWithin (z i) (Icc (-1) 1) τ) +
        derivWithin (z i) (Icc (-1) 1) 0 / 2 * (derivWithin (z i) (Icc (-1) 1) τ / 2) ∧
      |τ| * |derivWithin (a i) (Icc (-1) 1) 0 + c * derivWithin (z i) (Icc (-1) 1) 0| < δ / 8 ∧
      |τ| * |derivWithin (z i) (Icc (-1) 1) 0 / 2| < δ / 8 := by
    refine Filter.eventually_all.2 fun i => ?_
    have hopen : IsOpen {y : ℝ | |y| < δ / 8} := isOpen_lt continuous_abs continuous_const
    have e1 : ∀ᶠ τ in 𝓝[Icc (-1 : ℝ) 1] 0, |a i τ - a i 0 + c * (z i τ - z i 0)| < δ / 8 :=
      ((hb i).continuousOn 0 h0mem).eventually (hopen.mem_nhds (by simpa using hr))
    have e2 : ∀ᶠ τ in 𝓝[Icc (-1 : ℝ) 1] 0, |(z i τ - z i 0) / 2| < δ / 8 :=
      ((hd i).continuousOn 0 h0mem).eventually (hopen.mem_nhds (by simpa using hr))
    have e3 : ∀ᶠ τ in 𝓝[Icc (-1 : ℝ) 1] 0,
        0 < (derivWithin (a i) (Icc (-1) 1) 0 + c * derivWithin (z i) (Icc (-1) 1) 0) *
          (derivWithin (a i) (Icc (-1) 1) τ + c * derivWithin (z i) (Icc (-1) 1) τ) +
        derivWithin (z i) (Icc (-1) 1) 0 / 2 * (derivWithin (z i) (Icc (-1) 1) τ / 2) := by
      have hc3 : ContinuousOn (fun τ =>
          (derivWithin (a i) (Icc (-1) 1) 0 + c * derivWithin (z i) (Icc (-1) 1) 0) *
            (derivWithin (a i) (Icc (-1) 1) τ + c * derivWithin (z i) (Icc (-1) 1) τ) +
          derivWithin (z i) (Icc (-1) 1) 0 / 2 * (derivWithin (z i) (Icc (-1) 1) τ / 2))
          (Icc (-1) 1) :=
        (continuousOn_const.mul ((hca i).add (continuousOn_const.mul (hcz i)))).add
          (continuousOn_const.mul ((hcz i).div_const 2))
      refine (hc3 0 h0mem).eventually (lt_mem_nhds ?_)
      rcases hpq i with h1 | h1
      · nlinarith [mul_self_pos.2 h1, mul_self_nonneg (derivWithin (z i) (Icc (-1) 1) 0 / 2)]
      · nlinarith [mul_self_pos.2 h1, mul_self_nonneg
          (derivWithin (a i) (Icc (-1) 1) 0 + c * derivWithin (z i) (Icc (-1) 1) 0)]
    have e4 : ∀ C : ℝ, ∀ᶠ τ in 𝓝[Icc (-1 : ℝ) 1] 0, |τ| * C < δ / 8 := fun C =>
      (Continuous.continuousWithinAt (by fun_prop)).eventually
        (gt_mem_nhds (by simpa using hr))
    filter_upwards [e1, e2, e3, e4 _, e4 _] with τ h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨ε₂, hε₂, hε₂1, hall⟩ := exists_pos_forall_abs_le hev
  have hm₂ := mapsTo_mul_Icc hε₂ hε₂1
  have habs : ∀ t ∈ Icc (-1 : ℝ) 1, |ε₂ * t| ≤ ε₂ := fun t ht => by
    rw [abs_mul, abs_of_pos hε₂]
    exact mul_le_of_le_one_right hε₂.le (abs_le.2 ht)
  have hε₂abs : |ε₂| ≤ ε₂ := (abs_of_pos hε₂).le
  have hin : ∀ t : ℝ, HasDerivWithinAt (fun t : ℝ => ε₂ * t) ε₂ (Icc (-1) 1) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul ε₂).hasDerivWithinAt
  -- polar coordinates of the velocities at the centres
  have hPQ : ∀ i,
      ε₂ * (derivWithin (a i) (Icc (-1) 1) 0 + c * derivWithin (z i) (Icc (-1) 1) 0) ≠ 0 ∨
      ε₂ * (derivWithin (z i) (Icc (-1) 1) 0 / 2) ≠ 0 := fun i => by
    rcases hpq i with h1 | h1
    · exact Or.inl (mul_ne_zero hε₂.ne' h1)
    · exact Or.inr (mul_ne_zero hε₂.ne' h1)
  choose ρ ψ hρ hPρ hQρ using fun i => exists_polar (hPQ i)
  have hP : ∀ i,
      |ε₂ * (derivWithin (a i) (Icc (-1) 1) 0 + c * derivWithin (z i) (Icc (-1) 1) 0)| <
        δ / 8 := fun i => by
    have := (hall ε₂ hε₂abs i).2.2.2.1
    rwa [abs_mul]
  have hQ : ∀ i, |ε₂ * (derivWithin (z i) (Icc (-1) 1) 0 / 2)| < δ / 8 := fun i => by
    have := (hall ε₂ hε₂abs i).2.2.2.2
    rwa [abs_mul]
  have hρ2 : ∀ i, 0 < ρ i ∧ ρ i < 2 * (δ / 8) := fun i => by
    refine ⟨hρ i, ?_⟩
    have h1 := abs_lt.1 (hP i)
    have h2 := abs_lt.1 (hQ i)
    rw [hPρ i] at h1
    rw [hQρ i] at h2
    have h3 := Real.sin_sq_add_cos_sq (ψ i)
    have h4 : (ρ i * Real.cos (ψ i)) ^ 2 < (δ / 8) ^ 2 := by nlinarith
    have h5 : (ρ i * Real.sin (ψ i)) ^ 2 < (δ / 8) ^ 2 := by nlinarith
    have h6 : ρ i ^ 2 < 2 * (δ / 8) ^ 2 := by nlinarith
    nlinarith [hρ i]
  -- the four stages
  have hA := isStage_shorten hξ hsm hε₁ hε₁1
  have hB := isStage_shear hs c hε₂ hε₂1
  have hC : IsStage (straighten α (fun i => z i 0 / 2 + 1 / 4)
      (fun i => ε₂ * (derivWithin (a i) (Icc (-1) 1) 0 + c * derivWithin (z i) (Icc (-1) 1) 0))
      (fun i => ε₂ * (derivWithin (z i) (Icc (-1) 1) 0 / 2))
      (fun i t => a i (ε₂ * t) - a i 0 + c * (z i (ε₂ * t) - z i 0))
      (fun i t => (z i (ε₂ * t) - z i 0) / 2)) := by
    refine isStage_straighten hr hr8 hsep hζ
      (fun i => (hb i).comp (contDiff_const.mul contDiff_id).contDiffOn hm₂)
      (fun i => (hd i).comp (contDiff_const.mul contDiff_id).contDiffOn hm₂)
      (fun i t ht => (hall _ (habs t ht) i).1) (fun i t ht => (hall _ (habs t ht) i).2.1)
      hP hQ hPQ fun i t ht => ?_
    obtain ⟨h1, h2⟩ := hbd i _ (hm₂ ht)
    refine ⟨_, _, h1.scomp t (hin t) hm₂, h2.scomp t (hin t) hm₂, ?_⟩
    have h3 := (hall _ (habs t ht) i).2.2.1
    simp only [smul_eq_mul]
    nlinarith [mul_pos hε₂ hε₂, mul_pos (mul_pos hε₂ hε₂) h3]
  have hD : IsStage (turn α (fun i => z i 0 / 2 + 1 / 4) ρ ψ (δ / 8)) :=
    isStage_turn hr hr8 hsep hζ hρ2 hr (by linarith)
  -- the stages fit
  have hAB : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, shorten ξ ε₁ 1 i t = shear a z c ε₂ 0 i t := by
    intro i t ht
    simp only [shorten, shear]
    rw [show (1 - 1 * (1 - ε₁)) * t = ε₁ * t by ring, hlift i t ht]
    congr 1 <;> ring_nf
  have hBC : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, concat (shorten ξ ε₁) (shear a z c ε₂) 1 i t =
      straighten α (fun i => z i 0 / 2 + 1 / 4)
      (fun i => ε₂ * (derivWithin (a i) (Icc (-1) 1) 0 + c * derivWithin (z i) (Icc (-1) 1) 0))
      (fun i => ε₂ * (derivWithin (z i) (Icc (-1) 1) 0 / 2))
      (fun i t => a i (ε₂ * t) - a i 0 + c * (z i (ε₂ * t) - z i 0))
      (fun i t => (z i (ε₂ * t) - z i 0) / 2) 0 i t := by
    intro i t ht
    rw [concat_one]
    simp only [shear, straighten]
    rw [show (1 - 1 * (1 - ε₂)) * t = ε₂ * t by ring]
    have e1 : a i (ε₂ * t) + c * 1 * (z i (ε₂ * t) - 1 / 2) =
        α i + ((1 - 0) * (a i (ε₂ * t) - a i 0 + c * (z i (ε₂ * t) - z i 0)) +
          0 * (t * (ε₂ * (derivWithin (a i) (Icc (-1) 1) 0 +
            c * derivWithin (z i) (Icc (-1) 1) 0)))) + 2 * Real.pi * m i := by
      have := hαeq i
      linarith
    rw [e1, sidePt_add_int_mul]
    congr 1
    ring
  have hCD : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      concat (concat (shorten ξ ε₁) (shear a z c ε₂)) (straighten α (fun i => z i 0 / 2 + 1 / 4)
      (fun i => ε₂ * (derivWithin (a i) (Icc (-1) 1) 0 + c * derivWithin (z i) (Icc (-1) 1) 0))
      (fun i => ε₂ * (derivWithin (z i) (Icc (-1) 1) 0 / 2))
      (fun i t => a i (ε₂ * t) - a i 0 + c * (z i (ε₂ * t) - z i 0))
      (fun i t => (z i (ε₂ * t) - z i 0) / 2)) 1 i t =
      turn α (fun i => z i 0 / 2 + 1 / 4) ρ ψ (δ / 8) 0 i t := by
    intro i t ht
    rw [concat_one]
    simp only [straighten, turn]
    rw [hPρ i, hQρ i]
    congr 1 <;> ring_nf
  refine ⟨α, δ / 8, _, hr, hr8, fun i => ⟨hα0 i, hα1 i⟩, hsep,
    isStage_concat (isStage_concat (isStage_concat hA hB hAB) hC hBC) hD hCD, ?_, ?_⟩
  · rw [concat_zero, concat_zero, concat_zero]
    funext i t
    simp [shorten]
  · rw [concat_one]
    funext i t
    simp [turn]

end Motion

open Motion

/-- **Every system of framed points on the lateral surface is moved to a standard
one**, up to the numbering.  Stages: shorten the arcs; in the chart (angle, height) of the
lateral surface, a shear about the axis making the angles of the centres distinct, with a
vertical compression away from the rims and a further shortening; the straight-line homotopy to
the tangent segments at the centres; the segments are turned to the horizontal anticlockwise
direction while the centres move to mid-height; the numbering `σ` orders the angles. -/
theorem exists_motion {n : ℕ} (ξ : Fin (2 * n) → ℝ → EuclideanSpace ℝ (Fin 3))
    (hξ : IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) :
    ∃ (θ : Fin (2 * n) → ℝ) (w : ℝ) (σ : Equiv.Perm (Fin (2 * n)))
      (P : ℝ → Fin (2 * n) → ℝ → EuclideanSpace ℝ (Fin 3)), IsStdAngles θ w ∧ IsMotion P ∧
      P 0 = (fun i => stdPts θ w (σ i)) ∧ P 1 = ξ := by
  obtain ⟨α, r, Q, hr, hr8, hα, hsep, hQ, hQ0, hQ1⟩ :=
    exists_stage (IsGood.of_isFramedPoints hξ hside) (contDiffOn_of_isFramedPoints hξ)
  have hαinj : Function.Injective α := by
    intro i j hij
    by_contra hne
    have h1 := hsep i j hne 0
    rw [hij] at h1
    simp at h1
    linarith
  have hmono : StrictMono (α ∘ Tuple.sort α) :=
    (Tuple.monotone_sort α).strictMono_of_injective (hαinj.comp (Tuple.sort α).injective)
  refine ⟨α ∘ Tuple.sort α, r, (Tuple.sort α)⁻¹, fun h => Q (Real.smoothTransition (1 - h)),
    ⟨hr, fun i j hij => ?_, fun i j => ?_⟩, hQ.isMotion, ?_, ?_⟩
  · have h1 := hmono hij
    have h2 := hsep (Tuple.sort α j) (Tuple.sort α i)
      (fun h => hij.ne' ((Tuple.sort α).injective h)) 0
    simp only [Function.comp_apply] at h1 ⊢
    rw [Int.cast_zero, mul_zero, sub_zero, abs_of_pos (by linarith)] at h2
    linarith
  · simp only [Function.comp_apply]
    by_cases hij : i = j
    · subst hij
      linarith [Real.two_le_pi]
    · have h2 := hsep (Tuple.sort α j) (Tuple.sort α i)
        (fun h => hij ((Tuple.sort α).injective h).symm) 1
      have h3 := hα (Tuple.sort α j)
      have h4 := hα (Tuple.sort α i)
      rw [Int.cast_one, mul_one, abs_of_neg (by linarith)] at h2
      linarith
  · simp only [sub_zero, Real.smoothTransition.one, hQ1]
    funext i t
    have h1 : (α ∘ Tuple.sort α) ((Tuple.sort α)⁻¹ i) = α i := by
      simp
    simp only [stdPts, collar, h1, sidePt]
    apply ext3 <;> simp [mul_comm]
  · simp only [sub_self, Real.smoothTransition.zero, hQ0]

end RelKauffmanCylinder

end Skein
