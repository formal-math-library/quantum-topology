import Canon.Lemmas.Skein.MarkedQuadrilateral
import Canon.Skein.SimpleMulticurveClass
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# The annulus and its circles

The product of the unit interval with the unit circle is a compact surface whose boundary
consists of two circles; with no marked point it is a compact marked surface, the annulus.
For a height `r` in `[0, 1]` and a number `k ≥ 1` the loop `t ↦ (r, exp (2 π k t))` goes `k`
times around the circle at height `r`. Loops at different heights with the same `k` are
homotopic. The loop that goes once around is simple: it has no double point and it does not
cut out a disc, because a map of a disc to the circle lifts to the line, and no continuous
map of a circle to the line is injective. The loop that goes twice around is not simple.
-/

noncomputable section

open Set unitInterval
open scoped Manifold ContDiff Real
open Skein HomotopicMulticurves

namespace MarkedAnnulus

attribute [local instance] MarkedSquare.factZeroLtOne MarkedSquare.connectedSpaceIcc
  finrank_real_complex_fact'

/-- The annulus `[0, 1] × S¹`. -/
abbrev Annulus : Type := Icc (0 : ℝ) 1 × Circle

attribute [local instance] MarkedSquare.fact_finrank

/-- A curve of the annulus `[0, 1] × S¹` with no marked point. -/
abbrev AnnulusCurve : Type := MarkedCurve ((𝓡∂ 1).prod (𝓡 1)) Annulus (∅ : Set Annulus)

/-- The boundary of the annulus consists of the circles at the heights `0` and `1`. -/
theorem mem_boundary_annulus {p : Annulus} :
    p ∈ ((𝓡∂ 1).prod (𝓡 1)).boundary Annulus ↔ (p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1 := by
  obtain ⟨a, b⟩ := p
  rw [ModelWithCorners.boundary_of_boundaryless_right, boundary_Icc]
  change (a, b) ∈ ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) ×ˢ (univ : Set Circle) ↔ _
  simp only [mem_prod, mem_univ, and_true, mem_insert_iff, mem_singleton_iff,
    MarkedSquare.eq_bot_iff_val, MarkedSquare.eq_top_iff_val]

/-- The derivative of `t ↦ exp (i a t)`. -/
theorem hasDerivAt_cexp_mul_I (a t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (((a * t : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) * ((a : ℂ) * Complex.I)) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((a * t : ℝ) : ℂ) * Complex.I) ((a : ℂ) * Complex.I) t := by
    have := (((hasDerivAt_id t).const_mul a).ofReal_comp).mul_const Complex.I
    simpa using this
  exact h1.cexp

/-- The inclusion of the unit circle into the complex plane is smooth. -/
theorem contMDiff_circle_coe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
  contMDiff_coe_sphere

/-- A curve in the annulus whose second coordinate is `t ↦ exp (i a t)` with `a ≠ 0` has
nowhere vanishing velocity. -/
theorem mfderiv_ne_zero_of_snd {f : ℝ → Annulus}
    (hf : ContMDiff 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 1)) ∞ f) {a : ℝ} (ha : a ≠ 0)
    (h : ∀ t, (f t).2 = Circle.exp (a * t)) (t : ℝ) :
    mfderivWithin 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 1)) f univ t ≠ 0 := by
  intro h0
  have hF : MDifferentiableWithinAt 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 1)) f univ t :=
    ((hf t).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  have hg : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      ((fun z : Circle => (z : ℂ)) ∘ Prod.snd) :=
    contMDiff_circle_coe.comp (contMDiff_snd (M := Icc (0 : ℝ) 1) (N := Circle))
  have k : fderivWithin ℝ (((fun z : Circle => (z : ℂ)) ∘ Prod.snd) ∘ f) univ t = 0 := by
    rw [← mfderivWithin_eq_fderivWithin, mfderiv_comp_mfderivWithin t
      ((hg _).mdifferentiableAt (by simp)) hF (uniqueMDiffWithinAt_univ _), h0]
    exact ContinuousLinearMap.comp_zero _
  have hcongr : (((fun z : Circle => (z : ℂ)) ∘ Prod.snd) ∘ f) =
      fun t : ℝ => Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) := by
    funext u
    simp only [Function.comp_apply, h u, Circle.coe_exp]
  rw [hcongr, fderivWithin_univ, (hasDerivAt_cexp_mul_I a t).hasFDerivAt.fderiv] at k
  have k1 : Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) * ((a : ℂ) * Complex.I) = 0 := by
    simpa using congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) k
  rcases mul_eq_zero.1 k1 with h1 | h1
  · exact Complex.exp_ne_zero _ h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact ha (Complex.ofReal_eq_zero.1 h2)
    · exact Complex.I_ne_zero h2

/-- The loop `t ↦ (r, exp (2 π k t))` of the annulus, going `k` times around the circle at the
height `r`. -/
def circleLoop (r : Icc (0 : ℝ) 1) (k : ℕ) (hk : k ≠ 0) : AnnulusCurve :=
  ⟨(true, fun t => (r, Circle.exp (2 * π * k * t))), by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · intro _ t
      refine Prod.ext rfl (Circle.exp_eq_exp.2 ⟨k, ?_⟩)
      push_cast
      ring
    · intro h
      exact absurd h (by decide)
    · rw [show MarkedCurve.domain true = univ from if_pos rfl]
      exact (contMDiff_const.prodMk
        (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff)).contMDiffOn
    · intro t _
      rw [show MarkedCurve.domain true = univ from if_pos rfl]
      refine mfderiv_ne_zero_of_snd (contMDiff_const.prodMk
        (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff))
        (a := 2 * π * k) ?_ (fun _ => rfl) t
      have := Real.pi_pos
      have : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
      positivity
    · intro h
      exact absurd h (by decide)
    · intro _ _
      exact Set.notMem_empty _⟩

section CircleLoop

variable (r : Icc (0 : ℝ) 1) (k : ℕ) (hk : k ≠ 0)

/-- The loop around the circle at height `r` is a loop. -/
theorem circleLoop_isLoop : (circleLoop r k hk).loop = true := rfl

/-- The point of the loop around the circle at height `r` at the parameter `t`. -/
theorem circleLoop_apply (t : ℝ) :
    (circleLoop r k hk).toFun t = (r, Circle.exp (2 * π * k * t)) := rfl

/-- The loop around the circle at height `0` lies in the boundary of the annulus. -/
theorem range_circleLoop_subset_boundary :
    range (circleLoop ⊥ k hk).toFun ⊆ ((𝓡∂ 1).prod (𝓡 1)).boundary Annulus := by
  rintro _ ⟨t, rfl⟩
  rw [mem_boundary_annulus]
  exact Or.inl rfl

/-- A loop around a circle at a height strictly between `0` and `1` does not meet the boundary
of the annulus. -/
theorem circleLoop_notMem_boundary (h0 : (r : ℝ) ≠ 0) (h1 : (r : ℝ) ≠ 1) (t : ℝ) :
    (circleLoop r k hk).toFun t ∉ ((𝓡∂ 1).prod (𝓡 1)).boundary Annulus := by
  rw [mem_boundary_annulus]
  rintro (h | h)
  · exact h0 h
  · exact h1 h

/-- Loops that go the same number of times around circles at two heights are homotopic:
the height is moved along the segment between the two heights. -/
theorem circleLoop_homotopic (r' : Icc (0 : ℝ) 1) :
    (circleLoop r k hk).Homotopic (circleLoop r' k hk) := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * (r : ℝ) + s * r' ∈ Icc (0 : ℝ) 1 := by
    intro s hs
    have a := r.2
    have b := r'.2
    constructor
    · have := mul_nonneg (sub_nonneg.2 hs.2) a.1
      have := mul_nonneg hs.1 b.1
      linarith
    · have := mul_le_mul_of_nonneg_left a.2 (sub_nonneg.2 hs.2)
      have := mul_le_mul_of_nonneg_left b.2 hs.1
      linarith
  let Hf : I → AnnulusCurve := fun s =>
    circleLoop (projIcc 0 1 zero_le_one ((1 - (s : ℝ)) * r + s * r')) k hk
  refine ⟨Hf, ⟨fun _ => rfl, ?_, fun h s => ?_⟩, ?_, Or.inl ?_⟩
  · rw [show MarkedCurve.domain (Hf 0).loop = univ from if_pos rfl]
    have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞
        (fun p : ℝ × ℝ => (1 - p.1) * (r : ℝ) + p.1 * r') := by
      exact (((contDiff_const.sub contDiff_fst).mul contDiff_const).add
        (contDiff_fst.mul contDiff_const)).contMDiff
    have hsm' : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun p : ℝ × ℝ => 2 * π * k * p.2) := by
      exact (contDiff_const.mul contDiff_snd).contMDiff
    refine ((contMDiffOn_projIcc.comp hsm.contMDiffOn fun p hp => hmem p.1 hp.1).prodMk
      (contMDiff_circleExp.comp hsm').contMDiffOn).congr fun p hp => ?_
    simp only [Hf, circleLoop_apply, Function.comp_apply, projIcc_of_mem _ hp.1]
  · exact Bool.noConfusion h
  · have e : projIcc (0 : ℝ) 1 zero_le_one ((1 - ((0 : I) : ℝ)) * r + ((0 : I) : ℝ) * r') = r := by
      rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, projIcc_val]
    simp only [Hf, e]
  · have e : projIcc (0 : ℝ) 1 zero_le_one ((1 - ((1 : I) : ℝ)) * r + ((1 : I) : ℝ) * r') = r' := by
      rw [Set.Icc.coe_one, sub_self, one_mul, zero_mul, zero_add, projIcc_val]
    simp only [Hf, e]

/-- The loop that goes once around a circle has no double point. -/
theorem circleLoop_one_injOn :
    InjOn (circleLoop r 1 one_ne_zero).toFun (MarkedCurve.params true) := by
  rw [show MarkedCurve.params true = Ico 0 1 from if_pos rfl]
  intro t ht u hu h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
  have hπ := Real.pi_pos
  have e : t - u = m := by
    have : 2 * π * (t - u - m) = 0 := by
      push_cast at hm
      linarith
    have h2 : t - u - m = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    linarith
  have hm0 : m = 0 := by
    have h1 : (m : ℝ) < 1 := by rw [← e]; linarith [ht.2, hu.1]
    have h2 : (-1 : ℝ) < m := by rw [← e]; linarith [ht.1, hu.2]
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    omega
  rw [hm0, Int.cast_zero] at e
  linarith

/-- The loop that goes twice around a circle passes through its first point again at the
parameter `1/2`. -/
theorem circleLoop_two_half :
    (circleLoop r 2 two_ne_zero).toFun (1 / 2) = (circleLoop r 2 two_ne_zero).toFun 0 := by
  refine Prod.ext rfl (Circle.exp_eq_exp.2 ⟨1, ?_⟩)
  push_cast
  ring

end CircleLoop

/-- No continuous real function on the unit circle is injective. -/
theorem not_injective_of_continuous_circle {G : Circle → ℝ} (hG : Continuous G) :
    ¬Function.Injective G := by
  intro hi
  let g : ℝ → ℝ := fun θ => G (Circle.exp (θ + π)) - G (Circle.exp θ)
  have hg : Continuous g :=
    (hG.comp (Circle.exp.continuous.comp (continuous_id.add continuous_const))).sub
      (hG.comp Circle.exp.continuous)
  have e2 : Circle.exp (π + π) = Circle.exp 0 := Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
  have hgπ : g π = -g 0 := by
    simp only [g, e2, zero_add]
    ring
  obtain ⟨θ, -, hθ⟩ : (0 : ℝ) ∈ g '' uIcc 0 π := by
    apply intermediate_value_uIcc hg.continuousOn
    rw [hgπ, mem_uIcc]
    rcases le_total (g 0) 0 with h | h
    · exact Or.inl ⟨h, by linarith⟩
    · exact Or.inr ⟨by linarith, h⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hi (sub_eq_zero.1 hθ))
  have hπ := Real.pi_pos
  have h2 : (2 * m : ℝ) = 1 := by
    have : π * (2 * m - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have h3 : 2 * m = 1 := by exact_mod_cast h2
  omega

/-- A loop around a circle of the annulus does not cut out a disc: the second coordinate of
a disc with this boundary would lift to the line, and the lift would be injective on the
boundary circle of the disc. -/
theorem not_isUnknot_circleLoop (r : Icc (0 : ℝ) 1) (k : ℕ) (hk : k ≠ 0) :
    ¬(circleLoop r k hk).IsUnknot := by
  rintro ⟨-, -, e, he, himg, -⟩
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    Metric.contractibleSpace_closedBall zero_le_one
  have : LocallyPathConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    Convex.locallyPathConnectedSpace ℂ (convex_closedBall 0 1)
  let q : C(Metric.closedBall (0 : ℂ) 1, Circle) :=
    ⟨fun z => (e z).2, continuous_snd.comp he.continuous⟩
  let a₀ : Metric.closedBall (0 : ℂ) 1 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts q a₀
    ((q a₀ : ℂ).arg) (Circle.exp_arg _)
  let ι : Circle → Metric.closedBall (0 : ℂ) 1 := fun w =>
    ⟨(w : ℂ), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  have hfst : ∀ w : Circle, (e (ι w)).1 = r := by
    intro w
    have hw : e (ι w) ∈ e '' {z | ‖(z : ℂ)‖ = 1} := ⟨ι w, Circle.norm_coe w, rfl⟩
    rw [himg] at hw
    obtain ⟨t, ht⟩ := hw
    rw [← ht]
    rfl
  refine not_injective_of_continuous_circle (G := fun w => F (ι w)) (F.continuous.comp hι) ?_
  intro w₁ w₂ h
  have hq : q (ι w₁) = q (ι w₂) := by
    have h1 := congrFun hF (ι w₁)
    have h2 := congrFun hF (ι w₂)
    simp only [Function.comp_apply] at h1 h2
    have h' : F (ι w₁) = F (ι w₂) := h
    rw [← h1, ← h2, h']
  have he' : e (ι w₁) = e (ι w₂) := Prod.ext ((hfst w₁).trans (hfst w₂).symm) hq
  have := congrArg Subtype.val (he.injective he')
  exact Circle.coe_injective this

/-- The boundary circle of the annulus at height `0`, run through once. -/
def boundaryLoop : AnnulusCurve := circleLoop ⊥ 1 one_ne_zero

/-- The core circle of the annulus, at height `1/2`, run through once. -/
def coreLoop : AnnulusCurve := circleLoop MarkedSquare.halfIcc 1 one_ne_zero

/-- The boundary circle of the annulus at height `0`, run through twice. -/
def doubleLoop : AnnulusCurve := circleLoop ⊥ 2 two_ne_zero

/-- The core circle does not meet the boundary of the annulus. -/
theorem coreLoop_notMem_boundary (t : ℝ) :
    coreLoop.toFun t ∉ ((𝓡∂ 1).prod (𝓡 1)).boundary Annulus :=
  circleLoop_notMem_boundary _ _ _ (by norm_num [MarkedSquare.halfIcc])
    (by norm_num [MarkedSquare.halfIcc]) t

/-! ### The annulus with one marked point -/

/-- The point `(0, 1)` of the annulus, on its boundary circle at height `0`. -/
def basePt : Annulus := (⊥, 1)

/-- A curve of the annulus with the one marked point `basePt`. -/
abbrev PointedAnnulusCurve : Type :=
  MarkedCurve ((𝓡∂ 1).prod (𝓡 1)) Annulus ({basePt} : Set Annulus)

/-- A curve into a manifold has nonzero velocity at a point as soon as its composition with
some differentiable map to a normed space has nonzero derivative there. -/
theorem mfderivWithin_ne_zero_of_comp {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → M}
    {s : Set ℝ} {t : ℝ} (hf : MDifferentiableWithinAt 𝓘(ℝ) J f s t)
    (hs : UniqueDiffWithinAt ℝ s t) (ht : t ∈ s) {g : M → F}
    (hg : MDifferentiableAt J 𝓘(ℝ, F) g (f t)) {φ : ℝ → F} {φ' : F} (hφ : HasDerivAt φ φ' t)
    (hφ' : φ' ≠ 0) (hcongr : ∀ u ∈ s, (g ∘ f) u = φ u) :
    mfderivWithin 𝓘(ℝ) J f s t ≠ 0 := by
  intro h0
  have k : fderivWithin ℝ (g ∘ f) s t = 0 := by
    rw [← mfderivWithin_eq_fderivWithin, mfderiv_comp_mfderivWithin t hg hf
      hs.uniqueMDiffWithinAt, h0]
    exact ContinuousLinearMap.comp_zero _
  rw [fderivWithin_congr hcongr (hcongr t ht),
    hφ.hasFDerivAt.hasFDerivWithinAt.fderivWithin hs] at k
  exact hφ' (by simpa using congrArg (fun L : ℝ →L[ℝ] F => L 1) k)

/-- The height `c sin (π t)` of the winding arcs lies in `[0, 1]`. -/
theorem mul_sin_mem_Icc {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    c * Real.sin (π * t) ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ Real.sin (π * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
      (by nlinarith [Real.pi_pos, ht.2])
  have h1 : Real.sin (π * t) ≤ 1 := Real.sin_le_one _
  exact ⟨mul_nonneg hc.1 h0, by nlinarith [hc.1, hc.2]⟩

/-- The smooth map `t ↦ (c sin (π t), exp (i (2 π t + B sin (4 π t))))` into the annulus. -/
theorem contMDiffOn_wind (c B : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    ContMDiffOn 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (fun t : ℝ => ((projIcc 0 1 zero_le_one (c * Real.sin (π * t)),
        Circle.exp (2 * π * t + B * Real.sin (4 * π * t))) : Annulus)) (Icc 0 1) :=
  (contMDiffOn_projIcc.comp
    (contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).contMDiff.contMDiffOn
    fun _ ht => mul_sin_mem_Icc hc ht).prodMk
  (contMDiff_circleExp.comp ((contDiff_const.mul contDiff_id).add
    (contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))).contMDiff).contMDiffOn

/-- The arc `t ↦ (c sin (π t), exp (i (2 π t + B sin (4 π t))))` of the annulus with one marked
point, for `0 ≤ c ≤ 1` and `0 ≤ B`, with `B = 0` if `c = 0`: it leaves the marked point, goes
once around the annulus, moving back and forth if `B` is large, and comes back to the marked
point. -/
def windArc (c B : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (hB : 0 ≤ B) (hcB : c = 0 → B = 0) :
    PointedAnnulusCurve :=
  ⟨(false, fun t => (projIcc 0 1 zero_le_one (c * Real.sin (π * (projIcc (0 : ℝ) 1 zero_le_one t : ℝ))),
    Circle.exp (2 * π * (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) +
      B * Real.sin (4 * π * (projIcc (0 : ℝ) 1 zero_le_one t : ℝ))))), by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · intro h
      exact absurd h (by decide)
    · intro _ t
      exact by simp only [projIcc_val]
    · rw [show MarkedCurve.domain false = Icc 0 1 from if_neg (by decide)]
      refine (contMDiffOn_wind c B hc).congr fun t ht => ?_
      simp only [projIcc_of_mem _ ht]
    · intro t ht
      rw [show MarkedCurve.domain false = Icc 0 1 from if_neg (by decide)] at ht ⊢
      have hsm : ContMDiffOn 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 1)) ∞ (fun t : ℝ =>
          ((projIcc 0 1 zero_le_one (c * Real.sin (π * (projIcc (0 : ℝ) 1 zero_le_one t : ℝ))),
            Circle.exp (2 * π * (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) +
              B * Real.sin (4 * π * (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)))) : Annulus))
          (Icc 0 1) :=
        (contMDiffOn_wind c B hc).congr fun t ht => by simp only [projIcc_of_mem _ ht]
      have hF := (hsm t ht).mdifferentiableWithinAt (by simp)
      have hs := uniqueDiffOn_Icc zero_lt_one t ht
      by_cases h : c ≠ 0 ∧ Real.cos (π * t) ≠ 0
      · have hg : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ) ∞
            ((fun z : Icc (0 : ℝ) 1 => (z : ℝ)) ∘ Prod.fst) :=
          contMDiff_subtypeVal_Icc.comp (contMDiff_fst (M := Icc (0 : ℝ) 1) (N := Circle))
        have hφ : HasDerivAt (fun t : ℝ => c * Real.sin (π * t))
            (c * (Real.cos (π * t) * π)) t := by
          have := ((hasDerivAt_id t).const_mul π).sin.const_mul c
          simpa using this
        refine mfderivWithin_ne_zero_of_comp hF hs ht ((hg _).mdifferentiableAt (by simp)) hφ
          (mul_ne_zero h.1 (mul_ne_zero h.2 Real.pi_pos.ne')) fun u hu => ?_
        simp only [Function.comp_apply, projIcc_of_mem _ hu]
        exact congrArg Subtype.val (projIcc_of_mem _ (mul_sin_mem_Icc hc hu))
      · have hg : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
            ((fun z : Circle => (z : ℂ)) ∘ Prod.snd) :=
          contMDiff_circle_coe.comp (contMDiff_snd (M := Icc (0 : ℝ) 1) (N := Circle))
        have hθ : HasDerivAt (fun t : ℝ => 2 * π * t + B * Real.sin (4 * π * t))
            (2 * π + B * (Real.cos (4 * π * t) * (4 * π))) t := by
          have h1 : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
            simpa using (hasDerivAt_id t).const_mul (2 * π)
          have h2 : HasDerivAt (fun t : ℝ => B * Real.sin (4 * π * t))
              (B * (Real.cos (4 * π * t) * (4 * π))) t := by
            have := ((hasDerivAt_id t).const_mul (4 * π)).sin.const_mul B
            simpa using this
          exact h1.add h2
        have hφ : HasDerivAt
            (fun t : ℝ => Complex.exp (((2 * π * t + B * Real.sin (4 * π * t) : ℝ) : ℂ) * Complex.I))
            (Complex.exp (((2 * π * t + B * Real.sin (4 * π * t) : ℝ) : ℂ) * Complex.I) *
              (((2 * π + B * (Real.cos (4 * π * t) * (4 * π)) : ℝ) : ℂ) * Complex.I)) t :=
          (hθ.ofReal_comp.mul_const Complex.I).cexp
        have hne : 2 * π + B * (Real.cos (4 * π * t) * (4 * π)) ≠ 0 := by
          have hπ := Real.pi_pos
          rcases not_and_or.1 h with h | h
          · rw [hcB (not_not.1 h), zero_mul, add_zero]
            positivity
          · have h1 : Real.cos (4 * π * t) = 1 := by
              have e1 : Real.cos (2 * (π * t)) = -1 := by
                rw [Real.cos_two_mul, not_not.1 h]
                norm_num
              have e2 : 4 * π * t = 2 * (2 * (π * t)) := by ring
              rw [e2, Real.cos_two_mul, e1]
              norm_num
            rw [h1]
            positivity
        refine mfderivWithin_ne_zero_of_comp hF hs ht ((hg _).mdifferentiableAt (by simp)) hφ
          (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (Complex.ofReal_ne_zero.2 hne)
            Complex.I_ne_zero)) fun u hu => ?_
        simp only [Function.comp_apply, projIcc_of_mem _ hu, Circle.coe_exp]
    · intro _
      have e0 : ((projIcc (0 : ℝ) 1 zero_le_one 0 : Icc (0 : ℝ) 1) : ℝ) = 0 := by simp
      have e1 : ((projIcc (0 : ℝ) 1 zero_le_one 1 : Icc (0 : ℝ) 1) : ℝ) = 1 := by simp
      have h4 : Real.sin (4 * π) = 0 := by
        have := Real.sin_nat_mul_pi 4
        simpa using this
      simp only [Set.mem_singleton_iff, basePt, e0, e1, mul_zero, Real.sin_zero,
        mul_one, Real.sin_pi, add_zero, h4, Circle.exp_zero, Circle.exp_two_pi, and_self]
      exact Prod.ext (MarkedSquare.eq_bot_iff_val.2 (by simp)) rfl
    · intro t ht
      rcases ht with h | ht
      · exact absurd h (by decide)
      intro hm
      have hm' : _ = basePt := Set.mem_singleton_iff.1 hm
      have hT : ((projIcc (0 : ℝ) 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ) = t :=
        congrArg Subtype.val (projIcc_of_mem _ (Ioo_subset_Icc_self ht))
      rw [hT] at hm'
      have hπ := Real.pi_pos
      have hsin : 0 < Real.sin (π * t) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ ht.1) (by nlinarith [ht.2])
      have h1 := congrArg (fun p : Annulus => (p.1 : ℝ)) hm'
      simp only [basePt, Set.Icc.coe_bot] at h1
      rw [congrArg Subtype.val (projIcc_of_mem _ (mul_sin_mem_Icc hc (Ioo_subset_Icc_self ht)))]
        at h1
      have hc0 : c = 0 := by
        rcases mul_eq_zero.1 h1 with h | h
        · exact h
        · exact absurd h hsin.ne'
      have h2 := congrArg Prod.snd hm'
      simp only [basePt, hcB hc0, zero_mul, add_zero] at h2
      rw [← Circle.exp_zero] at h2
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
      have e : t = m := by
        have : 2 * π * (t - m) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · linarith
      have hm0 : (0 : ℝ) < m := by rw [← e]; exact ht.1
      have hm1 : (m : ℝ) < 1 := by rw [← e]; exact ht.2
      have hm0' : 0 < m := by exact_mod_cast hm0
      have hm1' : m < 1 := by exact_mod_cast hm1
      omega⟩

section WindArc

variable (c B : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (hB : 0 ≤ B) (hcB : c = 0 → B = 0)

/-- The point of a winding arc at a parameter `t` of `[0, 1]`. -/
theorem windArc_apply {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (windArc c B hc hB hcB).toFun t = (projIcc 0 1 zero_le_one (c * Real.sin (π * t)),
      Circle.exp (2 * π * t + B * Real.sin (4 * π * t))) := by
  simp only [MarkedCurve.toFun, windArc, projIcc_of_mem _ ht]

/-- A winding arc of height `0` lies in the boundary of the annulus. -/
theorem range_windArc_subset_boundary (h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1) (hB0 : (0 : ℝ) ≤ 0)
    (h00 : (0 : ℝ) = 0 → (0 : ℝ) = 0) :
    range (windArc 0 0 h0 hB0 h00).toFun ⊆ ((𝓡∂ 1).prod (𝓡 1)).boundary Annulus := by
  rintro _ ⟨t, rfl⟩
  rw [mem_boundary_annulus]
  left
  simp [MarkedCurve.toFun, windArc]

/-- A winding arc is homotopic to the winding arc of height `0`, which runs once around the
boundary circle: the height and the back and forth motion are scaled down to `0`. -/
theorem windArc_homotopic (h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1) (hB0 : (0 : ℝ) ≤ 0)
    (h00 : (0 : ℝ) = 0 → (0 : ℝ) = 0) :
    (windArc c B hc hB hcB).Homotopic (windArc 0 0 h0 hB0 h00) := by
  have hmem : ∀ s : I, (1 - (s : ℝ)) * c ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨mul_nonneg (sub_nonneg.2 s.2.2) hc.1, by nlinarith [s.2.1, s.2.2, hc.1, hc.2]⟩
  let Hf : I → PointedAnnulusCurve := fun s =>
    windArc ((1 - (s : ℝ)) * c) ((1 - (s : ℝ)) * B) (hmem s)
      (mul_nonneg (sub_nonneg.2 s.2.2) hB) fun h => by
        rcases mul_eq_zero.1 h with h | h
        · rw [h, zero_mul]
        · rw [hcB h, mul_zero]
  refine ⟨Hf, ⟨fun _ => rfl, ?_, fun h s => ?_⟩, ?_, Or.inl ?_⟩
  · rw [show MarkedCurve.domain (Hf 0).loop = Icc 0 1 from if_neg Bool.false_ne_true]
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞
        (fun p : ℝ × ℝ => (1 - p.1) * c * Real.sin (π * p.2)) := by
      exact (((contDiff_const.sub contDiff_fst).mul contDiff_const).mul
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))).contMDiff
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞
        (fun p : ℝ × ℝ => 2 * π * p.2 + (1 - p.1) * B * Real.sin (4 * π * p.2)) := by
      exact ((contDiff_const.mul contDiff_snd).add
        (((contDiff_const.sub contDiff_fst).mul contDiff_const).mul
          (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)))).contMDiff
    refine ((contMDiffOn_projIcc.comp h1.contMDiffOn fun p hp => ?_).prodMk
      (contMDiff_circleExp.comp h2).contMDiffOn).congr fun p hp => ?_
    · exact mul_sin_mem_Icc (hmem ⟨p.1, hp.1⟩) hp.2
    · simp only [Hf, MarkedCurve.toFun, windArc, Function.comp_apply, projIcc_of_mem _ hp.1,
        projIcc_of_mem _ hp.2]
  · have h4 : Real.sin (4 * π) = 0 := by exact_mod_cast Real.sin_nat_mul_pi 4
    constructor <;> simp [Hf, MarkedCurve.toFun, windArc, h4]
  · simp only [Hf, Set.Icc.coe_zero, sub_zero, one_mul]
  · simp only [Hf, Set.Icc.coe_one, sub_self, zero_mul]

/-- A winding arc with `B = 3 π / 4` passes through the same point at the parameters `1/8` and
`7/8`. -/
theorem windArc_double (hB' : (0 : ℝ) ≤ 3 * π / 4) (hcB' : c = 0 → 3 * π / 4 = 0) :
    (windArc c (3 * π / 4) hc hB' hcB').toFun (1 / 8) =
      (windArc c (3 * π / 4) hc hB' hcB').toFun (7 / 8) := by
  rw [windArc_apply _ _ _ _ _ (show (1 / 8 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num),
    windArc_apply _ _ _ _ _ (show (7 / 8 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)]
  have e1 : Real.sin (π * (7 / 8)) = Real.sin (π * (1 / 8)) := by
    rw [show π * (7 / 8) = π - π * (1 / 8) by ring, Real.sin_pi_sub]
  have e2 : Real.sin (4 * π * (1 / 8)) = 1 := by
    rw [show 4 * π * (1 / 8) = π / 2 by ring, Real.sin_pi_div_two]
  have e3 : Real.sin (4 * π * (7 / 8)) = -1 := by
    rw [show 4 * π * (7 / 8) = -(π / 2) + 2 * π + 2 * π by ring, Real.sin_add_two_pi,
      Real.sin_add_two_pi, Real.sin_neg, Real.sin_pi_div_two]
  rw [e1, e2, e3]
  refine Prod.ext rfl (Circle.exp_eq_exp.2 ⟨0, ?_⟩)
  push_cast
  ring

end WindArc

/-- The boundary circle at height `0` as an arc of the annulus with one marked point: from the
marked point once around the circle back to the marked point. -/
def circleArc : PointedAnnulusCurve :=
  windArc 0 0 (left_mem_Icc.2 zero_le_one) le_rfl fun _ => rfl

/-- Three quarters of `π` is not negative. -/
theorem three_pi_div_four_nonneg : (0 : ℝ) ≤ 3 * π / 4 := by positivity

/-- One half lies in the unit interval. -/
theorem half_mem_Icc : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

/-- An arc of the annulus with one marked point that goes once around the annulus, moves back
on the way and crosses itself. -/
def curlArc : PointedAnnulusCurve :=
  windArc (1 / 2) (3 * π / 4) half_mem_Icc three_pi_div_four_nonneg
    fun h => absurd h (by norm_num)

/-- The boundary circle, as an arc, lies in the boundary of the annulus. -/
theorem range_circleArc_subset_boundary :
    range circleArc.toFun ⊆ ((𝓡∂ 1).prod (𝓡 1)).boundary Annulus :=
  range_windArc_subset_boundary _ _ _

/-- The arc that crosses itself is homotopic to the boundary circle. -/
theorem curlArc_homotopic_circleArc : curlArc.Homotopic circleArc :=
  windArc_homotopic _ _ _ _ _ _ _ _

end MarkedAnnulus

end
