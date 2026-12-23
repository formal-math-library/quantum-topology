/-
The straight rectangle is regular in the plane and in no higher dimension.
-/
import Canon.Lemmas.Published5.RegularRectangle.Independence
import Canon.Lemmas.Published5.StraightRectangle.Frame
import Canon.Lemmas.Published5.StraightRectangle.Section

/-!
# Regularity of the straight rectangle

In the plane no direction is missed by the linearised operator together with the change of height.
In `ℂ^d` the changes of the heights of the single entries give `d` directions off the range of the
operator, of which the change of the common height is one.

## Main results

* `Published5.StraightRectangle.exists_isRegularRectangle_iff`: the straight rectangle in `ℂ^d` is
  regular exactly when `d ≤ 1`.
-/

open scoped ContDiff Real Topology ComplexConjugate Manifold
open Set Complex Filter FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence FarFloer.Signs
open Published5.TurnedTriangle

noncomputable section

namespace Published5.StraightRectangle

variable {h : ℝ} {d : ℕ} {m : ℝ × ℝ → ℂ} {χ : ℝ → ℝ}

/-- The derivative of the map in the time. -/
theorem fderivWithin_map {r : StripRep d (Fin d → ℂ)}
    (hr : ∀ p ∈ strip \ {(0, 0), (0, h)}, r.map p = fun _ => m p)
    (hm : ∀ p ∈ strip \ {(0, 0), (0, h)},
      HasFDerivWithinAt m (dz (-I * (slowness h (pt p))⁻¹)) strip p) {p : ℝ × ℝ}
    (hp : p ∈ strip \ {(0, 0), (0, h)}) :
    fderivWithin ℝ (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p')) strip p (0, 1) =
      fun _ => (slowness h (pt p))⁻¹ := by
  have h2 : (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p')) =ᶠ[𝓝[strip] p]
      fun p' _ => m p' := by
    filter_upwards [marked_mem_nhdsWithin hp] with p' hp'
    simpa [chartAt_self_eq] using hr p' hp'
  rw [h2.fderivWithin_eq (by simpa [chartAt_self_eq] using hr p hp),
    (hasFDerivWithinAt_pi.2 fun _ : Fin d => hm p hp).fderivWithin (uniqueDiffOn_strip p hp.1)]
  funext j
  show -I * (slowness h (pt p))⁻¹ * pt (0, 1) = _
  rw [pt_eq (0, 1), ofReal_zero, ofReal_one]
  linear_combination (-(slowness h (pt p))⁻¹) * I_sq

/-- The derivative in the height is the change of all heights with the speed minus one. -/
theorem heightDerivative_eq {r : StripRep d (Fin d → ℂ)}
    (hr : ∀ p ∈ strip \ {(0, 0), (0, h)}, r.map p = fun _ => m p)
    (hm : ∀ p ∈ strip \ {(0, 0), (0, h)},
      HasFDerivWithinAt m (dz (-I * (slowness h (pt p))⁻¹)) strip p) :
    heightDerivative r (fun _ => flat d) h χ = heightTarget r h χ fun _ => -1 := by
  funext p
  by_cases hp : p ∈ strip \ {((0 : ℝ), (0 : ℝ)), (0, h)}
  · rw [heightDerivative, if_pos (show p ∈ rectangleStrip h from hp), heightTarget,
      indicator_of_mem hp]
    have h3 : deriv (F := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (fun τ => (1 + τ * deriv χ p.2)⁻¹ •
        FloerAnalysis.Gauge.mulI d) 0 = (-deriv χ p.2) • FloerAnalysis.Gauge.mulI d := by
      have h4 := ((((hasDerivAt_id (0 : ℝ)).mul_const (deriv χ p.2)).const_add 1).inv
        (by simp)).smul_const (FloerAnalysis.Gauge.mulI d)
      refine h4.deriv.trans (congrArg (· • FloerAnalysis.Gauge.mulI d) ?_)
      simp
    congr 2
    erw [fderivWithin_map hr hm hp, h3]
    funext j
    show (-deriv χ p.2) • (I * (slowness h (pt p))⁻¹) = ((-1 : ℝ) : ℂ) * I * _ * _
    rw [real_smul]
    push_cast
    ring
  · rw [heightDerivative, if_neg (show p ∉ rectangleStrip h from hp), heightTarget,
      indicator_of_notMem hp]

theorem heightTarget_sub_smul (r : StripRep d (Fin d → ℂ)) (c c' : Fin d → ℝ) (a : ℝ) :
    heightTarget r h χ c - a • heightTarget r h χ c' = heightTarget r h χ (c - a • c') := by
  funext p
  by_cases hp : p ∈ strip \ {((0 : ℝ), (0 : ℝ)), (0, h)}
  · simp only [Pi.sub_apply, Pi.smul_apply, heightTarget, indicator_of_mem hp]
    rw [smul_comm a, ← smul_sub, ← map_smul, ← map_sub]
    congr 2
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, real_smul, smul_eq_mul]
    push_cast
    ring
  · simp [heightTarget, indicator_of_notMem hp]

section Frames

variable {A B : ℝ} {x y v w : Fin d → ℂ} {r : StripRep d (Fin d → ℂ)}
  {u : C(Metric.closedBall (0 : ℂ) 1, Fin d → ℂ)}

/-- The changes of height are right-hand sides of the rectangle. -/
theorem heightTarget_mem_rectangleTargets (hh : 0 < h) (hχ : IsVertexCutoff h χ)
    (hr : IsRectangleFrame r (flat d) h (level d 0) (column d 0) (level d A) (column d B) x y v w u)
    (c : Fin d → ℝ) : heightTarget r h χ c ∈ rectangleTargets d h := by
  obtain ⟨h1, h2, h3, h4⟩ := heightTarget_mem hh hχ.1 hχ.2.1 hχ.2.2.1 hχ.2.2.2 hr.isFramedOn c
  exact ⟨h1, h2, h3 (-1), h3 1, h4 0 (Or.inl rfl), h4 h (Or.inr rfl)⟩

/-- **The changes of height are no values of the operator** of a rectangle between two horizontal
and two vertical lines. -/
theorem eq_zero_of_rectangleOperator_eq (hh : 0 < h) (hχ : IsVertexCutoff h χ)
    (hr : IsRectangleFrame r (flat d) h (level d 0) (column d 0) (level d A) (column d B) x y v w u)
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ rectangleSections d h) {c : Fin d → ℝ}
    (e : rectangleOperator r (flat d) h ξ = heightTarget r h χ c) : c = 0 := by
  refine eq_zero_of_operator_eq hh hχ.1 hχ.2.1 ?_
    hr.isFramedOn hr.image_realVectors (fun σ => ?_) (fun k hk => ?_) hξ.1.1 hξ.1.2.1 (fun σ => ?_)
    (fun k hk => ?_) hξ.2 (fun p hp => (congrArg (r.frame p) (congrFun e p).symm).trans
      (hr.2.2.2.2.2.2 ξ hξ p hp))
  · rw [hχ.2.2.1.eq_of_nhds, hχ.2.2.2.eq_of_nhds]
    exact zero_ne_one
  · rcases Int.units_eq_one_or σ with rfl | rfl
    exacts [⟨w, hr.hasEnd.2.2.2⟩, ⟨x, hr.hasEnd.1⟩]
  · rcases hk with rfl | rfl
    exacts [⟨_, y, hr.hasEnd.2.1, fun _ => rfl⟩, ⟨_, v, hr.hasEnd.2.2.1, fun _ => rfl⟩]
  · rcases Int.units_eq_one_or σ with rfl | rfl
    exacts [hξ.1.2.2.2.1, hξ.1.2.2.1]
  · rcases hk with rfl | rfl
    exacts [hξ.1.2.2.2.2.1, hξ.1.2.2.2.2.2]

/-- **No straight rectangle of higher dimension is regular.** -/
theorem le_one_of_isRegularRectangle (hh : 0 < h)
    {φ : RectangleClass (level d 0) (column d 0) (level d A) (column d B) x y v w}
    (hu : ∀ p ∈ strip \ {(0, 0), (0, h)}, diskExtension u (stripPoint p) = fun _ => m p)
    (hm : ∀ p ∈ strip \ {(0, 0), (0, h)},
      HasFDerivWithinAt m (dz (-I * (slowness h (pt p))⁻¹)) strip p)
    (hreg : IsRegularRectangle (fun _ => flat d) φ h u) : d ≤ 1 := by
  by_contra hd
  obtain ⟨-, r, χ, hr, hχ, honto⟩ := hreg
  set c : Fin d → ℝ := Pi.single ⟨0, by omega⟩ 1 with hc
  obtain ⟨a, ξ, hξ, e⟩ := honto _ (heightTarget_mem_rectangleTargets hh hχ hr c)
  rw [heightDerivative_eq (fun p hp => (hr.map_eq p hp).trans (hu p hp)) hm] at e
  have key := eq_zero_of_rectangleOperator_eq hh hχ hr hξ
    ((eq_sub_of_add_eq e).trans (heightTarget_sub_smul r c _ a))
  have k0 := congrFun key ⟨0, by omega⟩
  have k1 := congrFun key ⟨1, by omega⟩
  simp [hc] at k0 k1
  linarith

end Frames

/-- The right-hand sides of the rectangle as functions with limits. -/
theorem endLimits_of_mem_rectangleTargets (hh : 0 < h) {f : ℝ × ℝ → Fin d → ℂ}
    (hf : f ∈ rectangleTargets d h) : (∀ σ, EndLimit f (fun _ => 0) σ) ∧
      ∀ k, k = 0 ∨ k = h → EndLimit (fun q => f (cornerPoint q + (0, k))) (fun _ => 0) (-1) := by
  obtain ⟨-, hs, h1, h2, h3, h4⟩ := hf
  refine ⟨fun σ => ?_, fun k hk => ?_⟩
  · refine endLimit_of_convergesAtEnd (R := |h|) (hs.mono (endRegion_subset_rectangleStrip σ))
      contDiffOn_const ?_
    rcases Int.units_eq_one_or σ with rfl | rfl
    exacts [h2, h1]
  · obtain ⟨T, -, hT⟩ := exists_corner_mem hh hk
    have hmem : ∀ q ∈ endRegion (-1) T, q.2 < 0 ∧
        cornerPoint q + (0, k) ∈ strip \ {((0 : ℝ), (0 : ℝ)), (0, h)} := fun q hq =>
      hT q hq.1 (by simpa using (show T < (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 from hq.2).le)
    refine endLimit_of_convergesAtEnd (R := T) (hs.comp ((contDiffOn_cornerPoint.mono
      fun q hq => (hmem q hq).1).add contDiffOn_const) fun q hq => (hmem q hq).2)
        contDiffOn_const ?_
    rcases hk with rfl | rfl
    exacts [h3, h4]

/-- Functions with limits as unknowns of the rectangle. -/
theorem indicator_mem_rectangleSections (hh : 0 < h) {ζ : ℝ × ℝ → ℂ}
    (hζ : ContDiffOn ℝ ∞ ζ (strip \ {(0, 0), (0, h)}))
    (hζr : ∀ t, (ζ (0, t)).im = 0 ∧ (ζ (1, t)).im = 0) (hζl : ∀ σ, EndLimit ζ (fun _ => 0) σ)
    (hζc : ∀ k, k = 0 ∨ k = h → EndLimit (fun q => ζ (cornerPoint q + (0, k))) (fun _ => 0) (-1)) :
    (strip \ {((0 : ℝ), (0 : ℝ)), (0, h)}).indicator (fun p _ => ζ p) ∈ rectangleSections d h := by
  have hΦ : ContDiff ℝ ∞ fun (z : ℂ) (_ : Fin d) => z := contDiff_pi.2 fun _ => contDiff_id
  have he : ∀ σ : ℤˣ, ConvergesAtEnd
      ((strip \ {((0 : ℝ), (0 : ℝ)), (0, h)}).indicator fun p (_ : Fin d) => ζ p) (fun _ => 0) σ :=
    fun σ => (((hζl σ).comp_contDiff hΦ).congr (T₀ := |h| + 1) fun p hp ht => indicator_of_mem
      (endRegion_subset_rectangleStrip σ ⟨hp, show |h| < _ by linarith⟩) _).convergesAtEnd
  have hc : ∀ k, k = 0 ∨ k = h → ConvergesAtEnd (fun q =>
      (strip \ {((0 : ℝ), (0 : ℝ)), (0, h)}).indicator (fun p (_ : Fin d) => ζ p)
        (cornerPoint q + (0, k))) (fun _ => 0) (-1) := fun k hk => by
    obtain ⟨T, -, hT⟩ := exists_corner_mem hh hk
    exact (((hζc k hk).comp_contDiff hΦ).congr (T₀ := T) fun q hq ht => indicator_of_mem
      (hT q hq (by simpa using ht)).2 _).convergesAtEnd
  have hr : ∀ p : ℝ × ℝ, (ζ p).im = 0 →
      (strip \ {((0 : ℝ), (0 : ℝ)), (0, h)}).indicator (fun p _ => ζ p) p ∈ realVectors d :=
    fun p hp j => by
      by_cases hpS : p ∈ strip \ {((0 : ℝ), (0 : ℝ)), (0, h)}
      · rwa [indicator_of_mem hpS]
      · rw [indicator_of_notMem hpS]
        rfl
  exact ⟨⟨fun p hp => indicator_of_notMem hp _,
    (hΦ.comp_contDiffOn hζ).congr fun p hp => indicator_of_mem hp _, he (-1), he 1,
    hc 0 (Or.inl rfl), hc h (Or.inr rfl)⟩, fun t => ⟨hr _ (hζr t).1, hr _ (hζr t).2⟩⟩

/-- The linearised equation, with a change of height, in one entry. -/
theorem rectangleOperator_add_heightTarget {ζ : ℝ × ℝ → ℂ}
    (hζ : ContDiffOn ℝ ∞ ζ (strip \ {(0, 0), (0, h)})) (c : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ strip \ {(0, 0), (0, h)}) (j : Fin d) :
    (rectangleOperator (straightRep d h m) (flat d) h
        ((strip \ {((0 : ℝ), (0 : ℝ)), (0, h)}).indicator fun p _ => ζ p) +
      c • heightTarget (straightRep d h m) h χ fun _ => -1) p j =
      ((triangleWeight (p - (0, h)) * triangleWeight p : ℝ) : ℂ) *
        ((direction h p)⁻¹ * (dbar (fun q => direction h q * ζ q) p -
          c * I * deriv χ p.2 * (slowness h (pt p))⁻¹)) := by
  have h1 : ((strip \ {((0 : ℝ), (0 : ℝ)), (0, h)}).indicator fun p (_ : Fin d) => ζ p)
      =ᶠ[𝓝[strip] p] fun p _ => ζ p := by
    filter_upwards [marked_mem_nhdsWithin hp] with q hq using indicator_of_mem hq _
  have h2 : DifferentiableWithinAt ℝ (fun p (_ : Fin d) => ζ p) strip p :=
    differentiableWithinAt_pi.2 fun _ => differentiableWithinAt_marked hζ hp
  rw [Pi.add_apply, Pi.add_apply, rectangleOperator_straightRep hp
    (h2.congr_of_eventuallyEq h1 (indicator_of_mem hp _)), Pi.smul_apply, heightTarget,
    indicator_of_mem hp]
  have h3 : dbar (fun q => direction h q *
      (strip \ {((0 : ℝ), (0 : ℝ)), (0, h)}).indicator (fun p (_ : Fin d) => ζ p) q j) p =
      dbar (fun q => direction h q * ζ q) p := by
    have h4 : (fun q => direction h q *
        (strip \ {((0 : ℝ), (0 : ℝ)), (0, h)}).indicator (fun p (_ : Fin d) => ζ p) q j)
        =ᶠ[𝓝[strip] p] fun q => direction h q * ζ q := h1.mono fun q hq => by
      show direction h q * _ = direction h q * ζ q
      rw [hq]
    rw [dbar, h4.fderivWithin_eq (by rw [indicator_of_mem hp]), dbar]
  rw [h3]
  show _ + c • ((triangleWeight (p - (0, h)) * triangleWeight p) • ((direction h p)⁻¹ *
    (((-1 : ℝ) : ℂ) * I * deriv χ p.2 * (slowness h (pt p))⁻¹))) = _
  simp only [real_smul]
  push_cast
  ring

/-- **In the plane the straight rectangle is regular.** -/
theorem isRegularRectangle_of_le_one (hh : 0 < h) (hd : d ≤ 1) {A B : ℝ}
    {φ : RectangleClass (level d 0) (column d 0) (level d A) (column d B) (0 : Fin d → ℂ)
      (fun _ => A * I) (fun _ => B + A * I) fun _ => B}
    {u : C(Metric.closedBall (0 : ℂ) 1, Fin d → ℂ)}
    (hmod : (h, u) ∈ rectangleModuli 𝓘(ℝ, Fin d → ℂ) (fun _ => flat d) φ)
    (hu : ∀ p ∈ strip \ {(0, 0), (0, h)}, diskExtension u (stripPoint p) = fun _ => m p)
    (hm : ∀ p ∈ strip \ {(0, 0), (0, h)},
      HasFDerivWithinAt m (dz (-I * (slowness h (pt p))⁻¹)) strip p)
    (he : ∀ t : ℝ, (m (1, t)).im = 0 ∧ (t < 0 → (m (0, t)).re = 0) ∧
      (0 < t → t < h → (m (0, t)).im = A) ∧ (h < t → (m (0, t)).re = B))
    (hx : EndLimit m (fun _ => 0) (-1))
    (hy : EndLimit (fun q => m (cornerPoint q + (0, 0))) (fun _ => A * I) (-1))
    (hv : EndLimit (fun q => m (cornerPoint q + (0, h))) (fun _ => B + A * I) (-1))
    (hw : EndLimit m (fun _ => B) 1) : IsRegularRectangle (fun _ => flat d) φ h u := by
  obtain ⟨χ, hχ, hχc, hχ0, hχ1⟩ := exists_isVertexCutoff hh
  refine ⟨hmod, straightRep d h m, χ, isRectangleFrame_straightRep hh hu hm he hx hy hv hw,
    ⟨hχ, hχc, hχ0, hχ1⟩, fun f hf => ?_⟩
  have : Subsingleton (Fin d) := Fin.subsingleton_iff_le_one.2 hd
  obtain ⟨L, hL⟩ : ∃ L : (Fin d → ℂ) →L[ℝ] ℂ, ∀ v j, L v = v j :=
    ⟨∑ j, ContinuousLinearMap.proj j, fun v j => by
      rw [sum_apply]
      exact Fintype.sum_subsingleton v j⟩
  obtain ⟨hfe, hfc⟩ := endLimits_of_mem_rectangleTargets hh hf
  have hGe : ∀ σ, EndLimit (fun p => L (f p)) (fun _ => 0) σ := fun σ =>
    ((hfe σ).comp_contDiff L.contDiff).congr_limit fun _ _ => L.map_zero.symm
  have hGc : ∀ k, k = 0 ∨ k = h →
      EndLimit (fun q => L (f (cornerPoint q + (0, k)))) (fun _ => 0) (-1) := fun k hk =>
    ((hfc k hk).comp_contDiff L.contDiff).congr_limit fun _ _ => L.map_zero.symm
  obtain ⟨c, ζ, hζ, hζr, hζl, hζc, hζe⟩ := exists_section hh hχ hχc hχ0.eq_of_nhds hχ1.eq_of_nhds
    (L.contDiff.comp_contDiffOn hf.2.1) hGe hGc
  refine ⟨c, _, indicator_mem_rectangleSections hh hζ hζr hζl hζc, funext fun p => ?_⟩
  rw [heightDerivative_eq (fun p _ => rfl) hm]
  by_cases hp : p ∈ strip \ {((0 : ℝ), (0 : ℝ)), (0, h)}
  · funext j
    exact (rectangleOperator_add_heightTarget hζ c hp j).trans ((hζe p hp).trans (hL _ j))
  · rw [Pi.add_apply, rectangleOperator_of_notMem hp, hf.1 p hp, Pi.smul_apply, heightTarget,
      indicator_of_notMem hp, smul_zero, add_zero]

/-- **The straight rectangle is regular in the plane alone.**  For every height there is a conformal
map onto a straight rectangle in the plane; the map to `ℂ^d` with all entries equal to it is a
holomorphic rectangle, and this is regular exactly when `d ≤ 1`. -/
theorem exists_isRegularRectangle_iff (hh : 0 < h) (d : ℕ) : ∃ (A B : ℝ)
    (φ : RectangleClass (level d 0) (column d 0) (level d A) (column d B) (0 : Fin d → ℂ)
      (fun _ => A * I) (fun _ => B + A * I) fun _ => B)
    (u : C(Metric.closedBall (0 : ℂ) 1, Fin d → ℂ)), 0 < A ∧ 0 < B ∧
    (h, u) ∈ rectangleModuli 𝓘(ℝ, Fin d → ℂ) (fun _ => flat d) φ ∧
    (IsRegularRectangle (fun _ => flat d) φ h u ↔ d ≤ 1) := by
  obtain ⟨m, A, B, φ, u, hA, hB, hmod, hu, hm, he, hx, hy, hv, hw⟩ :=
    exists_mem_rectangleModuli hh d
  exact ⟨A, B, φ, u, hA, hB, hmod, le_one_of_isRegularRectangle hh hu hm,
    fun hd => isRegularRectangle_of_le_one hh hd hmod hu hm he hx hy hv hw⟩

end Published5.StraightRectangle

end
