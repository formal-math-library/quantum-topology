/-
The clockwise order of two ends at a boundary point, in the coordinates of a half-disc.
-/
import Canon.Lemmas.Skein.EdgeClass.Germ
import Canon.Lemmas.Skein.EndOrder
import Canon.Lemmas.Skein.MullerShift.HalfDiscChart
import Canon.Skein.Muller.CrossingPairing

/-!
# The clockwise order of two ends in the coordinates of a half-disc

At a boundary point of an oriented surface two ends of curves are compared in the chart at the
point (`Skein.MullerSkein.crossingPairing.IsClockwiseEnd`).  In the coordinates of an oriented
half-disc around the point the comparison is that of the angles: an immersed curve which starts at
the point has an angle, a continuous function of the distance from the point, and one end is
clockwise of another when its angle is smaller at all small distances.

## Main results

* `RefinedNotions.HasAngle`: the angle of an end;
* `RefinedNotions.exists_hasAngle`: an immersed curve has an angle;
* `RefinedNotions.isClockwiseEnd_iff_eventually_lt`: the clockwise order is the order of the angles.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

open Skein Skein.MullerSkein Skein.MullerSkein.IsQuantumBracelet

/-- An isomorphism which carries one orientation to the other carries the positively oriented pairs
to the positively oriented pairs. -/
theorem isPositivePair_map_iff {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] {n n' : ℕ} (h : n = n') (A : V ≃ₗ[ℝ] V') {w : _root_.Orientation ℝ V (Fin n)}
    {w' : _root_.Orientation ℝ V' (Fin n')} (hw : _root_.Orientation.reindex ℝ V' (finCongr h)
      (_root_.Orientation.map (Fin n) A w) = w') (a b : V) :
    IsPositivePair w' (A a) (A b) ↔ IsPositivePair w a b := by
  subst h hw
  rw [finCongr_refl, _root_.Orientation.reindex_refl, Equiv.refl_apply]
  constructor
  · rintro ⟨e, β, h, h1, h2⟩
    refine ⟨e, β.map A.symm, ?_, by simp [h1], by simp [h2]⟩
    rw [Basis.orientation_map, h, ← _root_.Orientation.map_symm, Equiv.symm_apply_apply]
  · rintro ⟨e, β, h, h1, h2⟩
    exact ⟨e, β.map A, by rw [Basis.orientation_map, h], by simp [h1], by simp [h2]⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {ψ : EuclideanHalfSpace 2 → S}
  {p : S} {δ ε : ℝ}

/-- In the coordinates of the half-disc, two vectors are a positively oriented basis of the surface
exactly when their determinant is positive. -/
theorem isPositivePair_half_disc_iff (hψ : IsOrientedHalfDisc o ψ) (h0 : ψ 0 = p)
    (hchart : ∀ x : EuclideanHalfSpace 2, (∀ k, |x.val k| < 2) →
      extChartAt (𝓡∂ 2) p (ψ x) - extChartAt (𝓡∂ 2) p p = δ • !₂[x.val 0, ε * x.val 1])
    (a b : EuclideanSpace ℝ (Fin 2)) :
    IsPositivePair (o.toFun p) (δ • !₂[a 0, ε * a 1]) (δ • !₂[b 0, ε * b 1]) ↔
      0 < a 0 * b 1 - a 1 * b 0 := by
  subst h0
  obtain ⟨A, hA, hAo⟩ := hψ.2.1 0
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => δ • !₂[v 0, ε * v 1]
        map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }
  have hLv : ∀ v, L v = δ • !₂[v 0, ε * v 1] := fun v => rfl
  have hev : ∀ x : EuclideanHalfSpace 2, (∀ k, |x.val k| < 2) →
      writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) (0 : EuclideanHalfSpace 2) ψ x.val =
        L x.val + extChartAt (𝓡∂ 2) (ψ 0) (ψ 0) := fun x hx => by
    rw [hLv, ← hchart x hx, sub_add_cancel]
    exact congrArg (fun y => extChartAt (𝓡∂ 2) (ψ 0) (ψ y))
      ((extChartAt (𝓡∂ 2) (0 : EuclideanHalfSpace 2)).left_inv (by simp [chartAt_self_eq]))
  have hd : HasFDerivWithinAt (writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) (0 : EuclideanHalfSpace 2) ψ) L
      (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) (0 : EuclideanHalfSpace 2) 0) := by
    refine (L.hasFDerivWithinAt.add_const _).congr_of_eventuallyEq ?_
      (hev 0 fun k => by show |(0 : ℝ)| < 2; norm_num)
    have h1 : {v : EuclideanSpace ℝ (Fin 2) | ∀ k, |v k| < 2} ∈ 𝓝 0 := by
      refine IsOpen.mem_nhds ?_ fun k => by simp
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin]
    rintro _ hx ⟨x, rfl⟩
    exact hev x hx
  have hAv : ∀ v : EuclideanSpace ℝ (Fin 2), A v = L v := by
    intro v
    rw [hA v]
    have h1 : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) ψ (0 : EuclideanHalfSpace 2) L :=
      ⟨(hψ.1 0).continuousAt, hd⟩
    rw [h1.mfderiv]
    rfl
  have h := (isPositivePair_map_iff A.finrank_eq A hAo a b).trans
    (EndOrder.exists_basis_halfPlaneOrientation_iff 0 a b)
  rwa [hAv, hAv] at h

/-- The determinant of two vectors of the same norm in the coordinates of `HalfPolar`. -/
theorem det_eq_of_norm_eq {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ HalfPolar.domain)
    (hb : b ∈ HalfPolar.domain) (hab : ‖a‖ = ‖b‖) :
    a 0 * b 1 - a 1 * b 0 = 2 * ‖a‖ ^ 2 / ((1 + HalfPolar.slope a ^ 2) *
      (1 + HalfPolar.slope b ^ 2)) * ((1 + HalfPolar.slope a * HalfPolar.slope b) *
        (HalfPolar.slope b - HalfPolar.slope a)) := by
  have e1 := HalfPolar.point_norm_slope ha
  have e2 := HalfPolar.point_norm_slope hb
  rw [← hab] at e2
  generalize HalfPolar.slope a = m at *
  generalize HalfPolar.slope b = m' at *
  generalize ‖a‖ = r at *
  subst e1 e2
  simp [HalfPolar.point]
  field_simp
  ring

/-- **Clockwise is the order of the angles.**  For two vectors of the same length in the half-plane
of the half-disc, the comparison of two ends at a boundary point says that the angle of the first
is smaller. -/
theorem clockwise_pair_iff (hψ : IsOrientedHalfDisc o ψ) (h0 : ψ 0 = p) (hδ : 0 < δ) (hε : |ε| = 1)
    (hchart : ∀ x : EuclideanHalfSpace 2, (∀ k, |x.val k| < 2) →
      extChartAt (𝓡∂ 2) p (ψ x) - extChartAt (𝓡∂ 2) p p = δ • !₂[x.val 0, ε * x.val 1])
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : 0 ≤ a 0) (hb : 0 ≤ b 0) (ha0 : a ≠ 0)
    (hab : ‖a‖ = ‖b‖) :
    (IsPositivePair (o.toFun p) (δ • !₂[a 0, ε * a 1]) (δ • !₂[b 0, ε * b 1]) ∨
      ((δ • !₂[b 0, ε * b 1] : EuclideanSpace ℝ (Fin 2)) = -(δ • !₂[a 0, ε * a 1]) ∧
        (∃ z ∈ range (𝓡∂ 2), IsPositivePair (o.toFun p) (δ • !₂[a 0, ε * a 1])
          (z - extChartAt (𝓡∂ 2) p p)) ∧
        ∀ z ∈ range (𝓡∂ 2), ¬ IsPositivePair (o.toFun p) (δ • !₂[b 0, ε * b 1])
          (z - extChartAt (𝓡∂ 2) p p))) ↔
      HalfPolar.slope a < HalfPolar.slope b := by
  have hε2 : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  set q := extChartAt (𝓡∂ 2) p p with hqdef
  have hq : q 0 = 0 := by
    have h1 : q ∈ frontier (range (𝓡∂ 2)) :=
      show p ∈ (𝓡∂ 2).boundary S from h0 ▸ (hψ.2.2.2 0).2 rfl
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h1
    exact h1.symm
  have hpos (c z : EuclideanSpace ℝ (Fin 2)) :
      IsPositivePair (o.toFun p) (δ • !₂[c 0, ε * c 1]) (z - q) ↔
        0 < c 0 * (ε * δ⁻¹ * (z 1 - q 1)) - c 1 * (δ⁻¹ * z 0) := by
    rw [← show δ • !₂[δ⁻¹ * z 0, ε * (ε * δ⁻¹ * (z 1 - q 1))] = z - q by
      ext i
      fin_cases i
      · simp [hq, hδ.ne']
      · simp [← mul_assoc, hε2, hδ.ne']]
    exact isPositivePair_half_disc_iff hψ h0 hchart c
      !₂[δ⁻¹ * z 0, ε * δ⁻¹ * (z 1 - q 1)]
  rw [isPositivePair_half_disc_iff hψ h0 hchart]
  simp only [hpos]
  have had := HalfPolar.mem_domain ha ha0
  have hbd : b ∈ HalfPolar.domain :=
    HalfPolar.mem_domain hb fun h => ha0 (norm_eq_zero.1 (by rw [hab, h, norm_zero]))
  have hr : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hm := abs_le.1 (HalfPolar.abs_slope_le ha)
  have hm' := abs_le.1 (HalfPolar.abs_slope_le hb)
  have hdet := det_eq_of_norm_eq had hbd hab
  constructor
  · rintro (h | ⟨h1, ⟨z, ⟨z, rfl⟩, h2⟩, -⟩)
    · by_contra hle
      rw [hdet] at h
      refine h.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos ?_ (by linarith)))
      nlinarith
    · have hb0 : δ * b 0 = -(δ * a 0) := by simpa using congrArg (fun v => v 0) h1
      have hb1 : δ * (ε * b 1) = -(δ * (ε * a 1)) := by simpa using congrArg (fun v => v 1) h1
      have ha0' : a 0 = 0 := by nlinarith
      have hb1' : b 1 = -a 1 := by
        have h3 : b 1 + a 1 = δ⁻¹ * ε * (δ * (ε * b 1) + δ * (ε * a 1)) := by
          field_simp
          linear_combination (-(b 1 + a 1)) * hε2
        rw [hb1, neg_add_cancel, mul_zero] at h3
        linarith
      have hz0 : 0 ≤ (𝓡∂ 2) z 0 := z.2
      have ha1 : a 1 < 0 := by
        by_contra h4
        rw [ha0', zero_mul, zero_sub, neg_pos] at h2
        exact h2.not_ge (mul_nonneg (not_lt.1 h4) (mul_nonneg (inv_pos.2 hδ).le hz0))
      exact (div_neg_of_neg_of_pos ha1 had).trans (div_pos (by linarith) hbd)
  · intro h
    by_cases hmm : 0 < 1 + HalfPolar.slope a * HalfPolar.slope b
    · left
      rw [hdet]
      have := sub_pos.2 h
      positivity
    · have h1 : HalfPolar.slope a < 0 := by
        by_contra h1
        exact hmm (by nlinarith)
      have h2 : HalfPolar.slope b = 1 := by nlinarith
      have h3 : HalfPolar.slope a = -1 := by
        rw [h2] at hmm
        linarith
      have ea := HalfPolar.point_norm_slope had
      have eb := HalfPolar.point_norm_slope hbd
      rw [h3] at ea
      rw [h2, ← hab] at eb
      have ea0 : a 0 = 0 := by rw [← ea]; simp [HalfPolar.point]
      have ea1 : a 1 = -‖a‖ := by
        conv_lhs => rw [← ea]
        simp [HalfPolar.point]
        ring
      have eb0 : b 0 = 0 := by rw [← eb]; simp [HalfPolar.point]
      have eb1 : b 1 = ‖a‖ := by
        rw [← eb]
        simp [HalfPolar.point]
        ring
      refine Or.inr ⟨?_, ⟨q + EuclideanSpace.single 0 1, ?_, ?_⟩, ?_⟩
      · rw [ea0, ea1, eb0, eb1]
        ext i
        fin_cases i <;> simp
      · rw [range_modelWithCornersEuclideanHalfSpace]
        simp [hq]
      · rw [ea0, ea1]
        simp [hq]
        positivity
      · rintro _ ⟨z, rfl⟩
        have hz0 : 0 ≤ (𝓡∂ 2) z 0 := z.2
        rw [eb0, eb1, zero_mul, zero_sub, neg_pos, not_lt]
        positivity

/-- The *angle* of the end `α` at the centre of the half-disc with the coordinates `z`: on `[0, w]`
the curve stays in the half-disc and its distance from the centre increases, and the tangent of half
its angle is the continuous function `G` of this distance. -/
structure HasAngle (ψ : EuclideanHalfSpace 2 → S) (z : S → EuclideanSpace ℝ (Fin 2)) (α : ℝ → S)
    (G : ℝ → ℝ) (w : ℝ) : Prop where
  pos : 0 < w
  mem : ∀ s ∈ Icc 0 w, α s ∈ ψ '' {x | ∀ k, |x.val k| < 2}
  zero : z (α 0) = 0
  mono : StrictMonoOn (fun s => ‖z (α s)‖) (Icc 0 w)
  continuousOn : ContinuousOn G (Ioc 0 ‖z (α w)‖)
  slope_eq : ∀ s ∈ Ioc 0 w, HalfPolar.slope (z (α s)) = G ‖z (α s)‖
  surj : ∀ r ∈ Ioc 0 ‖z (α w)‖, ∃ s ∈ Ioc 0 w, ‖z (α s)‖ = r

/-- An immersed curve which starts at the centre of the half-disc has an angle. -/
theorem exists_hasAngle {z : S → EuclideanSpace ℝ (Fin 2)} (hψ : IsOrientedHalfDisc o ψ)
    (h0 : ψ 0 = p) (hW : IsOpen (ψ '' {x | ∀ k, |x.val k| < 2}))
    (hz : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ z (ψ '' {x | ∀ k, |x.val k| < 2}))
    (hzψ : ∀ x : EuclideanHalfSpace 2, (∀ k, |x.val k| < 2) → z (ψ x) = x.val)
    (hzW : ∀ y ∈ ψ '' {x | ∀ k, |x.val k| < 2}, 0 ≤ z y 0 ∧
      ψ (HalfPlaneBand.pt (z y 0) (z y 1)) = y ∧ (y ∈ (𝓡∂ 2).boundary S ↔ z y 0 = 0))
    {γ : ℝ → S} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1)) (hγ0 : γ 0 = p)
    (hγ' : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) 0 ≠ 0) :
    ∃ G w, HasAngle ψ z γ G w := by
  obtain ⟨w₀, hw₀, -, hmem, hc, hc0, hv⟩ :=
    EdgeClass.exists_contDiffOn_coord hψ h0 hW hz hzψ hzW hγ hγ0 hγ'
  obtain ⟨w, q, G, hw, hww, -, -, -, -, hmono, hG, hslope, hsurj⟩ :=
    HalfPolar.exists_window hw₀ hc hc0 (fun t ht => (hzW _ (hmem t ht)).1) hv
  exact ⟨G, w, hw, fun s hs => hmem s ⟨hs.1, hs.2.trans hww⟩, hc0, hmono, hG, hslope, hsurj⟩

section HasAngle

variable {z : S → EuclideanSpace ℝ (Fin 2)} {α β : ℝ → S} {G G' : ℝ → ℝ} {w w' : ℝ}

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- The distance from the centre is positive after the start. -/
theorem HasAngle.norm_pos (h : HasAngle ψ z α G w) {s : ℝ} (hs : s ∈ Ioc 0 w) : 0 < ‖z (α s)‖ := by
  have h1 := h.mono (left_mem_Icc.2 h.pos.le) (Ioc_subset_Icc_self hs) hs.1
  simpa only [h.zero, norm_zero] using h1

/-- Every small distance from the centre is attained at a small parameter. -/
theorem HasAngle.eventually_exists (h : HasAngle ψ z α G w) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ s ∈ Ioo 0 η, s ∈ Ioc 0 w ∧ ‖z (α s)‖ = r := by
  have h1 : min (η / 2) w ∈ Ioc 0 w := ⟨lt_min (by linarith) h.pos, min_le_right _ _⟩
  filter_upwards [Ioo_mem_nhdsGT (h.norm_pos h1)] with r hr
  obtain ⟨s, hs, e⟩ := h.surj r ⟨hr.1, hr.2.le.trans
    (h.mono.monotoneOn (Ioc_subset_Icc_self h1) (right_mem_Icc.2 h.pos.le) h1.2)⟩
  refine ⟨s, ⟨hs.1, ?_⟩, hs, e⟩
  by_contra hle
  have h2 : min (η / 2) w ≤ s := (min_le_left _ _).trans (by linarith)
  exact hr.2.not_ge (e ▸ h.mono.monotoneOn (Ioc_subset_Icc_self h1) (Ioc_subset_Icc_self hs) h2)

/-- At small parameters the distance from the centre is small. -/
theorem HasAngle.eventually_lt (h : HasAngle ψ z α G w) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioc 0 w ∧ ‖z (α s)‖ < ρ := by
  have hw := h.norm_pos (right_mem_Ioc.2 h.pos)
  obtain ⟨s₁, hs₁, e⟩ := h.surj (min ρ ‖z (α w)‖) ⟨lt_min hρ hw, min_le_right _ _⟩
  filter_upwards [Ioo_mem_nhdsGT hs₁.1] with s hs
  refine ⟨⟨hs.1, hs.2.le.trans hs₁.2⟩, lt_of_lt_of_le ?_ (min_le_left ρ ‖z (α w)‖)⟩
  rw [← e]
  exact h.mono ⟨hs.1.le, hs.2.le.trans hs₁.2⟩ (Ioc_subset_Icc_self hs₁) hs.2

end HasAngle

/-- **The clockwise order of two ends** at the centre of the half-disc is the order of their
angles. -/
theorem isClockwiseEnd_iff_eventually_lt (hψ : IsOrientedHalfDisc o ψ) (h0 : ψ 0 = p) (hδ : 0 < δ)
    (hε : |ε| = 1) (hchart : ∀ x : EuclideanHalfSpace 2, (∀ k, |x.val k| < 2) →
      extChartAt (𝓡∂ 2) p (ψ x) - extChartAt (𝓡∂ 2) p p = δ • !₂[x.val 0, ε * x.val 1])
    {z : S → EuclideanSpace ℝ (Fin 2)}
    (hzψ : ∀ x : EuclideanHalfSpace 2, (∀ k, |x.val k| < 2) → z (ψ x) = x.val)
    {α β : ℝ → S} {G G' : ℝ → ℝ} {w w' : ℝ} (hα : HasAngle ψ z α G w)
    (hβ : HasAngle ψ z β G' w') :
    crossingPairing.IsClockwiseEnd o p α β ↔ ∀ᶠ r in 𝓝[>] (0 : ℝ), G r < G' r := by
  have hc : ∀ y ∈ ψ '' {x | ∀ k, |x.val k| < 2}, 0 ≤ z y 0 ∧
      extChartAt (𝓡∂ 2) p y - extChartAt (𝓡∂ 2) p p = δ • !₂[z y 0, ε * z y 1] := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hchart x hx, hzψ x hx]
    exact ⟨x.2, rfl⟩
  have hn (a : EuclideanSpace ℝ (Fin 2)) :
      ‖(δ • !₂[a 0, ε * a 1] : EuclideanSpace ℝ (Fin 2))‖ = δ * ‖a‖ := by
    rw [norm_smul, Real.norm_of_nonneg hδ.le, ← sq_eq_sq₀ (by positivity) (by positivity),
      mul_pow, mul_pow, HalfPolar.norm_sq, HalfPolar.norm_sq]
    simp [mul_pow, ← sq_abs ε, hε]
  have key {s s' : ℝ} (hs : s ∈ Ioc 0 w) (hs' : s' ∈ Ioc 0 w') (e : ‖z (α s)‖ = ‖z (β s')‖) :=
    clockwise_pair_iff hψ h0 hδ hε hchart (hc _ (hα.mem s (Ioc_subset_Icc_self hs))).1
      (hc _ (hβ.mem s' (Ioc_subset_Icc_self hs'))).1 (norm_pos_iff.1 (hα.norm_pos hs)) e
  have e1 {s : ℝ} (hs : s ∈ Ioc 0 w) := (hc _ (hα.mem s (Ioc_subset_Icc_self hs))).2
  have e2 {s : ℝ} (hs : s ∈ Ioc 0 w') := (hc _ (hβ.mem s (Ioc_subset_Icc_self hs))).2
  constructor
  · rintro ⟨η, hη, h⟩
    filter_upwards [hα.eventually_exists hη, hβ.eventually_exists hη]
    rintro r ⟨s, hs, hsw, rfl⟩ ⟨s', hs', hsw', e⟩
    have h1 := h s hs s' hs' (by rw [e1 hsw, e2 hsw', hn, hn, e])
    rw [e1 hsw, e2 hsw', key hsw hsw' e.symm, hα.slope_eq s hsw, hβ.slope_eq s' hsw', e] at h1
    exact h1
  · intro h
    obtain ⟨ρ, hρ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
    obtain ⟨η, hη, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      ((hα.eventually_lt hρ).and (hβ.eventually_lt hρ))
    refine ⟨η, hη, fun s hs s' hs' e => ?_⟩
    obtain ⟨⟨hsw, hsρ⟩, -⟩ := h1 hs
    obtain ⟨-, hsw', -⟩ := h1 hs'
    rw [e1 hsw, e2 hsw', hn, hn, mul_right_inj' hδ.ne'] at e
    rw [e1 hsw, e2 hsw', key hsw hsw' e, hα.slope_eq s hsw, hβ.slope_eq s' hsw', ← e]
    exact h ⟨hα.norm_pos hsw, hsρ⟩

end RefinedNotions
