/-
Zeros of a wide curve where functions on the strip are seen.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.RestingAtlas
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCurve

/-!
# Zeros where functions on a strip are seen

Functions on a wide strip are fields along a holomorphic curve. At the points of the curve where
they are seen, that is, where not all these fields are zero, the place on the strip and the fields
are continuous functions of the point.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsWide.mem_interior_and_imQ_mul`: fields and values are
  normal and conormal.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.continuousWithinAt`: **places, fields and values**
  are continuous.
-/

open Complex Filter Manifold SeibergWitten.DiscSurface Set Topology
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

section IsStripLift

variable {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ}
  {foot : ℝ × Y → ℝ × Y} {K : ℝ} {W : Fin g → Set ℂ} {π : ℝ × Y → ℂ}
  {L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
  {A A' C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
  (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C) {x : ℝ × Y} (h0 : σ x.1 x.2 = 0)
  {b : EuclideanSpace ℂ (Fin g)} (hb : ∀ i, b i ≠ 0 → W i ∈ 𝓝 (π x))
include h h0 hb

/-- Fields and values of functions with small supports are continuous along the curve. -/
private theorem IsStripLift.exists_continuousWithinAt_smul {s : Set ℂ} (hs : s ∈ 𝓝 (π x)) :
    ∃ θ : ℂ → ℝ, Continuous θ ∧ θ (π x) = 1 ∧ tsupport θ ⊆ s ∧
      ContinuousWithinAt (fun x => θ (π x) • L x b) {x | σ x.1 x.2 = 0} x ∧
      ContinuousWithinAt (fun x => θ (π x) • L' x b) {x | σ x.1 x.2 = 0} x := by
  obtain ⟨θ, h1, h2, h3, -, h4⟩ := exists_contDiff_tsupport_subset (n := ⊤) (x := π x)
    (s := s ∩ {z | ∀ i, b i ≠ 0 → z ∈ W i})
    (inter_mem hs (eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi => hb i hi))
  have ha (i : Fin g) : IsPlaneTest (W i) fun z => (θ z • b) i := by
    by_cases hi : b i = 0
    · exact ⟨by simpa [hi] using contDiff_const, by simpa [hi] using .zero, by simp [hi]⟩
    · refine ⟨h3.smul contDiff_const, h2.smul_right, fun z hz => (h1 ?_).2 i hi⟩
      exact tsupport_smul_subset_left θ _ hz
  obtain ⟨η, _, hη, -, -, h5, -⟩ := h.exists_field _ ha
  obtain ⟨w, hw, -, h6, -⟩ := h.exists_conormal _ ha
  have key {η : ℝ → Y → ℍ[ℝ]} {L : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
      (hη : IsTestField univ η) (h : ∀ t y, σ t y = 0 → η t y = L (t, y) (θ (π (t, y)) • b)) :
      ContinuousWithinAt (fun x => θ (π x) • L x b) {x | σ x.1 x.2 = 0} x :=
    have key (x : ℝ × Y) (h0 : σ x.1 x.2 = 0) : θ (π x) • L x b = η x.1 x.2 :=
      ((h _ _ h0).trans (map_smul ..)).symm
    hη.1.continuous.continuousWithinAt.congr key (key x h0)
  exact ⟨θ, h3.continuous, h4, h1.trans inter_subset_left, key hη fun t y h0 => (h5 t y h0).1,
    key hw h6⟩

/-- Places are continuous along the curve. -/
private theorem IsStripLift.continuousWithinAt_proj (hL : L x b ≠ 0) :
    ContinuousWithinAt π {x | σ x.1 x.2 = 0} x := by
  intro s hs
  obtain ⟨θ, -, h1, h2, h3, -⟩ := h.exists_continuousWithinAt_smul h0 hb hs
  have h4 : θ (π x) • L x b ≠ 0 := by rwa [h1, one_smul]
  exact mem_map.2 ((h3.eventually_ne h4).mono fun a ha =>
    h2 (subset_tsupport θ (left_ne_zero_of_smul ha)))

/-- Fields and values of functions on a strip are continuous along the curve. -/
private theorem IsStripLift.continuousWithinAt_lift
    (hπ : ContinuousWithinAt π {x | σ x.1 x.2 = 0} x) :
    ContinuousWithinAt (fun x => L x b) {x | σ x.1 x.2 = 0} x ∧
      ContinuousWithinAt (fun x => L' x b) {x | σ x.1 x.2 = 0} x := by
  obtain ⟨θ, h1, h2, -, h3, h4⟩ := h.exists_continuousWithinAt_smul h0 hb univ_mem
  have h5 : ContinuousWithinAt (fun x => θ (π x)) {x | σ x.1 x.2 = 0} x :=
    h1.continuousAt.comp_continuousWithinAt hπ
  have h6 : θ (π x) ≠ 0 := by rw [h2]; exact one_ne_zero
  have key {F : ℝ × Y → ℍ[ℝ]}
      (hF : ContinuousWithinAt (fun x => θ (π x) • F x) {x | σ x.1 x.2 = 0} x) :
      ContinuousWithinAt F {x | σ x.1 x.2 = 0} x :=
    ((h5.inv₀ h6).smul hF).congr_of_eventuallyEq
      ((h5.eventually_ne h6).mono fun a ha => (inv_smul_smul₀ ha _).symm) (inv_smul_smul₀ h6 _).symm
  exact ⟨key h3, key h4⟩

end IsStripLift

variable {K κ A r ℓ α β h : ℝ} {p q q' : Fin g → Bool → ℝ} {X : WideCurve Y g}

/-- The places over which the sheets of a curve are, if none is left out. -/
theorem stripPart_mem_nhds {Z : Set ℂ} (hZ : Z = ∅) {i : Fin g} {z : ℂ}
    (hz : z.re ∈ Ioo (q' i false - r) (q' i true + r)) : stripPart r Z q' i ∈ 𝓝 z := by
  rw [hZ]
  filter_upwards [(isOpen_Ioo.preimage continuous_re).mem_nhds hz] with w hw using ⟨id, hw⟩

/-- The places belong to the sheets of the components that are not zero. -/
private theorem stripPart_mem_nhds_of_ne_zero {Z : Set ℂ} (hZ : Z = ∅) {i : Fin g} {z : ℂ}
    (hz : z.re ∈ Ioo (q' i false - r) (q' i true + r)) {b : ℂ} (j : Fin g)
    (hj : EuclideanSpace.single i b j ≠ 0) : stripPart r Z q' j ∈ 𝓝 z := by
  obtain rfl : j = i := by
    by_contra h
    exact hj (by simp [h])
  exact stripPart_mem_nhds hZ hz

namespace WideCurve

variable (hX : X.IsWide he u K κ A r ℓ α β h p q q')
include hX

/-- The places between the edges belong to the sheets of all components. -/
theorem IsWide.mem_Ioo (hr : 0 < r) {s : ℝ} (hs : s ∈ Icc 0 1) (j : Fin g) :
    s ∈ Ioo (q' j false - r) (q' j true + r) := by
  obtain ⟨-, h1, h2, h3⟩ := hX.hasBarriers.left j
  obtain ⟨h4, h5, h6, -⟩ := hX.hasBarriers.right j
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

variable {x : ℝ × Y} (h0 : X.σ x.1 x.2 = 0) (hZ : X.Z = ∅) {i : Fin g} {b₀ : ℂ}
  (hi : (X.π x).re ∈ Ioo (q' i false - r) (q' i true + r))
  (hb₀ : X.L x (EuclideanSpace.single i b₀) ≠ 0)
include h0 hZ hi hb₀

/-- Behind the edges each zero belongs to one component. -/
theorem IsWide.apply_single (h1 : (X.π x).re ∉ Icc 0 1) (b : EuclideanSpace ℂ (Fin g)) :
    X.L x (EuclideanSpace.single i (b i)) = X.L x b ∧
      X.L' x (EuclideanSpace.single i (b i)) = X.L' x b := by
  obtain ⟨j, -, h2⟩ := hX.isWideLift.exists_eq (t := x.1) (y := x.2) h0
    (mem_of_mem_nhds (stripPart_mem_nhds hZ hi)) h1
  obtain rfl : j = i := by
    by_contra h
    exact hb₀ (by rw [(h2 _ 0 (by simp [h])).1, map_zero])
  exact h2 _ _ (by simp)

/-- **Zeros where functions are seen**: the fields are normal, and the values are conormal. -/
theorem IsWide.mem_interior_and_imQ_mul (hr : 0 < r) :
    x ∈ interior X.Ω ∧ ∀ b,
      imQ (X.v x.1 x.2) * X.L x b = X.L x b * imQ (direction he u x.2) ∧ ∀ w w' : ℍ[ℝ],
        imQ (X.v x.1 x.2) * w = w * imQ (direction he u x.2) →
          imQ (X.v x.1 x.2) * w' = w' * imQ (direction he u x.2) →
            ⟪X.L' x b, star (normalVector e X.σ x.1 x.2 w) * w'⟫ = 0 := by
  obtain ⟨_, hL⟩ := hX.isWideLift.exists_isStripLift
  refine ⟨hL.mem_interior i _ _ h0 (mem_of_mem_nhds (stripPart_mem_nhds hZ hi)), fun b => ?_⟩
  by_cases h1 : (X.π x).re ∈ Icc 0 1
  · exact hL.imQ_mul_and_inner_eq_zero h0 fun j _ => stripPart_mem_nhds hZ (hX.mem_Ioo hr h1 j)
  · have h2 := hL.imQ_mul_and_inner_eq_zero h0 (b := EuclideanSpace.single i (b i))
      (stripPart_mem_nhds_of_ne_zero hZ hi)
    rwa [(hX.apply_single h0 hZ hi hb₀ h1 b).1, (hX.apply_single h0 hZ hi hb₀ h1 b).2] at h2

/-- **Places, fields and values are continuous** along a wide curve, where functions are seen. -/
theorem IsWide.continuousWithinAt (hr : 0 < r) :
    ContinuousWithinAt X.π {x | X.σ x.1 x.2 = 0} x ∧
      ContinuousWithinAt X.L {x | X.σ x.1 x.2 = 0} x ∧
      ContinuousWithinAt X.L' {x | X.σ x.1 x.2 = 0} x := by
  obtain ⟨_, hL⟩ := hX.isWideLift.exists_isStripLift
  have hπ := hL.continuousWithinAt_proj h0 (stripPart_mem_nhds_of_ne_zero hZ hi) hb₀
  have hsingle (b : ℂ) := hL.continuousWithinAt_lift h0 (b := EuclideanSpace.single i b)
    (stripPart_mem_nhds_of_ne_zero hZ hi) hπ
  refine ⟨hπ, ?_⟩
  rw [continuousWithinAt_clm_apply, continuousWithinAt_clm_apply, ← forall_and]
  intro b
  by_cases h1 : (X.π x).re ∈ Icc 0 1
  · exact hL.continuousWithinAt_lift h0 (fun j _ => stripPart_mem_nhds hZ (hX.mem_Ioo hr h1 j)) hπ
  · have h2 : ∀ᶠ x in 𝓝[{x | X.σ x.1 x.2 = 0}] x,
        X.L x b = X.L x (EuclideanSpace.single i (b i)) ∧
          X.L' x b = X.L' x (EuclideanSpace.single i (b i)) := by
      have h3 := continuous_re.continuousAt.comp_continuousWithinAt hπ
      filter_upwards [(hsingle b₀).1.eventually_ne hb₀, eventually_mem_nhdsWithin,
        h3.eventually (isOpen_Ioo.mem_nhds hi),
        h3.eventually (isClosed_Icc.isOpen_compl.mem_nhds h1)] with x h3 h4 h5 h6
      exact (hX.apply_single h4 hZ h5 h3 h6 b).imp Eq.symm Eq.symm
    have h3 := h2.self_of_nhdsWithin h0
    exact ⟨(hsingle _).1.congr_of_eventuallyEq (h2.mono fun x hx => hx.1) h3.1,
      (hsingle _).2.congr_of_eventuallyEq (h2.mono fun x hx => hx.2) h3.2⟩

end WideCurve

end SeibergWitten.VortexSurface
