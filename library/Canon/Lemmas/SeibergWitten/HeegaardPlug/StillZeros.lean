/-
The points of lines that do not move.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillCurves
import Canon.Lemmas.SeibergWitten.VortexSurface.SeenZeros

/-!
# The zeros of curves at rest

Curves of lines at rest over the same lines have the same zeros and the same places. The zeros where
functions on the strip are seen lie in a closed set that does not depend on the curve.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.stillPoints`: the points of the lines.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsStillCurve.isClosed_stillPoints`: they are closed.
* `SeibergWitten.HeegaardPlug.AlignedField.IsStillCurve.mem_stillPoints`: the zeros are among them.
* `SeibergWitten.HeegaardPlug.AlignedField.IsStillCurve.eventually_iff`: **curves with the same
  lines have the same zeros.**
-/

open Complex Filter FloerAnalysis.GenericCurves HeegaardFloer Manifold Metric
open SeibergWitten.DiscSurface SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Each distance from an edge belongs to a place. -/
private theorem exists_re_edgeCoord_eq {g : ℕ} (j : Fin g ⊕ Fin g) (x : ℝ) :
    ∃ z : ℝ, (edgeCoord (zeroSign j) z).re = x := by
  have h1 : (zeroSign j) ^ 2 = 1 := by rcases zeroSign_eq j with h | h <;> simp [h]
  refine ⟨(edgeCoord (zeroSign j) x).re, ?_⟩
  have h2 : (((edgeCoord (zeroSign j) x).re : ℝ) : ℂ) = edgeCoord (zeroSign j) x :=
    Complex.ext rfl (by simp [edgeCoord])
  rw [h2, edgeCoord_edgeCoord h1, ofReal_re]

namespace AlignedField

section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The points of lines that do not move: the pages over the points of the tuple `x`, the lines with
the real places `ξ j` behind them, and the axes of the handles, up to the distance `2 * μ` behind
the place where the wide strips end. -/
def stillPoints (N : AlignedField F A H P ν ε δ μ B) (s : FineScale w d)
    (x : SymmetricProductSpace S g) (ξ : Fin g ⊕ Fin g → ℝ → ℝ) : Set M :=
  {y | (∃ z ∈ Icc (0 : ℝ) 1, ∃ p ∈ points x, (F.pageMap (ε + (1 - 2 * ε) * z, p)).2 = y) ∨
    ∃ (j : Fin g ⊕ Fin g) (z : ℝ), let p := edgeCoord (zeroSign j) z
      p.re ∈ Ioo (N.axisPlace 0 j) 0 ∧
        N.line j (ξ j (-(1 - 2 * ε) * p.re), -(1 - 2 * ε) * p.re) = y ∨
      p.re ∈ Icc (N.rayPlace s s.strip j - 2 * μ) (N.axisPlace 0 j) ∧
        N.handle j (spacePoint ((s.axis o ι a b c T L j).point (N.neckTime j z), 0)) = y}

end

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {s : FineScale w d} {G : ExactField o} {x : SymmetricProductSpace S g}
  {W W₁ : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x} {ξ h h₁ : Fin g ⊕ Fin g → ℝ → ℝ}
  {X X₁ : WideCurve M g} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}

/-- The points of the pages are zeros, and they know their places. -/
theorem IsStillCurve.page_apply (hX : N.IsStillCurve s G x W ξ h X) (hx : (points x).Nodup) {z : ℝ}
    (hz : z ∈ Icc 0 1) {p : S} (hp : p ∈ points x) :
    let y := (F.pageMap (ε + (1 - 2 * ε) * z, p)).2
    X.σ 0 y = 0 ∧ X.π (0, y) = z := by
  obtain ⟨r, hr, hrt, hxr⟩ := exists_mem_onePoint hx hp (mem_chart_source ℂ p)
  have h1 := hX.page z hz (IsManifold.chart_mem_maximalAtlas p) hrt hxr
  simp only [coordinate_eq_of_mem hxr hp (mem_chart_source ℂ p) (by simpa using hr), sub_self,
    add_zero, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)] at h1
  exact ⟨h1.1, h1.2.1⟩

/-- **Curves with the same lines** have the same zeros and places, where functions are seen. -/
theorem IsStillCurve.apply_eq (hX : N.IsStillCurve s G x W ξ h X)
    (hX₁ : N.IsStillCurve s G x W₁ ξ h₁ X₁) (hx : (points x).Nodup) {y : M} (h0 : X.σ 0 y = 0)
    (hL : X.L (0, y) ≠ 0 ∨ X.L' (0, y) ≠ 0) : X₁.σ 0 y = 0 ∧ X₁.π (0, y) = X.π (0, y) := by
  obtain ⟨z, hz, p, hp, rfl⟩ | ⟨j, z, ⟨hz, rfl⟩ | ⟨hz, rfl⟩⟩ := hX.cases h0 hL
  · obtain ⟨h1, h2⟩ := hX₁.page_apply hx hz hp
    exact ⟨h1, h2.trans (hX.page_apply hx hz hp).2.symm⟩
  · obtain ⟨h1, h2, -⟩ := hX₁.line j z hz
    exact ⟨h1, h2.trans (hX.line j z hz).2.1.symm⟩
  · obtain ⟨h1, h2, -⟩ := hX₁.axis j z hz
    exact ⟨h1, h2.trans (hX.axis j z hz).2.1.symm⟩

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {Z : StripSize g} {A₁ : ℝ}

section IsWide

variable [MeasurableSpace M] [BorelSpace M]

/-- Zeros and places near a point where functions are seen. -/
private theorem IsStillCurve.eventually_apply_eq (hX : N.IsStillCurve s G x W ξ h X)
    (hX₁ : N.IsStillCurve s G x W₁ ξ h₁ X₁) (hx : (points x).Nodup)
    (hW : X.IsWide he u Z.K Z.κ A₁ Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hZ : X.Z = ∅) {y : M}
    (h0 : X.σ 0 y = 0) {j : Fin g} {b₀ : ℂ}
    (hj : (X.π (0, y)).re ∈ Ioo (Z.q' j false - Z.r) (Z.q' j true + Z.r))
    (hb₀ : X.L (0, y) (EuclideanSpace.single j b₀) ≠ 0) :
    ∀ᶠ z in 𝓝 y, X.σ 0 z = 0 → X₁.σ 0 z = 0 ∧ X₁.π (0, z) = X.π (0, z) := by
  have h1 : X.L (0, y) ≠ 0 := fun h => hb₀ (by rw [h]; rfl)
  have h2 := (hW.continuousWithinAt (x := (0, y)) h0 hZ hj hb₀ Z.r_pos).2.1.eventually_ne h1
  filter_upwards [(Continuous.prodMk_right (0 : ℝ)).continuousAt.eventually
    (eventually_nhdsWithin_iff.1 h2)] with z hz h0 using hX.apply_eq hX₁ hx h0 (.inl (hz h0))

/-- **Curves with the same lines** have the same unit field, zeros and places near the points where
functions are seen. -/
theorem IsStillCurve.eventually_iff (hX : N.IsStillCurve s G x W ξ h X)
    (hX₁ : N.IsStillCurve s G x W₁ ξ h₁ X₁) (hx : (points x).Nodup)
    (hW : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hW₁ : X₁.IsWide he u Z.K Z.κ A₁ Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hZ : X.Z = ∅)
    (hZ₁ : X₁.Z = ∅) {y : M} (h0 : ∀ X' ∈ ({X, X₁} : Set (WideCurve M g)), X'.σ 0 y = 0 ∧ ∃ j b,
      (X'.π (0, y)).re ∈ Ioo (Z.q' j false - Z.r) (Z.q' j true + Z.r) ∧
        X'.L (0, y) (EuclideanSpace.single j b) ≠ 0) :
    X.v 0 y = X₁.v 0 y ∧ ∀ᶠ z in 𝓝 y, (X.σ 0 z = 0 ↔ X₁.σ 0 z = 0) ∧
      (X.σ 0 z = 0 → (X₁.π (0, z)).re = (X.π (0, z)).re) := by
  obtain ⟨k0, j, b, hj, hb⟩ := h0 X (by simp)
  obtain ⟨k1, j₁, b₁, hj₁, hb₁⟩ := h0 X₁ (by simp)
  constructor
  · obtain ⟨k, hk, h2⟩ := hX.field_eq k0 (.inl fun h => hb (by rw [h]; rfl))
    obtain ⟨k', hk', h3⟩ := hX₁.field_eq k1 (.inl fun h => hb₁ (by rw [h]; rfl))
    have h4 : k ^ 2 = k' ^ 2 := by
      have h5 := congrArg (fun v => v ⬝ᵥ v) (h2.symm.trans h3)
      simpa [hW.isCurveSetting.dotProduct_self, hW₁.isCurveSetting.dotProduct_self, sq] using h5
    obtain rfl := (pow_left_inj₀ hk.le hk'.le two_ne_zero).1 h4
    exact smul_right_injective _ hk.ne' (h2.symm.trans h3)
  · filter_upwards [hX.eventually_apply_eq hX₁ hx hW hZ k0 hj hb,
      hX₁.eventually_apply_eq hX hx hW₁ hZ₁ k1 hj₁ hb₁] with z h2 h3
    exact ⟨⟨fun h => (h2 h).1, fun h => (h3 h).1⟩, fun h => congrArg re (h2 h).2⟩

/-- **The zeros where functions are seen** are points of the lines. -/
theorem IsStillCurve.mem_stillPoints (hX : N.IsStillCurve s G x W ξ h X) (hd : 0 ≤ d)
    (hε : ε < 1 / 2) (hμ : 0 < μ) (hN : N.IsStripSize s Z)
    (hW : X.IsWide he u Z.K Z.κ A₁ Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hZ : X.Z = ∅)
    (hL : ∀ y, X.σ 0 y = 0 → X.L' (0, y) ≠ 0 → X.L (0, y) ≠ 0) {y : M}
    (hy : (0, y) ∈ stripZeros X.σ X.π X.L X.L'
      fun j => Icc (Z.q' j false - Z.r / 2) (Z.q' j true + Z.r / 2)) :
    y ∈ N.stillPoints s x ξ := by
  obtain ⟨h0, i, b, hi, hb⟩ := hy
  have h1 : X.L (0, y) ≠ 0 := by
    by_contra h1
    refine hL y h0 (fun h2 => ?_) h1
    rw [h1, h2] at hb
    simp at hb
  obtain h2 | ⟨j, z, h2 | ⟨hz, h2⟩⟩ := hX.cases h0 (.inl h1)
  · exact .inl h2
  · exact .inr ⟨j, z, .inl h2⟩
  refine .inr ⟨j, z, .inr ⟨⟨?_, hz.2⟩, h2⟩⟩
  obtain ⟨-, h3, -, h4⟩ := hX.axis j z hz
  rw [h2] at h3 h4
  have haxis : N.axisPlace 0 j < 0 := by
    rw [axisPlace, Pi.zero_apply, mul_zero, zero_sub]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (N.delay_pos hμ hd j)) (by linarith)
  -- the zero belongs to the component of the handle
  have h5 : (X.π (0, y)).re ∉ Icc 0 1 := by
    rw [h3, ofReal_re]
    intro h5
    have h6 := hz.2.trans_lt haxis
    simp only [edgeCoord, ofReal_re] at h6
    rcases zeroSign_eq j with h | h <;> rw [h] at h6 <;> linarith [h5.1, h5.2]
  obtain ⟨k, -, h6⟩ := hW.isWideLift.exists_eq h0 (mem_of_mem_nhds (stripPart_mem_nhds hZ (i := i)
    ⟨by linarith [hi.1, Z.r_pos], by linarith [hi.2, Z.r_pos]⟩)) h5
  obtain rfl : i = k := by
    by_contra h
    obtain ⟨h7, h8⟩ := h6 (EuclideanSpace.single i b) 0 (by simp [Ne.symm h])
    rw [h7, h8] at hb
    simp at hb
  have h7 : i = j.elim id id := by
    by_contra h
    have h7 (a : ℂ) : X.L (0, y) (EuclideanSpace.single i a) = X.L (0, y) 0 := by
      rw [h4, h4]
      simp [Ne.symm h]
    refine h1 (ContinuousLinearMap.ext fun b' => ?_)
    rw [(h6 b' (EuclideanSpace.single i (b' i)) (by simp)).1, h7, map_zero]
    rfl
  simp only [hN.q'_eq, hN.r_eq, h3, ofReal_re, h7] at hi
  cases j <;> simp [edgePlaces, edgeCoord, zeroSign] at hi ⊢ <;> linarith [hi.1, hi.2]

end IsWide

omit [RiemannSurface S] [Nonempty S] in
/-- The points of the pages are a closed set. -/
private theorem isClosed_pages [T2Space M] (F : PlugField o ι a b c thin T L)
    (hε : ε ∈ Ioo 0 (1 / 2)) (hx : c.symm 0 ∉ points x) :
    IsClosed {y | ∃ z ∈ Icc (0 : ℝ) 1, ∃ p ∈ points x,
      (F.pageMap (ε + (1 - 2 * ε) * z, p)).2 = y} := by
  have h1 (z : ℝ) (p : S) : (F.pageMap (ε + (1 - 2 * ε) * z, p)).2 =
      F.page (p, 2 - (ε + (1 - 2 * ε) * z)) := by
    simp [PlugField.pageMap, discMap]
  have h2 : IsCompact (⋃ p ∈ {p | p ∈ points x},
      (fun z : ℝ => F.page (p, 2 - (ε + (1 - 2 * ε) * z))) '' Icc 0 1) := by
    refine (Multiset.finite_toSet _).isCompact_biUnion fun p hp =>
      isCompact_Icc.image_of_continuousOn fun z hz => ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.comp (f := fun z : ℝ => (p, 2 - (ε + (1 - 2 * ε) * z)))
      (F.page.continuousAt (PlugField.mem_page_source_of_mem_Ioo (fun h => hx (h ▸ hp)) ?_))
      (by fun_prop)
    constructor <;> simp only <;> nlinarith [hε.1, hε.2, hz.1, hz.2]
  convert h2.isClosed using 1
  ext y
  simp only [h1, mem_ofPred_eq, mem_iUnion, mem_image]
  exact ⟨fun ⟨z, hz, p, hp, h⟩ => ⟨p, hp, z, hz, h⟩, fun ⟨p, hp, z, hz, h⟩ => ⟨z, hz, p, hp, h⟩⟩

/-- **The points of the lines are a closed set.** -/
theorem IsStillCurve.isClosed_stillPoints [T2Space M] (hX : N.IsStillCurve s G x W ξ h X)
    (hx : c.symm 0 ∉ points x) (hs : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d)
    (hε : ε ∈ Ioo 0 (1 / 2)) (hδ : 0 < δ) (hμ : 0 < μ) (hH : H.radius 0 = s.handle.radius 0)
    (hB : H.radius 1 < B) : IsClosed (N.stillPoints s x ξ) := by
  have hc : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hR := H.strictMono_radius
  have hΓ := s.isCommon_axis hs hw hd o ι a b c T L
  have hD (j : Fin g ⊕ Fin g) : 0 < N.delay j := N.delay_pos hμ (by linarith) j
  have ht (j : Fin g ⊕ Fin g) : ∃ t₀ ∈ Iio (N.delay j), Ico t₀ (N.delay j) ⊆
      {t | ξ j t = 0 ∧ t ∈ Ioo 0 (N.delay j) ∧ t ∈ Ioo (N.delay j - μ) (N.delay j)} :=
    mem_nhdsLT_iff_exists_Ico_subset.1 (inter_mem (hX.eventually_eq_zero j)
      (inter_mem (Ioo_mem_nhdsLT (hD j)) (Ioo_mem_nhdsLT (by linarith))))
  choose t₀ ht₀ ht using ht
  have hstrip : 90 ≤ s.strip ∧ s.strip ≤ s.handle.tubeLength - 1 / 2 := by
    have h1 := s.hasLongRay
    rw [FineScale.strip]
    constructor <;> linarith [h1.one_le, h1.add_le, h1.lt, h1.add_le_tubeLength]
  let line (j : Fin g ⊕ Fin g) (t : ℝ) : M := N.line j (ξ j t, t)
  let neck (j : Fin g ⊕ Fin g) (t : ℝ) : M :=
    N.handle j (spacePoint (H.radius ((N.delay j - t) / μ), 0))
  let axis (j : Fin g ⊕ Fin g) (y : ℝ) : M :=
    N.handle j (spacePoint ((s.axis o ι a b c T L j).point ((N.delay j + (1 - 2 * ε) * y) / μ), 0))
  have h1 (j : Fin g ⊕ Fin g) : IsClosed (line j '' Icc 0 (t₀ j) ∪
      neck j '' Icc (t₀ j) (N.delay j) ∪
      axis j '' Icc (N.rayPlace s s.strip j - 2 * μ) (N.axisPlace 0 j)) := by
    refine (((isCompact_Icc.image_of_continuousOn fun t ht' => ?_).union
      (isCompact_Icc.image_of_continuousOn fun t ht' => ?_)).union
        (isCompact_Icc.image_of_continuousOn fun y hy => ?_)).isClosed
    · have h1 : t < N.delay j := ht'.2.trans_lt (ht₀ j)
      have h2 : ((ξ j t : ℂ), t) ∈ lineDomain δ μ (-δ) (N.delay j) :=
        ⟨⟨by linarith [ht'.1], h1⟩, by simpa using by positivity⟩
      exact ((N.isLineStrip j).contMDiffAt _ h2).continuousAt.comp_continuousWithinAt
        (f := fun t => ((ξ j t : ℂ), t)) ((continuous_ofReal.continuousAt.comp_continuousWithinAt
          (((hX.contDiffOn j).continuousOn t ⟨ht'.1, h1⟩).mono fun t' h =>
            ⟨h.1, h.2.trans_lt (ht₀ j)⟩)).prodMk continuousWithinAt_id)
    · have h1 := (ht j (left_mem_Ico.2 (ht₀ j))).2.2.1
      have h2 : 0 ≤ (N.delay j - t) / μ := div_nonneg (by linarith [ht'.2]) hμ.le
      have h3 : (N.delay j - t) / μ ≤ 1 := (div_le_one hμ).2 (by linarith [ht'.1])
      refine (ContinuousAt.comp (f := fun t => H.radius ((N.delay j - t) / μ))
        (N.continuousAt_axis j ?_) ?_).continuousWithinAt
      · rw [abs_of_pos (H.radius_pos h2)]
        exact (hR.monotone h3).trans_lt hB
      · exact (H.contDiff_radius.continuous.comp (by fun_prop)).continuousAt
    · refine (ContinuousAt.comp (f := fun y => (s.axis o ι a b c T L j).point
        ((N.delay j + (1 - 2 * ε) * y) / μ)) (N.continuousAt_axis j ?_)
          ((hΓ.2 j).continuous_point.comp (by fun_prop)).continuousAt).continuousWithinAt
      have h1 : (s.axis o ι a b c T L j).point ((N.delay j + (1 - 2 * ε) * y) / μ) ≤
          H.radius 0 := by
        rw [hH, ← (hΓ.2 j).point_zero]
        refine (hΓ.2 j).strictMono.monotone (div_nonpos_of_nonpos_of_nonneg ?_ hμ.le)
        have h2 := hy.2
        rw [axisPlace, le_div_iff₀ hc, Pi.zero_apply] at h2
        linarith
      have h2 := N.point_rayPlace s hs hw hd hε.2 hμ.ne' hstrip.2 j
      have h3 := ((hΓ.2 j).ray (.refl _ _ _) _ (h2.trans_le hstrip.2)).2.2.2 _
        (sub_le_self _ zero_le_two)
      have h4 : (N.delay j + (1 - 2 * ε) * N.rayPlace s s.strip j) / μ - 2 <
          (N.delay j + (1 - 2 * ε) * y) / μ := by
        rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', ← sub_div, div_lt_iff₀ hμ]
        nlinarith [hy.1, hε.1]
      have h5 := (hΓ.2 j).strictMono h4
      rw [abs_of_pos (by linarith [hstrip.1])]
      linarith [hR one_pos]
  have hline (j : Fin g ⊕ Fin g) {t : ℝ} (ht : t ∈ Ioo 0 (N.delay j)) :
      line j t ∈ N.stillPoints s x ξ := by
    obtain ⟨z, hz⟩ := exists_re_edgeCoord_eq j (-t / (1 - 2 * ε))
    have h2 : -(1 - 2 * ε) * (edgeCoord (zeroSign j) z).re = t := by
      rw [hz]
      field_simp
    refine .inr ⟨j, z, .inl ⟨?_, by rw [h2]⟩⟩
    rw [hz, axisPlace, Pi.zero_apply, mul_zero, zero_sub, mem_Ioo, div_lt_div_iff_of_pos_right hc]
    exact ⟨by linarith [ht.2], div_neg_of_neg_of_pos (by linarith [ht.1]) hc⟩
  have hneck (j : Fin g ⊕ Fin g) {t : ℝ} (ht' : t ∈ Ico (t₀ j) (N.delay j)) :
      line j t = neck j t := by
    obtain ⟨h2, -, h3⟩ := ht j ht'
    simp only [line, neck, h2, ofReal_zero]
    exact N.line_eq_axis j hμ hB ⟨h3.1.le, h3.2⟩
  have haxis (j : Fin g ⊕ Fin g) {y : ℝ}
      (hy : y ∈ Icc (N.rayPlace s s.strip j - 2 * μ) (N.axisPlace 0 j)) :
      axis j y ∈ N.stillPoints s x ξ := by
    obtain ⟨z, hz⟩ := exists_re_edgeCoord_eq j y
    exact .inr ⟨j, z, .inr ⟨by rwa [hz], by simp only [neckTime, hz, axis]⟩⟩
  convert (isClosed_pages F hε hx).union (isClosed_iUnion_of_finite h1) using 1
  refine subset_antisymm ?_ (union_subset (fun y hy => .inl hy) (iUnion_subset fun j =>
    union_subset (union_subset ?_ ?_) ?_))
  · rintro _ (h2 | ⟨j, z, ⟨hz, rfl⟩ | ⟨hz, rfl⟩⟩)
    · exact .inl h2
    · have h2 : -(1 - 2 * ε) * (edgeCoord (zeroSign j) z).re ∈ Ioo 0 (N.delay j) := by
        have h2 := hz.1
        rw [axisPlace, Pi.zero_apply, mul_zero, zero_sub, div_lt_iff₀ hc] at h2
        constructor <;> nlinarith [hz.2]
      refine .inr (mem_iUnion.2 ⟨j, .inl ?_⟩)
      obtain h3 | h3 := le_total (-(1 - 2 * ε) * (edgeCoord (zeroSign j) z).re) (t₀ j)
      · exact .inl ⟨_, ⟨h2.1.le, h3⟩, rfl⟩
      · exact .inr ⟨_, ⟨h3, h2.2.le⟩, (hneck j ⟨h3, h2.2⟩).symm⟩
    · exact .inr (mem_iUnion.2 ⟨j, .inr ⟨_, hz, rfl⟩⟩)
  · rintro _ ⟨t, ht', rfl⟩
    obtain rfl | h2 := ht'.1.eq_or_lt
    · have h2 : 2 - (ε + (1 - 2 * ε) * ((1 + zeroSign j) / 2)) =
          3 / 2 - zeroSign j * (1 / 2 - ε + 0) := by ring
      refine .inl ⟨(1 + zeroSign j) / 2, ?_, P j (ξ j 0), hX.mem_points j, ?_⟩
      · rcases zeroSign_eq j with h | h <;> rw [h] <;> norm_num
      · simp only [line, N.line_eq_page j (ξ j 0) 0 (by simpa using hδ)
          ⟨by linarith, by positivity⟩, ← h2]
        simp [PlugField.pageMap, discMap]
    · exact hline j ⟨h2, ht'.2.trans_lt (ht₀ j)⟩
  · rintro _ ⟨t, ht', rfl⟩
    obtain rfl | h2 := ht'.2.eq_or_lt
    · have h2 : N.delay j + (1 - 2 * ε) * N.axisPlace 0 j = 0 := by
        rw [axisPlace, Pi.zero_apply]
        field_simp
        ring
      convert haxis j ⟨?_, le_rfl⟩ using 1
      · simp only [neck, axis, h2, sub_self, zero_div, (hΓ.2 j).point_zero, hH]
      · have h3 := (s.point_invFun (o := o) (ι := ι) (a := a) (b := b) (c := c) (T := T) (L := L)
          hs hw hd hstrip.2 j).2
        have h4 : N.rayPlace s s.strip j ≤ N.axisPlace 0 j := by
          simp only [rayPlace, axisPlace]
          gcongr
          exact h3
        linarith
    · rw [← hneck j ⟨ht'.1, h2⟩]
      exact hline j (ht j ⟨ht'.1, h2⟩).2.1
  · rintro _ ⟨y, hy, rfl⟩
    exact haxis j hy

end AlignedField

end SeibergWitten.HeegaardPlug
