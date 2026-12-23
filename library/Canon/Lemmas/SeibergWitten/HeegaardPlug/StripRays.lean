/-
The strips of slides along the rays of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeFunction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HasStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayIsometry
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayPlaces
import Canon.Lemmas.SeibergWitten.VortexEnd.StripSheetParts
import Canon.Lemmas.SeibergWitten.VortexSurface.IsometricCharts

/-!
# Strips along the rays

A surface of solutions that consists of strips runs along the rays of the handles. There the charts
of its sheets have a bound that does not depend on the surface.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasStrips.hasRays`: **the sheets of the
  strips run along the rays.**
-/

open Complex Metric SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Axis

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {ε δ μ B : ℝ} (N : AlignedField F A H P ν ε δ μ B)
  (s : FineScale w d) (hs : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d) (hμ : 0 < μ) (hε : ε < 1 / 2)
  {r : ℝ} (hr : r ≤ s.handle.tubeLength - 1 / 2) (j : Fin g ⊕ Fin g) (z : ℂ)
include hs hw hd hμ hε hr

/-- Which points of the axis are on the first part of the ray. -/
private theorem point_le_iff : (s.axis o ι a b c T L j).point (N.neckTime j z) ≤ r ↔
    (edgeCoord (zeroSign j) z).re ≤ N.rayPlace s r j := by
  have h1 := (s.isCommon_axis hs hw hd o ι a b c T L).2 j
  have h2 := (s.point_invFun (o := o) (ι := ι) (a := a) (b := b) (c := c) (T := T) (L := L) hs hw hd
    hr j).1
  have h3 := h1.strictMono.le_iff_le (a := N.neckTime j z)
    (b := Function.invFun (s.axis o ι a b c T L j).point r)
  rw [h2, AlignedField.neckTime, div_le_iff₀ hμ] at h3
  rw [AlignedField.neckTime, h3, AlignedField.rayPlace, AlignedField.axisPlace,
    le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- The points of the ray. -/
private theorem point_eq (h : (s.axis o ι a b c T L j).point (N.neckTime j z) ≤
    s.handle.tubeLength - 1 / 2) : (s.axis o ι a b c T L j).point (N.neckTime j z) =
      r + (1 - 2 * ε) / μ * ((edgeCoord (zeroSign j) z).re - N.rayPlace s r j) := by
  have h1 := (s.isCommon_axis hs hw hd o ι a b c T L).2 j
  have h2 := N.point_rayPlace (s := s) hs hw hd hε hμ.ne' hr j
  have h3 : N.neckTime j z - (N.delay j + (1 - 2 * ε) * N.rayPlace s r j) / μ =
      (1 - 2 * ε) / μ * ((edgeCoord (zeroSign j) z).re - N.rayPlace s r j) := by
    rw [AlignedField.neckTime]
    ring
  rw [← h3]
  rcases le_total (N.neckTime j z) ((N.delay j + (1 - 2 * ε) * N.rayPlace s r j) / μ) with h4 | h4
  · rw [(h1.ray (.refl _ _ _) _ (h2.trans_le hr)).2.2.2 _ h4, h2]
  · have h5 := (h1.ray (.refl _ _ _) _ h).2.2.2 _ h4
    linarith

/-- The places on the ray are behind the edges. -/
private theorem rayPlace_le : N.rayPlace s r j ≤ N.axisPlace 0 j ∧ N.axisPlace 0 j < 0 := by
  have h2 := (s.point_invFun (o := o) (ι := ι) (a := a) (b := b) (c := c) (T := T) (L := L) hs hw
    hd hr j).2
  have h3 : 0 < 1 - 2 * ε := by linarith
  rw [AlignedField.rayPlace, AlignedField.axisPlace, AlignedField.axisPlace]
  refine ⟨by gcongr; exact h2, div_neg_of_neg_of_pos ?_ h3⟩
  simpa using N.delay_pos hμ (by linarith) j

end Axis

/-- Barriers on a longer part of the ray. -/
theorem Handle.IsRaised.mono {w d : ℝ} {H H' : Handle w d} {a b a' b' : ℝ}
    (h : H.IsRaised H' a b) (ha : a' ≤ a) (hb : b ≤ b') : H.IsRaised H' a' b' :=
  { h with
    rate_eq := fun t ht => h.rate_eq t fun h1 => ht ⟨ha.trans h1.1, h1.2.trans hb⟩
    form_eq := fun p hp => h.form_eq p fun h1 => hp ⟨ha.trans h1.1, h1.2.trans hb⟩ }

end SeibergWitten.HeegaardPlug

namespace SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasStrips

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
  {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁} {s : FineScale w d} {K κ h : ℝ} {τ : Fin g ≃ Fin g}
  {v : Fin g → ℂ} {F₁ : Fin g → ℂ → ℝ × M} {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {B₁ : Fin g → Set ℝ}
  {m₁ c₁ : Fin g → ℂ → ℝ} {A₁ A₁' Q : Fin g → ℂ → ℂ →L[ℝ] ℂ} {a' : Fin g → Bool → ℂ}
  {k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n₁ n' : Fin g → ℂ → ℂ} {S₂ : Fin g → ℂ → ℂ →L[ℝ] ℂ}
  {σ P' B' : ℝ → M → ℍ[ℝ]} {d₁ : ℝ} {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {Ω : Set (ℝ × M)} {Z : StripSize g}

/-- Numbers on the ray and on the strip. -/
private theorem four_mul_le {c μ t : ℝ} (hc : c ∈ Ioc 0 1) (hμ : 0 < μ) (h : 4 ≤ c / μ * t) :
    4 * μ ≤ t := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hμ] at h
  have ht : 0 < t := pos_of_mul_pos_right (by linarith) hc.1.le
  nlinarith [hc.2]

/-- The points of the axis. -/
private theorem norm_axis {r : ℝ} (hr : 0 ≤ r) : ‖spacePoint (r, 0)‖ = r := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hr, norm_spacePoint_sq, norm_real, Real.norm_of_nonneg hr]
  simp

/-- Parts of the strip along an edge. -/
private theorem isOpen_edge (σ x y : ℝ) : IsOpen {z | (edgeCoord σ z).re ∈ Ioo x y} :=
  isOpen_Ioo.preimage (continuous_re.comp (continuous_iff_continuousAt.2 fun z =>
    (hasFDerivAt_edgeCoord _ z).continuousAt))

/-- The places of a strip in the coordinates from one of its edges. -/
private theorem mem_Ioo_of_edgeCoord {x : Fin g ⊕ Fin g → ℝ} (hx : ∀ j, x j ≤ 0) {i : Fin g}
    {j : Fin g ⊕ Fin g} (hj : j = .inl i ∨ j = .inr (τ i)) {r : ℝ} (hr : 0 ≤ r) {z : ℂ}
    (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo (x j - r) 1) :
    z.re ∈ Ioo (x (.inr (τ i)) - r) (1 - x (.inl i) + r) := by
  have h1 := hx (.inl i)
  have h2 := hx (.inr (τ i))
  rcases hj with rfl | rfl <;> simp only [edgeCoord, zeroSign, Sum.elim_inl, Sum.elim_inr] at hz <;>
  constructor <;> linarith [hz.1, hz.2]

omit [CompactSpace M] in
/-- The isometric parts of the strips. -/
private theorem isIsometricSheet (hR : R.HasStrips s K κ h τ v F₁ E B₁ m₁ c₁ A₁ A₁' Q)
    (hs : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d) (hH : s.handle.IsRaised H s.left s.right)
    (hμ : 0 < μ) (hε : ε ∈ Ioc 0 (1 / 4)) (hB : H.radius 0 < B) {i : Fin g} {j : Fin g ⊕ Fin g}
    (hj : j = .inl i ∨ j = .inr (τ i)) {α : ℂ} (hα : j.elim (fun _ => v i) (fun _ => 1) * α = 1) :
    IsIsometricSheet e (1 - 2 * ε) {z | (edgeCoord (zeroSign j) z).re ∈
      Ioo (N.rayPlace s s.strip j - 4 * μ) (N.rayPlace s (s.handle.tubeLength - 1 / 2) j)} (F₁ i)
      fun z => (E i z).comp (.mul ℝ ℂ α) := by
  have hc : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hA := (s.isCommon_axis hs hw hd o ι a b c T L).2 j
  have hlr := s.hasLongRay
  have hr : s.strip ≤ s.handle.tubeLength - 1 / 2 := by
    rw [FineScale.strip]
    linarith [hlr.add_le, hlr.lt, hlr.add_le_tubeLength]
  have hς : zeroSign j ^ 2 = 1 := by rcases zeroSign_eq j with h | h <;> simp [h]
  have hς' : |zeroSign j| = 1 := by rcases zeroSign_eq j with h | h <;> simp [h]
  have hH' : s.handle.IsRaised H s.strip s.right := hH.mono (by
    rw [FineScale.strip]
    linarith [hlr.add_le]) le_rfl
  -- the points of the ray
  obtain ⟨p, hp⟩ : ∃ p : ℂ → ℝ, ∀ z, (s.axis o ι a b c T L j).point (N.neckTime j z) = p z :=
    ⟨_, fun _ => rfl⟩
  have h1 (z : ℂ) : s.strip + (1 - 2 * ε) / μ * ((1 + zeroSign j) / 2 - N.rayPlace s s.strip j) +
      -zeroSign j * ((1 - 2 * ε) / μ) * z.re = s.strip + (1 - 2 * ε) / μ *
        ((edgeCoord (zeroSign j) z).re - N.rayPlace s s.strip j) := by
    rw [edgeCoord]
    ring
  have h2 (z : ℂ) (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo (N.rayPlace s s.strip j - 4 * μ)
      (N.rayPlace s (s.handle.tubeLength - 1 / 2) j)) : p z = s.strip + (1 - 2 * ε) / μ *
        ((edgeCoord (zeroSign j) z).re - N.rayPlace s s.strip j) ∧
      p z ∈ Ioc 0 (H.tubeLength - 1 / 2) ∧ N.neckTime j z ≤ 0 := by
    have h2 := (point_le_iff N s hs hw hd hμ (by linarith [hε.2]) le_rfl j z).2 hz.2.le
    have h3 := point_eq N s hs hw hd hμ (by linarith [hε.2]) hr j z h2
    obtain ⟨t, ht0, ht⟩ := hA.exists_point
    have h5 := (hA.strictMono.le_iff_le.1 (h2.trans_eq ht.symm)).trans ht0
    rw [hp] at h2 h3
    refine ⟨h3, ⟨?_, hH.tubeLength_eq ▸ h2⟩, h5⟩
    have h4 : -8 ≤ (1 - 2 * ε) / μ * ((edgeCoord (zeroSign j) z).re - N.rayPlace s s.strip j) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
      nlinarith [hz.1, hε.1]
    have h6 : 90 ≤ s.strip := by
      rw [FineScale.strip]
      linarith [hlr.one_le]
    linarith
  have h3 (z : ℂ) (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo (N.rayPlace s s.strip j - 4 * μ)
      (N.rayPlace s (s.handle.tubeLength - 1 / 2) j)) := hR.followsAxis i j hj z
      (by linarith [hz.1]) (h2 z hz).2.2
  have h4 (z : ℂ) (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo (N.rayPlace s s.strip j - 4 * μ)
      (N.rayPlace s (s.handle.tubeLength - 1 / 2) j)) : p z ≤ H.radius 0 := by
    rw [← hp, hH.radius_eq, ← hA.point_zero]
    exact hA.strictMono.monotone (h2 z hz).2.2
  have h5 (z : ℂ) (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo (N.rayPlace s s.strip j - 4 * μ)
      (N.rayPlace s (s.handle.tubeLength - 1 / 2) j)) (k : Fin 3) :
      e k (F₁ i z).2 = N.frame k (F₁ i z).2 := by
    have h5 (y : M) (hy : y = N.handle j (spacePoint (p z, 0))) : e k y = N.frame k y := by
      rw [hy]
      exact hR.frame_eq j _ ⟨(h2 z hz).2.1.1.le, h4 z hz⟩ k
    exact h5 _ (hp z ▸ congrArg Prod.snd (h3 z hz).1)
  refine N.isIsometricSheet_ray j hμ (ς := zeroSign j) hc
    (r := s.strip + (1 - 2 * ε) / μ * ((1 + zeroSign j) / 2 - N.rayPlace s s.strip j))
    (k := -zeroSign j * ((1 - 2 * ε) / μ)) ?_ hς ?_ (fun z hz => ?_) (fun z hz => ?_) h5
    fun z hz β => ?_
  · rw [abs_mul, abs_neg, hς', one_mul, abs_of_pos (by positivity), mul_div_cancel₀ _ hμ.ne']
  · exact isOpen_edge _ _ _
  · rw [h1, ← (h2 z hz).1]
    exact ⟨⟨(h2 z hz).2.1.1, by linarith [(h2 z hz).2.1.2]⟩, (h4 z hz).trans_lt hB⟩
  · rw [h1, ← (h2 z hz).1, ← hp]
    exact (h3 z hz).1
  · have h6 : tangentVector e (F₁ i z) = tangentVector N.frame (F₁ i z) := by
      funext x
      simp only [tangentVector, h5 z hz]
      rfl
    have h7 := (h3 z hz).2.2.2 (α * β)
    rw [h1, ← (h2 z hz).1, h6, ← hp]
    refine h7.trans ?_
    have h8 := (hA.ray hH' (N.neckTime j z) (by
      rw [← hH.tubeLength_eq, hp]
      exact (h2 z hz).2.1.2)).2.2.1
    have h9 : (j.elim (fun _ => v i) fun _ => 1) * (α * β) = β := by rw [← mul_assoc, hα, one_mul]
    simp only [h8, h9]
    congr 3
    rw [Prod.mk.injEq]
    constructor
    · congr 2
      simp [inv_mul_eq_div]
    · simp [inv_mul_eq_div, mul_div_assoc]

/-- The charts of the sheets on the rays. -/
private theorem exists_isCurveChart (hR : R.HasStrips s K κ h τ v F₁ E B₁ m₁ c₁ A₁ A₁' Q)
    (hs : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d) (hH : s.handle.IsRaised H s.left s.right)
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε : ε ∈ Ioc 0 (1 / 4)) (hB : H.radius 0 < B)
    (hZ : N.IsStripSize s Z) (hset : IsCurveSetting he u R.unit Ω σ P' B' d₁ foot R')
    (hΩ : ∀ i z, z.re ∈ Ioo (N.rayPlace s s.strip (.inr (τ i)) - 8 * μ)
      (1 - N.rayPlace s s.strip (.inl i) + 8 * μ) →
        F₁ i z ∈ interior Ω ∧ σ (F₁ i z).1 (F₁ i z).2 = 0)
    (hk' : ∀ i z, z.re ∈ Ioo (Z.q' (τ i) false - Z.r) (Z.q' i true + Z.r) →
      (z.re ∈ Iic (Z.p (τ i) false) ∪ Icc 0 1 ∪ Ici (Z.p i true) → n₁ i z = 1 ∧ n' i z = 1) ∧
      ∀ (b : ℂ) (h : ℍ[ℝ]), mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F₁ i) z (1 : ℂ) =
        tangentVector e (F₁ i z) h → h * k' i z b =
          -(imQ (R.unit (F₁ i z).1 (F₁ i z).2) * derivMap e σ (F₁ i z) (E i z (n₁ i z * b))))
    {i : Fin g} {j : Fin g ⊕ Fin g} (hj : j = .inl i ∨ j = .inr (τ i)) {α : ℂ}
    (hα : j.elim (fun _ => v i) (fun _ => 1) * α = 1) :
    ∃ A A' C, IsCurveChart he u R.unit σ P' B' d₁ foot 4 {z | (edgeCoord (zeroSign j) z).re ∈
      Ioo (N.rayPlace s s.strip j - 4 * μ) (N.rayPlace s (s.handle.tubeLength - 1 / 2) j)} (F₁ i)
      (fun z => ((derivMap e σ (F₁ i z)).comp (E i z)).comp (.mul ℝ ℂ α))
      (fun z => (k' i z).comp (.mul ℝ ℂ α)) A A' C := by
  have hε' : ε < 1 / 2 := by linarith [hε.2]
  have hlr := s.hasLongRay
  have hr : s.strip ≤ s.handle.tubeLength - 1 / 2 := by
    rw [FineScale.strip]
    linarith [hlr.add_le, hlr.lt, hlr.add_le_tubeLength]
  have hx (j : Fin g ⊕ Fin g) := rayPlace_le N s hs hw hd hμ hε' hr j
  have hx' (j : Fin g ⊕ Fin g) := rayPlace_le N s hs hw hd hμ hε' le_rfl j
  have hα0 : α ≠ 0 := right_ne_zero_of_mul (hα ▸ one_ne_zero)
  have h1 (z : ℂ) (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo (N.rayPlace s s.strip j - 4 * μ)
      (N.rayPlace s (s.handle.tubeLength - 1 / 2) j)) :
      z.re ∈ Ioo (N.rayPlace s s.strip (.inr (τ i)) - 4 * μ)
        (1 - N.rayPlace s s.strip (.inl i) + 4 * μ) :=
    mem_Ioo_of_edgeCoord (fun j => (hx j).1.trans (hx j).2.le) hj (by positivity)
      ⟨hz.1, by linarith [hz.2, (hx' j).1, (hx' j).2]⟩
  refine (hR.isIsometricSheet hs hw hd hH hμ hε hB hj hα).exists_isCurveChart
    ⟨by linarith [hε.2], by linarith [hε.1]⟩ hset
    (fun z hz => hΩ i z ⟨by linarith [(h1 z hz).1], by linarith [(h1 z hz).2]⟩)
    (hR.isWalledStrip i).isSurfaceChart hK hα0 (fun z hz => ?_) fun z hz b h hh => ?_
  · have h2 := h1 z hz
    simp only [edgePlaces, Bool.false_eq_true, if_false, if_true, mem_ofPred_eq]
    constructor <;> linarith [h2.1, h2.2]
  · obtain ⟨h2, h3⟩ := hk' i z (by
      simpa only [hZ.q'_eq, hZ.r_eq, edgePlaces, Bool.false_eq_true, if_false, if_true] using
        h1 z hz)
    have h4 : n₁ i z = 1 := (h2 (by
      have h4 := hz.2.le.trans (hx' j).1
      rw [hZ.p_eq]
      rcases hj with rfl | rfl
      · refine .inr ?_
        simp only [edgeCoord, zeroSign, Sum.elim_inl] at h4
        simp only [edgePlaces, if_true, mem_Ici]
        linarith
      · refine .inl (.inl ?_)
        simp only [edgeCoord, zeroSign, Sum.elim_inr] at h4
        simp only [edgePlaces, Bool.false_eq_true, if_false, mem_Iic]
        linarith)).1
    rw [h3 b h hh, h4, one_mul]

omit [CompactSpace M] in
/-- The points of a strip on the axis of a handle. -/
private theorem exists_point (hR : R.HasStrips s K κ h τ v F₁ E B₁ m₁ c₁ A₁ A₁' Q)
    (hs : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d) (hH : s.handle.IsRaised H s.left s.right)
    (hμ : 0 < μ) (hε : ε < 1 / 2) {i : Fin g} {j : Fin g ⊕ Fin g}
    (hj : j = .inl i ∨ j = .inr (τ i)) {z : ℂ}
    (hz : N.rayPlace s s.strip j - 8 * μ < (edgeCoord (zeroSign j) z).re)
    (hz' : (edgeCoord (zeroSign j) z).re ≤ N.axisPlace 0 j) :
    ∃ p ≤ H.radius 0, (F₁ i z).2 = N.handle j (spacePoint (p, 0)) ∧
      ∀ r ≤ s.handle.tubeLength - 1 / 2,
        (p ≤ r ↔ (edgeCoord (zeroSign j) z).re ≤ N.rayPlace s r j) ∧
        (p ≤ s.handle.tubeLength - 1 / 2 →
          p = r + (1 - 2 * ε) / μ * ((edgeCoord (zeroSign j) z).re - N.rayPlace s r j)) := by
  have hA := (s.isCommon_axis hs hw hd o ι a b c T L).2 j
  have h1 := (AlignedField.neckTime_nonpos_iff hμ hε).2 hz'
  refine ⟨_, ?_, congrArg Prod.snd (hR.followsAxis i j hj z hz h1).1, fun r hr =>
    ⟨point_le_iff N s hs hw hd hμ hε hr j z, point_eq N s hs hw hd hμ hε hr j z⟩⟩
  rw [hH.radius_eq, ← hA.point_zero]
  exact hA.strictMono.monotone h1

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S] in
/-- The balls about the zeros are disjoint. -/
private theorem eq_of_handle_eq {j j' : Fin g ⊕ Fin g} {p p' : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ ball 0 B) (hp' : p' ∈ ball 0 B) (h : N.handle j p = N.handle j' p') :
    j = j' ∧ p = p' := by
  have hs (j) : (N.handle j).source = ball 0 B := (N.isScaled j).source_eq
  obtain rfl | hj := eq_or_ne j j'
  · exact ⟨rfl, (N.handle j).injOn (hs j ▸ hp) (hs j ▸ hp') h⟩
  · exact (disjoint_left.1 (N.disjoint hj) (.inl ((N.handle j).map_source (hs j ▸ hp)))
      (.inl (h ▸ (N.handle j').map_source (hs j' ▸ hp')))).elim

/-- **The sheets of the strips run along the rays of the handles.** -/
theorem hasRays (hR : R.HasStrips s K κ h τ v F₁ E B₁ m₁ c₁ A₁ A₁' Q)
    (hs : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d) (hH : s.handle.IsRaised H s.left s.right)
    (hK : 1 ≤ K) (hμ : μ ∈ Ioc 0 (1 / 8)) (hε : ε ∈ Ioc 0 (1 / 4)) (hB : H.radius 0 < B)
    (hZ : N.IsStripSize s Z) (hℓ : Z.ℓ ≤ 1 / 8)
    (ha' : ∀ i, a' i false = 1 ∧ a' i true = (v i)⁻¹)
    (hset : IsCurveSetting he u R.unit Ω σ P' B' d₁ foot R')
    (hΩ : ∀ i z, z.re ∈ Ioo (N.rayPlace s s.strip (.inr (τ i)) - 8 * μ)
      (1 - N.rayPlace s s.strip (.inl i) + 8 * μ) →
        F₁ i z ∈ interior Ω ∧ σ (F₁ i z).1 (F₁ i z).2 = 0)
    (hk' : ∀ i z, z.re ∈ Ioo (Z.q' (τ i) false - Z.r) (Z.q' i true + Z.r) →
      (z.re ∈ Iic (Z.p (τ i) false) ∪ Icc 0 1 ∪ Ici (Z.p i true) → n₁ i z = 1 ∧ n' i z = 1) ∧
      ∀ (b : ℂ) (h : ℍ[ℝ]), mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F₁ i) z (1 : ℂ) =
        tangentVector e (F₁ i z) h → h * k' i z b =
          -(imQ (R.unit (F₁ i z).1 (F₁ i z).2) * derivMap e σ (F₁ i z) (E i z (n₁ i z * b))))
    {ψ θ' : M → ℝ} (hσ : ∀ t y, σ t y = 0 → ψ y ≠ 0 ∨ θ' y ≠ 0 → (t, y) ∈ R.surface)
    (hψ : ∀ y, ψ y ≠ 0 → ∃ j, ∃ p ∈ closedBall 0 (H.radius 0),
      p 0 ∈ Icc (s.strip + 4) (s.right + 3 * s.room / 4 - 4) ∧ N.handle j p = y)
    {θ : M → ℝ} (hθ : N.IsEdgeFunction ((1 - 2 * ε) * (Z.ℓ / 2)) (s.right + s.room / 4)
      (s.right + s.room / 4 + 1) θ) (hθ' : ∀ y, θ' y ≠ 0 → θ y ≠ 0) :
    (stripSheets τ a' F₁ (fun i z => (derivMap e σ (F₁ i z)).comp (E i z)) k' n' S₂).HasRays he u
      R.unit σ P' B' d₁ foot 4 Z.r (4 * Z.ℓ) (1 - 2 * ε) Z.p₁
      (edgePlaces (N.rayPlace s (s.right + 3 * s.room / 4))) Z.q'
      {y | ∃ j, ∃ r : ℝ, |r - s.strip| ≤ 4 ∧ N.handle j (spacePoint (r, 0)) = y} ψ θ' := by
  have hμ0 := hμ.1
  have hε0 := hε.1
  have hε' : ε < 1 / 2 := by linarith [hε.2]
  have hc : 0 < 1 - 2 * ε := by linarith
  have hlr := s.hasLongRay
  have hℓ0 := Z.ℓ_pos
  -- the places on the rays
  have hlt : s.strip + 8 < s.right ∧ 0 < s.strip := by
    rw [FineScale.strip]
    constructor <;> linarith [hlr.add_le, hlr.lt, hlr.one_le]
  have hr {r : ℝ} (h : r ≤ s.right + 3 * s.room / 4) : r ≤ s.handle.tubeLength - 1 / 2 := by
    linarith [hlr.add_le_tubeLength]
  have hplace {r r' : ℝ} (h : r ≤ r') (h' : r' ≤ s.handle.tubeLength - 1 / 2)
      (j : Fin g ⊕ Fin g) : N.rayPlace s r j + (r' - r) * μ ≤ N.rayPlace s r' j := by
    rw [N.rayPlace_eq_add s hs hw hd h' (h.trans h') j, div_div_eq_mul_div]
    have h1 : (r' - r) * μ ≤ (r' - r) * μ / (1 - 2 * ε) := by
      rw [le_div_iff₀ hc]
      have h2 : 0 ≤ (r' - r) * μ := mul_nonneg (by linarith) hμ0.le
      nlinarith
    linarith
  have hneg {r : ℝ} (h : r ≤ s.right + 3 * s.room / 4) (j : Fin g ⊕ Fin g) :
      N.rayPlace s r j < 0 :=
    have h1 := rayPlace_le N s hs hw hd hμ0 hε' (hr h) j
    h1.1.trans_lt h1.2
  have hp₁ : s.right + s.room / 4 ≤ s.right + 3 * s.room / 4 := by linarith
  have hstrip : s.strip ≤ s.right + s.room / 4 := by linarith [hlt.1]
  -- places near the edges
  have hedge {x y : Fin g ⊕ Fin g → ℝ} {i : Fin g} {j : Fin g ⊕ Fin g}
      (hj : j = .inl i ∨ j = .inr (τ i)) {t t' : ℝ} {z : ℂ}
      (hz : (edgeCoord (zeroSign j) z).re ∈ Icc (x j + t) (y j - t')) :
      z.re ∈ Icc (edgePlaces x (τ i) false + t) (edgePlaces y (τ i) false - t') ∨
        z.re ∈ Icc (edgePlaces y i true + t') (edgePlaces x i true - t) := by
    rcases hj with rfl | rfl <;>
      simp only [edgeCoord, zeroSign, Sum.elim_inl, Sum.elim_inr, mem_Icc] at hz <;>
      simp only [edgePlaces, Bool.false_eq_true, if_false, if_true, mem_Icc]
    · exact .inr ⟨by linarith [hz.2], by linarith [hz.1]⟩
    · exact .inl ⟨by linarith [hz.1], by linarith [hz.2]⟩
  rw [hZ.r_eq, hZ.p₁_eq, hZ.q'_eq]
  refine hasRays_stripSheets ⟨by linarith, by linarith [hμ.2]⟩ ⟨by linarith, by linarith⟩
    (fun i => ⟨?_, ?_, ?_, ?_⟩) (fun i => ⟨?_, ?_⟩) (fun i z hz => ⟨?_, fun h => ?_⟩)
    (fun i s' => ?_) (fun t y h0 h => ?_) fun t y h0 h => ?_
  · simp only [edgePlaces, Bool.false_eq_true, if_false]
    linarith [hplace hstrip (hr hp₁) (.inr i), mul_nonneg (sub_nonneg.2 hstrip) hμ0.le]
  · simpa only [edgePlaces, Bool.false_eq_true, if_false] using (hneg hp₁ (.inr i)).le
  · simp only [edgePlaces, if_true]
    linarith [hneg hp₁ (.inl i)]
  · simp only [edgePlaces, if_true]
    linarith [hplace hstrip (hr hp₁) (.inl i), mul_nonneg (sub_nonneg.2 hstrip) hμ0.le]
  · simpa only [edgePlaces, Bool.false_eq_true, if_false] using (hneg le_rfl (.inr i)).le
  · simp only [edgePlaces, if_true]
    linarith [hneg le_rfl (.inl i)]
  · simp only [edgePlaces, Bool.false_eq_true, if_false, if_true] at hz
    exact (hR.mem_surface i z ⟨by linarith [hz.1], by linarith [hz.2]⟩).2.1
  · simp only [edgePlaces, Bool.false_eq_true, if_false, if_true] at hz h
    obtain ⟨j, hj, h1⟩ : ∃ j, (j = .inl i ∨ j = .inr (τ i)) ∧
        |(edgeCoord (zeroSign j) z).re - N.rayPlace s s.strip j| ≤ 4 * μ := by
      by_cases h1 : z.re < N.rayPlace s s.strip (.inr (τ i)) + 4 * μ
      · refine ⟨_, .inr rfl, _root_.abs_le.2 ?_⟩
        simp only [edgeCoord, zeroSign, Sum.elim_inr]
        constructor <;> linarith [hz.1]
      · have h2 : 1 - N.rayPlace s s.strip (.inl i) - 4 * μ < z.re :=
          not_le.1 fun h2 => h ⟨not_lt.1 h1, h2⟩
        refine ⟨_, .inl rfl, _root_.abs_le.2 ?_⟩
        simp only [edgeCoord, zeroSign, Sum.elim_inl]
        constructor <;> linarith [hz.2]
    have h1' := _root_.abs_le.1 h1
    have hr8 := hr (r := s.strip + 8) (by linarith)
    have h2 := hplace (r := s.strip) (by linarith) hr8 j
    have h3 := rayPlace_le N s hs hw hd hμ0 hε' hr8 j
    obtain ⟨p, hp, hy, h4⟩ := hR.exists_point hs hw hd hH hμ0 hε' hj (z := z) (by linarith)
      (by linarith)
    have h5 := (h4 _ hr8).1.2 (by linarith)
    have h6 := (h4 _ (hr (hstrip.trans hp₁))).2 (h5.trans hr8)
    refine ⟨j, p, ?_, hy.symm⟩
    rw [h6, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ hμ0]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans h1
  · have h1 := hplace (r := s.right + 3 * s.room / 4) (hr le_rfl) le_rfl
    have h2 : 0 < s.handle.tubeLength - 1 / 2 - (s.right + 3 * s.room / 4) := by
      linarith [hlr.add_le_tubeLength]
    have h3 := mul_pos h2 hμ0
    cases s'
    · obtain ⟨A₀, A₀', C₀, h4⟩ := hR.exists_isCurveChart hs hw hd hH hK hμ0 hε hB hZ hset hΩ hk'
        (i := τ.symm i) (j := .inr i) (.inr (by rw [τ.apply_symm_apply]))
        (α := a' (τ.symm i) false) (by simp [(ha' _).1])
      refine ⟨_, A₀, A₀', C₀, fun z hz => ?_, h4⟩
      rw [(isOpen_edge _ _ _).interior_eq]
      simp only [sheetPart, edgePlaces, Bool.false_eq_true, if_false, if_true, mem_sdiff,
        mem_ofPred_eq, edgeCoord, zeroSign, Sum.elim_inr] at hz ⊢
      have h5 : z.re ≤ N.rayPlace s (s.right + 3 * s.room / 4) (.inr i) := not_lt.1 fun h5 =>
        hz.2 ⟨h5, by linarith [hz.1.2, hneg le_rfl (.inl i)]⟩
      constructor <;> linarith [hz.1.1, h1 (.inr i)]
    · obtain ⟨A₀, A₀', C₀, h4⟩ := hR.exists_isCurveChart hs hw hd hH hK hμ0 hε hB hZ hset hΩ hk'
        (i := i) (j := .inl i) (.inl rfl) (α := a' i true) (by simp [(ha' _).2, hR.ne_zero i])
      refine ⟨_, A₀, A₀', C₀, fun z hz => ?_, h4⟩
      rw [(isOpen_edge _ _ _).interior_eq]
      simp only [sheetPart, edgePlaces, Bool.false_eq_true, if_false, if_true, mem_sdiff,
        mem_ofPred_eq, edgeCoord, zeroSign, Sum.elim_inl] at hz ⊢
      have h5 : 1 - N.rayPlace s (s.right + 3 * s.room / 4) (.inl i) ≤ z.re := not_lt.1 fun h5 =>
        hz.2 ⟨by linarith [hz.1.1, hneg le_rfl (.inr i)], h5⟩
      constructor <;> linarith [hz.1.2, h1 (.inl i)]
  · obtain ⟨j, q, hq, hq', rfl⟩ := hψ y h
    have hqB : q ∈ ball 0 B := closedBall_subset_ball hB hq
    have hq0 : s.strip < H.radius 0 := by
      have h1 := (PiLp.norm_apply_le q 0).trans (mem_closedBall_zero_iff.1 hq)
      rw [Real.norm_eq_abs] at h1
      linarith [le_abs_self (q 0), hq'.1]
    obtain ⟨i, z, hz, hzy⟩ := hR.exists_eq _ (hσ _ _ h0 (.inl h)) fun j' ⟨q₁, hq₁, h1⟩ => by
      obtain ⟨-, rfl⟩ := eq_of_handle_eq (closedBall_subset_ball (hq0.trans hB) hq₁) hqB h1
      have h2 := (PiLp.norm_apply_le q₁ 0).trans (mem_closedBall_zero_iff.1 hq₁)
      rw [Real.norm_eq_abs] at h2
      linarith [le_abs_self (q₁ 0), hq'.1]
    refine ⟨i, z, hzy, ?_⟩
    obtain ⟨j', hj', h1⟩ : ∃ j', (j' = .inl i ∨ j' = .inr (τ i)) ∧
        (edgeCoord (zeroSign j') z).re ≤ N.axisPlace 0 j' := by
      by_contra! h1
      have h2 := h1 _ (.inl rfl)
      have h3 := h1 _ (.inr rfl)
      simp only [edgeCoord, zeroSign, Sum.elim_inl, Sum.elim_inr] at h2 h3
      exact hR.notMem_closedBall i z ⟨by linarith, by linarith⟩ j
        ⟨q, hq, (congrArg Prod.snd hzy).symm⟩
    have h2 : N.rayPlace s s.strip j' < (edgeCoord (zeroSign j') z).re := by
      rcases hj' with rfl | rfl <;>
        simp only [edgeCoord, zeroSign, Sum.elim_inl, Sum.elim_inr] <;> linarith [hz.1, hz.2]
    obtain ⟨p, hp, hy, h4⟩ := hR.exists_point hs hw hd hH hμ0 hε' hj' (z := z) (by linarith) h1
    have h5 : s.strip < p := not_le.1 fun h5 =>
      h2.not_ge ((h4 _ (hr (hstrip.trans hp₁))).1.1 h5)
    obtain ⟨rfl, rfl⟩ := eq_of_handle_eq (p := spacePoint (p, 0)) (mem_ball_zero_iff.2 (by
      rw [norm_axis (by linarith)]
      exact hp.trans_lt hB)) hqB (hy.symm.trans (congrArg Prod.snd hzy))
    rw [show spacePoint (p, 0) 0 = p by simp [spacePoint]] at hq'
    have h6 : p ≤ s.right + 3 * s.room / 4 := by linarith [hq'.2]
    have h7 := (h4 _ (hr (hstrip.trans hp₁))).2 (hr h6)
    have h8 := (h4 _ (hr le_rfl)).2 (hr h6)
    have hc' : 1 - 2 * ε ∈ Ioc 0 1 := ⟨hc, by linarith⟩
    refine hedge hj' ⟨?_, ?_⟩
    · linarith [four_mul_le hc' hμ0 (by linarith [hq'.1] : 4 ≤ (1 - 2 * ε) / μ *
        ((edgeCoord (zeroSign j') z).re - N.rayPlace s s.strip j'))]
    · linarith [four_mul_le hc' hμ0 (by linarith [hq'.2] : 4 ≤ (1 - 2 * ε) / μ *
        (N.rayPlace s (s.right + 3 * s.room / 4) j' - (edgeCoord (zeroSign j') z).re))]
  · have h1 := hθ' y h
    obtain ⟨i, z, hz, hzy⟩ := hR.exists_eq _ (hσ _ _ h0 (.inr h)) fun j ⟨q, hq, h2⟩ =>
      h1 ((congrArg θ h2).symm.trans (hθ.ball_eq (closedBall_subset_closedBall hstrip hq)))
    have hzy' : (F₁ i z).2 = y := congrArg Prod.snd hzy
    refine ⟨i, z, hzy, ?_⟩
    have h2 {j : Fin g ⊕ Fin g} (hj : j = .inl i ∨ j = .inr (τ i))
        (h3 : N.rayPlace s s.strip j < (edgeCoord (zeroSign j) z).re) :
        N.rayPlace s (s.right + s.room / 4) j ≤ (edgeCoord (zeroSign j) z).re := by
      by_contra! h4
      have h5 := rayPlace_le N s hs hw hd hμ0 hε' (hr hp₁) j
      obtain ⟨p, hp, hy, h6⟩ := hR.exists_point hs hw hd hH hμ0 hε' hj (z := z) (by linarith)
        (by linarith)
      have h7 : s.strip < p := not_le.1 fun h7 => h3.not_ge ((h6 _ (hr (hstrip.trans hp₁))).1.1 h7)
      refine h1 ?_
      rw [← hzy', hy]
      refine hθ.ball_eq (mem_closedBall_zero_iff.2 ?_)
      rw [norm_axis (by linarith)]
      exact (h6 _ (hr hp₁)).1.2 h4.le
    by_cases h3 : z.re ≤ 4 * Z.ℓ / 8
    · refine .inl ⟨?_, h3⟩
      simpa [edgePlaces, edgeCoord, zeroSign] using h2 (.inr rfl) (by
        simpa [edgeCoord, zeroSign] using hz.1)
    by_cases h4 : 1 - 4 * Z.ℓ / 8 ≤ z.re
    · refine .inr ⟨h4, ?_⟩
      have h5 := h2 (.inl rfl) (by
        simp only [edgeCoord, zeroSign, Sum.elim_inl]
        linarith [hz.2])
      simp only [edgeCoord, zeroSign, Sum.elim_inl] at h5
      simp only [edgePlaces, if_true]
      linarith
    · refine (h1 (hθ.page_eq ?_)).elim
      rw [← hzy']
      refine biUnion_subset_biUnion_left (Icc_subset_Icc ?_ ?_)
        (hR.mem_slab i z ⟨by linarith, by linarith⟩)
      · nlinarith
      · nlinarith

end SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasStrips
