/-
Strips of sliding lines end at the rays of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AxisRays
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HasStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayPlaces

/-!
# Strips that end at the rays

A surface of lines that slide slowly in a neck consists of strips between two handles. Behind their
edges the strips go on along the rays of the handles. There the functions on the strips are the same
as those on the wide strips of holomorphic discs.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.EndAtRays`: strips that follow the axes of the handles.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasStrips.endAtRays`: the strips of a
  surface.
* `SeibergWitten.HeegaardPlug.AlignedField.EndAtRays.freeze`: strips that do not move.
* `SeibergWitten.HeegaardPlug.AlignedField.EndAtRays.hasRaySheets`: **the strips end at the rays**.
-/

open Complex HeegaardFloer Manifold Metric SeibergWitten.VortexSurface Set
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {s : FineScale w d} {K : ℝ} {τ : Fin g ≃ Fin g} {v : Fin g → ℂ} {F₁ : Fin g → ℂ → ℝ × M}
  {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {m₁ c₁ : Fin g → ℂ → ℝ} {ℓ : ℝ} {a' : Fin g → Bool → ℂ}
  {k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n' : Fin g → ℂ → ℂ} {S₂ : Fin g → ℂ → ℂ →L[ℝ] ℂ}
  {σ : ℝ → M → ℍ[ℝ]} {v' : ℝ → M → Fin 3 → ℝ}

/-- The handle of an edge is at one end of its strip. -/
theorem edgeHandle_eq (i : Fin g) (s : Bool) : edgeHandle i s = .inl (stripIndex τ i s) ∨
    edgeHandle i s = .inr (τ (stripIndex τ i s)) := by
  cases s <;> simp [edgeHandle, stripIndex]

/-- **The strips `F₁ i` end at the rays of the handles**: behind their edges they follow the axes.
Before the axes they are not near the zeros of the field, and before the barriers their walls have
the bound `K / (4 * μ)`. -/
structure AlignedField.EndAtRays (N : AlignedField F A H P ν ε δ μ B) (s : FineScale w d) (K : ℝ)
    (e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y) (τ : Fin g ≃ Fin g) (v : Fin g → ℂ)
    (F₁ : Fin g → ℂ → ℝ × M) (E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]) (m₁ c₁ : Fin g → ℂ → ℝ) : Prop where
  ne_zero (i : Fin g) : v i ≠ 0
  notMem_closedBall (i : Fin g) (z : ℂ) (hz : z.re ∈ Ioo (N.axisPlace 0 (.inr (τ i)))
    (1 - N.axisPlace 0 (.inl i))) (j : Fin g ⊕ Fin g) :
    (F₁ i z).2 ∉ N.handle j '' closedBall 0 (H.radius 0)
  abs_le (i : Fin g) (z : ℂ) (hz : z.re ∈ Icc (N.rayPlace s s.right (.inr (τ i)))
    (1 - N.rayPlace s s.right (.inl i))) : |m₁ i z| ≤ K / (4 * μ) ∧ |c₁ i z| ≤ K / (4 * μ)
  frame_eq (j : Fin g ⊕ Fin g) (r : ℝ) (hr : r ∈ Icc 0 (H.radius 0)) (k : Fin 3) :
    e k (N.handle j (spacePoint (r, 0))) = N.frame k (N.handle j (spacePoint (r, 0)))
  followsAxis (i : Fin g) (j : Fin g ⊕ Fin g) (hj : j = .inl i ∨ j = .inr (τ i)) :
    N.FollowsAxis (s.axis o ι a b c T L j) j (j.elim (fun _ => v i) fun _ => 1)
      (N.rayPlace s s.strip j - 8 * μ) (F₁ i) (E i) (m₁ i) (c₁ i)

/-- The strips of a surface end at the rays. -/
theorem AlignedField.SolvableSurface.HasStrips.endAtRays [MeasurableSpace M] [BorelSpace M]
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
    {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁} {κ h : ℝ} {B₁ : Fin g → Set ℝ}
    {A₁ A₁' Q : Fin g → ℂ → ℂ →L[ℝ] ℂ} (hR : R.HasStrips s K κ h τ v F₁ E B₁ m₁ c₁ A₁ A₁' Q) :
    N.EndAtRays s K e τ v F₁ E m₁ c₁ where
  ne_zero := hR.ne_zero
  notMem_closedBall := hR.notMem_closedBall
  abs_le := hR.abs_le
  frame_eq := hR.frame_eq
  followsAxis := hR.followsAxis

/-- The strips at one time, continued to all times, end at the rays, too. -/
theorem AlignedField.EndAtRays.freeze (hR : N.EndAtRays s K e τ v F₁ E m₁ c₁) (r : ℝ) :
    N.EndAtRays s K e τ v (fun i z => ((1 - 2 * ε) * z.im, (F₁ i ⟨z.re, r⟩).2))
      (fun i z => E i ⟨z.re, r⟩) (fun i z => m₁ i ⟨z.re, r⟩) fun i z => c₁ i ⟨z.re, r⟩ where
  ne_zero := hR.ne_zero
  notMem_closedBall i z := hR.notMem_closedBall i ⟨z.re, r⟩
  abs_le i z := hR.abs_le i ⟨z.re, r⟩
  frame_eq := hR.frame_eq
  followsAxis i j hj z hz hz' := by
    obtain ⟨h1, h2, h3, h4⟩ := hR.followsAxis i j hj ⟨z.re, r⟩ hz hz'
    exact ⟨Prod.ext rfl (congrArg Prod.snd h1 :), h2, h3, h4⟩

/-- **The sheets of strips end at the rays of the handles.** -/
theorem AlignedField.EndAtRays.hasRaySheets [T2Space M] [RiemannSurface S]
    (hR : N.EndAtRays s K e τ v F₁ E m₁ c₁) (hs : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d)
    (hε : ε ∈ Ico 0 (1 / 2)) (hμ : 0 < μ) (hB : H.radius 0 < B)
    (hH : s.handle.IsRaised H s.strip s.right) (hℓ : ℓ ∈ Ioc 0 (1 / 2))
    (ha' : ∀ i, a' i false = 1 ∧ a' i true = (v i)⁻¹)
    (hσ : ∀ i s', ∀ z ∈ sheetPart (4 * μ) ℓ (edgePlaces (N.rayPlace s s.strip)) i s',
      σ (F₁ (stripIndex τ i s') z).1 (F₁ (stripIndex τ i s') z).2 = 0)
    (hk' : ∀ i s', ∀ z ∈ sheetPart (4 * μ) ℓ (edgePlaces (N.rayPlace s s.strip)) i s',
      let j := stripIndex τ i s'
      z.re ∈ Iic (N.axisPlace 0 (.inr (τ j))) ∪ Ici (1 - N.axisPlace 0 (.inl j)) →
      ∀ (b : ℂ) (h : ℍ[ℝ]), mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F₁ j) z (1 : ℂ) =
        tangentVector e (F₁ j z) h → h * k' j z b =
          -(imQ (v' (F₁ j z).1 (F₁ j z).2) * derivMap e σ (F₁ j z) (E j z b))) :
    N.HasRaySheets s ℓ σ v'
      (stripSheets τ a' F₁ (fun i z => (derivMap e σ (F₁ i z)).comp (E i z)) k' n' S₂) := by
  have hc : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hL := s.hasLongRay
  have hL1 := hL.add_le_tubeLength
  have hL2 := H.tubeLength_le_core.trans (H.le_radius 0 le_rfl)
  rw [hH.tubeLength_eq] at hL2
  have hstrip : s.strip = s.start + 5 * s.room / 8 := rfl
  have h0 : s.strip < s.right := (s.hasLongRay_strip hs).lt
  have h1 : 0 < s.strip - 4 * (1 - 2 * ε) := by linarith [hL.one_le, hε.1]
  -- the places on the ray
  have hplace {r r' : ℝ} (hr : r ≤ s.right + s.room) (hr' : r' ≤ s.right + s.room)
      (j : Fin g ⊕ Fin g) : N.rayPlace s r j = N.rayPlace s r' j + μ / (1 - 2 * ε) * (r - r') := by
    rw [N.rayPlace_eq_add s hs hw hd (r' := r') (by linarith) (by linarith) j]
    field_simp
  have haxis (j : Fin g ⊕ Fin g) : N.axisPlace 0 j < 0 := by
    rw [axisPlace, Pi.zero_apply, mul_zero, zero_sub]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (N.delay_pos hμ (by linarith) j)) hc
  have hle {r : ℝ} (hr : r ≤ s.right + s.room) (j : Fin g ⊕ Fin g) :
      N.rayPlace s r j ≤ N.axisPlace 0 j := by
    have h2 := (s.point_invFun (o := o) (ι := ι) (a := a) (b := b) (c := c) (T := T) (L := L) hs hw
      hd (r := r) (by linarith) j).2
    rw [rayPlace, axisPlace, axisPlace]
    gcongr
    exact h2
  have hpos : 0 < μ / (1 - 2 * ε) := div_pos hμ hc
  refine ⟨fun i s' r hr t => ?_, fun i s' z hz hz' => ?_⟩
  · intro j z y
    have hj := edgeHandle_eq (τ := τ) i s'
    have hz : (edgeCoord (zeroSign j) z).re = N.rayPlace s r j := by
      rw [re_edgeCoord_edgeHandle]
      cases s' <;> simp [z, j, edgePlaces, edgeHandle]
    have h2 : N.rayPlace s s.strip j - 4 * μ < N.rayPlace s r j := by
      rw [hplace (r := r) (r' := s.strip) hr.2.le (by linarith) j]
      have h3 : μ / (1 - 2 * ε) * (-(4 * (1 - 2 * ε))) < μ / (1 - 2 * ε) * (r - s.strip) :=
        mul_lt_mul_of_pos_left (by linarith [hr.1]) hpos
      have h4 : μ / (1 - 2 * ε) * (-(4 * (1 - 2 * ε))) = -(4 * μ) := by field_simp
      linarith
    have h3 : z ∈ sheetPart (4 * μ) ℓ (edgePlaces (N.rayPlace s s.strip)) i s' := by
      rw [mem_sheetPart_edgePlaces, hz]
      exact ⟨h2, ((hle hr.2.le j).trans_lt (haxis j)).trans hℓ.1⟩
    have h4 : (1 - 2 * ε) * z.im = t := mul_div_cancel₀ t hc.ne'
    have h5 : r ∈ Ioo 0 B := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h6 : r < s.handle.tubeLength - 1 / 2 := by linarith [hr.2]
    obtain ⟨h7, -⟩ := (hR.followsAxis _ j hj).ray hs hw hd hε.2 hμ hH h5 h6 (by linarith) hz
    rw [h4] at h7
    refine ⟨h3, h7, ?_, fun b => ?_⟩
    · have h8 := hσ i s' z h3
      rwa [h7] at h8
    · have h8 : (j.elim (fun _ => v (stripIndex τ i s')) fun _ => 1) *
          (a' (stripIndex τ i s') s' * b) = b := by
        cases s'
        · simp [j, edgeHandle, stripIndex, (ha' _).1]
        · simp [j, edgeHandle, stripIndex, (ha' _).2, mul_inv_cancel_left₀ (hR.ne_zero i)]
      have h9 := (hR.followsAxis _ j hj).isRayLift hs hw hd hε.2 hμ hH h5 h6 (by linarith) hz
        (hR.frame_eq j r ⟨h5.1.le, by linarith [hr.2]⟩) h8 (v := v') (σ := σ)
        (L' := k' (stripIndex τ i s') z (a' (stripIndex τ i s') s' * b)) (hk' i s' z h3 (by
          have h10 := hle hr.2.le j
          rw [← hz, re_edgeCoord_edgeHandle] at h10
          cases s'
          · left
            simpa [j, edgeHandle, stripIndex] using h10
          · right
            have h11 : 1 - z.re ≤ N.axisPlace 0 (.inl i) := by simpa [j, edgeHandle] using h10
            change 1 - N.axisPlace 0 (.inl i) ≤ z.re
            linarith) _)
      rw [h4] at h9
      exact h9
  · set j := edgeHandle i s' with hj0
    have hj := edgeHandle_eq (τ := τ) i s'
    obtain ⟨x, hx⟩ : ∃ x, x = (edgeCoord (zeroSign j) z).re := ⟨_, rfl⟩
    have h2 := mem_sheetPart_edgePlaces.1 hz
    rw [← hj0, ← hx] at h2
    have h3 : x = if s' then 1 - z.re else z.re := hx.trans (re_edgeCoord_edgeHandle i s' z)
    have h4 : x ≤ 0 := by
      by_contra h4
      refine hz' ?_
      cases s' <;> simp only [if_true, Bool.false_eq_true, if_false] at h3 <;>
        constructor <;> linarith [h2.2, hℓ.2]
    rcases lt_or_ge x (N.rayPlace s (s.right + s.room) j) with h5 | h5
    · left
      obtain ⟨r, hr⟩ : ∃ r, r = s.right + s.room + (1 - 2 * ε) / μ *
        (x - N.rayPlace s (s.right + s.room) j) := ⟨_, rfl⟩
      have h6 : r < s.right + s.room := by
        have h7 := mul_neg_of_pos_of_neg (div_pos hc hμ) (sub_neg_of_lt h5)
        linarith
      have h7 : N.rayPlace s r j = x := by
        rw [hplace h6.le le_rfl, hr]
        field_simp
        ring
      have h8 : s.strip - 4 * (1 - 2 * ε) < r := by
        rw [← h7, hplace h6.le (r' := s.strip) (by linarith)] at h2
        have h8 : μ / (1 - 2 * ε) * (-(4 * (1 - 2 * ε))) < μ / (1 - 2 * ε) * (r - s.strip) := by
          have h4 : μ / (1 - 2 * ε) * (-(4 * (1 - 2 * ε))) = -(4 * μ) := by field_simp
          linarith [h2.1]
        linarith [lt_of_mul_lt_mul_left h8 hpos.le]
      refine ⟨r, ⟨h8, h6⟩, ?_⟩
      obtain ⟨h9, -⟩ := (hR.followsAxis _ j hj).ray hs hw hd hε.2 hμ hH (r := r)
        ⟨by linarith, by linarith⟩ (by linarith) (by linarith [h2.1]) (hx.symm.trans h7.symm)
      exact (congrArg Prod.snd h9).symm
    · right
      have h6 (j : Fin g ⊕ Fin g) : N.rayPlace s (s.right + 3 / 4 * s.room) j ≤
          N.rayPlace s (s.right + s.room) j := by
        rw [hplace (r' := s.right + s.room) (by linarith) le_rfl]
        have h7 : μ / (1 - 2 * ε) * (s.right + 3 / 4 * s.room - (s.right + s.room)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)
        linarith
      have h7 (j : Fin g ⊕ Fin g) : N.rayPlace s (s.right + 3 / 4 * s.room) j < 0 :=
        (hle (by linarith) j).trans_lt (haxis j)
      refine ⟨?_, ?_⟩
      · rcases le_or_gt x (N.axisPlace 0 j) with h8 | h8
        · -- on the axis
          have hA := (s.isCommon_axis hs hw hd o ι a b c T L).2 j
          have h9 := (neckTime_nonpos_iff (N := N) hμ hε.2).2 (hx ▸ h8)
          obtain ⟨h10, -⟩ := hR.followsAxis _ j hj z (by rw [← hx]; linarith [h2.1]) h9
          have h11 := N.point_rayPlace s hs hw hd hε.2 hμ.ne' (r := s.right + s.room)
            (by linarith) j
          have h12 : s.right + s.room ≤ (s.axis o ι a b c T L j).point (N.neckTime j z) := by
            refine h11.symm.trans_le (hA.strictMono.monotone ?_)
            rw [neckTime, ← hx]
            gcongr
          have h13 := hA.strictMono.monotone h9
          rw [hA.point_zero, ← hH.radius_eq] at h13
          rintro i' ⟨q, hq, hq'⟩
          exact N.axis_notMem_ball (norm_nonneg q)
            ⟨(mem_ball_zero_iff.1 hq).trans_le h12, h13.trans_lt hB⟩ i' j
            ⟨q, mem_closedBall_zero_iff.2 le_rfl, hq'.trans (congrArg Prod.snd h10)⟩
        · refine fun i' h9 => hR.notMem_closedBall _ z ?_ i' (image_mono
            (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) h9)
          cases s' <;> simp only [j, edgeHandle, stripIndex, if_true, Bool.false_eq_true, if_false,
            τ.apply_symm_apply] at h3 h8 ⊢ <;> constructor <;>
            linarith [haxis (.inl i), haxis (.inr i), haxis (.inl (τ.symm i)), haxis (.inr (τ i))]
      · have h8 := h6 j
        have h9 := h7 (.inl i)
        have h10 := h7 (.inr i)
        cases s' <;> simp only [j, edgeHandle, edgePlaces, if_true, Bool.false_eq_true, if_false]
          at h3 h5 h8 ⊢ <;> constructor <;> linarith

end SeibergWitten.HeegaardPlug
