/-
Wide curves that consist of strips, over the rays of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinearStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripRaySheets

/-!
# Strips over the rays of the handles

The surface of lines that slide slowly in a neck consists of strips between two handles. Over the
rays of the handles its wide curve is that of all discs. So near the rays one can exchange the two.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.EndAtRays.isRayCurve`: **wide curves that consist of
  strips** are explicit over the rays.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasStrips.isRayCurve`: the same for the
  strips of a surface.
-/

open Complex HeegaardFloer Metric SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {s : FineScale w d} {K κ h : ℝ} {τ : Fin g ≃ Fin g}
  {v : Fin g → ℂ} {F₁ : Fin g → ℂ → ℝ × M} {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {B₁ : Fin g → Set ℝ}
  {m₁ c₁ : Fin g → ℂ → ℝ} {A₁ A₁' Q : Fin g → ℂ → ℂ →L[ℝ] ℂ} {Z : StripSize g} {K₁ : ℝ}
  {a' : Fin g → Bool → ℂ} {G : ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
  {π₀ : ℝ × M → ℂ} {L₀ L₀' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
  {k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n₁ n₂ : Fin g → ℂ → ℂ} {S₂ : Fin g → ℂ → ℂ →L[ℝ] ℂ}
  {X : WideCurve M g}

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S] in
/-- The rays are in the balls about the zeros. -/
private theorem right_add_room_le (hH : s.handle.IsRaised H s.strip s.right) :
    s.right + s.room ≤ H.radius 0 := by
  rw [hH.radius_eq]
  linarith [s.hasLongRay.add_le_tubeLength, s.handle.tubeLength_le_core,
    s.handle.le_radius 0 le_rfl]

/-- The walls of the curve over the rays are those of all discs. -/
private theorem EndAtRays.wall_eq_ray (hR : N.EndAtRays s K e τ v F₁ E m₁ c₁) (hs : 156 ≤ s.room)
    (hw : 0 < w) (hd : 2 < d) (hε : ε ∈ Ico 0 (1 / 2)) (hμ : 0 < μ) (hB : H.radius 0 < B)
    (hH : s.handle.IsRaised H s.strip s.right) (hZ : N.IsStripSize s Z)
    (hX : IsStripCurve he u K₁ Z.r (4 * Z.ℓ) τ a' G Z.p Z.q' F₁ E m₁ c₁ A₁ A₁' Q π₀ L₀ L₀' k' n₁ n₂
      S₂ X) (i : Fin g) (e' : Bool) {r : ℝ}
    (hr : r ∈ Ioo (s.strip - 4 * (1 - 2 * ε)) (s.right + s.room)) (t : ℝ) :
    let x := edgePlaces (N.rayPlace s r) i e'
    X.m i (x, t) = -zeroSign (edgeHandle i e') * ((1 - 2 * ε) / μ * H.rate r) ∧
      X.c i (x, t) = 0 := by
  intro x
  have hl := s.hasLongRay
  have hc : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hr' : r < s.handle.tubeLength - 1 / 2 := by linarith [hr.2, hl.add_le_tubeLength]
  have hst : s.strip < s.right := (s.hasLongRay_strip hs).lt
  have hst' : s.strip = s.start + 5 * s.room / 8 := rfl
  have hr0 : r ∈ Ioo 0 B :=
    ⟨by linarith [hr.1, hε.1, hl.one_le], by linarith [hr.2, right_add_room_le hH]⟩
  have hstrip (j : Fin g ⊕ Fin g) : N.rayPlace s s.strip j - 4 * μ < N.rayPlace s r j := by
    rw [N.rayPlace_eq_add s hs hw hd hr'.le (by linarith [hl.add_le_tubeLength] :
      s.strip ≤ s.handle.tubeLength - 1 / 2) j, div_div_eq_mul_div, sub_lt_iff_lt_add, add_assoc,
      lt_add_iff_pos_right, ← sub_lt_iff_lt_add, zero_sub, lt_div_iff₀ hc]
    nlinarith [hr.1]
  have hneg (j : Fin g ⊕ Fin g) := N.rayPlace_neg hs hw hd hε hμ hr'.le j
  cases e'
  · obtain ⟨i, rfl⟩ := τ.surjective i
    have hz : (edgeCoord (zeroSign (.inr (τ i) : Fin g ⊕ Fin g)) ⟨x, t⟩).re =
        N.rayPlace s r (.inr (τ i)) := by
      simp [x, edgeCoord, zeroSign, edgePlaces]
    obtain ⟨-, h1, h2, -⟩ := (hR.followsAxis i (.inr (τ i)) (.inr rfl)).ray hs hw hd hε.2 hμ hH hr0
      hr' (by linarith [hstrip (.inr (τ i))]) hz
    obtain ⟨h3, h4⟩ := hX.wall_left i ⟨x, t⟩ (by
      rw [hZ.q'_eq, hZ.r_eq]
      exact ⟨hstrip _, hneg _⟩)
    exact ⟨h3.trans (h1.trans (by simp [edgeHandle, zeroSign])), h4.trans h2⟩
  · have hz : (edgeCoord (zeroSign (.inl i : Fin g ⊕ Fin g)) ⟨x, t⟩).re =
        N.rayPlace s r (.inl i) := by
      simp [x, edgeCoord, zeroSign, edgePlaces]
      ring
    obtain ⟨-, h1, h2, -⟩ := (hR.followsAxis i (.inl i) (.inl rfl)).ray hs hw hd hε.2 hμ hH hr0
      hr' (by linarith [hstrip (.inl i)]) hz
    obtain ⟨h3, h4⟩ := hX.wall_right i ⟨x, t⟩ (by
      rw [hZ.q'_eq, hZ.r_eq]
      have h1 := hstrip (.inl i)
      have h2 := hneg (.inl i)
      simp only [x, edgePlaces, if_true]
      constructor <;> linarith)
    exact ⟨h3.trans ((congrArg Neg.neg h1).trans (by simp [edgeHandle, zeroSign])), h4.trans h2⟩

/-- **Between the barriers the walls have a bound** that is the same for all barriers. -/
private theorem EndAtRays.wall_le (hR : N.EndAtRays s K e τ v F₁ E m₁ c₁) (hs : 156 ≤ s.room)
    (hw : 0 < w) (hd : 2 < d) (hε : ε ∈ Ico 0 (1 / 2)) (hμ : 0 < μ) (hZ : N.IsStripSize s Z)
    (hK : 8 * K ≤ Z.exchange)
    (hX : IsStripCurve he u K₁ Z.r (4 * Z.ℓ) τ a' G Z.p Z.q' F₁ E m₁ c₁ A₁ A₁' Q π₀ L₀ L₀' k' n₁ n₂
      S₂ X) (hX' : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') {i : Fin g} {x : ℝ}
    (hx : x ∈ Ioo (Z.p₁ i false) (Z.p₁ i true)) (t : ℝ) :
    |X.m i (x, t)| ≤ Z.exchange / (8 * Z.r) ∧ |X.c i (x, t)| ≤ Z.exchange / (8 * Z.r) := by
  have hl := s.hasLongRay
  have hst : s.strip < s.right := (s.hasLongRay_strip hs).lt
  have h0 {x : ℝ} (hx : |x| ≤ K / (4 * μ)) : |x| ≤ Z.exchange / (8 * Z.r) := by
    refine hx.trans ?_
    rw [hZ.r_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h1 (j : Fin g ⊕ Fin g) := N.rayPlace_add_le hs hw hd hε hμ (r := s.strip) (r' := s.right)
    le_rfl (by linarith) (by linarith [hl.add_le_tubeLength]) j
  have h2 (j : Fin g ⊕ Fin g) := N.rayPlace_add_le hs hw hd hε hμ (r := s.right)
    (r' := s.right + s.room / 4) le_rfl (by linarith) (by linarith [hl.add_le_tubeLength]) j
  have h3 (j : Fin g ⊕ Fin g) := N.rayPlace_neg hs hw hd hε hμ (r := s.right)
    (by linarith [hl.add_le_tubeLength]) j
  rw [hZ.p₁_eq] at hx
  obtain ⟨hx0, hx1⟩ : N.rayPlace s (s.right + s.room / 4) (.inr i) < x ∧
    x < 1 - N.rayPlace s (s.right + s.room / 4) (.inl i) := hx
  rcases lt_or_ge x 0 with h4 | h4
  · obtain ⟨i, rfl⟩ := τ.surjective i
    obtain ⟨h5, h6⟩ := hX.wall_left i ⟨x, t⟩ (by
      rw [hZ.q'_eq, hZ.r_eq]
      exact ⟨show N.rayPlace s s.strip (.inr (τ i)) - 4 * μ < x by
        linarith [(h1 (.inr (τ i))).1, (h2 (.inr (τ i))).1], h4⟩)
    obtain ⟨h7, h8⟩ := hR.abs_le i ⟨x, t⟩
      ⟨by linarith [(h2 (.inr (τ i))).1], by linarith [h3 (.inl i)]⟩
    exact ⟨h0 (h5 ▸ h7), h0 (h6 ▸ h8)⟩
  rcases lt_or_ge 1 x with h5 | h5
  · obtain ⟨h6, h7⟩ := hX.wall_right i ⟨x, t⟩ (by
      rw [hZ.q'_eq, hZ.r_eq]
      exact ⟨h5, show x < 1 - N.rayPlace s s.strip (.inl i) + 4 * μ by
        linarith [(h1 (.inl i)).1, (h2 (.inl i)).1]⟩)
    obtain ⟨h8, h9⟩ := hR.abs_le i ⟨x, t⟩
      ⟨by linarith [h3 (.inr (τ i))], by linarith [(h2 (.inl i)).1]⟩
    exact ⟨h0 (h6 ▸ (abs_neg _).trans_le h8), h0 (h7 ▸ h9)⟩
  · obtain ⟨D₀, m₀, c₀, h6⟩ := hX'.exists_isSlowWall
    obtain ⟨h7, h8⟩ := ((h6 i).1.isThinWall t).page ⟨h4, h5⟩
    have h9 := (abs_nonneg _).trans (h0 (hR.abs_le i ⟨x, t⟩
      ⟨by linarith [h3 (.inr (τ i))], by linarith [h3 (.inl i)]⟩).1)
    change X.m i (x, t) = 0 at h7
    change X.c i (x, t) = 0 at h8
    rw [h7, h8, abs_zero]
    exact ⟨h9, h9⟩

/-- **Wide curves that consist of strips are explicit over the rays** of the handles. -/
theorem EndAtRays.isRayCurve (hR : N.EndAtRays s K e τ v F₁ E m₁ c₁) (hs : 156 ≤ s.room)
    (hw : 0 < w) (hd : 2 < d) (hε : ε ∈ Ico 0 (1 / 2)) (hμ : 0 < μ) (hB : H.radius 0 < B)
    (hH : s.handle.IsRaised H s.strip s.right) (hZ : N.IsStripSize s Z) (hℓ : 8 * Z.ℓ ≤ 1)
    (hK : 8 * K ≤ Z.exchange)
    (hX : IsStripCurve he u K₁ Z.r (4 * Z.ℓ) τ a' G Z.p Z.q' F₁ E m₁ c₁ A₁ A₁' Q π₀ L₀ L₀' k' n₁ n₂
      S₂ X) (ha : ∀ i, a' i false = 1 ∧ a' i true = (v i)⁻¹) {K₃ : ℝ} {p' : Fin g → ℂ}
    {x q : Fin g → Bool → ℝ} (hF : AreStrips he X.v K₃ κ h Z.r τ p' x q Z.q' F₁ E B₁ m₁ c₁
      A₁ A₁' Q)
    (hX' : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') {p : Fin g → ℂ} {K₂ : ℝ}
    (hG : IsPageFrame τ p (4 * Z.ℓ) K₂ a' G)
    (hS : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t b, G x (X.S (x, t) b) = -(I • deriv G x b)) :
    N.IsRayCurve s Z he u X := by
  have hl := s.hasLongRay
  have hq (j : Fin g ⊕ Fin g) := N.rayPlace_neg hs hw hd hε hμ (r := s.right + 3 / 4 * s.room)
    (by linarith [hl.add_le_tubeLength]) j
  have hq' (j : Fin g ⊕ Fin g) := N.rayPlace_neg hs hw hd hε hμ (r := s.strip)
    (by linarith [hl.add_le_tubeLength, (s.hasLongRay_strip hs).lt]) j
  have h0 (i : Fin g) : Z.q' i false ≤ 0 ∧ 1 ≤ Z.q' i true := by
    rw [hZ.q'_eq]
    simp only [edgePlaces, if_true, Bool.false_eq_true, if_false]
    exact ⟨(hq' _).le, by linarith [hq' (.inl i)]⟩
  have h1 : N.HasRaySheets s (4 * Z.ℓ) X.σ X.v (stripSheets τ a' F₁
      (fun i z => (derivMap e X.σ (F₁ i z)).comp (E i z)) k' n₂ S₂) := by
    have hr := Z.r_pos
    refine hR.hasRaySheets hs hw hd hε hμ hB hH ⟨by linarith [Z.ℓ_pos], by linarith⟩ ha
      (fun i e' z hz => ?_) fun i e' z hz => ?_ <;> rw [← hZ.r_eq, ← hZ.q'_eq] at hz
    · obtain ⟨h1, h2⟩ := re_mem_of_mem_sheetPart (τ := τ) hr (by linarith) h0 hz
      exact (hX.zero _ z ⟨by linarith, by linarith⟩).2
    · intro j hz' b q hq
      obtain ⟨-, h1, -, h2⟩ := hX.factor j z (re_mem_of_mem_sheetPart hr (by linarith) h0 hz)
      have h3 := h2 b q hq
      rwa [(h1 (by
        rw [hZ.p_eq]
        exact hz'.elim (fun h => .inl (.inl h)) .inr)).1, one_mul] at h3
  have h2 (i : Fin g) : IsSurfaceChart he X.v K₃ {z | z.re ∈ Ioo (Z.q' (τ i) false - 2 * Z.r)
      (Z.q' i true + 2 * Z.r)} (F₁ i) (E i) (A₁ i) (A₁' i) (Q i) := by
    have h2 := (hF.isWalledStrip i).isSurfaceChart
    rwa [sub_sub_cancel] at h2
  refine h1.isRayCurve (by rw [← hZ.r_eq, ← hZ.q'_eq]; exact hX.isJoined) (fun i => ?_)
    (fun t y _ hy j => ?_) (fun x hx t b => hG.potential_smul_I (hS x hx t) b)
    (fun t y i _ _ b => hX.apply_smul_I h2 hX'.isCurveSetting hG.smul_I Z.r_pos (by linarith)
      h0 (t, y) b)
    (fun i x hx t => hR.wall_le hs hw hd hε hμ hZ hK hX hX' hx t)
    fun i e' x hx t => N.wall_eq_rate hs hw hd hε hμ (W := fun x => X.m i (x, t))
      (V := fun x => X.c i (x, t)) (by fun_prop) (by fun_prop)
      (fun r hr => hR.wall_eq_ray hs hw hd hε hμ hB hH hZ hX i e' hr t) (fun x => ?_) hx
  · simp only [edgePlaces, if_true, Bool.false_eq_true, if_false]
    exact ⟨(hq _).le, by linarith [hq (.inl i)]⟩
  · obtain ⟨i, hi⟩ := hX.exists_eq (t, y) (Ioo_subset_Icc_self hy)
    have h3 (j : Fin g ⊕ Fin g) := N.axisPlace_zero_neg (by linarith) hε.2 hμ j
    have h4 := hR.notMem_closedBall i (π₀ (t, y))
      ⟨(h3 _).trans hy.1, by linarith [hy.2, h3 (.inl i)]⟩ j
    rw [hi] at h4
    exact fun h5 => h4 (image_mono ((ball_subset_ball (right_add_room_le hH)).trans
      ball_subset_closedBall) h5)
  · have h2 := hX.wall_behind i x t
    rwa [hZ.q'_eq, hZ.r_eq] at h2

/-- **The wide curves of surfaces that consist of strips** are explicit over the rays. -/
theorem SolvableSurface.HasStrips.isRayCurve {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
    {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁}
    (hR : R.HasStrips s K κ h τ v F₁ E B₁ m₁ c₁ A₁ A₁' Q) (hs : 156 ≤ s.room) (hw : 0 < w)
    (hd : 2 < d) (hε : ε ∈ Ico 0 (1 / 2)) (hμ : 0 < μ) (hB : H.radius 0 < B)
    (hH : s.handle.IsRaised H s.strip s.right) (hZ : N.IsStripSize s Z) (hℓ : 8 * Z.ℓ ≤ 1)
    (hK : 8 * K ≤ Z.exchange)
    (hX : IsStripCurve he u K₁ Z.r (4 * Z.ℓ) τ a' G Z.p Z.q' F₁ E m₁ c₁ A₁ A₁' Q π₀ L₀ L₀' k' n₁ n₂
      S₂ X) (ha : ∀ i, a' i false = 1 ∧ a' i true = (v i)⁻¹) (hv : X.v = R.unit)
    (hX' : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') {p : Fin g → ℂ} {K₂ : ℝ}
    (hG : IsPageFrame τ p (4 * Z.ℓ) K₂ a' G)
    (hS : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t b, G x (X.S (x, t) b) = -(I • deriv G x b)) :
    N.IsRayCurve s Z he u X :=
  hR.endAtRays.isRayCurve hs hw hd hε hμ hB hH hZ hℓ hK hX ha
    (by rw [hv, hZ.r_eq, hZ.q'_eq]; exact hR.toAreStrips) hX' hG hS

end SeibergWitten.HeegaardPlug.AlignedField
