/-
An aligned field across which a barrier changes little.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BackPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BarrierPositive
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FasterField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatHandle
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlanePoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlowGrowth
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SmallVolume

/-!
# Faster fields and barriers

Behind the pages a barrier grows along an aligned field. If the lines are run through in a shorter
time, except near the curves and in the handles, then it changes little across the field.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.HasFlatBarrier.exists_faster`
-/

open Complex Filter Manifold MeasureTheory Metric Set Topology
open SeibergWitten.MovingPath
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {ρ r r₀ r' s B' k : ℝ}
  {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} {t : Fin g ⊕ Fin g → ℂ × ℝ → ℝ}
  {e : ℝ → ℝ} {m : Fin g ⊕ Fin g → ℝ → ℝ} {G : EuclideanSpace ℝ (Fin 3) → ℝ}
  {u : Fin g ⊕ Fin g → ℂ × ℝ → ℝ} {F₀ : ExactField o} {K C : ℝ} {f : M → ℝ}

/-- The points of the planes behind the pages lie on the lines of the curves, or in the handles. -/
theorem HasFlatBarrier.exists_of_eq_zero [T2Space M]
    (h : N.HasFlatBarrier F₀ ρ r r₀ s B' k K C φ t e m G u) (hw : 0 < w) (hμ : 0 < μ) (hρ : 0 < ρ)
    {x b : ℝ} (hx : 0 < x) (hxb : H.radius x < b) (hb : b ≤ B) {j : Fin g ⊕ Fin g}
    (hxD : μ * x < N.delay j) {η : ℝ} (hη : η ∈ Ioc 0 δ) {q : ℂ × ℝ}
    (hq : ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r₀ ^ 2) (hq0 : q.2 = 0) (hqt : -η < t j q) :
    (∃ p ∈ lineDomain η μ (-η) (N.delay j - μ * x), p.1.im = 0 ∧ N.line j p = φ j q) ∨
      ∃ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) b, p 2 = 0 ∧ N.handle j p = φ j q := by
  obtain ⟨l, E, hl, -, hE, hE'⟩ := h.isFlat.exists_linear j
  exact h.hasFlatLines.exists_line_or_handle hw hμ h.form_eq h.isFlatZero hρ
    (h.sq_add_sq_le.trans_lt h.sq_lt_one) j hl (fun p => ⟨(hE p).1, (hE p).2.1⟩) hE' hx hxb hb hxD
    (h.contDiffOn_time j) (h.fderiv_time_neg j) (h.time_line j) hη (h.mem_source hq) hq0 hqt

/-- **A faster field, across which a barrier changes little.** Its volume is small. -/
theorem HasFlatBarrier.exists_faster [T2Space M] [CompactSpace M]
    (h : N.HasFlatBarrier F₀ ρ r r₀ s B' k K C φ t e m G u) (hT : 6 < T) (hw : 0 < w) (hd : 0 ≤ d)
    (hμ : 0 < μ) (hδ : 0 < δ) (hε : ε ∈ Ioo 0 (1 / 8)) (hρ : 0 < ρ) (hK : 0 < K)
    (hA : IsClosed A) (hFA : F.handles ⊆ interior A) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hfφ : ∀ j, ∀ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r₀ ^ 2 → f (φ j q) = -zeroSign j * u j q)
    -- the number of the line
    (he : ContDiff ℝ ∞ e) {E Y : ℝ} (hE : 0 ≤ E) (heE : ∀ y, deriv e y ^ 2 ≤ E * e y)
    (hEY : 9 * μ * E * Y < 4 * K) {y : M → ℝ} (hy : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ y)
    (hyφ : ∀ j, ∀ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r₀ ^ 2 →
      y (φ j q) = flatArea (zeroSign j) ρ w q) (hY : ∀ x, F.gradient y x ⬝ᵥ F.gradient y x ≤ Y)
    -- the handles
    (hk : 0 < k) (hG : ContDiff ℝ ∞ G) {C' : ℝ} (hC' : 0 < C')
    (hGC : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B',
      H.gradient G p ⬝ᵥ H.gradient G p ≤ C' * -fderiv ℝ G p (H.vector (H.field p) p))
    (hCK : C' * k ≤ 4 * K * μ) (hB : B' ≤ B) {b : ℝ} (hbB : b < B') (hHb : H.radius 1 < b)
    (hneck : ∀ t ∈ Ioc 0 (d + 1), ∀ z : ℂ, |z.im| < H.stretch t ^ 2 →
      neckPoint w H.radius (z, t) ∈ ball 0 B)
    (hneck' : ∀ t ∈ Ioo 0 1, ∀ z : ℂ, |z.im| < H.stretch t ^ 2 →
      neckPoint w H.radius (z, t) ∈ closedBall 0 b)
    -- the points behind the pages
    {ℓ : ℝ} (hℓ : ℓ ∈ Ioo 0 (1 / 8)) (hℓδ : ℓ < δ / 2) (hr' : 0 ≤ r') (hrr : r' < r₀)
    (htr : ∀ j, ∀ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r' ^ 2 → |t j q| < 1 / 4)
    (hvol : 2 * g * (ENNReal.ofReal (4 * w * δ ^ 2 + 8 * w * δ * μ) +
      ENNReal.ofReal (μ ^ 3) * frameVolume H.frame (ball 0 B)) < 1) :
    ∃ (Φ : ℝ → ℝ) (N' : AlignedField F A H P ν ε (δ / 4) μ b), ContDiff ℝ ∞ Φ ∧
      (∀ s, |s| ≤ 1 / 4 → Φ s = s) ∧ (∀ s, deriv Φ s ∈ Ioc 0 1) ∧ N'.field = N.field ∧
      N'.form = N.form ∧ N'.line = N.line ∧ N'.delay = N.delay ∧
      (∀ j p, N'.handle j p = N.handle j p) ∧
      JoinedFrames (range fun j => N.handle j 0) N.frame N'.frame ∧ N'.HasSmallVolume ∧
      ∀ x ∈ N.back r' ℓ φ,
        IsPositiveAt (N'.field x) (N'.gradient (Φ ∘ f) x) (K • N'.field x) := by
  have hHC : H.core < b := (H.le_radius 1 zero_le_one).trans_lt hHb
  have hC : H.core < B := by linarith
  have hR (s : ℝ) (hs : s ≤ 1) : H.radius s < b :=
    (H.strictMono_radius.monotone hs).trans_lt hHb
  have hrr2 : r' ^ 2 < r₀ ^ 2 := pow_lt_pow_left₀ hrr hr' two_ne_zero
  have hD (j) : μ < N.delay j := by nlinarith [N.lt_delay j]
  -- the sets
  let V (j : Fin g ⊕ Fin g) := lineDomain (δ / 2) μ (-(δ / 2)) (N.delay j - μ / 2)
  have hV (j) : V j ⊆ lineDomain δ μ (-δ) (N.delay j) :=
    lineDomain_mono (by linarith) (by linarith) (by linarith)
  let U : Set M := (⋃ j, N.line j '' V j) ∪ ⋃ j, N.handle j '' ball 0 B'
  have hU : IsOpen U := (isOpen_iUnion fun j => N.isOpen_image_line j (isOpen_lineDomain _ _ _ _)
    (hV j)).union (isOpen_iUnion fun j => (N.handle j).isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_ball hB).trans (N.isScaled j).source_eq.ge))
  let β (s : ℝ) : ℝ := δ / 4 * Real.exp (-2 * max s 0 / μ)
  let W (j : Fin g ⊕ Fin g) : Set (ℂ × ℝ) :=
    {p | p.2 ∈ Icc (-(δ / 4)) (N.delay j - μ) ∧ |p.1.im| ≤ β p.2}
  have hW (j) : W j ⊆ V j := fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
    hp.2.trans_lt (mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _))⟩
  have hWc (j) : IsClosed (N.line j '' W j) := ((N.isLineStrip j).isCompact_image hw.ne'
    (by fun_prop) ((hW j).trans (hV j))).isClosed
  have hBc (j) : IsClosed (N.handle j '' closedBall 0 b) :=
    ((isCompact_closedBall 0 b).image_of_continuousOn ((N.handle j).continuousOn.mono
      ((closedBall_subset_ball (hbB.trans_le hB)).trans (N.isScaled j).source_eq.ge))).isClosed
  let D : Set M := (interior A)ᶜ ∪ ((⋃ j, N.line j '' W j) ∪ ⋃ j, N.handle j '' closedBall 0 b)
  have hDc : IsClosed D := isOpen_interior.isClosed_compl.union
    ((isClosed_iUnion_of_finite hWc).union (isClosed_iUnion_of_finite hBc))
  have hDU {x : M} (hx : x ∈ D) (hxU : x ∉ U) : x ∉ interior A := by
    refine hx.resolve_right fun h => hxU ?_
    exact h.imp (fun h => iUnion_mono (fun j => image_mono (hW j)) h)
      fun h => iUnion_mono (fun j => image_mono (closedBall_subset_ball hbB)) h
  -- the points behind the pages
  have hback {x : M} (hx : x ∈ N.back r' ℓ φ \ U) : ∃ j, ∃ q : ℂ × ℝ,
      ‖q.1‖ ^ 2 + q.2 ^ 2 < r₀ ^ 2 ∧ φ j q = x ∧ q.2 ≠ 0 := by
    obtain ⟨j, q, hq, rfl, hqt⟩ := N.exists_of_mem_back hT hε hℓ (fun j q hq =>
      ⟨htr j q hq, h.winding_eq j q (h.mem_source (hq.trans hrr2.le))⟩) hx.1
    have hq' := hq.trans_lt hrr2
    refine ⟨j, q, hq', rfl, fun hq0 => hx.2 ?_⟩
    have hμ2 : μ * (1 / 2) = μ / 2 := mul_one_div μ 2
    exact (h.exists_of_eq_zero hw hμ hρ one_half_pos ((hR _ (by norm_num)).trans hbB) hB
      (by linarith [hD j]) (η := δ / 2) ⟨by linarith, by linarith⟩ hq'.le hq0 (by linarith)).imp
        (fun ⟨p, hp, _, h⟩ => mem_iUnion.2 ⟨j, p, (hμ2 ▸ hp :), h⟩)
        fun ⟨p, hp, _, h⟩ => mem_iUnion.2 ⟨j, p, hp, h⟩
  have hcore {x : M} (hx : x ∉ U) (i) : x ∉ N.handle i '' closedBall 0 H.core := fun h =>
    hx (.inr (mem_iUnion.2 ⟨i, image_mono (closedBall_subset_ball (hHC.trans hbB)) h⟩))
  obtain ⟨Φ, Λ, hΦ, hΦ0, hΦ1, hΛ, hΛ1, hΛD, h1⟩ := ExactField.exists_isPositiveAt_comp
    (N := N.toExactField) hf hK
    (N.isClosed_back fun j q hq => h.mem_source (hq.trans hrr2.le)) hDc hU (fun x hx => by
      obtain h1 | h1 := hx.2
      · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 h1
        exact h.isPositiveAt_line hw hμ hδ hρ hK hf hfφ hneck hp
      · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 h1
        exact h.isPositiveAt_handle hμ hK hf hfφ hB hk hG hC' hGC hCK hp)
    (fun x hx => by
      obtain ⟨j, q, hq, rfl, hq0⟩ := hback hx
      exact h.dotProduct_pos hρ hf hfφ hC hq hq0 (hcore hx.2)) fun x hx hx1 => by
      obtain ⟨j, q, hq, rfl, hq0⟩ := hback ⟨hx.1.2, hx.2⟩
      exact h.lt_of_notMem_interior hμ hρ hf hfφ hA hFA ((hR 0 zero_le_one).trans (by linarith))
        (by linarith) hd he hE heE hEY hy (hyφ j) (hY _) hq hq0 (hDU hx.1.1 hx.2) hx1
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨Λ', hΛ', hΛΛ', hΛD', hΛv⟩ := N.toExactField.exists_faster_volume_le hDc (fun x hx h2 => by
    have h3 := N.dotProduct_self x fun j hj => hx (.inr (.inr (mem_iUnion.2
      ⟨j, image_mono (closedBall_subset_closedBall hHC.le) hj⟩)))
    simp [h2] at h3) hΛ hΛ1 hΛD (tsub_pos_of_lt hvol).ne'
  replace hΛ1 (x : M) := (hΛ1 x).trans (hΛΛ' x)
  obtain ⟨N', h2, h3, h4, h5, h6, h7⟩ := N.exists_faster hμ hd hΛ' hΛ1
    (fun x hx => hΛD' x (.inl fun h => hx (interior_subset h))) (δ' := δ / 4) (B' := b)
    (by linarith) (by linarith)
    (fun j p hp => hΛD' _ (.inr (.inr (mem_iUnion.2 ⟨j, p, ball_subset_closedBall hp, rfl⟩))))
    fun j p hp => hΛD' _ (.inr (by
      obtain h2 | h2 := le_or_gt p.2 (N.delay j - μ)
      · exact .inl (mem_iUnion.2 ⟨j, p, ⟨⟨hp.1.1.le, h2⟩, hp.2.le⟩, rfl⟩)
      · obtain ⟨z, s, hs, hz, hps, h3⟩ := N.exists_neck_eq hμ
          (lineDomain_mono (by linarith) (by linarith) le_rfl hp) (by linarith [hD j])
        have h4 := hneck' s ⟨hs, by
          by_contra! h4
          nlinarith⟩ z hz
        refine .inr (mem_iUnion.2 ⟨j, _, h4, ?_⟩)
        rw [h3]
        exact (N.line_eq_handle j z s hs hz (closedBall_subset_ball (hbB.trans_le hB) h4)).symm))
  refine ⟨Φ, N', hΦ, hΦ0, hΦ1, h2, h3, h4, h5, h6,
    N.toExactField.joinedFrames_faster hΛ' hΛ1 ?_ h7, (hΛv N'.frame N'.isFrame h7).trans ?_,
    h1 Λ' hΛΛ' N'.toExactField h2 h7⟩
  · rintro _ ⟨j, rfl⟩
    have h8 : IsOpen (N.handle j '' ball 0 b) := (N.handle j).isOpen_image_of_subset_source
      isOpen_ball ((ball_subset_ball (by linarith)).trans (N.isScaled j).source_eq.ge)
    filter_upwards [h8.mem_nhds ⟨0, mem_ball_self (H.core_pos.trans hHC), rfl⟩] with x hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact hΛD' _ (.inr (.inr (mem_iUnion.2 ⟨j, p, ball_subset_closedBall hp, rfl⟩)))
  · refine (add_le_add_left (N.frameVolume_le hw hδ hμ hneck (union_subset_union_right _
      (union_subset_union (iUnion_mono fun j => image_mono ((hW j).trans (hV j)))
        (iUnion_mono fun j => ?_)))) _).trans ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact (N.handle j).map_source ((N.isScaled j).source_eq.ge
        (closedBall_subset_ball (hbB.trans_le hB) hp))
    · rw [add_assoc, add_tsub_cancel_of_le hvol.le]

end SeibergWitten.HeegaardPlug.AlignedField
