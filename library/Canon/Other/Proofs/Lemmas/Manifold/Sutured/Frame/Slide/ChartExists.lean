import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.StripWrap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.PushAcross
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.BaseWitness
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.SheetEquation
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.SquareTubeExists
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The slide chart of a finger and a square

The finger wrapped by a strip and joined to the tube about the part of a square under its top arc
is a slide chart: the squares are rays leaning left, the sutures are lines beyond `y = 3 / 2`, the
top arc is the profile and ends at `y = 2`.

## Main results

* `Canon.Sutured.connectedComponentIn_fingerRay`
* `Canon.Sutured.Frame.IsSquareTube.exists_slideBox`
* `Canon.Sutured.Frame.IsFingerChart.exists_slideChart`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}

section Joined

variable {F : Frame O P} {φ : N → ℂ} {i : Fin F.card} {M : Finset ℂ} {Lv : Finset ℝ}
  {e f' f : OpenPartialHomeomorph (ℂ × ℝ) N} {v : ℂ} {T c : ℝ} {W D A₀ : Set N} {a : ℝ → ℝ}
  {c₁ η r δ τ : ℝ} {C : Finset ℝ} {Λ : ℝ} {p : ℂ → ℂ} {κ ψ : ℝ → ℝ} {cap : ℝ → ℝ → ℝ}
  {A : ℂ ≃L[ℝ] ℂ} {m : ℂ → ℝ}

/-- The core, the other cores and the discs in a joined chart. -/
private theorem joined_core_disc
    (he : F.IsFingerChart φ i M Lv e) (hsq : F.IsSquareTube φ e v T c W D A₀ a c₁ η r δ τ C f')
    (hf : F.IsJoinedChart φ v T c a η r δ e f' Λ p κ ψ cap f) (hc : 0 < c) (hT : 0 < T)
    (hcap : ∀ m, 0 < m → ∀ x, (0 < cap m x ↔ 0 < x) ∧ (cap m x = 0 ↔ x = 0))
    (hA : ∀ z, ‖A z‖ ≤ 1 → |z.re| < 1 / 4 ∧ |z.im| < 1) (hm : ∀ w ∈ M, 0 < m w)
    (hcore : ∀ z, |z.im| < 4 → (‖p z‖ ≤ 1 ↔ ‖A z‖ ≤ 1) ∧ (‖p z‖ = 1 ↔ ‖A z‖ = 1))
    (hray : ∀ z, |z.im| < 4 → 1 ≤ ‖p z‖ → ∀ w ∈ M,
      (p z / (‖p z‖ : ℂ) = w ↔ 0 < z.im ∧ z.re = -m w * z.im))
    {q : ℂ × ℝ} (hq : q ∈ slideBox Λ) (hq0 : 0 ≤ q.2) :
    ((0 ≤ F.core i (f q) ↔ ‖A q.1‖ ≤ 1) ∧ (F.core i (f q) = 0 ↔ ‖A q.1‖ = 1)) ∧
      (∀ j ≠ i, F.core j (f q) < 0) ∧
      (f q ∈ discSet P F.core F.disc ↔
        1 ≤ ‖A q.1‖ ∧ 0 < q.1.im ∧ ∃ w ∈ M.image m, q.1.re = -w * q.1.im) := by
  have hre : |q.1.re| < Λ + 1 := hq.1.trans_lt (lt_add_one Λ)
  have him : |q.1.im| < 4 := hq.2.1.trans_lt (by norm_num)
  have hcap0 : ∀ {n : ℝ}, 0 < n → 0 ≤ cap n q.2 := fun {n} hn => by
    rcases hq0.lt_or_eq with h | h
    · exact ((hcap n hn q.2).1.2 h).le
    · exact ((hcap n hn q.2).2.2 h.symm).ge
  rcases lt_or_ge q.1.re (3 / 2) with h | h
  · obtain ⟨hbox, -⟩ := hf.finger_mem q hre him
    have hδ := hsq.small.1
    have h0 : 0 ≤ c * cap (T / c + δ / 2) q.2 := mul_nonneg hc.le (hcap0 (by positivity))
    rw [hf.eq_finger q hre him h]
    obtain ⟨h1, h2⟩ := he.core_iff _ hbox h0
    refine ⟨⟨h1.trans (hcore _ him).1, h2.trans (hcore _ him).2⟩,
      fun j hj => he.core_neg j hj _ hbox h0, (he.disc_iff _ hbox h0).trans ?_⟩
    have hge : 1 ≤ ‖p q.1‖ ↔ 1 ≤ ‖A q.1‖ := by
      constructor <;> intro hh <;> by_contra hlt <;> rw [not_le] at hlt
      · exact ((hcore _ him).2.not.2 hlt.ne) (le_antisymm ((hcore _ him).1.2 hlt.le) hh)
      · exact ((hcore _ him).2.not.1 hlt.ne) (le_antisymm ((hcore _ him).1.1 hlt.le) hh)
    constructor
    · rintro ⟨hn, hM⟩
      exact ⟨hge.1 hn, ((hray _ him hn _ hM).1 rfl).1, _, Finset.mem_image_of_mem m hM,
        ((hray _ him hn _ hM).1 rfl).2⟩
    · rintro ⟨hn, him', w', hw', hre'⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hw'
      refine ⟨hge.2 hn, ?_⟩
      exact ((hray _ him (hge.2 hn) w hw).2 ⟨him', hre'⟩).symm ▸ hw
  · obtain ⟨hbox, hκ, hψ, hpos⟩ := hf.square_mem q hre him (by linarith)
    rw [hf.eq_square q hre him (by linarith)]
    set G := squareCoordinates κ ψ cap (fun Y => a Y + δ / 2) q
    have hG0 : 0 ≤ G.1.im := by simpa [G, squareCoordinates] using hcap0 hpos
    have hcore' : ∀ j, F.core j (f' G) < 0 :=
      hsq.core_neg G hbox hG0 (by simpa [G, squareCoordinates] using hκ)
    have hA1 : 1 < ‖A q.1‖ := by
      by_contra! hle
      linarith [(hA _ hle).1, le_abs_self q.1.re]
    refine ⟨⟨iff_of_false (hcore' i).not_ge hA1.not_ge, iff_of_false (hcore' i).ne hA1.ne'⟩,
      fun j _ => hcore' j, iff_of_false (hsq.off_discs G hbox hG0 hψ.ne') ?_⟩
    rintro ⟨-, him', w', hw', hre'⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hw'
    nlinarith [mul_pos (hm w hw) him']

/-- The sutures in a joined chart. -/
private theorem joined_suture
    (he : F.IsFingerChart φ i M Lv e) (hsq : F.IsSquareTube φ e v T c W D A₀ a c₁ η r δ τ C f')
    (hf : F.IsJoinedChart φ v T c a η r δ e f' Λ p κ ψ cap f) (hT : 0 < T) (hc : 0 < c)
    (hcap : ∀ m, 0 < m → cap m 0 = 0) {q : ℂ × ℝ} (hq : q ∈ slideBox Λ) (hq0 : q.2 = 0) :
    P.sign (f q) = 0 ↔ κ q.1.re ∈ C := by
  have hre : |q.1.re| < Λ + 1 := hq.1.trans_lt (lt_add_one Λ)
  have him : |q.1.im| < 4 := hq.2.1.trans_lt (by norm_num)
  rcases lt_or_ge q.1.re (3 / 2) with h | h
  · rw [hf.eq_finger q hre him h]
    refine iff_of_false (he.off_sutures _ (hf.finger_mem q hre him).1 ?_) fun hC => ?_
    · have hδ := hsq.small.1
      simp [hq0, hcap (T / c + δ / 2) (by positivity)]
    · linarith [(hsq.sutures_between _ hC).1, hf.progress.2.2.2.2 _ h.le]
  · obtain ⟨hbox, -, -, hpos⟩ := hf.square_mem q hre him (by linarith)
    rw [hf.eq_square q hre him (by linarith), hsq.suture_iff _ hbox
      (by simp [squareCoordinates, hq0, hcap _ hpos])]
    simp [squareCoordinates]

/-- A point of the finger at the core on the edge or the sheet is in a joined chart. -/
private theorem joined_mem
    (hsq : F.IsSquareTube φ e v T c W D A₀ a c₁ η r δ τ C f')
    (hf : F.IsJoinedChart φ v T c a η r δ e f' Λ p κ ψ cap f) (hΛ : 4 ≤ Λ) (hc : 0 < c)
    (hT : 0 < T) (hTc : T / c < 1)
    (hcap : ∀ m, 0 < m → ∀ x ∈ Icc 0 m, cap m x = x)
    (hA : ∀ z, ‖A z‖ ≤ 1 → |z.re| < 1 / 4 ∧ |z.im| < 1)
    (hcore : ∀ z, |z.im| < 4 → (‖p z‖ ≤ 1 ↔ ‖A z‖ ≤ 1) ∧ (‖p z‖ = 1 ↔ ‖A z‖ = 1))
    (hcov : Metric.closedBall 0 1 ⊆ p '' {z | |z.im| < 4})
    {w : ℂ × ℝ} (hw1 : ‖w.1‖ ≤ 1) (hw2 : w.2 ∈ Icc 0 T) :
    e w ∈ f '' slideBox Λ := by
  obtain ⟨z, hz, hpz⟩ := hcov (mem_closedBall_zero_iff.2 hw1)
  obtain ⟨h1, h2⟩ := hA z ((hcore z hz).1.1 (by rw [hpz]; exact hw1))
  obtain ⟨h1, h1'⟩ := abs_lt.1 h1
  have hx : w.2 / c ∈ Icc 0 (T / c) := ⟨div_nonneg hw2.1 hc.le, by gcongr; exact hw2.2⟩
  refine ⟨(z, w.2 / c), ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith,
    abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩, ?_⟩
  rw [hf.eq_finger (z, w.2 / c) (abs_lt.2 ⟨by linarith, by linarith⟩) hz (by dsimp; linarith)]
  have hδ := hsq.small.1
  rw [hcap (T / c + δ / 2) (by positivity) _ ⟨hx.1, by linarith [hx.2]⟩]
  show e (p z, c * (w.2 / c)) = e w
  rw [hpz, mul_div_cancel₀ _ hc.ne']

/-- The part of the square under the profile lies in the box of its tube. -/
private theorem underProfile_subset (hsq : F.IsSquareTube φ e v T c W D A₀ a c₁ η r δ τ C f') :
    underProfile a ⊆ squareBox a r δ := fun q hq => by
  obtain ⟨hδ, hδη, hηr, -⟩ := hsq.small
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have hqr : q.1.re ≤ r := not_lt.1 fun h => (hsq.profile_edge.2.2 _ h).not_ge (h2.trans h3)
  exact ⟨⟨h1, by linarith⟩, ⟨by linarith, by linarith [le_max_left (a q.1.re) 0]⟩,
    by rw [h4, abs_zero]; exact hδ.le⟩

/-- The sutures under the arc are crossed beyond it. -/
private theorem card_le_crossings [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (hsq : F.IsSquareTube φ e v T c W D A₀ a c₁ η r δ τ C f') (hD : D ⊆ discSet P F.core F.disc)
    {Z : Set N} (hZ : Disjoint Z (f' '' underProfile a)) :
    C.card ≤ ((D \ (A₀ ∪ Z)) ∩ P.sutures).ncard := by
  rw [← ncard_coe_finset]
  have hCu : ∀ Y ∈ C, ((Y : ℂ), (0 : ℝ)) ∈ underProfile a := fun Y hY => by
    obtain ⟨h1, h2⟩ := hsq.sutures_between Y hY
    obtain ⟨hδ, hδη, -⟩ := hsq.small
    exact ⟨by simp; linarith, by simp, by simpa using (hsq.profile_edge.2.1 Y h2).le, rfl⟩
  have hsub := underProfile_subset hsq
  refine ncard_le_ncard_of_injOn (fun Y : ℝ => f' ((Y : ℂ), 0)) (fun Y hY => ?_)
    (fun Y hY Y' hY' h => ?_) ?_
  · have hu := hCu Y hY
    refine ⟨⟨hsq.image_under (mem_image_of_mem f' hu), ?_⟩, ?_, ?_⟩
    · rintro (h | h)
      · rw [← hsq.image_arc] at h
        obtain ⟨q, ⟨hq, hq'⟩, hqe⟩ := h
        obtain rfl := f'.injOn (hsq.box_subset (hsub hq)) (hsq.box_subset (hsub hu)) hqe
        simp at hq'
        exact (hsq.profile_edge.2.1 Y (hsq.sutures_between Y hY).2).ne hq'
      · exact hZ.le_bot ⟨h, mem_image_of_mem f' hu⟩
    · exact (hsq.eq_zero_iff _ (hsq.box_subset (hsub hu))).2 (by simp)
    · exact (hsq.suture_iff _ (hsub hu) (by simp)).2 (by simpa using hY)
  · have := f'.injOn (hsq.box_subset (hsub (hCu Y hY))) (hsq.box_subset (hsub (hCu Y' hY'))) h
    simpa using this
  · exact F.finite_discSet_inter_sutures.subset (inter_subset_inter_left _ (sdiff_subset.trans hD))

/-- The sutures under the arc are reached from the foot of the ray without meeting the arc. -/
theorem Frame.IsSquareTube.mem_below (hsq : F.IsSquareTube φ e v T c W D A₀ a c₁ η r δ τ C f')
    {Y : ℝ} (hY : Y ∈ C) :
    f' ((Y : ℂ), 0) ∈ f' '' underProfile a ∩
      (connectedComponentIn (D \ A₀) (e (v, 0)) ∩ P.sutures) := by
  obtain ⟨hY0, hYr⟩ := hsq.sutures_between Y hY
  obtain ⟨hδ, hδη, -⟩ := hsq.small
  have hsub := underProfile_subset hsq
  set l : ℝ → ℂ × ℝ := fun s => ((s : ℂ), 0)
  have hu : ∀ s ∈ Icc 0 Y, l s ∈ underProfile a ∧ 0 < a s := fun s hs =>
    have h := hsq.profile_edge.2.1 s (hs.2.trans_lt hYr)
    ⟨⟨by simpa [l] using hs.1, by simp [l], by simpa [l] using h.le, rfl⟩, h⟩
  have hend : Y ∈ Icc 0 Y := right_mem_Icc.2 (by linarith)
  have hb := hsub (hu Y hend).1
  refine ⟨mem_image_of_mem f' (hu Y hend).1, (isPreconnected_Icc.image (f' ∘ l)
      (f'.continuousOn.comp (by fun_prop) fun s hs =>
        hsq.box_subset (hsub (hu s hs).1))).subset_connectedComponentIn ?_ ?_
      (mem_image_of_mem _ hend),
    (hsq.eq_zero_iff _ (hsq.box_subset hb)).2 (by simp [l]),
    (hsq.suture_iff _ hb (by simp [l])).2 (by simpa [l] using hY)⟩
  · have h0 : (0 : ℝ) ∈ Icc 0 Y := left_mem_Icc.2 (by linarith)
    have h := hsq.finger _ (hsub (hu 0 h0).1) (show (l 0).1.re ≤ η by simp [l]; linarith)
    exact ⟨0, h0, by simpa [l] using h⟩
  · refine image_subset_iff.2 fun s hs => ⟨hsq.image_under (mem_image_of_mem f' (hu s hs).1),
      fun h => ?_⟩
    rw [← hsq.image_arc] at h
    obtain ⟨q, ⟨hq, hq'⟩, hqe⟩ := h
    obtain rfl := f'.injOn (hsq.box_subset (hsub hq)) (hsq.box_subset (hsub (hu s hs).1)) hqe
    simp [l] at hq'
    exact (hu s hs).2.ne hq'

/-- If what is reached from above the arc favours the side of the sheet at the end of the arc, so
does the edge just beyond it, read in a joined chart. -/
private theorem eventually_side
    (hsq : F.IsSquareTube φ e v T c W D A₀ a c₁ η r δ τ C f')
    (hf : F.IsJoinedChart φ v T c a η r δ e f' Λ p κ ψ cap f) (hΛ : 4 ≤ Λ)
    (hψ : ψ 0 ∈ Icc 0 δ) (hcap : ∀ n, 0 < n → cap n 0 = 0) {Z : Set N} (hZD : Z ⊆ D)
    (hZ : Disjoint Z (f' '' underProfile a)) {r₁ : N} (hr₁ : r₁ ∈ A₀ ∩ P.edge)
    (hfreq : ∃ᶠ z in 𝓝 r₁, z ∈ Z ∧ 0 < P.sign r₁ * (φ z).im) :
    ∀ᶠ y in 𝓝[>] (2 : ℝ),
      0 < P.sign (f (((y : ℝ) : ℂ), 0)) * (φ (f (((y : ℝ) : ℂ), 0))).im := by
  obtain ⟨hδ, hδη, hηr, -⟩ := hsq.small
  obtain ⟨-, hapos, haneg⟩ := hsq.profile_edge
  obtain ⟨hκs, -, hκm, hκ2, -⟩ := hf.progress
  have hsub := underProfile_subset hsq
  obtain ⟨hr₁A, hr₁h⟩ := hr₁
  rw [← hsq.image_arc] at hr₁A
  obtain ⟨q, ⟨hq, hqa⟩, rfl⟩ := hr₁A
  have hqim : q.1.im = 0 :=
    (hsq.eq_zero_iff q (hsq.box_subset (hsub hq))).1 hr₁h
  have hqr : q.1.re = r := by
    rcases lt_trichotomy q.1.re r with h | h | h
    · linarith [hapos _ h]
    · exact h
    · linarith [haneg _ h]
  obtain rfl : q = ((r : ℂ), 0) :=
    Prod.ext (Complex.ext (by simp [hqr]) (by simp [hqim])) hq.2.2.2
  obtain ⟨-, hside, hnear⟩ := hsq.side
  set σ₀ := P.sign (f' ((r : ℂ), 0))
  have hσ₀ : 0 < τ * σ₀ := by
    obtain ⟨z, ⟨hza, hzσ⟩, hz⟩ := (hfreq.and_eventually hnear).exists
    have hτ := hz (hZD hza) fun h => hZ.le_bot ⟨hza, h⟩
    by_contra! hneg
    nlinarith [mul_pos hτ hzσ, mul_self_nonneg (φ z).im]
  -- the sign is constant across the square at the edge
  have hrs : ∀ s : ℝ, |s| ≤ δ → ((r : ℂ), s) ∈ squareBox a r δ := fun s hs =>
    ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith,
      by simp; linarith [le_max_right (a r) 0]⟩, hs⟩
  have hne : ∀ s : ℝ, |s| ≤ δ → P.sign (f' ((r : ℂ), s)) ≠ 0 := fun s hs h => by
    have := (hsq.suture_iff _ (hrs s hs) (by simp)).1 h
    simp at this
    linarith [(hsq.sutures_between r this).2]
  have hcont : ContinuousOn (fun s : ℝ => τ * P.sign (f' ((r : ℂ), s))) (Icc 0 δ) :=
    continuousOn_const.mul (P.contMDiff_sign.continuous.comp_continuousOn
      (f'.continuousOn.comp (by fun_prop) fun s hs =>
        hsq.box_subset (hrs s (by rw [abs_of_nonneg hs.1]; exact hs.2))))
  have hτ0 := hsq.side.1
  have hpos : 0 < τ * P.sign (f' ((r : ℂ), ψ 0)) := by
    by_contra! hle
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hψ.1
      (hcont.mono (Icc_subset_Icc_right hψ.2)) ⟨hle, hσ₀.le⟩
    exact hne s (by rw [abs_of_nonneg hs.1]; linarith [hs.2, hψ.2])
      ((mul_eq_zero.1 hs0).resolve_left hτ0)
  have hnhds : Ioo (1 : ℝ) 3 ∈ 𝓝 (2 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have heq : ∀ y ∈ Ioo (1 : ℝ) 3, f ((y : ℂ), 0) = f' ((κ y : ℂ), ψ 0) := fun y hy => by
    have h1 : |((y : ℂ)).re| < Λ + 1 := by simp [abs_lt]; constructor <;> linarith [hy.1, hy.2]
    have h3 : 1 / 2 < ((y : ℂ)).re := by simp; linarith [hy.1]
    rw [hf.eq_square _ h1 (by simp) h3]
    have hpos := (hf.square_mem ((y : ℂ), 0) h1 (by simp) h3).2.2.2
    simp only [Complex.ofReal_re] at hpos
    simp [squareCoordinates, hcap _ hpos]
  have htend : Tendsto κ (𝓝[>] 2) (𝓝[>] r) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      simpa [hκ2] using (hκs.continuous.tendsto 2).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun y hy => mem_Ioi.2 (hκ2 ▸ hκm hy)⟩
  have hev : ∀ᶠ y : ℝ in 𝓝[>] 2, 0 < τ * P.sign (f ((y : ℂ), 0)) := by
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    have hca : ContinuousAt (fun y : ℝ => τ * P.sign (f' ((κ y : ℂ), ψ 0))) 2 := by
      refine continuousAt_const.mul (P.contMDiff_sign.continuous.continuousAt.comp
        ((f'.continuousAt ?_).comp (f := fun y : ℝ => ((κ y : ℂ), ψ 0))
          (((Complex.continuous_ofReal.comp hκs.continuous).continuousAt).prodMk
            continuousAt_const)))
      rw [hκ2]
      exact hsq.box_subset (hrs _ (by rw [abs_of_nonneg hψ.1]; exact hψ.2))
    filter_upwards [hca.eventually_const_lt
      (show 0 < τ * P.sign (f' ((κ 2 : ℂ), ψ 0)) by rwa [hκ2]), hnhds] with y hy hy'
    rwa [heq y hy']
  filter_upwards [hev, htend.eventually hside, mem_nhdsWithin_of_mem_nhds hnhds]
    with y hy hy' hy''
  have hIm := hy' (ψ 0) (by rw [abs_of_nonneg hψ.1]; exact hψ.2)
  rw [← heq y hy''] at hIm
  nlinarith [mul_pos hy hIm, sq_nonneg τ]

/-- The points of a ray at a level of the sheet lie in one component of any set that holds the
discs in the sheet. -/
theorem connectedComponentIn_fingerRay (he : F.IsFingerChart φ i M Lv e) (hv : v ∈ M)
    (hT : T ∈ Lv) {ρ : ℝ} (hρ : ρ ∈ Icc (1 : ℝ) 4) {Z : Set N}
    (hZ : discSet P F.core F.disc ∩ φ ⁻¹' {1} ⊆ Z) :
    connectedComponentIn Z (e ((2 : ℂ) * v, T)) =
      connectedComponentIn Z (e ((ρ : ℂ) * v, T)) := by
  have hT0 : 0 < T := (he.levels hT).1
  have hmem : ∀ s ∈ Icc (1 : ℝ) 4, ((s : ℂ) * v, T) ∈ fingerBox ∧
      e ((s : ℂ) * v, T) ∈ discSet P F.core F.disc ∩ φ ⁻¹' {1} := by
    intro s hs
    have hn : ‖(s : ℂ) * v‖ = s := by
      simp [he.norm_ray v hv, abs_of_nonneg (zero_le_one.trans hs.1)]
    have hb : ((s : ℂ) * v, T) ∈ fingerBox :=
      ⟨hn.trans_le hs.2, by rw [abs_of_pos hT0]; linarith [(he.levels hT).2]⟩
    refine ⟨hb, (he.disc_iff _ hb hT0.le).2 ⟨hn.symm ▸ hs.1, ?_⟩, (he.sheet_iff _ hb hT0.le).2 hT⟩
    rwa [hn, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (by linarith [hs.1]))]
  have hpre : IsPreconnected ((fun s : ℝ => e ((s : ℂ) * v, T)) '' Icc 1 4) :=
    isPreconnected_Icc.image _ (e.continuousOn.comp (by fun_prop) fun s hs =>
      he.box_subset (hmem s hs).1)
  refine connectedComponentIn_eq
    (hpre.subset_connectedComponentIn ⟨2, by norm_num, by simp⟩ ?_ (mem_image_of_mem _ hρ))
  exact image_subset_iff.2 fun s hs => hZ (hmem s hs).2

/-- Above the core a ray of a joined chart is a ray of the finger, with the height scaled by `c`
up to the top level. -/
private theorem joined_ray
    (hsq : F.IsSquareTube φ e v T c W D A₀ a c₁ η r δ τ C f')
    (hf : F.IsJoinedChart φ v T c a η r δ e f' Λ p κ ψ cap f) (hT : 0 < T) (hc : 0 < c)
    (hcap : ∀ m, 0 < m → (∀ x ∈ Icc 0 m, cap m x = x) ∧ ∀ x, m < x → m < cap m x)
    (hA : ∀ z, ‖A z‖ ≤ 1 → |z.re| < 1 / 4 ∧ |z.im| < 1) (hm : ∀ w ∈ M, 0 < m w)
    (hmΛ : ∀ w ∈ M, 4 * m w < Λ)
    (hcore : ∀ z, |z.im| < 4 → (‖p z‖ ≤ 1 ↔ ‖A z‖ ≤ 1) ∧ (‖p z‖ = 1 ↔ ‖A z‖ = 1))
    (hray : ∀ z, |z.im| < 4 → 1 ≤ ‖p z‖ → ∀ w ∈ M,
      (p z / (‖p z‖ : ℂ) = w ↔ 0 < z.im ∧ z.re = -m w * z.im))
    {w : ℂ} (hw : w ∈ M) {t : ℝ} (ht : t ∈ Icc (2 : ℝ) 3) :
    ∃ ρ ∈ Icc (1 : ℝ) 4, ∀ x ∈ Icc (0 : ℝ) 1, ∃ y,
      f (((-t * m w : ℝ) : ℂ) + t * Complex.I, x) = e ((ρ : ℂ) * w, y) ∧
      (x ≤ T / c → y = c * x) ∧ (T / c < x → y ∈ Ioc T c) := by
  set z : ℂ := ((-t * m w : ℝ) : ℂ) + t * Complex.I with hzdef
  have hre : z.re = -t * m w := by simp [hzdef]
  have him : z.im = t := by simp [hzdef]
  have hwm := hm w hw
  have hz4 : |z.im| < 4 := by rw [him, abs_of_pos (by linarith [ht.1])]; linarith [ht.2]
  have hzΛ : |z.re| < Λ + 1 := by
    rw [hre, neg_mul, abs_neg, abs_of_pos (mul_pos (by linarith [ht.1]) hwm)]
    nlinarith [ht.2, hmΛ w hw]
  have hz32 : z.re < 3 / 2 := by rw [hre]; nlinarith [ht.1]
  have h1 : 1 ≤ ‖p z‖ := by
    by_contra! h
    have h' := (hA _ ((hcore z hz4).1.1 h.le)).2
    rw [him, abs_of_pos (by linarith [ht.1])] at h'
    linarith [ht.1]
  refine ⟨‖p z‖, ⟨h1, (hf.finger_mem (z, 0) hzΛ hz4).1.1⟩, fun x hx =>
    ⟨c * cap (T / c + δ / 2) x, ?_, fun hxT => ?_, fun hxT => ⟨?_, ?_⟩⟩⟩
  · have hpz : p z = (‖p z‖ : ℂ) * w := by
      have := (hray z hz4 h1 w hw).2 ⟨by linarith [ht.1], by rw [hre, him]; ring⟩
      rw [← this, mul_div_cancel₀]
      exact Complex.ofReal_ne_zero.2 (by linarith)
    rw [hf.eq_finger (z, x) hzΛ hz4 hz32, ← hpz]
  all_goals have hδ := hsq.small.1
  all_goals obtain ⟨hid, hbig⟩ := hcap (T / c + δ / 2) (by positivity)
  · rw [hid x ⟨hx.1, by linarith⟩]
  · refine lt_of_eq_of_lt (mul_div_cancel₀ T hc.ne').symm (mul_lt_mul_of_pos_left ?_ hc)
    rcases le_or_gt x (T / c + δ / 2) with h | h
    · rwa [hid x ⟨hx.1, h⟩]
    · linarith [hbig x h]
  · have := (hf.finger_mem (z, x) hzΛ hz4).2.2
    nlinarith [hsq.small.2.2.2.2.1]

/-- In a joined chart the square of the base is a slice of the tube under the profile. -/
private theorem baseSquare_eq_slice (hsq : F.IsSquareTube φ e v T c W D A₀ a c₁ η r δ τ C f')
    (hf : F.IsJoinedChart φ v T c a η r δ e f' Λ p κ ψ cap f) (hΛ : 4 ≤ Λ)
    (hcap : ∀ n, 0 < n → ∀ x ∈ Icc 0 n, cap n x = x) :
    κ 1 ∈ Ioc 0 η ∧
      f '' {q ∈ slideBox Λ | q.1.im = 0 ∧ q.1.re ∈ Icc 1 2 ∧ q.2 ∈ Icc 0 ((a ∘ κ) q.1.re)} =
        f' '' underSlice a (κ 1) r (ψ 0) ∧
      f '' {q | q.1.im = 0 ∧ q.1.re ∈ Icc 1 2 ∧ q.2 = (a ∘ κ) q.1.re} =
        f' '' {q ∈ underSlice a (κ 1) r (ψ 0) | q.1.im = a q.1.re} ∧
      ∀ x ∈ Icc 0 (T / c), f (1, x) = f' ((κ 1 : ℂ) + (x : ℂ) * Complex.I, ψ 0) := by
  obtain ⟨hδ, hδη, hηr, -, hTδ, -⟩ := hsq.small
  obtain ⟨hκs, -, hκm, hκ2, hκη⟩ := hf.progress
  obtain ⟨ha0, hapos, -⟩ := hsq.profile_edge
  have hκ : κ 1 ∈ Ioc 0 η := by
    refine ⟨?_, hκη 1 (by norm_num)⟩
    have := (hf.square_mem ((1 : ℂ), 0) (by simp; linarith) (by simp)
      (by norm_num)).2.1
    simpa using this
  have hat : ∀ t ≤ 2, 0 ≤ a (κ t) ∧ a (κ t) ≤ T / c := fun t ht => by
    refine ⟨ha0 ▸ hsq.antitone_profile (hκ2 ▸ hκm.monotone ht), ?_⟩
    rw [← hsq.profile_left _ (min_le_right (κ t) η)]
    exact hsq.antitone_profile (min_le_left _ _)
  have heq : ∀ t ∈ Icc (1 : ℝ) 2, ∀ x ∈ Icc 0 (a (κ t)),
      ((t : ℂ), x) ∈ slideBox Λ ∧
        f ((t : ℂ), x) = f' ((κ t : ℂ) + (x : ℂ) * Complex.I, ψ 0) := fun t ht x hx => by
    have h1 : |((t : ℂ)).re| < Λ + 1 := by
      simp [abs_lt]; constructor <;> linarith [ht.1, ht.2]
    refine ⟨⟨?_, by simp, abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2, (hat t ht.2).2]⟩⟩, ?_⟩
    · simp [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [hf.eq_square _ h1 (by simp) (by simp; linarith [ht.1])]
    simp [squareCoordinates, hcap (a (κ t) + δ / 2) (by linarith [(hat t ht.2).1]) x
      ⟨hx.1, by linarith [hx.2]⟩]
  have hinv : ∀ q ∈ underSlice a (κ 1) r (ψ 0), ∃ t ∈ Icc (1 : ℝ) 2, κ t = q.1.re ∧
      q.1.im ∈ Icc 0 (a (κ t)) ∧ f ((t : ℂ), q.1.im) = f' q := fun q ⟨h1, h2, h3⟩ => by
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc one_le_two hκs.continuous.continuousOn
      (show q.1.re ∈ Icc (κ 1) (κ 2) from hκ2.symm ▸ h2)
    refine ⟨t, ht, hte, hte.symm ▸ h3, ((heq t ht _ (hte.symm ▸ h3)).2).trans ?_⟩
    rw [hte, Complex.re_add_im, ← h1]
  have hmem : ∀ t ∈ Icc (1 : ℝ) 2, ∀ x ∈ Icc 0 (a (κ t)),
      ((κ t : ℂ) + (x : ℂ) * Complex.I, ψ 0) ∈ underSlice a (κ 1) r (ψ 0) := fun t ht x hx =>
    ⟨rfl, ⟨by simpa using hκm.monotone ht.1, by simpa using hκ2 ▸ hκm.monotone ht.2⟩,
      by simpa using hx⟩
  have hreal : ∀ q : ℂ × ℝ, q.1.im = 0 → q = ((q.1.re : ℂ), q.2) := fun q h =>
    Prod.ext (Complex.ext rfl (by simp [h])) rfl
  refine ⟨hκ, ?_, ?_, fun x hx => ?_⟩
  · ext z
    constructor
    · rintro ⟨q, ⟨-, h0, ht, hx⟩, rfl⟩
      rw [hreal q h0, (heq _ ht _ hx).2]
      exact mem_image_of_mem f' (hmem _ ht _ hx)
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨t, ht, -, hx, hfe⟩ := hinv q hq
      exact ⟨((t : ℂ), q.1.im), ⟨(heq t ht _ hx).1, by simp, by simpa using ht,
        by simpa using hx⟩, hfe⟩
  · ext z
    constructor
    · rintro ⟨q, ⟨h0, ht, hx⟩, rfl⟩
      have hx' : q.2 ∈ Icc 0 (a (κ q.1.re)) := by
        simp only [comp_apply] at hx
        rw [hx]
        exact ⟨(hat _ ht.2).1, le_rfl⟩
      rw [hreal q h0, (heq _ ht _ hx').2]
      exact mem_image_of_mem f' ⟨hmem _ ht _ hx', by simpa using hx⟩
    · rintro ⟨q, ⟨hq, hqa⟩, rfl⟩
      obtain ⟨t, ht, hte, -, hfe⟩ := hinv q hq
      exact ⟨((t : ℂ), q.1.im), ⟨by simp, by simpa using ht, by simp [hte, hqa]⟩, hfe⟩
  · have h1 := (heq 1 (left_mem_Icc.2 one_le_two) x (by rwa [hsq.profile_left _ hκ.2])).2
    rwa [Complex.ofReal_one] at h1

/-- If in the square the sheet has no circle and no arc from the ray back to it, the sheet comes to
the edge in the square of the base, and a two sided set below the top of the ray gives one there. -/
private theorem joined_baseSquare [T2Space N] [IsManifold (𝓡 3) ∞ N] (hφ : P.IsSheet φ)
    (htr : ∀ x ∈ discSet P F.core F.disc, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((φ y).im, (F.disc y).im)) x))
    (he : F.IsFingerChart φ i M Lv e) (hT : T ∈ Lv) (hv : v ∈ M) (hc : 0 < c)
    (hsq : F.IsSquareTube φ e v T c W D A₀ a c₁ η r δ τ C f')
    (hD : D = connectedComponentIn (discSet P F.core F.disc) (e ((2 : ℂ) * v, T)))
    (hA₀ : A₀ = connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e ((2 : ℂ) * v, T)))
    (hf : F.IsJoinedChart φ v T c a η r δ e f' Λ p κ ψ cap f) (hΛ : 4 ≤ Λ) (hψ : ψ 0 ∈ Icc 0 δ)
    (hcap : ∀ n, 0 < n → ∀ x ∈ Icc 0 n, cap n x = x)
    (harcs : ∀ x ∈ D, φ x = 1 → (connectedComponentIn (D ∩ φ ⁻¹' {1}) x ∩
      {y | P.height y = 0 ∨ ∃ j, F.core j y = 0}).Nonempty)
    (hret : ∀ x ∈ Lv, ∀ y ∈ Lv,
      e (v, x) ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, y)) → x = y) :
    let Q := f '' {q ∈ slideBox Λ | q.1.im = 0 ∧ q.1.re ∈ Icc 1 2 ∧
      q.2 ∈ Icc 0 ((a ∘ κ) q.1.re)}
    (∀ z ∈ Q, φ z = 1 → (connectedComponentIn (Q ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty) ∧
      ∀ V ⊆ D, P.IsTwoSided φ A₀ V → ∀ ρ ∈ Icc (1 : ℝ) 4, ∀ y ∈ Ico 0 T,
        (∀ l ∈ Lv, l < T → l < y) → e ((ρ : ℂ) * v, y) ∈ V →
        ∃ V' ⊆ Q, P.IsTwoSided φ
            (f '' {q | q.1.im = 0 ∧ q.1.re ∈ Icc 1 2 ∧ q.2 = (a ∘ κ) q.1.re}) V' ∧
          (∀ z ∈ V', φ z = 1 → (connectedComponentIn (Q ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty) ∧
          ∃ x ∈ Ico 0 (T / c), (∀ l ∈ (Lv.filter (· ≤ T)).image (· / c), l < T / c → l < x) ∧
            f (1, x) ∈ V' := by
  intro Q
  obtain ⟨hκ, hQ, htopQ, hone⟩ := baseSquare_eq_slice hsq hf hΛ hcap
  replace hQ : Q = _ := hQ
  have hsheet : ∀ z ∈ Q, φ z = 1 →
      (connectedComponentIn (Q ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty := fun z hz h1 => by
    rw [hQ] at hz ⊢
    exact hsq.sheet_meets_edge he hT hv hc (Ioc_subset_Icc_self hκ) hψ (fun q hq hqA hq1 =>
      hsq.exists_arc_to_edge he hT hv hc hφ htr hD hA₀ harcs hret hq hqA hq1) hz h1
  refine ⟨hsheet, fun V hVD hV ρ hρ y hy hgap hyV => ?_⟩
  have hray : ∀ ρ ∈ Icc (1 : ℝ) 4, ∀ y ∈ Icc (0 : ℝ) T, e ((ρ : ℂ) * v, y) ∈ D :=
    fun ρ hρ y hy => by
    have hy1 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, by linarith [hy.2, (he.levels hT).2]⟩
    have h2 := he.connectedComponentIn_ray hv (r := 2) (by norm_num) (he.level_mem_Icc hT)
    rw [Complex.ofReal_ofNat] at h2
    rw [hD, h2, ← he.connectedComponentIn_ray hv hρ hy1]
    exact mem_connectedComponentIn (he.ray_mem_discSet hv hρ hy1)
  obtain ⟨V', hV'Q, hV', hstart⟩ :=
    hsq.exists_isTwoSided_slice he hT hv hc hφ
    (Ioc_subset_Icc_self hκ) hψ hray hVD hV hρ hy hgap hyV
  rw [← hQ] at hV'Q
  refine ⟨V', hV'Q, htopQ ▸ hV', fun z hz => hsheet z (hV'Q hz), y / c,
    ⟨div_nonneg hy.1 hc.le, by gcongr; exact hy.2⟩, fun l hl hlt => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hl
    exact (div_lt_div_iff_of_pos_right hc).2
      (hgap x (Finset.mem_filter.1 hx).1 ((div_lt_div_iff_of_pos_right hc).1 hlt))
  · rwa [hone (y / c) ⟨div_nonneg hy.1 hc.le, by gcongr; exact hy.2.le⟩]

end Joined

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- The chart joined from a finger and the tube about the part of the square of `v` under its top
arc is a slide box, which holds the cross-sections of its core up to the level. The base arc has
beyond it at least the sutures to be crossed, and its end favours the body only if the new one
does. If in the square the sheet has no circle and no arc from the ray back to it, it comes to the
edge in the square of the base, and a two sided set below the top of the ray gives one there. -/
theorem Frame.IsSquareTube.exists_slideBox {F : Frame O P} {φ : N → ℂ} (hφ : P.IsSheet φ)
    (htr : ∀ x ∈ discSet P F.core F.disc, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((φ y).im, (F.disc y).im)) x))
    {i : Fin F.card} {M : Finset ℂ} {Lv : Finset ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    (he : F.IsFingerChart φ i M Lv e) {T : ℝ} (hT : T ∈ Lv)
    {v : ℂ} (hv : v ∈ M)
    (hedge : (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1})
      (e ((2 : ℂ) * v, T)) ∩ P.edge).Nonempty)
    {W : Set N} (heW : e '' fingerBox ⊆ W) {c : ℝ} (hc : T < c) (hc1 : c < 1) (hc2 : T / c < 1 / 2)
    (hgap : ∀ x ∈ Lv, x ≤ c → x ≤ T)
    {a : ℝ → ℝ} {c₁ η r δ τ : ℝ} {C : Finset ℝ} {f' : OpenPartialHomeomorph (ℂ × ℝ) N}
    (hsq : F.IsSquareTube φ e v T c W
      (connectedComponentIn (discSet P F.core F.disc) (e ((2 : ℂ) * v, T)))
      (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e ((2 : ℂ) * v, T)))
      a c₁ η r δ τ C f') :
    ∃ (Λ : ℝ) (A : ℂ ≃L[ℝ] ℂ) (M' Lv' : Finset ℝ) (top r : ℝ) (C' : Finset ℝ) (g : ℝ × ℝ → ℝ)
      (a L : ℝ → ℝ) (f : OpenPartialHomeomorph (ℂ × ℝ) N) (m₀ : ℝ),
      F.IsSlideBox φ i Λ A M' Lv' top r C' g a L f ∧ f '' slideBox Λ ⊆ W ∧ m₀ ∈ M' ∧
      M'.card = M.card ∧ C'.card ≤ C.card ∧
      (∀ w : ℂ × ℝ, ‖w.1‖ ≤ 1 → w.2 ∈ Icc 0 T → e w ∈ f '' slideBox Λ) ∧
      (∃ m : ℂ → ℝ, top = T / c ∧ Lv' = (Lv.filter (· ≤ T)).image (· / c) ∧ M' = M.image m ∧
        m₀ = m v ∧ ∀ w ∈ M, ∀ t ∈ Icc (2 : ℝ) 3, ∃ ρ ∈ Icc (1 : ℝ) 4, ∀ x ∈ Icc (0 : ℝ) 1, ∃ y,
          f (((-t * m w : ℝ) : ℂ) + t * Complex.I, x) = e ((ρ : ℂ) * w, y) ∧
          (x ≤ top → y = c * x) ∧ (top < x → y ∈ Ioc T c)) ∧
      let b := f ((-2 * m₀ : ℝ) + 2 * Complex.I, top)
      let D := connectedComponentIn (discSet P F.core F.disc) b
      let A₀ := connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) b
      let above := connectedComponentIn (D \ A₀) (f ((-2 * m₀ : ℝ) + 2 * Complex.I, 3 / 4))
      (A₀ ∩ P.edge).Nonempty ∧
      C'.card ≤ ((D \ (A₀ ∪ above)) ∩ P.sutures).ncard ∧
      (∀ r₀ ∈ A₀ ∩ P.edge, (∃ᶠ z in 𝓝 r₀, z ∈ above ∧ 0 < P.sign r₀ * (φ z).im) →
        ∀ᶠ y in 𝓝[>] r, 0 < P.sign (f (((y : ℝ) : ℂ), 0)) * (φ (f (((y : ℝ) : ℂ), 0))).im) ∧
      (∃ H, F.IsSquareCollar φ
        (f '' {p ∈ slideBox Λ | p.1.im = 0 ∧ p.1.re ∈ Icc 1 r ∧ p.2 ∈ Icc 0 (a p.1.re)})
        (f '' {p | p.1.im = 0 ∧ p.1.re ∈ Icc 1 r ∧ p.2 = a p.1.re})
        (D \ (A₀ ∪ above) ∪ A₀) A₀ H) ∧
      ((∀ x ∈ D, φ x = 1 → (connectedComponentIn (D ∩ φ ⁻¹' {1}) x ∩
          {y | P.height y = 0 ∨ ∃ j, F.core j y = 0}).Nonempty) →
        (∀ x ∈ Lv, ∀ y ∈ Lv, e (v, x) ∈
          connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, y)) → x = y) →
        let Q := f '' {p ∈ slideBox Λ | p.1.im = 0 ∧ p.1.re ∈ Icc 1 r ∧ p.2 ∈ Icc 0 (a p.1.re)}
        (∀ z ∈ Q, φ z = 1 → (connectedComponentIn (Q ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty) ∧
        ∀ V ⊆ D, P.IsTwoSided φ A₀ V → ∀ ρ ∈ Icc (1 : ℝ) 4, ∀ y ∈ Ico 0 T,
          (∀ l ∈ Lv, l < T → l < y) → e ((ρ : ℂ) * v, y) ∈ V →
          ∃ V' ⊆ Q, P.IsTwoSided φ
              (f '' {p | p.1.im = 0 ∧ p.1.re ∈ Icc 1 r ∧ p.2 = a p.1.re}) V' ∧
            (∀ z ∈ V', φ z = 1 → (connectedComponentIn (Q ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty) ∧
            ∃ x ∈ Ico 0 top, (∀ l ∈ Lv', l < top → l < x) ∧ f (1, x) ∈ V') := by
  classical
  have hT0 : 0 < T := (he.levels hT).1
  have hc0 : 0 < c := hT0.trans hc
  obtain ⟨hδ, hδη, hηr, -, hTδ, -⟩ := hsq.small
  have hTc0 : 0 < T / c := div_pos hT0 hc0
  obtain ⟨A, m, r₀, ψ, hA, hm, hmi, hr₀, hr₀', hψ, hψI, hψd, hstrip⟩ :=
    exists_wrappedStrip he.norm_ray hv hδ
  set Λ : ℝ := 4 + ∑ w ∈ M, 4 * m w
  have hΛ : 4 ≤ Λ := le_add_of_nonneg_right (Finset.sum_nonneg fun w hw => by linarith [hm w hw])
  have hmΛ : ∀ w ∈ M, 4 * m w < Λ := fun w hw => by
    have := Finset.single_le_sum (f := fun w => 4 * m w) (fun w hw => by linarith [hm w hw]) hw
    simp only [Λ]; linarith
  obtain ⟨k, cap, hk, hcapc, hcap, hjoin⟩ :=
    hsq.exists_joinedChart he (he.norm_ray v hv) hT0 hc0 hc1.le hΛ ⟨hr₀, hr₀'⟩ hψ hψI hψd
  obtain ⟨p, hp, hpi, hpd, hcore, hcov, hpn, hray, hpr⟩ := hstrip k hk
  obtain ⟨κ, f, hf⟩ := hjoin p hp hpi hpd hpn hpr
  obtain ⟨g, hg, hgs, hgr, hgt, hgl, hgc, hga⟩ :=
    hf.exists_sheetEquation hφ he hT hc hgap hsq hΛ hcapc hcap
  obtain ⟨hκs, -, hκm, hκ2, hκη⟩ := hf.progress
  obtain ⟨ha0, hapos, haneg⟩ := hsq.profile_edge
  have hcap0 : ∀ n, 0 < n → cap n 0 = 0 := fun n hn => ((hcap n hn).2.1 0).2.2 rfl
  have hale : ∀ Y, a Y ≤ T / c := fun Y => by
    rw [← hsq.profile_left _ (min_le_right Y η)]
    exact hsq.antitone_profile (min_le_left _ _)
  set C' : Finset ℝ := C.preimage κ hκm.injective.injOn
  have hC' : ∀ {y}, y ∈ C' ↔ κ y ∈ C := Finset.mem_preimage
  have hCy : ∀ y ∈ C', 3 / 2 < y ∧ y < 2 := fun y hy => by
    obtain ⟨h1, h2⟩ := hsq.sutures_between _ (hC'.1 hy)
    exact ⟨not_le.1 fun h => (hκη y h).not_gt h1, hκm.lt_iff_lt.1 (by rwa [hκ2])⟩
  set S : ℝ → ℝ := fun x => 1 - Real.smoothTransition (4 * (x - 1 / 2))
  have hS : ∀ x, S x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  set L : ℝ → ℝ := fun x => (Λ - 1) * S x
  have hL : ∀ x, L x ∈ Icc 0 (Λ - 1) := fun x =>
    ⟨mul_nonneg (by linarith) (hS x).1, mul_le_of_le_one_right (by linarith) (hS x).2⟩
  have hfW : f '' slideBox Λ ⊆ W := by
    rintro _ ⟨q, hq, rfl⟩
    have hre : |q.1.re| < Λ + 1 := hq.1.trans_lt (lt_add_one Λ)
    have him : |q.1.im| < 4 := hq.2.1.trans_lt (by norm_num)
    rcases lt_or_ge q.1.re (3 / 2) with h | h
    · rw [hf.eq_finger q hre him h]
      exact heW (mem_image_of_mem e (hf.finger_mem q hre him).1)
    · rw [hf.eq_square q hre him (by linarith)]
      exact hsq.target_subset (f'.map_source
        (hsq.box_subset (hf.square_mem q hre him (by linarith)).1))
  have hmem := fun w => joined_mem (w := w) hsq hf hΛ hc0 hT0 (by linarith)
    (fun n hn => (hcap n hn).2.2.1) hA hcore hcov
  have hfc := fun q hq hq0 =>
    joined_core_disc (q := q) he hsq hf hc0 hT0 (fun n hn => (hcap n hn).2.1) hA hm hcore hray hq
      hq0
  have hchart : F.IsSlideBox φ i Λ A (M.image m) ((Lv.filter (· ≤ T)).image (· / c)) (T / c) 2
      C' g (a ∘ κ) L f := by
    refine ⟨hf.isLevelChart, hf.box_subset, ?_, hA, fun q hq hq0 => (hfc q hq hq0).1,
      fun j hj q hq hq0 => (hfc q hq hq0).2.1 j hj, fun x hx0 hxc => ?_,
      fun q hq hq0 => (hfc q hq hq0).2.2, hg, hgs, hgr, hgt, hgl, hgc, ⟨?_, ?_⟩,
      fun q hq hq0 => (joined_suture he hsq hf hT0 hc0 hcap0 hq hq0).trans hC'.symm,
      fun y hy => ⟨by linarith [hCy y hy], (hCy y hy).2⟩, hsq.contDiff_profile.comp hκs,
      hsq.antitone_profile.comp_monotone hκm.monotone,
      fun y hy => hsq.profile_left _ (hκη y (by linarith)),
      ⟨by norm_num, (congrArg a hκ2).trans ha0, fun y hy => haneg _ (hκ2 ▸ hκm hy)⟩, ?_,
      fun x => ⟨hL x, fun hx => ?_⟩, fun x hx y hy => ?_,
      fun x hx y hy hy' hay => hga x hx y ⟨hy, by linarith [(hL x).2]⟩ hay⟩
    · intro m' hm'
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hm'
      exact ⟨hm w hw, hmΛ w hw⟩
    · obtain ⟨w, hw, rfl⟩ := he.mouth_subset x hx0 hxc
      have h0 : w.2 = 0 := (he.isLevelChart.eq_zero_iff w (he.box_subset hw)).1 hx0
      exact hmem w ((he.core_iff w hw h0.ge).1.1 hxc) (by rw [h0]; exact ⟨le_rfl, hT0.le⟩)
    · exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hT, le_rfl⟩)
    · intro x hx
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hl, hlT⟩ := Finset.mem_filter.1 hl
      exact ⟨div_pos (he.levels hl).1 hc0, by gcongr, hc2⟩
    · exact contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const))))
    · simp only [L, S, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * (x - 1 / 2) by linarith),
        sub_self, mul_zero]
    · obtain ⟨hy1, hy2⟩ := abs_le.1 hy
      have hlt : a (κ y) < x := by
        rcases le_or_gt x (1 / 2) with h | h
        · have hLx : L x = Λ - 1 := by
            simp only [L, S, Real.smoothTransition.zero_of_nonpos
              (show 4 * (x - 1 / 2) ≤ 0 by linarith), sub_zero, mul_one]
          exact (haneg _ (hκ2 ▸ hκm (show 2 < y by linarith))).trans_le hx.1
        · exact ((hale _).trans_lt hc2).trans h
      refine ⟨fun hg0 => ?_, hlt⟩
      exact hlt.ne' ((hga x hx y ⟨by linarith [(hL x).1], by linarith [(hL x).2]⟩ hlt.le).1 hg0)
  have hrays := fun w (hw : w ∈ M) t (ht : t ∈ Icc (2 : ℝ) 3) => joined_ray hsq hf hT0 hc0
    (fun n hn => (hcap n hn).2.2) hA hm hmΛ hcore hray hw ht
  -- the point over the ray at the top
  obtain ⟨ρ, hρ, hy⟩ := hrays v hv 2 ⟨le_rfl, by norm_num⟩
  set z₀ : ℂ := ((-2 * m v : ℝ) : ℂ) + 2 * Complex.I with hz₀def
  simp only [Complex.ofReal_ofNat, ← hz₀def] at hy
  obtain ⟨_, hbb, htop', -⟩ := hy (T / c) ⟨hTc0.le, by linarith⟩
  rw [htop' le_rfl, mul_div_cancel₀ _ hc0.ne'] at hbb
  have hcomp := fun Z hZ => connectedComponentIn_fingerRay (Z := Z) he hv hT hρ hZ
  refine ⟨Λ, A, M.image m, (Lv.filter (· ≤ T)).image (· / c), T / c, 2, C', g, a ∘ κ, L, f, m v,
    hchart, hfW,
    Finset.mem_image_of_mem m hv, Finset.card_image_of_injOn hmi,
    Finset.card_le_card_of_injOn κ (fun y hy => hC'.1 hy) hκm.injective.injOn, hmem,
    ⟨m, rfl, rfl, rfl, rfl, hrays⟩, ?_⟩
  simp only [← hz₀def, hbb, ← hcomp _ inter_subset_left, ← hcomp _ Subset.rfl]
  set D := connectedComponentIn (discSet P F.core F.disc) (e ((2 : ℂ) * v, T))
  set A₀ := connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e ((2 : ℂ) * v, T))
  set above := connectedComponentIn (D \ A₀) (f (z₀, 3 / 4))
  have hdisj : Disjoint above (f' '' underProfile a) := by
    obtain ⟨y, hab, -, hgt⟩ := hy (3 / 4) ⟨by norm_num, by norm_num⟩
    simp only [above, hab]
    obtain ⟨hTy, hy1⟩ := hgt (by linarith)
    exact hsq.above_disjoint ρ hρ _ ⟨hTy, hy1⟩
  refine ⟨hedge, ?_, fun r₁ hr₁ hfreq => eventually_side hsq hf hΛ (Ioo_subset_Icc_self (hψI 0))
    hcap0 ((connectedComponentIn_subset _ _).trans sdiff_subset) hdisj hr₁ hfreq,
    ?_, joined_baseSquare hφ htr he hT hv hc0 hsq rfl rfl hf hΛ (Ioo_subset_Icc_self (hψI 0))
      fun n hn => (hcap n hn).2.2.1⟩
  · exact (Finset.card_le_card_of_injOn κ (fun y hy => hC'.1 hy) hκm.injective.injOn).trans
      (card_le_crossings hsq (connectedComponentIn_subset _ _) hdisj)
  · obtain ⟨hκ1, hQ, htopQ, -⟩ := baseSquare_eq_slice hsq hf hΛ fun n hn => (hcap n hn).2.2.1
    rw [hQ, htopQ]
    refine hsq.exists_squareCollar hφ hκ1 (Ioo_subset_Ioc_self (hψI 0)) fun z hz => ?_
    by_cases hA : z ∈ A₀
    · exact .inr hA
    · exact .inl ⟨hsq.image_under hz, not_or.2 ⟨hA, disjoint_right.1 hdisj hz⟩⟩

/-- **The slide chart** at a ray whose top arc reaches the edge. -/
theorem Frame.IsFingerChart.exists_slideChart [SigmaCompactSpace N] {F : Frame O P} {φ : N → ℂ}
    (hφ : P.IsSheet φ)
    (htr : ∀ x ∈ discSet P F.core F.disc, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((φ y).im, (F.disc y).im)) x))
    (htre : ∀ x ∈ discSet P F.core F.disc, P.height x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, (φ y).im, (F.disc y).im)) x))
    (hoff : ∀ x ∈ discSet P F.core F.disc, x ∈ P.sutures → φ x ≠ 1)
    {i : Fin F.card} {M : Finset ℂ} {Lv : Finset ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    (he : F.IsFingerChart φ i M Lv e) {T : ℝ} (hT : T ∈ Lv) (htop : ∀ x ∈ Lv, x ≤ T)
    {v : ℂ} (hv : v ∈ M)
    (hedge : (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1})
      (e ((2 : ℂ) * v, T)) ∩ P.edge).Nonempty)
    {W : Set N} (hW : IsOpen W) (heW : e '' fingerBox ⊆ W)
    (hDW : connectedComponentIn (discSet P F.core F.disc) (e ((2 : ℂ) * v, T)) ⊆ W) :
    ∃ (Λ : ℝ) (A : ℂ ≃L[ℝ] ℂ) (M' Lv' : Finset ℝ) (top r : ℝ) (C : Finset ℝ) (g : ℝ × ℝ → ℝ)
      (a L : ℝ → ℝ) (f : OpenPartialHomeomorph (ℂ × ℝ) N) (m₀ : ℝ),
      F.IsSlideChart φ i Λ A M' Lv' top r C g a L f ∧ f '' slideBox Λ ⊆ W ∧ m₀ ∈ M' ∧
      M'.card = M.card ∧
      (∃ (c : ℝ) (m : ℂ → ℝ), 0 < c ∧ top = T / c ∧ Lv' = Lv.image (· / c) ∧ M' = M.image m ∧
        m₀ = m v ∧ ∀ w ∈ M, ∀ t ∈ Icc (2 : ℝ) 3, ∃ ρ ∈ Icc (1 : ℝ) 4, ∀ x ∈ Icc (0 : ℝ) 1, ∃ y,
          f (((-t * m w : ℝ) : ℂ) + t * Complex.I, x) = e ((ρ : ℂ) * w, y) ∧
          (x ≤ top → y = c * x) ∧ (top < x → y ∈ Ioc T 1)) ∧
      let b := f ((-2 * m₀ : ℝ) + 2 * Complex.I, top)
      let D := connectedComponentIn (discSet P F.core F.disc) b
      let A₀ := connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) b
      let above := connectedComponentIn (D \ A₀) (f ((-2 * m₀ : ℝ) + 2 * Complex.I, 3 / 4))
      (A₀ ∩ P.edge).Nonempty ∧
      C.card ≤ ((D \ (A₀ ∪ above)) ∩ P.sutures).ncard ∧
      (∀ r₀ ∈ A₀ ∩ P.edge, (∃ᶠ z in 𝓝 r₀, z ∈ above ∧ 0 < P.sign r₀ * (φ z).im) →
        ∀ᶠ y in 𝓝[>] r, 0 < P.sign (f (((y : ℝ) : ℂ), 0)) * (φ (f (((y : ℝ) : ℂ), 0))).im) ∧
      (∃ H, F.IsSquareCollar φ
        (f '' {p ∈ slideBox Λ | p.1.im = 0 ∧ p.1.re ∈ Icc 1 r ∧ p.2 ∈ Icc 0 (a p.1.re)})
        (f '' {p | p.1.im = 0 ∧ p.1.re ∈ Icc 1 r ∧ p.2 = a p.1.re})
        (D \ (A₀ ∪ above) ∪ A₀) A₀ H) ∧
      ((∀ x ∈ D, φ x = 1 → (connectedComponentIn (D ∩ φ ⁻¹' {1}) x ∩
          {y | P.height y = 0 ∨ ∃ j, F.core j y = 0}).Nonempty) →
        (∀ x ∈ Lv, ∀ y ∈ Lv, e (v, x) ∈
          connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, y)) → x = y) →
        let Q := f '' {p ∈ slideBox Λ | p.1.im = 0 ∧ p.1.re ∈ Icc 1 r ∧ p.2 ∈ Icc 0 (a p.1.re)}
        (∀ z ∈ Q, φ z = 1 → (connectedComponentIn (Q ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty) ∧
        ∀ V ⊆ D, P.IsTwoSided φ A₀ V → ∀ ρ ∈ Icc (1 : ℝ) 4, ∀ y ∈ Ico 0 T,
          (∀ l ∈ Lv, l < T → l < y) → e ((ρ : ℂ) * v, y) ∈ V →
          ∃ V' ⊆ Q, P.IsTwoSided φ
              (f '' {p | p.1.im = 0 ∧ p.1.re ∈ Icc 1 r ∧ p.2 = a p.1.re}) V' ∧
            (∀ z ∈ V', φ z = 1 → (connectedComponentIn (Q ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty) ∧
            ∃ x ∈ Ico 0 top, (∀ l ∈ Lv', l < top → l < x) ∧ f (1, x) ∈ V') := by
  obtain ⟨hT0, hT2⟩ : 0 < T ∧ T < 1 / 2 := he.levels hT
  obtain ⟨a, c₁, η, r, δ, τ, C, f', hsq⟩ := he.exists_squareTube hφ htr htre hoff hT hv hedge
    hW hDW (show T < T + 1 / 2 by linarith) (by linarith) fun x hx _ => htop x hx
  obtain ⟨Λ, A, M', Lv', top, r, C, g, a, L, f, m₀, hbox, hfW, hm₀, hcard, -, hcore,
      ⟨m, rfl, rfl, hM', hm, hrays⟩, hrest⟩ :=
    hsq.exists_slideBox hφ htr he hT hv hedge heW (by linarith) (by linarith)
      (by rw [div_lt_div_iff₀ (by linarith) two_pos]; linarith) fun x hx _ => htop x hx
  refine ⟨Λ, A, M', _, _, r, C, g, a, L, f, m₀, ⟨hbox, fun x hx0 hxc hxφ => ?_⟩, hfW, hm₀, hcard,
    ⟨_, m, by linarith, rfl, by rw [Finset.filter_true_of_mem htop], hM', hm, fun w hw t ht => ?_⟩,
    hrest⟩
  · obtain ⟨w, hw, rfl⟩ := he.sections_subset x hx0 hxc hxφ
    have hnn : 0 ≤ w.2 := hx0.lt_or_eq.elim
      (fun h => ((he.isLevelChart.pos_iff w (he.box_subset hw)).1 h).le)
      fun h => ((he.isLevelChart.eq_zero_iff w (he.box_subset hw)).1 h.symm).ge
    exact hcore w ((he.core_iff w hw hnn).1.1 hxc) ⟨hnn, htop _ ((he.sheet_iff w hw hnn).1 hxφ)⟩
  · obtain ⟨ρ, hρ, hy⟩ := hrays w hw t ht
    refine ⟨ρ, hρ, fun x hx => ?_⟩
    obtain ⟨y, h1, h2, h3⟩ := hy x hx
    exact ⟨y, h1, h2, fun h => ⟨(h3 h).1, (h3 h).2.trans (by linarith)⟩⟩

end Canon.Sutured

end
