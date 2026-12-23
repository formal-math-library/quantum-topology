/-
Curvature control backwards in time along a history.
-/
import Canon.Lemmas.Riemannian.Global.LocalIsometry
import Canon.Lemmas.Riemannian.Surgery.Existence.CapCurvature
import Canon.Lemmas.Riemannian.Surgery.Existence.SpatialControl

/-!
# Curvature control along trajectories

In a history with canonical neighbourhoods a point where the scalar curvature is at most `Q`, for
`Q` between `r⁻²` and a small multiple of `h⁻²`, was made by no surgery for a time of order
`1 / (C Q)` before, and the scalar curvature along it stays below `2 Q` there: the points made by a
surgery lie in caps, whose curvature is of order `h⁻²`.

* `Riemannian.Surgery.History.ScalLEBack`: a point exists back to a time with bounded curvature.
* `Riemannian.Surgery.scal_le_div_of_rate`: the bound along one stage from `|∂R/∂t| ≤ C R²`.
* `Riemannian.Surgery.exists_mem_source_of_scal_le`: no surgery makes a point of bounded curvature.
* `Riemannian.Surgery.exists_scalLEBack`: the bound backwards along the history.
* `Riemannian.Surgery.exists_scalLEBack_of_mem_ball`: on a parabolic neighbourhood.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Metric

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

open Coord (Space)

universe u

namespace History

/-- The point of the last stage was made by no surgery after the time `s`, and at each time `t`
from then on the scalar curvature along it is at most `B t`. -/
def ScalLEBack (s : ℝ) (B : ℝ → ℝ) : {S : Stage.{u}} → History S → S.space.carrier → Prop
  | _, .start S, x => S.start ≤ s ∧ ∀ t ∈ Icc s S.finish, Global.scal (S.metric t) x ≤ B t
  | _, .surgery H S old, x =>
      (∀ t ∈ Icc (max s S.start) S.finish, Global.scal (S.metric t) x ≤ B t) ∧
        (S.start ≤ s ∨ x ∈ old.source ∧ H.ScalLEBack s B (old x))

/-- A bound along the trajectory includes that the point is unscathed. -/
theorem ScalLEBack.isUnscathed {s : ℝ} {B : ℝ → ℝ} :
    ∀ {S : Stage.{u}} {H : History S} {x : S.space.carrier},
      H.ScalLEBack s B x → H.IsUnscathed s x
  | _, .start _, _, h => h.1
  | _, .surgery _ _ _, _, h => h.2.imp id fun h1 => ⟨h1.1, h1.2.isUnscathed⟩

/-- A bound along the trajectory persists when the bound grows. -/
theorem ScalLEBack.mono {s : ℝ} {B B' : ℝ → ℝ} (hB : ∀ t, s ≤ t → B t ≤ B' t) :
    ∀ {S : Stage.{u}} {H : History S} {x : S.space.carrier},
      H.ScalLEBack s B x → H.ScalLEBack s B' x
  | _, .start _, _, h => ⟨h.1, fun t ht => (h.2 t ht).trans (hB t ht.1)⟩
  | _, .surgery _ _ _, _, h =>
      ⟨fun t ht => (h.1 t ht).trans (hB t ((le_max_left _ _).trans ht.1)),
        h.2.imp id fun h1 => ⟨h1.1, h1.2.mono hB⟩⟩

/-- A bound along the trajectory holds back to every later time. -/
theorem ScalLEBack.mono_time {s s' : ℝ} {B : ℝ → ℝ} (hs : s ≤ s') :
    ∀ {S : Stage.{u}} {H : History S} {x : S.space.carrier},
      H.ScalLEBack s B x → H.ScalLEBack s' B x
  | _, .start _, _, h => ⟨h.1.trans hs, fun t ht => h.2 t ⟨hs.trans ht.1, ht.2⟩⟩
  | _, .surgery _ _ _, _, h =>
      ⟨fun t ht => h.1 t ⟨(max_le_max hs le_rfl).trans ht.1, ht.2⟩,
        h.2.imp (fun h1 => h1.trans hs) fun h1 => ⟨h1.1, h1.2.mono_time hs⟩⟩

/-- A bound along the trajectory holds at the times of the last stage. -/
theorem ScalLEBack.scal_le_of_mem {S : Stage.{u}} {H : History S} {x : S.space.carrier} {s t : ℝ}
    {B : ℝ → ℝ} (h : H.ScalLEBack s B x) (hs : s ≤ t) (ht : t ∈ Icc S.start S.finish) :
    Global.scal (S.metric t) x ≤ B t := by
  cases H with
  | start => exact h.2 _ ⟨hs, ht.2⟩
  | surgery => exact h.1 _ ⟨max_le hs ht.1, ht.2⟩

/-- A bound along the trajectory holds at the present time. -/
theorem ScalLEBack.scal_le {S : Stage.{u}} {H : History S} {x : S.space.carrier} {s : ℝ}
    {B : ℝ → ℝ} (h : H.ScalLEBack s B x) (hs : s ≤ S.finish) :
    Global.scal (S.metric S.finish) x ≤ B S.finish :=
  h.scal_le_of_mem hs (right_mem_Icc.2 S.start_lt_finish.le)

end History

/-- The bound `Q / (1 - C Q (b - t))` is at most `2 Q` while `C Q (b - t) ≤ 1/2`. -/
theorem div_one_sub_le_two_mul {C Q d : ℝ} (hQ : 0 < Q) (hd : C * Q * d ≤ 1 / 2) :
    Q / (1 - C * Q * d) ≤ 2 * Q := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- Along one stage, if `|∂R/∂t| ≤ C R²` along a point where `R ≥ Q`, a bound
`Q / (1 - C Q (b - t))` at the end holds at all earlier times. -/
theorem scal_le_div_of_rate {S : Stage.{u}} {x : S.space.carrier} {C Q b t : ℝ} (hC : 0 ≤ C)
    (hQ : 0 < Q) (hb : S.finish ≤ b) (ht : t ∈ Icc S.start S.finish)
    (hsmall : C * Q * (b - t) ≤ 1 / 2)
    (hrate : ∀ u ∈ Ioo t S.finish, Q ≤ Global.scal (S.metric u) x →
      |Global.lap (S.metric u) (Global.scal (S.metric u)) x +
        2 * Global.ricNormSq (S.metric u) x| ≤ C * Global.scal (S.metric u) x ^ 2)
    (hx : Global.scal (S.metric S.finish) x ≤ Q / (1 - C * Q * (b - S.finish))) :
    Global.scal (S.metric t) x ≤ Q / (1 - C * Q * (b - t)) := by
  set q := Q / (1 - C * Q * (b - S.finish)) with hq
  have hCQ : 0 ≤ C * Q := mul_nonneg hC hQ.le
  have h0 : 0 ≤ C * Q * (b - S.finish) := mul_nonneg hCQ (by linarith)
  have hden : C * Q * (b - S.finish) ≤ C * Q * (b - t) :=
    mul_le_mul_of_nonneg_left (by linarith [ht.2]) hCQ
  have hqQ : Q ≤ q := by
    rw [hq, le_div_iff₀ (by linarith)]
    nlinarith
  have habs : |t - S.finish| = S.finish - t := by rw [abs_of_nonpos (by linarith [ht.2]), neg_sub]
  have hne : (1 - C * Q * (b - S.finish)) ≠ 0 := by linarith
  have hsum : 1 - C * q * |t - S.finish| =
      (1 - C * Q * (b - t)) / (1 - C * Q * (b - S.finish)) := by
    rw [habs, hq]
    field_simp
    ring
  have hpos : 0 < (1 - C * Q * (b - t)) / (1 - C * Q * (b - S.finish)) :=
    div_pos (by linarith) (by linarith)
  have hsub : Icc t S.finish ⊆ Icc S.start S.finish := Icc_subset_Icc_left ht.1
  have h := le_div_of_abs_deriv_le_sq (f := fun u => Global.scal (S.metric u) x)
    (ordConnected_Icc (a := t) (b := S.finish)) hC (hQ.trans_le hqQ) (f' := fun u =>
      Global.lap (S.metric u) (Global.scal (S.metric u)) x + 2 * Global.ricNormSq (S.metric u) x)
    (fun u hu => ((S.flow.hasDerivWithinAt_scal (hsub hu) x).continuousWithinAt).mono hsub)
    (fun u hu hQu => by
      rw [interior_Icc] at hu
      exact ⟨(S.flow.hasDerivWithinAt_scal (hsub (Ioo_subset_Icc_self hu)) x).hasDerivAt
        (Icc_mem_nhds (ht.1.trans_lt hu.1) hu.2), hrate u hu (hqQ.trans hQu.le)⟩)
    (right_mem_Icc.2 ht.2) (left_mem_Icc.2 ht.2) hx (by linarith)
  rw [hsum, hq, div_div_div_cancel_right₀ hne] at h
  exact h

/-- For surgeries of small quality, no surgery makes a point where `R ≤ Q`, for `Q` less than a
small multiple of `h⁻²`. -/
theorem exists_mem_source_of_scal_le :
    ∃ δ₀ > 0, ∃ c > 0, ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ δ₀ → ∀ {A B : Stage.{u}}
      {old : OpenPartialHomeomorph B.space.carrier A.space.carrier}, IsSurgery P A B old →
      ∀ {Q : ℝ}, 0 < Q → Q < c * (P.h ^ 2)⁻¹ →
        ∀ x, Global.scal (B.metric B.start) x ≤ Q → x ∈ old.source := by
  obtain ⟨δ₀, hδ₀, c, hc, hcap⟩ := exists_le_scal_surgeryCap 1
  refine ⟨δ₀, hδ₀, c / 2, by positivity, fun {P} hδ hδle {A B old} hsurg {Q} hQ hQh x hx => ?_⟩
  by_contra hxs
  obtain ⟨Qc, ψ, φ, hQc, -, hψ, ⟨z, hz, rfl⟩, -⟩ := hsurg.exists_cap x hxs
  have hh : 0 < (P.h ^ 2)⁻¹ := pos_of_mul_pos_right (hQ.trans hQh) (half_pos hc).le
  have h1 := hcap (B.metric B.start) hψ hδ hδle (lt_of_lt_of_le (half_pos hh) hQc) z hz
  nlinarith [mul_le_mul_of_nonneg_left hQc hc.le]

/-- **Backwards in time.** For surgeries of small quality `δ`, in a history with canonical
neighbourhoods before the present a point with `R ≤ Q`, where `r⁻² ≤ Q` and `Q` is less than a
small multiple of `h⁻²`, was made by no surgery for the time `1 / (2 C Q)` before, and along it
`R ≤ Q / (1 - C Q (b - t))` at the earlier times `t`. -/
theorem exists_scalLEBack :
    ∃ δ₀ > 0, ∃ c > 0, ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ δ₀ → 0 ≤ P.C →
      ∀ {Q b s : ℝ}, 0 < Q → (P.r ^ 2)⁻¹ ≤ Q → Q < c * (P.h ^ 2)⁻¹ → 0 ≤ s →
        P.C * Q * (b - s) ≤ 1 / 2 →
      ∀ {S : Stage.{u}} {H : History S} {x : S.space.carrier}, H.IsBubblingOff P →
        H.CanonicalBefore P b → s ≤ S.finish → S.finish ≤ b →
        Global.scal (S.metric S.finish) x ≤ Q / (1 - P.C * Q * (b - S.finish)) →
        H.ScalLEBack s (fun t => Q / (1 - P.C * Q * (b - t))) x := by
  obtain ⟨δ₀, hδ₀, c, hc, hsource⟩ := exists_mem_source_of_scal_le.{u}
  refine ⟨δ₀, hδ₀, c / 2, by positivity,
    fun {P} hδ hδle hC {Q b s} hQ hQr hQh hs hsmall {S H} => ?_⟩
  have hsm : ∀ {t : ℝ}, s ≤ t → P.C * Q * (b - t) ≤ 1 / 2 := fun {t} ht =>
    (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC hQ.le)).trans hsmall
  induction H with
  | start S =>
    intro x hbub hcn hsf hfb hx
    refine ⟨by rw [hbub.1]; exact hs, fun t ht => ?_⟩
    exact scal_le_div_of_rate hC hQ hfb ⟨by rw [hbub.1]; linarith [ht.1], ht.2⟩ (hsm ht.1)
      (fun u hu hQu => (hcn u ⟨by rw [hbub.1]; linarith [ht.1, hu.1], hu.2.le⟩
        (hu.2.trans_le hfb) x (hQr.trans hQu)).2.2) hx
  | @surgery A H S old ih =>
    intro x hbub hcn hsf hfb hx
    have hstage : ∀ t ∈ Icc (max s S.start) S.finish,
        Global.scal (S.metric t) x ≤ Q / (1 - P.C * Q * (b - t)) := fun t ht =>
      scal_le_div_of_rate hC hQ hfb ⟨(le_max_right _ _).trans ht.1, ht.2⟩
        (hsm ((le_max_left _ _).trans ht.1))
        (fun u hu hQu => (hcn.2 u ⟨((le_max_right _ _).trans ht.1).trans hu.1.le, hu.2.le⟩
          (hu.2.trans_le hfb) x (hQr.trans hQu)).2.2) hx
    refine ⟨hstage, or_iff_not_imp_left.2 fun hlt => ?_⟩
    push Not at hlt
    have htime := hbub.2.1.time_eq
    have hR := hstage S.start ⟨(max_eq_right hlt.le).le, S.start_lt_finish.le⟩
    have hxs : x ∈ old.source := hsource hδ hδle hbub.2.1 (by linarith : 0 < 2 * Q) (by linarith)
      x (hR.trans (div_one_sub_le_two_mul hQ (hsm hlt.le)))
    refine ⟨hxs, ih hbub.1 hcn.1 (by linarith) (by linarith [S.start_lt_finish]) ?_⟩
    rw [← Global.scal_comp_eq hbub.2.1.contMDiffOn_old hbub.2.1.isometry hxs, ← htime]
    exact hR

/-- **On a parabolic neighbourhood.** For surgeries of small quality, where `R x ≤ Q` now, the
points at distance less than `1 / (√C √Q)` from `x` exist for the time `1 / (8 C Q)` before, with
`R ≤ 8 Q` along them. -/
theorem exists_scalLEBack_of_mem_ball :
    ∃ δ₀ > 0, ∃ c > 0, ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ δ₀ → 0 ≤ P.C →
      ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → H.CanonicalBefore P S.finish →
        HasCanonicalNeighbourhoods (S.metric S.finish) P.ε P.C P.r →
      ∀ {Q s d : ℝ} {x z : S.space.carrier}, 0 < Q → (P.r ^ 2)⁻¹ ≤ Q → Q < c * (P.h ^ 2)⁻¹ →
        0 ≤ s → s ≤ S.finish → P.C * Q * (S.finish - s) ≤ 1 / 8 →
        Global.scal (S.metric S.finish) x ≤ Q → z ∈ Riemannian.ball (S.metric S.finish) x d →
        √P.C * d * √Q ≤ 1 → H.ScalLEBack s (fun _ => 8 * Q) z := by
  obtain ⟨δ₀, hδ₀, c, hc, h⟩ := exists_scalLEBack.{u}
  refine ⟨δ₀, hδ₀, c / 4, by positivity, fun {P} hδ hδle hC {S H} hbub hcn hnow {Q s d x z} hQ
    hQr hQh hs hsf hsmall hx hz hd => ?_⟩
  have hfour : P.C * (4 * Q) * (S.finish - s) ≤ 1 / 2 := by linarith
  refine History.ScalLEBack.mono (fun t ht => ?_) (h hδ hδle hC (Q := 4 * Q)
    (b := S.finish) (by positivity) (by linarith) (by linarith) hs hfour hbub hcn hsf le_rfl ?_)
  · refine (div_one_sub_le_two_mul (by positivity) (le_trans ?_ hfour)).trans (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · simpa using scal_le_four_mul_of_hasCanonicalNeighbourhoods hnow hC hQ hQr hx hz hd

end Riemannian.Surgery
