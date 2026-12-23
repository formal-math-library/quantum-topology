/-
Caps followed forwards along a history.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.CapFlow
import Canon.Lemmas.Riemannian.Surgery.Existence.NewPoints
import Canon.Lemmas.Riemannian.Surgery.Existence.Restriction

/-!
# Caps followed forwards along a history

A ball of the coordinates of a cap made by a surgery at the time `s` is followed through the
surgeries after it: either all of it survives, or at a first surgery one of its points is removed.

* `Riemannian.Surgery.History.IsEarlier`: a history up to an earlier time, with the identification
  of points.
* `Riemannian.Surgery.History.IsUnscathed.exists_isEarlier`: the history up to a given time.
* `Riemannian.Surgery.History.IsCapChart`: coordinates of a surviving ball of a cap.
* `Riemannian.Surgery.History.IsMadeByCap`: the scale of the cap that made a point.
* `Riemannian.Surgery.History.CapsPersist`: persistence of caps up to an age, with a bound.
* `Riemannian.Surgery.History.IsMadeByCap.exists_isCapChart`: the cap at its making.
* `Riemannian.Surgery.History.IsEarlier.exists_isCapChart`: the ball survives, or a first surgery
  removes one of its points.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery.History

open Coord (Space)

universe u

/-- The history `H'` is `H` up to an earlier time, and the map identifies the points of the last
stage of `H` that exist then with points of the last stage of `H'`. -/
inductive IsEarlier : {A : Stage.{u}} → History A → {S : Stage.{u}} → History S →
    OpenPartialHomeomorph S.space.carrier A.space.carrier → Prop
  | refl {S : Stage.{u}} (H : History S) : IsEarlier H H (OpenPartialHomeomorph.refl _)
  | truncate {S : Stage.{u}} (H : History S) {t : ℝ} (ht : t ∈ Ioc S.start S.finish) :
      IsEarlier (H.truncate ht) H (OpenPartialHomeomorph.refl S.space.carrier)
  | surgery {A : Stage.{u}} {HA : History A} {S : Stage.{u}} {H : History S}
      {Φ : OpenPartialHomeomorph S.space.carrier A.space.carrier} (h : IsEarlier HA H Φ)
      (B : Stage.{u}) (old : OpenPartialHomeomorph B.space.carrier S.space.carrier) :
      IsEarlier HA (History.surgery H B old) (old.trans Φ)

variable {P : SurgeryParams} {A S : Stage.{u}} {HA : History A} {H : History S}
  {Φ : OpenPartialHomeomorph S.space.carrier A.space.carrier} {s δ Q r : ℝ}

/-- An earlier history of a bubbling-off solution is one, and it ends no later. -/
theorem IsEarlier.isBubblingOff (h : IsEarlier HA H Φ) (hH : H.IsBubblingOff P) :
    HA.IsBubblingOff P ∧ A.finish ≤ S.finish := by
  induction h with
  | refl H => exact ⟨hH, le_rfl⟩
  | truncate H ht => exact ⟨hH.truncate ht, ht.2⟩
  | surgery h B old ih =>
    obtain ⟨h1, h2⟩ := ih hH.1
    exact ⟨h1, h2.trans (hH.2.1.time_eq ▸ B.start_lt_finish).le⟩

/-- Conditions at all times pass to an earlier history, for conditions that do not see the end of
a stage. -/
theorem IsEarlier.forallTimes (h : IsEarlier HA H Φ) {p : Stage.{u} → ℝ → Prop}
    (hH : H.ForallTimes p)
    (hp : ∀ (S : Stage.{u}) t r, ∀ ht : t ∈ Ioc S.start S.finish, p S r →
      p (S.truncate t ht.1 ht.2) r) :
    HA.ForallTimes p := by
  induction h with
  | refl H => exact hH
  | truncate H ht => exact hH.truncate (fun S r ht' => hp S _ r ht') ht
  | surgery h B old ih => exact ih hH.1

/-- A bound along a trajectory passes to an earlier history. -/
theorem IsEarlier.scalLEBack (h : IsEarlier HA H Φ) (hH : H.IsBubblingOff P) (hs : s < A.finish)
    {B : ℝ → ℝ} {x : S.space.carrier} (hx : H.ScalLEBack s B x) :
    HA.ScalLEBack s B (Φ x) := by
  induction h with
  | refl H => exact hx
  | truncate H ht => exact hx.truncate ht
  | surgery h B old ih =>
    exact ih hH.1 hs (hx.2.resolve_left
      (hs.trans_le ((h.isBubblingOff hH.1).2.trans hH.2.1.time_eq.ge)).not_ge).2

/-- A point made after the earlier history began is made at the same time there. -/
theorem IsEarlier.isNewAt (h : IsEarlier HA H Φ) (hH : H.IsBubblingOff P) (hs : s < A.finish)
    {x : S.space.carrier} (hx : H.IsNewAt s x) : HA.IsNewAt s (Φ x) := by
  induction h with
  | refl H => exact hx
  | truncate H ht =>
    cases H with
    | start S => exact hx
    | surgery H B old => exact hx
  | surgery h B old ih =>
    exact ih hH.1 hs (hx.resolve_left fun h1 =>
      (hs.trans_le ((h.isBubblingOff hH.1).2.trans hH.2.1.time_eq.ge)).ne h1.1).2.2

/-- The surgery at the time `s` made the point where the trajectory of `x` begins, by a cap of
scale `Q`: there the point is in the unit ball of coordinates of such a cap. -/
def IsMadeByCap (P : SurgeryParams) (s Q : ℝ) :
    {S : Stage.{u}} → History S → S.space.carrier → Prop
  | _, .start _, _ => False
  | _, .surgery H B old, x =>
      (s = B.start ∧ x ∉ old.source ∧ (P.h ^ 2)⁻¹ / 2 ≤ Q ∧ Q ≤ 2 * (P.h ^ 2)⁻¹ ∧
        ∃ ψ : Space 3 → B.space.carrier,
          IsSurgeryCap (B.metric B.start) P.δ Q ψ ∧ x ∈ ψ '' Metric.closedBall 0 1) ∨
      (s < B.start ∧ x ∈ old.source ∧ H.IsMadeByCap P s Q (old x))

/-- A point made by a cap is made at that time. -/
theorem IsMadeByCap.isNewAt : ∀ {S : Stage.{u}} {H : History S} {x : S.space.carrier},
    H.IsMadeByCap P s Q x → H.IsNewAt s x
  | _, .start _, _, h => h.elim
  | _, .surgery _ _ _, _, h =>
      Or.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1, h.2.2.isNewAt⟩) h

/-- The scale of the cap that made a point is comparable to `h⁻²`. -/
theorem IsMadeByCap.scale_mem : ∀ {S : Stage.{u}} {H : History S} {x : S.space.carrier},
    H.IsMadeByCap P s Q x → Q ∈ Icc ((P.h ^ 2)⁻¹ / 2) (2 * (P.h ^ 2)⁻¹)
  | _, .start _, _, h => h.elim
  | _, .surgery _ _ _, _, h => h.elim (fun h => ⟨h.2.2.1, h.2.2.2.1⟩) fun h => h.2.2.scale_mem

/-- Every point made by a surgery is made by a cap. -/
theorem IsNewAt.exists_isMadeByCap : ∀ {S : Stage.{u}} {H : History S} {x : S.space.carrier},
    H.IsBubblingOff P → H.IsNewAt s x → ∃ Q, H.IsMadeByCap P s Q x
  | _, .start _, _, _, hx => hx.elim
  | _, .surgery H B old, x, hH, hx => by
    rcases hx with ⟨rfl, hxs⟩ | ⟨hlt, hxs, hx'⟩
    · obtain ⟨Q, ψ, -, hQ, hQ', hψ, hxψ, -⟩ := hH.2.1.exists_cap x hxs
      exact ⟨Q, Or.inl ⟨rfl, hxs, hQ, hQ', ψ, hψ, hxψ⟩⟩
    · exact (IsNewAt.exists_isMadeByCap hH.1 hx').imp fun Q hQ => Or.inr ⟨hlt, hxs, hQ⟩

/-- A point made by a cap after the earlier history began is made by it there. -/
theorem IsEarlier.isMadeByCap (h : IsEarlier HA H Φ) (hH : H.IsBubblingOff P) (hs : s < A.finish)
    {x : S.space.carrier} (hx : H.IsMadeByCap P s Q x) : HA.IsMadeByCap P s Q (Φ x) := by
  induction h with
  | refl H => exact hx
  | truncate H ht =>
    cases H with
    | start S => exact hx
    | surgery H B old => exact hx
  | surgery h B old ih =>
    exact ih hH.1 hs (hx.resolve_left fun h1 =>
      (hs.trans_le ((h.isBubblingOff hH.1).2.trans hH.2.1.time_eq.ge)).ne h1.1).2.2

/-- **The history up to a given time** of a point that exists then. -/
theorem IsUnscathed.exists_isEarlier {t : ℝ} (hst : s < t) :
    ∀ {S : Stage.{u}} {H : History S} {x : S.space.carrier}, H.IsBubblingOff P → t ≤ S.finish →
      H.IsUnscathed s x → ∃ (A : Stage.{u}) (HA : History A)
        (Φ : OpenPartialHomeomorph S.space.carrier A.space.carrier),
        IsEarlier HA H Φ ∧ A.finish = t ∧ x ∈ Φ.source
  | S, .start _, x, _, ht, hx => ⟨_, _, _, .truncate (.start S) ⟨hx.trans_lt hst, ht⟩, rfl,
      mem_univ x⟩
  | _, .surgery H B old, x, hH, ht, hx => by
    rcases lt_or_ge B.start t with h | h
    · exact ⟨_, _, _, .truncate (.surgery H B old) ⟨h, ht⟩, rfl, mem_univ x⟩
    · obtain ⟨hxs, hxu⟩ := hx.resolve_left (hst.trans_le h).not_ge
      obtain ⟨A, HA, Φ, hΦ, hA, hxΦ⟩ :=
        IsUnscathed.exists_isEarlier hst hH.1 (h.trans_eq hH.2.1.time_eq) hxu
      exact ⟨A, HA, _, hΦ.surgery B old, hA, hxs, hxΦ⟩

/-- The metrics seen through a parametrisation only depend on it near each point. -/
theorem family_congr :
    ∀ {S : Stage.{u}} (H : History S) {φ φ' : Space 3 → S.space.carrier} {y : Space 3},
      φ =ᶠ[𝓝 y] φ' → ∀ t, H.family φ t y = H.family φ' t y
  | S, .start _, φ, φ', y, h, t => pullback_eq_of_eventuallyEq (S.metric t) h
  | _, .surgery H B old, φ, φ', y, h, t => by
    show (if B.start ≤ t then pullback (B.metric t) φ else H.family (old ∘ φ) t) y =
      (if B.start ≤ t then pullback (B.metric t) φ' else H.family (old ∘ φ') t) y
    split
    · exact pullback_eq_of_eventuallyEq (B.metric t) h
    · exact family_congr H (h.fun_comp old) t

/-- Up to the time of a surgery the metrics at points that it did not make are those before it. -/
theorem family_surgery_of_le {B : Stage.{u}}
    {old : OpenPartialHomeomorph B.space.carrier S.space.carrier} (hsurg : IsSurgery P S B old)
    {φ : Space 3 → B.space.carrier} {y : Space 3} (hφ : MDifferentiableAt (𝓡 3) (𝓡 3) φ y)
    (hy : φ y ∈ old.source) {t : ℝ} (ht : t ≤ B.start) :
    (History.surgery H B old).family φ t y = H.family (old ∘ φ) t y := by
  rcases ht.lt_or_eq with hlt | rfl
  · exact congrFun (if_neg hlt.not_ge) y
  rw [family_eq_of_start_le le_rfl, family_eq_of_start_le (hsurg.time_eq ▸ S.start_lt_finish.le)]
  ext u v
  show (B.metric B.start).inner (φ y) _ _ = (S.metric B.start).inner (old (φ y))
    (mfderiv (𝓡 3) (𝓡 3) (old ∘ φ) y u) (mfderiv (𝓡 3) (𝓡 3) (old ∘ φ) y v)
  rw [mfderiv_comp y ((hsurg.contMDiffOn_old.contMDiffAt
    (old.open_source.mem_nhds hy)).mdifferentiableAt (by simp)) hφ]
  have hiso := hsurg.isometry (φ y) hy
  rw [← hsurg.time_eq] at hiso
  exact (hiso _ _).symm

/-- Coordinates on the ball of radius `r` of points that no surgery touched back to the time `s`,
in which the metric at that time, multiplied by `Q`, is within `δ` of the standard cap in the
norms of surgery caps. -/
structure IsCapChart (H : History S) (s δ Q r : ℝ) (ι : Space 3 → S.space.carrier) : Prop where
  /-- The coordinates are smooth. -/
  contMDiffOn : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ι (Metric.ball 0 r)
  /-- They are injective. -/
  injOn : InjOn ι (Metric.ball 0 r)
  /-- They are immersed. -/
  injective_mfderiv : ∀ y ∈ Metric.ball (0 : Space 3) r,
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) ι y)
  /-- Their points exist back to `s`. -/
  unscathed : ∀ y ∈ Metric.ball (0 : Space 3) r, H.IsUnscathed s (ι y)
  /-- The rescaled metric at the time `s` is close to the standard cap. -/
  close : ∀ j : ℕ, (j : ℝ) ≤ δ⁻¹ → ∀ x ∈ Metric.ball (0 : Space 3) r, (1 + ‖x‖) ^ (2 + j) *
    ‖iteratedFDeriv ℝ j (fun z => Q • H.family ι s z - StandardCap.capCoord z) x‖ ≤ δ

/-- Caps persist up to the age `θ` with the bound `B`: in every earlier history a point that a cap
of scale `Q` made at most `θ / Q` before the present is in the unit ball of a chart of that cap on
the ball of radius `L`, on which `R ≤ B Q` since. -/
def CapsPersist (P : SurgeryParams) (θ B L : ℝ) {S : Stage.{u}} (H : History S) : Prop :=
  ∀ ⦃A : Stage.{u}⦄ ⦃HA : History A⦄
    ⦃Φ : OpenPartialHomeomorph S.space.carrier A.space.carrier⦄, IsEarlier HA H Φ →
    ∀ (s Q : ℝ) (w : A.space.carrier), HA.IsMadeByCap P s Q w → (A.finish - s) * Q ≤ θ →
      ∃ ι : Space 3 → A.space.carrier, HA.IsCapChart s P.δ Q L ι ∧
        w ∈ ι '' Metric.closedBall 0 1 ∧ ∀ t ∈ Icc s A.finish,
          ∀ y ∈ Metric.ball (0 : Space 3) L, Coord.scal (HA.family ι t) y ≤ B * Q

/-- A cap chart restricts to smaller balls. -/
theorem IsCapChart.mono {ι : Space 3 → S.space.carrier} (h : H.IsCapChart s δ Q r ι) {r' : ℝ}
    (hr : r' ≤ r) : H.IsCapChart s δ Q r' ι :=
  have hsub := Metric.ball_subset_ball (x := (0 : Space 3)) hr
  ⟨h.contMDiffOn.mono hsub, h.injOn.mono hsub, fun y hy => h.injective_mfderiv y (hsub hy),
    fun y hy => h.unscathed y (hsub hy), fun j hj x hx => h.close j hj x (hsub hx)⟩

/-- Persistence on larger balls gives it on smaller ones. -/
theorem CapsPersist.mono {θ B L L' : ℝ} (h : H.CapsPersist P θ B L) (hL : L' ≤ L) :
    H.CapsPersist P θ B L' := fun _ _ _ hE s Q w hw hage =>
  let ⟨ι, hι, hwι, hb⟩ := h hE s Q w hw hage
  ⟨ι, hι.mono hL, hwι, fun t ht y hy => hb t ht y (Metric.ball_subset_ball hL hy)⟩

/-- A cap chart whose points survive a surgery gives one after it. -/
theorem IsCapChart.surgery {ι : Space 3 → S.space.carrier} (h : H.IsCapChart s δ Q r ι)
    {B : Stage.{u}} {old : OpenPartialHomeomorph B.space.carrier S.space.carrier}
    (hsurg : IsSurgery P S B old) (hs : s ≤ B.start)
    (hι : MapsTo ι (Metric.ball 0 r) old.target) :
    (History.surgery H B old).IsCapChart s δ Q r (old.symm ∘ ι) ∧
      ∀ y ∈ Metric.ball (0 : Space 3) r, ∀ t ≤ B.start,
        (History.surgery H B old).family (old.symm ∘ ι) t y = H.family ι t y := by
  have hsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (old.symm ∘ ι) (Metric.ball 0 r) :=
    hsurg.contMDiffOn_old_symm.comp h.contMDiffOn hι
  have hfam : ∀ y ∈ Metric.ball (0 : Space 3) r, ∀ t ≤ B.start,
      (History.surgery H B old).family (old.symm ∘ ι) t y = H.family ι t y := fun y hy t ht =>
    (family_surgery_of_le hsurg
      ((hsm.contMDiffAt (Metric.isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp))
      (old.map_target (hι hy)) ht).trans
      (family_congr H (eventually_of_mem (Metric.isOpen_ball.mem_nhds hy)
        fun z hz => old.right_inv (hι hz)) t)
  refine ⟨⟨hsm, fun y hy z hz he => h.injOn hy hz (old.symm.injOn (hι hy) (hι hz) he),
    fun y hy => ?_, fun y hy => Or.inr ⟨old.map_target (hι hy), ?_⟩, fun j hj x hx => ?_⟩, hfam⟩
  · have hm : old.MDifferentiable (𝓡 3) (𝓡 3) :=
      ⟨hsurg.contMDiffOn_old.mdifferentiableOn (by simp),
        hsurg.contMDiffOn_old_symm.mdifferentiableOn (by simp)⟩
    rw [mfderiv_comp y (hm.mdifferentiableAt_symm (hι hy))
      ((h.contMDiffOn.contMDiffAt (Metric.isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp))]
    exact (hm.symm.mfderiv_injective (hι hy)).comp (h.injective_mfderiv y hy)
  · rw [Function.comp_apply, old.right_inv (hι hy)]
    exact h.unscathed y hy
  · rw [(Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx) fun z hz =>
      show Q • (History.surgery H B old).family (old.symm ∘ ι) s z - StandardCap.capCoord z =
        Q • H.family ι s z - StandardCap.capCoord z by rw [hfam z hz s hs]).iteratedFDeriv
      ℝ j |>.eq_of_nhds]
    exact h.close j hj x hx

/-- **The cap at its making.** A point made by a cap of scale `Q` at the time `s` is, in the history
up to the end of the stage that begins then, in the unit ball of coordinates of a cap of that
scale. -/
theorem IsMadeByCap.exists_isCapChart (hδ : 0 < P.δ) (hδ1 : P.δ < 1) :
    ∀ {S : Stage.{u}} {H : History S} {x : S.space.carrier}, H.IsBubblingOff P →
      H.IsMadeByCap P s Q x → ∃ (A : Stage.{u}) (HA : History A)
        (Φ : OpenPartialHomeomorph S.space.carrier A.space.carrier)
        (ψ : Space 3 → A.space.carrier),
        IsEarlier HA H Φ ∧ x ∈ Φ.source ∧ A.start = s ∧
          HA.IsCapChart s P.δ Q (Real.exp P.δ⁻¹) ψ ∧ Φ x ∈ ψ '' Metric.closedBall 0 1
  | _, .start _, _, _, hx => hx.elim
  | _, .surgery H B old, x, hH, hx => by
    rcases hx with ⟨rfl, -, -, -, ψ, hψ, hxψ⟩ | ⟨-, hxs, hx'⟩
    · refine ⟨B, _, _, ψ, .refl _, mem_univ x, rfl, ⟨hψ.contMDiffOn, hψ.injOn,
        fun y hy => hψ.injective_mfderiv hδ hδ1 hy, fun y _ => Or.inl le_rfl,
        fun j hj z hz => ?_⟩, hxψ⟩
      rw [family_eq_of_start_le le_rfl]
      exact hψ.close j hj z hz
    · obtain ⟨A, HA, Φ, ψ, hΦ, hxΦ, hA, hψ, hxψ⟩ :=
        IsMadeByCap.exists_isCapChart hδ hδ1 hH.1 hx'
      exact ⟨A, HA, _, ψ, hΦ.surgery B old, ⟨hxs, hxΦ⟩, hA, hψ, hxψ⟩

/-- A point made at the time `s` is, in the history up to the end of the stage that begins then, in
the unit ball of the coordinates of a cap of scale about `h⁻²`. -/
theorem IsNewAt.exists_isCapChart (hδ : 0 < P.δ) (hδ1 : P.δ < 1) {x : S.space.carrier}
    (hH : H.IsBubblingOff P) (hx : H.IsNewAt s x) :
    ∃ (A : Stage.{u}) (HA : History A) (Φ : OpenPartialHomeomorph S.space.carrier A.space.carrier)
      (Q : ℝ) (ψ : Space 3 → A.space.carrier),
      IsEarlier HA H Φ ∧ x ∈ Φ.source ∧ A.start = s ∧ (P.h ^ 2)⁻¹ / 2 ≤ Q ∧
        Q ≤ 2 * (P.h ^ 2)⁻¹ ∧ HA.IsCapChart s P.δ Q (Real.exp P.δ⁻¹) ψ ∧
        Φ x ∈ ψ '' Metric.closedBall 0 1 := by
  obtain ⟨Q, hQ⟩ := hx.exists_isMadeByCap hH
  obtain ⟨A, HA, Φ, ψ, h1, h2, h3, h4, h5⟩ := hQ.exists_isCapChart hδ hδ1 hH
  exact ⟨A, HA, Φ, Q, ψ, h1, h2, h3, hQ.scale_mem.1, hQ.scale_mem.2, h4, h5⟩

/-- **A cap followed forwards.** A cap chart of an earlier history either continues to the present
or to a first surgery, one that removes some of its points. -/
theorem IsEarlier.exists_isCapChart (h : IsEarlier HA H Φ) (hH : H.IsBubblingOff P)
    (hs : s < A.finish) {ιA : Space 3 → A.space.carrier} (hι : HA.IsCapChart s δ Q r ιA) :
    (∃ ι : Space 3 → S.space.carrier, H.IsCapChart s δ Q r ι ∧
      ∀ y ∈ Metric.ball (0 : Space 3) r, ι y ∈ Φ.source ∧ Φ (ι y) = ιA y ∧
        ∀ t ≤ A.finish, H.family ι t y = HA.family ιA t y) ∨
    ∃ (A' : Stage.{u}) (H' : History A') (B : Stage.{u})
      (old : OpenPartialHomeomorph B.space.carrier A'.space.carrier)
      (Φ' : OpenPartialHomeomorph S.space.carrier A'.space.carrier)
      (ι : Space 3 → A'.space.carrier),
      IsEarlier H' H Φ' ∧ IsSurgery P A' B old ∧ A.finish ≤ A'.finish ∧ A'.finish < S.finish ∧
        H'.IsCapChart s δ Q r ι ∧
        (∀ x ∈ Φ.source, ∀ y ∈ Metric.ball (0 : Space 3) r, Φ x = ιA y →
          x ∈ Φ'.source ∧ Φ' x = ι y ∧ ι y ∈ old.target) ∧
        (∃ y ∈ Metric.ball (0 : Space 3) r, ι y ∉ old.target) ∧
        ∀ y ∈ Metric.ball (0 : Space 3) r, ∀ t ≤ A.finish,
          H'.family ι t y = HA.family ιA t y := by
  induction h with
  | refl H => exact Or.inl ⟨ιA, hι, fun y _ => ⟨mem_univ _, rfl, fun t _ => rfl⟩⟩
  | truncate H ht =>
    refine Or.inl ⟨ιA, ⟨hι.contMDiffOn, hι.injOn, hι.injective_mfderiv, fun y hy => ?_,
      fun j hj x hx => ?_⟩, fun y _ => ⟨mem_univ _, rfl, fun t _ => ?_⟩⟩
    · have := hι.unscathed y hy
      cases H with
      | start S => exact this
      | surgery H B old => exact this
    · have e : (H.truncate ht).family ιA = H.family ιA := family_truncate ht ιA
      exact e ▸ hι.close j hj x hx
    · have e : (H.truncate ht).family ιA = H.family ιA := family_truncate ht ιA
      exact (congrFun (congrFun e t) _).symm
  | @surgery A HA S H Φ h B old ih =>
    obtain ⟨hH', hsurg, -⟩ := hH
    have hle : A.finish ≤ B.start := (h.isBubblingOff hH').2.trans hsurg.time_eq.ge
    rcases ih hH' hs hι with ⟨ι, hch, hrel⟩ |
      ⟨A', H', B', old', Φ', ι, hE, hS', hA', hlt, hch, htar, hfail, hfam⟩
    · by_cases hmaps : MapsTo ι (Metric.ball 0 r) old.target
      · obtain ⟨hch', hfam⟩ := hch.surgery hsurg (hs.le.trans hle) hmaps
        refine Or.inl ⟨old.symm ∘ ι, hch', fun y hy => ?_⟩
        obtain ⟨h1, h2, h3⟩ := hrel y hy
        refine ⟨⟨old.map_target (hmaps hy), ?_⟩, ?_, fun t ht => (hfam y hy t (ht.trans hle)).trans
          (h3 t ht)⟩
        · show old (old.symm (ι y)) ∈ Φ.source
          rwa [old.right_inv (hmaps hy)]
        · show Φ (old (old.symm (ι y))) = ιA y
          rwa [old.right_inv (hmaps hy)]
      · obtain ⟨y, hy, hyt⟩ : ∃ y ∈ Metric.ball (0 : Space 3) r, ι y ∉ old.target := by
          simpa only [MapsTo, not_forall, exists_prop] using hmaps
        refine Or.inr ⟨S, H, B, old, old.trans (OpenPartialHomeomorph.refl _), ι,
          (IsEarlier.refl H).surgery B old, hsurg, (h.isBubblingOff hH').2,
          hsurg.time_eq ▸ B.start_lt_finish, hch, fun x hx z hz he => ?_, ⟨y, hy, hyt⟩,
          fun z hz t ht => (hrel z hz).2.2 t ht⟩
        have : ι z = old x := Φ.injOn (hrel z hz).1 hx.2 ((hrel z hz).2.1.trans he.symm)
        refine ⟨⟨hx.1, mem_univ _⟩, this.symm, ?_⟩
        rw [this]
        exact old.map_source hx.1
    · exact Or.inr ⟨A', H', B', old', _, ι, hE.surgery B old, hS', hA',
        hlt.trans (hsurg.time_eq ▸ B.start_lt_finish), hch,
        fun x hx z hz he =>
          let ⟨h1, h2, h3⟩ := htar (old x) hx.2 z hz he
          ⟨⟨hx.1, h1⟩, h2, h3⟩, hfail, hfam⟩

end Riemannian.Surgery.History

end
