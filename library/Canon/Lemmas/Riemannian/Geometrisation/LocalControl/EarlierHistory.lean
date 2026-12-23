/-
Earlier histories along the trajectory of a point, and bounds forwards in time along it.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.BallBack
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ParabolicControl.Along
import Canon.Lemmas.Riemannian.Surgery.Existence.CapChart

/-!
# Trajectories forwards in time

* `Riemannian.Surgery.History.IsEarlier.isUnscathed`, `IsEarlier.valueBack_eq`,
  `IsEarlier.mem_source`, `IsEarlier.forallBack`: a trajectory in an earlier history.
* `Riemannian.Surgery.History.exists_isEarlier_start`: the stage that begins at a given time.
* `Riemannian.Surgery.History.scalBack_le_div_of_valueBack_rate`, `scalBack_le_div`: with a bound
  of the rate along the trajectory or canonical neighbourhoods, a bound on the scalar curvature
  along a trajectory holds for a definite time afterwards.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery.History

universe u

variable {P : SurgeryParams} {A S : Stage.{u}} {HA : History A} {H : History S}
  {Φ : OpenPartialHomeomorph S.space.carrier A.space.carrier} {s : ℝ}

/-- A point that no surgery touched is such a point in an earlier history. -/
theorem IsEarlier.isUnscathed (h : IsEarlier HA H Φ) (hH : H.IsBubblingOff P) (hs : s < A.finish)
    {x : S.space.carrier} (hx : H.IsUnscathed s x) : HA.IsUnscathed s (Φ x) := by
  induction h with
  | refl H => exact hx
  | truncate H ht =>
    cases H with
    | start S => exact hx
    | surgery H B old => exact hx
  | surgery h B old ih =>
    exact ih hH.1 hs (hx.resolve_left
      (hs.trans_le ((h.isBubblingOff hH.1).2.trans hH.2.1.time_eq.ge)).not_ge).2

/-- A point unscathed back to a time before the end of an earlier history exists there. -/
theorem IsEarlier.mem_source (h : IsEarlier HA H Φ) (hH : H.IsBubblingOff P) (hs : s < A.finish)
    {x : S.space.carrier} (hx : H.IsUnscathed s x) : x ∈ Φ.source := by
  induction h with
  | refl H => exact mem_univ x
  | truncate H ht => exact mem_univ x
  | surgery h B old ih =>
    obtain ⟨hxs, hu⟩ := hx.resolve_left
      (hs.trans_le ((h.isBubblingOff hH.1).2.trans hH.2.1.time_eq.ge)).not_ge
    exact ⟨hxs, ih hH.1 hs hu⟩

/-- Conditions along a trajectory pass to an earlier history, for conditions that do not see the
end of a stage. -/
theorem IsEarlier.forallBack (h : IsEarlier HA H Φ) (hH : H.IsBubblingOff P) (hs : s < A.finish)
    {q : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop}
    (hq : ∀ (S : Stage.{u}) t r, ∀ ht : t ∈ Ioc S.start S.finish, ∀ x,
      q S r x → q (S.truncate t ht.1 ht.2) r x)
    {x : S.space.carrier} (hxΦ : x ∈ Φ.source) (hx : H.ForallBack q s x) :
    HA.ForallBack q s (Φ x) := by
  induction h with
  | refl H => exact hx
  | truncate H ht => exact hx.truncate (fun S r ht' z => hq S _ r ht' z) ht
  | surgery h B old ih =>
    exact ih hH.1 hs hxΦ.2
      (hx.2 (hs.trans_le ((h.isBubblingOff hH.1).2.trans hH.2.1.time_eq.ge)) hxΦ.1)

/-- A value at a time before the end of an earlier history is the value there, for quantities
that do not see the end of a stage. -/
theorem IsEarlier.valueBack_eq {α : Sort*} {f : ∀ S : Stage.{u}, ℝ → S.space.carrier → α}
    (hf : ∀ (S : Stage.{u}) t (ht : t ∈ Ioc S.start S.finish) r (z : S.space.carrier),
      f (S.truncate t ht.1 ht.2) r z = f S r z)
    (h : IsEarlier HA H Φ) (hH : H.IsBubblingOff P) {t : ℝ} (ht : t < A.finish)
    {x : S.space.carrier} : H.valueBack f t x = HA.valueBack f t (Φ x) := by
  induction h with
  | refl H => rfl
  | @truncate S H u hu =>
    cases H with
    | start S => exact (hf S u hu t x).symm
    | @surgery A' H _ old =>
      show (if S.start ≤ t then f S t x else _) = if S.start ≤ t then _ else _
      split
      · exact (hf S u hu t x).symm
      · rfl
  | surgery h B old ih =>
    have hlt := ht.trans_le ((h.isBubblingOff hH.1).2.trans hH.2.1.time_eq.ge)
    exact (if_neg hlt.not_ge).trans (ih hH.1 ht)

/-- **The stage that begins at a time** to which a point is unscathed, where a property of the
value there forces a stage to begin. -/
theorem exists_isEarlier_start {N : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop}
    (hN : ∀ (S : Stage.{u}) t z, N S t z → t = S.start) :
    ∀ {S : Stage.{u}} {H : History S} {x : S.space.carrier}, H.IsUnscathed s x →
      H.valueBack N s x →
      ∃ (A : Stage.{u}) (HA : History A)
        (Φ : OpenPartialHomeomorph S.space.carrier A.space.carrier),
        IsEarlier HA H Φ ∧ x ∈ Φ.source ∧ A.start = s ∧ N A s (Φ x)
  | S, .start _, x, _, hv => ⟨S, _, _, .refl _, mem_univ x, (hN S s x hv).symm, hv⟩
  | _, .surgery H B old, x, hx, hv => by
    rcases le_or_gt B.start s with h | h
    · rw [valueBack, if_pos h] at hv
      exact ⟨B, _, _, .refl _, mem_univ x, (hN B s x hv).symm, hv⟩
    · rw [valueBack, if_neg h.not_ge] at hv
      obtain ⟨hxs, hu⟩ := hx.resolve_left h.not_ge
      obtain ⟨A, HA, Φ, h1, h2, h3, h4⟩ := exists_isEarlier_start hN hu hv
      exact ⟨A, HA, _, h1.surgery B old, ⟨hxs, h2⟩, h3, h4⟩

/-- A condition that implies another at one time gives it backwards at that time. -/
theorem valueBack_mono_at {p q : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop} {t : ℝ}
    (hpq : ∀ (S : Stage.{u}) x, p S t x → q S t x) {x : S.space.carrier}
    (h : H.valueBack p t x) : H.valueBack q t x := by
  induction H with
  | start S => exact hpq S x h
  | @surgery A H B old ih =>
    rw [valueBack] at h ⊢
    split at h
    · next hB => rw [if_pos hB]; exact hpq B x h
    · next hB => rw [if_neg hB]; exact ih h

/-- A bound of the form `Q / (1 - k Q d)` continued by the same for a further time. -/
theorem div_one_sub_div_eq {Q k d e : ℝ} (hd : 0 < 1 - k * Q * d) :
    Q / (1 - k * Q * d) / (1 - k * (Q / (1 - k * Q * d)) * e) = Q / (1 - k * Q * (d + e)) := by
  have h : 1 - k * (Q / (1 - k * Q * d)) * e = (1 - k * Q * (d + e)) / (1 - k * Q * d) := by
    field_simp
    ring
  rw [h, div_div_div_cancel_right₀ hd.ne']

/-- **A bound forwards in time along a trajectory.** With `|ΔR + 2|Ric|²| ≤ C R²` at the times in
`(a, t)` along a trajectory where `R ≥ η`, inside the stages, `R ≤ Q` at the time `a`, where
`Q ≥ η`, gives `R ≤ Q / (1 - C Q (t - a))` at the time `t` while this is finite. -/
theorem scalBack_le_div_of_valueBack_rate {C η : ℝ} (hC : 0 ≤ C) :
    ∀ {S : Stage.{u}} {H : History S} {x : S.space.carrier} {a t Q : ℝ}, H.IsBubblingOff P →
      (∀ u ∈ Ioo a t, H.valueBack (fun S' u z => S'.start < u → η ≤ Global.scal (S'.metric u) z →
        |Global.lap (S'.metric u) (Global.scal (S'.metric u)) z +
          2 * Global.ricNormSq (S'.metric u) z| ≤ C * Global.scal (S'.metric u) z ^ 2) u x) →
      0 < Q → η ≤ Q → H.IsUnscathed a x →
      a ≤ t → t ≤ S.finish → C * Q * (t - a) < 1 → H.scalBack a x ≤ Q →
      H.scalBack t x ≤ Q / (1 - C * Q * (t - a)) := by
  have hstage : ∀ {B : Stage.{u}} {x : B.space.carrier} {a t Q : ℝ},
      (∀ u ∈ Ioo a t, η ≤ Global.scal (B.metric u) x →
        |Global.lap (B.metric u) (Global.scal (B.metric u)) x +
          2 * Global.ricNormSq (B.metric u) x| ≤ C * Global.scal (B.metric u) x ^ 2) →
      0 < Q → η ≤ Q → B.start ≤ a → a ≤ t → t ≤ B.finish → C * Q * (t - a) < 1 →
      Global.scal (B.metric a) x ≤ Q →
      Global.scal (B.metric t) x ≤ Q / (1 - C * Q * (t - a)) := by
    intro B x a t Q hrate hQ hQr ha hat ht hsmall hle
    have hsub : Icc a t ⊆ Icc B.start B.finish := Icc_subset_Icc ha ht
    have h := le_div_of_abs_deriv_le_sq (f := fun u => Global.scal (B.metric u) x)
      (f' := fun u => Global.lap (B.metric u) (Global.scal (B.metric u)) x +
        2 * Global.ricNormSq (B.metric u) x) (ordConnected_Icc (a := a) (b := t)) hC hQ
      (fun u hu => ((B.flow.hasDerivWithinAt_scal (hsub hu) x).continuousWithinAt).mono hsub)
      (fun u hu hQu => by
        rw [interior_Icc] at hu
        exact ⟨(B.flow.hasDerivWithinAt_scal (hsub (Ioo_subset_Icc_self hu)) x).hasDerivAt
          (Icc_mem_nhds (ha.trans_lt hu.1) (hu.2.trans_le ht)), hrate u hu (hQr.trans hQu.le)⟩)
      (left_mem_Icc.2 hat) (right_mem_Icc.2 hat) hle
      (by rwa [abs_of_nonneg (sub_nonneg.2 hat)])
    rwa [abs_of_nonneg (sub_nonneg.2 hat)] at h
  intro S H
  induction H with
  | start S =>
    intro x a t Q hH hrate hQ hQr hu hat ht hsmall hle
    exact hstage (fun u hu' => hrate u hu' ((show S.start ≤ a from hu).trans_lt hu'.1))
      hQ hQr hu hat ht hsmall hle
  | @surgery A H B old ih =>
    intro x a t Q hH hrate hQ hQr hu hat ht hsmall hle
    have hT := hH.2.1.time_eq
    have hlast : ∀ u ∈ Ioo a t, B.start < u → η ≤ Global.scal (B.metric u) x →
        |Global.lap (B.metric u) (Global.scal (B.metric u)) x +
          2 * Global.ricNormSq (B.metric u) x| ≤ C * Global.scal (B.metric u) x ^ 2 :=
      fun u hu' hBu => by
        have h := hrate u hu'
        rw [valueBack, if_pos hBu.le] at h
        exact h hBu
    rcases le_or_gt B.start a with hBa | hBa
    · rw [scalBack_of_start_le hBa] at hle
      rw [scalBack_of_start_le (hBa.trans hat)]
      exact hstage (fun u hu' => hlast u hu' (hBa.trans_lt hu'.1)) hQ hQr hBa hat ht hsmall hle
    obtain ⟨hx, hu'⟩ := hu.resolve_left hBa.not_ge
    have hrate' : ∀ u ∈ Ioo a (min t B.start), H.valueBack (fun S' u z => S'.start < u →
        η ≤ Global.scal (S'.metric u) z →
        |Global.lap (S'.metric u) (Global.scal (S'.metric u)) z +
          2 * Global.ricNormSq (S'.metric u) z| ≤ C * Global.scal (S'.metric u) z ^ 2) u (old x) :=
      fun u hu => by
        have h := hrate u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
        rwa [valueBack, if_neg (hu.2.trans_le (min_le_right _ _)).not_ge] at h
    rw [scalBack, valueBack, if_neg hBa.not_ge] at hle
    rcases lt_or_ge t B.start with hlt | hge
    · rw [scalBack, valueBack, if_neg hlt.not_ge]
      rw [min_eq_left hlt.le] at hrate'
      exact ih hH.1 hrate' hQ hQr hu' hat (hlt.le.trans_eq hT) hsmall hle
    -- across the surgery
    rw [min_eq_right hge] at hrate'
    have hsm : C * Q * (B.start - a) ≤ C * Q * (t - a) := by gcongr
    have hpos : 0 < 1 - C * Q * (B.start - a) := by linarith
    set Q' := Q / (1 - C * Q * (B.start - a)) with hQ'
    have hQQ' : Q ≤ Q' := by
      rw [hQ', le_div_iff₀ hpos]
      nlinarith [mul_nonneg (mul_nonneg hC hQ.le) (sub_nonneg.2 hBa.le)]
    have h1 := ih hH.1 hrate' hQ hQr hu' hBa.le hT.le (hsm.trans_lt hsmall) hle
    rw [scalBack_of_start_le (hT ▸ A.start_lt_finish.le), hT, ← scal_start_eq hH.2.1 hx, ← hT]
      at h1
    rw [scalBack_of_start_le hge]
    refine (hstage (fun u hu => hlast u ⟨hBa.trans hu.1, hu.2⟩ hu.1) (hQ.trans_le hQQ')
      (hQr.trans hQQ') le_rfl hge ht ?_ h1).trans_eq ?_
    · rw [hQ', mul_div_assoc', div_mul_eq_mul_div, div_lt_one hpos]
      linarith
    · rw [hQ', div_one_sub_div_eq hpos, sub_add_sub_cancel']

/-- With canonical neighbourhoods before the present the bound forwards in time holds with
`C = P.C`, for `Q ≥ r⁻²`. -/
theorem scalBack_le_div (hC : 0 ≤ P.C) {S : Stage.{u}} {H : History S} {x : S.space.carrier}
    {a t Q : ℝ} (hH : H.IsBubblingOff P) (hcn : H.CanonicalBefore P S.finish) (hQ : 0 < Q)
    (hQr : (P.r ^ 2)⁻¹ ≤ Q) (hu : H.IsUnscathed a x) (hat : a ≤ t) (ht : t ≤ S.finish)
    (hsmall : P.C * Q * (t - a) < 1) (hle : H.scalBack a x ≤ Q) :
    H.scalBack t x ≤ Q / (1 - P.C * Q * (t - a)) := by
  refine scalBack_le_div_of_valueBack_rate hC hH (fun u hu' => ?_) hQ hQr hu hat ht hsmall hle
  exact valueBack_mono_at (fun _ z hp _ hz => (hp (hu'.2.trans_le ht) z hz).2.2)
    ((hcn.forallBack (fun _ _ hp _ => hp) x).valueBack hH hu ⟨hu'.1.le, hu'.2.le.trans ht⟩)

end Riemannian.Surgery.History
