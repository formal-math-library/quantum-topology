/-
Conditions along trajectories: change of the condition, values and truncations.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.Truncation
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Backward
import Canon.Lemmas.Riemannian.Surgery.Existence.Restriction

/-!
# Conditions along the trajectory of a point

* `Riemannian.Surgery.History.ForallBack.imp_valid`: a weaker condition, on valid stages.
* `Riemannian.Surgery.History.forallBack_of_forall_valueBack`: from the values to a condition.
* `Riemannian.Surgery.History.forallBack_of_forall_truncate`: a condition at the times inside the
  stages from statements on histories that end at those times.
* `Riemannian.Surgery.History.exists_stage_of_valueBack`: the stage that has a given value.
* `Riemannian.Surgery.History.scalLEBack_of_forall_scalBack_le`: a bound from values.
* `Riemannian.Surgery.History.ScalLEBack.scalBack_le`: values from a bound.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Riemannian.Surgery.History

universe u

variable {P : SurgeryParams} {S : Stage.{u}} {H : History S} {x : S.space.carrier} {s : ℝ}

/-- A weaker condition holds along the trajectory as well. -/
theorem ForallBack.imp_valid {p q : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop}
    (hH : H.IsBubblingOff P) (h : H.ForallBack p s x)
    (hpq : ∀ (B : Stage.{u}) (t : ℝ) (z : B.space.carrier), B.IsValid P → t ∈ Icc s S.finish →
      t ∈ Icc B.start B.finish → p B t z → q B t z) :
    H.ForallBack q s x := by
  induction H with
  | start S =>
    exact fun t ht => hpq S t x hH.2.1 ⟨(le_max_left _ _).trans ht.1, ht.2⟩
      ⟨(le_max_right _ _).trans ht.1, ht.2⟩ (h t ht)
  | @surgery A H B old ih =>
    refine ⟨fun t ht => hpq B t x hH.2.2 ⟨(le_max_left _ _).trans ht.1, ht.2⟩
      ⟨(le_max_right _ _).trans ht.1, ht.2⟩ (h.1 t ht), fun hlt hx => ?_⟩
    refine ih hH.1 (h.2 hlt hx) fun C t z hC ht => hpq C t z hC ⟨ht.1, ht.2.trans ?_⟩
    exact hH.2.1.time_eq.symm.le.trans B.start_lt_finish.le

/-- The conjunction of two conditions along a trajectory. -/
theorem ForallBack.and {p q : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop} {s : ℝ} :
    ∀ {S : Stage.{u}} {H : History S} {x : S.space.carrier}, H.ForallBack p s x →
      H.ForallBack q s x → H.ForallBack (fun B t z => p B t z ∧ q B t z) s x
  | _, .start _, _, h, h' => fun t ht => ⟨h t ht, h' t ht⟩
  | _, .surgery _ _ _, _, h, h' => ⟨fun t ht => ⟨h.1 t ht, h'.1 t ht⟩,
      fun h1 h2 => ForallBack.and (h.2 h1 h2) (h'.2 h1 h2)⟩

/-- What holds of the values at the times between `s` and the present holds inside the stages
along the trajectory. -/
theorem forallBack_of_forall_valueBack {v : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop}
    (hH : H.IsBubblingOff P) (h : ∀ t ∈ Ioo s S.finish, H.valueBack v t x) :
    H.ForallBack (fun B t z => s < t → t ∈ Ioo B.start B.finish → v B t z) s x := by
  induction H with
  | start S => exact fun t _ hst ht => h t ⟨hst, ht.2⟩
  | @surgery A H B old ih =>
    refine ⟨fun t _ hst ht => ?_, fun hlt hx => ih hH.1 fun t ht => ?_⟩
    · have h1 := h t ⟨hst, ht.2⟩
      rwa [valueBack, if_pos ht.1.le] at h1
    · have h1 : t < B.start := hH.2.1.time_eq ▸ ht.2
      have h2 := h t ⟨ht.1, h1.trans B.start_lt_finish⟩
      rwa [valueBack, if_neg h1.not_ge] at h2

/-- **From histories that end inside the stages.** If a condition along the trajectory and a
condition `v` at the times inside the stages give `p` at the last time of every history with the
properties `Good`, they give `p` at the times inside the stages.  None of the conditions sees the
end of a stage. -/
theorem forallBack_of_forall_truncate {Good : ∀ S : Stage.{u}, History S → Prop}
    (hGood : IsTruncationStable Good)
    {q v p : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop}
    (hqr : ∀ (B : Stage.{u}) (t : ℝ) (ht : t ∈ Ioc B.start B.finish) (r : ℝ) (z : B.space.carrier),
      r ∈ Icc B.start t → q B r z → q (B.truncate t ht.1 ht.2) r z)
    (hvr : ∀ (B : Stage.{u}) (t : ℝ) (ht : t ∈ Ioc B.start B.finish) (z : B.space.carrier),
      v B t z → v (B.truncate t ht.1 ht.2) t z)
    (hpr : ∀ (B : Stage.{u}) (t : ℝ) (ht : t ∈ Ioc B.start B.finish) (z : B.space.carrier),
      p (B.truncate t ht.1 ht.2) t z → p B t z)
    (hH : H.IsBubblingOff P) (hgood : Good S H) (hu : H.IsUnscathed s x)
    (hq : H.ForallBack q s x)
    (hv : H.ForallBack (fun B t z => s < t → t ∈ Ioo B.start B.finish → v B t z) s x)
    (hstep : ∀ {B : Stage.{u}} {H' : History B} (z : B.space.carrier), H'.IsBubblingOff P →
      Good B H' → B.finish ∈ Ioo s S.finish → H'.IsUnscathed s z → H'.ForallBack q s z →
      v B B.finish z → p B B.finish z) :
    H.ForallBack (fun B t z => s < t → t ∈ Ioo B.start B.finish → p B t z) s x := by
  induction H with
  | start S =>
    intro t ht hst hti
    have hI : t ∈ Ioc S.start S.finish := Ioo_subset_Ioc_self hti
    exact hpr S t hI x (hstep (H' := (History.start S).truncate hI) x (hH.truncate hI)
      (hGood.shorten_start S t hI.1 hI.2 hgood) ⟨hst, hti.2⟩ hu
      (fun r hr => hqr S t hI r x ⟨(le_max_right _ _).trans hr.1, hr.2⟩
        (hq r ⟨hr.1, hr.2.trans hI.2⟩))
      (hvr S t hI x (hv t ht hst hti)))
  | @surgery A H B old ih =>
    refine ⟨fun t ht hst hti => ?_, fun hlt hx => ?_⟩
    · have hI : t ∈ Ioc B.start B.finish := Ioo_subset_Ioc_self hti
      exact hpr B t hI x (hstep (H' := (History.surgery H B old).truncate hI) x (hH.truncate hI)
        (hGood.shorten_surgery H B old t hI.1 hI.2 hgood) ⟨hst, hti.2⟩ hu
        ⟨fun r hr => hqr B t hI r x ⟨(le_max_right _ _).trans hr.1, hr.2⟩
          (hq.1 r ⟨hr.1, hr.2.trans hI.2⟩), hq.2⟩
        (hvr B t hI x (hv.1 t ht hst hti)))
    · refine ih hH.1 (hGood.drop_last H B old hgood) (hu.resolve_left hlt.not_ge).2
        (hq.2 hlt hx) (hv.2 hlt hx) fun z h1 h2 h3 => hstep z h1 h2 ⟨h3.1, h3.2.trans_le ?_⟩
      exact hH.2.1.time_eq.symm.le.trans B.start_lt_finish.le

/-- The stage at a time before the present in which the point has a value, with the conditions
along the trajectory there. -/
theorem exists_stage_of_valueBack {N p : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop}
    (hH : H.IsBubblingOff P) (hs : s < S.finish) (hu : H.IsUnscathed s x)
    (hN : H.valueBack N s x) (hp : H.ForallBack p s x) :
    ∃ (B : Stage.{u}) (z : B.space.carrier), B.IsValid P ∧ s ∈ Ico B.start B.finish ∧
      B.finish ≤ S.finish ∧ N B s z ∧ ∀ t ∈ Icc s B.finish, p B t z := by
  induction H with
  | start S => exact ⟨S, x, hH.2.1, ⟨hu, hs⟩, le_rfl, hN, fun t ht =>
      hp t ⟨max_le ht.1 ((hu : S.start ≤ s).trans ht.1), ht.2⟩⟩
  | @surgery A H B old ih =>
    rcases le_or_gt B.start s with hBs | hBs
    · rw [valueBack, if_pos hBs] at hN
      exact ⟨B, x, hH.2.2, ⟨hBs, hs⟩, le_rfl, hN, fun t ht =>
        hp.1 t ⟨max_le ht.1 (hBs.trans ht.1), ht.2⟩⟩
    · rw [valueBack, if_neg hBs.not_ge] at hN
      obtain ⟨hx, hu'⟩ := hu.resolve_left hBs.not_ge
      obtain ⟨C, z, h1, h2, h3, h4, h5⟩ :=
        ih hH.1 (hH.2.1.time_eq ▸ hBs) hu' hN (hp.2 hBs hx)
      exact ⟨C, z, h1, h2, h3.trans (hH.2.1.time_eq.symm.le.trans B.start_lt_finish.le), h4, h5⟩

/-- Values of the scalar curvature below a bound back to a time to which the point exists bound it
along the trajectory. -/
theorem scalLEBack_of_forall_scalBack_le {b : ℝ → ℝ} (hH : H.IsBubblingOff P)
    (hu : H.IsUnscathed s x) (h : ∀ t ∈ Icc s S.finish, H.scalBack t x ≤ b t) :
    H.ScalLEBack s b x := by
  induction H with
  | start S => exact ⟨hu, fun t ht => h t ht⟩
  | @surgery A H B old ih =>
    refine ⟨fun t ht => ?_, hu.imp_right fun hu' => ⟨hu'.1, ih hH.1 hu'.2 fun t ht => ?_⟩⟩
    · have h1 := h t ⟨(le_max_left _ _).trans ht.1, ht.2⟩
      rwa [scalBack_of_start_le ((le_max_right _ _).trans ht.1)] at h1
    · have hT := hH.2.1.time_eq
      have h1 := h t ⟨ht.1, ht.2.trans (hT.symm.le.trans B.start_lt_finish.le)⟩
      rcases ht.2.lt_or_eq with hlt | rfl
      · rwa [scalBack, valueBack, if_neg (hT ▸ hlt).not_ge] at h1
      · rw [scalBack_of_start_le A.start_lt_finish.le]
        rw [← hT] at h1 ⊢
        rw [scalBack_of_start_le le_rfl, scal_start_eq hH.2.1 hu'.1, ← hT] at h1
        exact h1

/-- A bound along the trajectory bounds the values. -/
theorem ScalLEBack.scalBack_le {b : ℝ → ℝ} (hH : H.IsBubblingOff P) (h : H.ScalLEBack s b x)
    {t : ℝ} (ht : t ∈ Icc s S.finish) : H.scalBack t x ≤ b t := by
  induction H with
  | start S => exact h.2 t ht
  | @surgery A H B old ih =>
    rcases le_or_gt B.start t with hBt | hBt
    · rw [scalBack_of_start_le hBt]
      exact h.1 t ⟨max_le ht.1 hBt, ht.2⟩
    · rw [scalBack, valueBack, if_neg hBt.not_ge]
      exact ih hH.1 (h.2.resolve_left (ht.1.trans_lt hBt).not_ge).2
        ⟨ht.1, hH.2.1.time_eq ▸ hBt.le⟩

end Riemannian.Surgery.History
