/-
Equations near those of a path of data keep the monopoles of small values.
-/
import Canon.Lemmas.MonopoleFloer.Limits.MovingForm
import Canon.Lemmas.MonopoleFloer.Limits.MovingValue
import Canon.Lemmas.MonopoleFloer.Lines.ConstantFrames
import Canon.Lemmas.MonopoleFloer.Lines.LowChange

/-!
# Lines between data of small values

In a torsion class the monopoles of values below those of the reducible zeros are the generators of
a regular datum. The solutions on a moving cylinder lead from such monopoles to such monopoles, if
the value does not rise too much along the trajectories. So it is for equations near the one-forms
of a path of data, if these have primitives that change little.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.keepsAllowed_lowChange`
* `FurtherProofs.MonopoleKnot.DataPath.exists_keepsAllowed_of_form_le`
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_keepsAllowed`
-/

open Filter Manifold MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- **Data of small values are kept** if the value does not rise too much along the trajectories,
for frames that do not change. -/
theorem keepsAllowed_lowChange {P : DataPath Y} (hP : ∀ t, P.frame t = P.frame 0) {s s' : ℝ}
    {L : TimeLine s s'} {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q)
    (hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q') {a a' : ℝ}
    {Q : (P.line L).Family Unit} (hQ : Q.metric () = 1)
    {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hp : ∀ v, (P.line L).theory.IsField v → Q.term () v = ((P.comp L.contDiff).datum 0).pathEquiv
      (0, fun τ => p τ ((P.comp L.contDiff).slice v τ)))
    (hle : HasFlatConnection (P.isLocalFrameOn 0) (P.datum 0).field → ∀ {x y z},
      IsFlowOn (P.isLocalFrameOn 0) (P.datum 0).field p univ z → IsSmoothField x →
      IsSmoothField y → TendsToField (P.frame 0) atBot z x → TendsToField (P.frame 0) atTop z y →
        perturbedValue (P.isLocalFrameOn 0) (P.datum 0).field q' y ≤
          perturbedValue (P.isLocalFrameOn 0) (P.datum 0).field q x + (a' - a)) :
    Q.KeepsAllowed
      ((P.toLine L).change ((P.datum s).lowChange hq a) ((P.datum s').lowChange hq' a')).ends := by
  intro u v x hv hvx hx hax
  have hval (t : ℝ) {r : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
      (hr : IsTame (P.datum t).isLocalFrameOn (P.datum t).field r) {y : MonopoleFloer.Field Y}
      (hy : IsSmoothField y) : ((P.datum t).perturb hr).value y 0 =
        perturbedValue (P.isLocalFrameOn 0) (P.datum 0).field r y := by
    obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
    let := borel Y
    refine Eq.trans ?_ ((((P.datum t).perturb hr).perturbedValue_perturbation hy).symm.trans
      (datum_congr (P := P) rfl (hP t) fun he u => perturbedValue he u r y))
    simp [SliceDatum.value]
  rintro (⟨⟩ | ⟨⟩)
  · exact hax (.inl ()) (by norm_num)
  · intro hf
    have hx' := fun k => (hx k).smooth
    have hf0 (t : ℝ) := datum_congr (P := P) rfl ((hP s').trans (hP t).symm)
      fun he u => HasFlatConnection he u
    obtain ⟨g, hg, hlt⟩ := hax (.inl ()) (by norm_num) ((hf0 s).mp hf)
    obtain ⟨z, hzs, hvz, hzx, h, hh, hzy⟩ := exists_tendsToField_of_isAsymptotic hP
      (SpincBundle.Ends.isShift_late _ _) hvx hx' hg
    have hn (t : ℝ) := SeibergWitten.contMDiff_direction (P.isLocalFrameOn t) (P.datum t).field
      (P.datum t).contMDiff_field (P.datum t).field_ne_zero
    have h1 := isSmoothField_gaugeField (hn s) hg (hx' (.inl ()))
    have h2 := isSmoothField_gaugeField (hn s') hh (hx' (.inr ()))
    have h3 := hle ((hf0 0).mp hf) (isFlowOn_of_isGaugeEquivalent hP hQ hp hv hzs hvz h1 h2 hzx
      hzy).2 h1 h2 hzx hzy
    refine ⟨h, hh, (hval s' hq' h2).trans_lt (h3.trans_lt ?_)⟩
    have h4 := (hval s hq h1).symm.trans_lt hlt
    linarith

/-- **Near equations keep data of small values**, if the bound grows with the path of the one-forms.
How near they must be depends on a bound of the one-forms alone. -/
theorem exists_keepsAllowed_of_form_le (P : DataPath Y) : ∃ C > 0, ∀ (K : ℝ) (n : ℕ) {η : ℝ},
    0 < η → ∃ ρ > 0, ∀ {P' : DataPath Y}, (∀ t, P'.frame t = P.frame 0) →
      P'.direction = P.direction → ∀ {l : ℝ → Y → Fin 3 → ℝ}, IsSmoothFunctionFamily l →
      (∀ t k y, frameCurl (P'.isLocalFrameOn t) (fun k y => l t y k) k y = P'.form t y k) →
      ∀ {s s'} {L : TimeLine s s'}, (∀ τ y k, |P'.form (L.toFun τ) y k| ≤ K) → ∀ {q q'}
        (hq : IsTame (P'.datum s).isLocalFrameOn (P'.datum s).field q)
        (hq' : IsTame (P'.datum s').isLocalFrameOn (P'.datum s').field q') {a a' : ℝ},
        let v τ := fieldNorm (P.frame 0) 0 (timeDeriv 1 (fun τ => (l (L.toFun τ), 0)) τ)
        a + (∫ τ, v τ * (3 * v τ + fieldNorm (P.frame 0) 0 (P'.form (L.toFun τ), 0) + C)) + η ≤
          a' →
        ∀ {Q : (P'.line L).Family Unit}, Q.metric () = 1 →
          P'.IsNearTerm L q q' ρ n (Q.term ()) → Q.KeepsAllowed ((P'.toLine L).change
            ((P'.datum s).lowChange hq a) ((P'.datum s').lowChange hq' a')).ends := by
  have hu := (P.datum 0).contMDiff_field
  have hu0 := (P.datum 0).field_ne_zero
  obtain ⟨C, hC, h⟩ := exists_fieldInner_timeDeriv_le (he := P.isLocalFrameOn 0) hu hu0
  refine ⟨C, hC, fun K n {η} hη => ?_⟩
  obtain ⟨ρ, hρ, h'⟩ := exists_forall_perturbedValue_le (he := P.isLocalFrameOn 0) hu hu0 K n hη
  refine ⟨ρ, hρ, fun {P'} hP hd {l} hl hlP {s s' L} hK {q q'} hq hq' {a a'} => ?_⟩
  intro v ha Q hQ ⟨p, hp, hpn, c, hc, hc', hcc⟩
  refine keepsAllowed_lowChange (fun t => (hP t).trans (hP 0).symm) hq hq' hQ hp
    fun hf {x y z} hz hx hy hzx hzy => ?_
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  let := borel Y
  let w (τ : ℝ) : Y → Fin 3 → ℝ := P'.form (L.toFun τ)
  have hL' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × Y => (L.toFun p.1, p.2) :=
    (L.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hw : IsSmoothFunctionFamily w := P'.contMDiff_form.comp hL'
  have hls : IsSmoothFunctionFamily fun τ => l (L.toFun τ) :=
    ContMDiff.comp (g := fun p : ℝ × Y => l p.1 p.2) hl hL'
  have h1 {f : ℝ → Y → Fin 3 → ℝ} (hf : IsSmoothFunctionFamily f) :
      IsSmoothFamily fun τ => ((f τ, 0) : MonopoleFloer.Field Y) := ⟨hf, contMDiff_const⟩
  have hv : Continuous v := continuous_fieldNorm_family (he := P.isLocalFrameOn 0)
    (MonopoleFloer.isSmoothFamily_timeDeriv (h1 hls) 1) 0
  have hwn := continuous_fieldNorm_family (he := P.isLocalFrameOn 0) (h1 hw) 0
  have hv0 (τ : ℝ) : 0 ≤ v τ := Real.sqrt_nonneg _
  have hwn0 (τ : ℝ) : 0 ≤ fieldNorm (P.frame 0) 0 (w τ, 0) := Real.sqrt_nonneg _
  have h2 := h' hw (fun t => (datum_congr hd (hP (L.toFun t))
    fun he u => IsTame he u fun _ => (w t, 0)).mp (P'.isTame _))
    (fun t => hK t)
    (p := p) (fun t x hx => hP (L.toFun t) ▸ hpn t x hx) ⟨c, fun a b hab hi => ?_⟩
    (M := fun τ => v τ * (3 * v τ + fieldNorm (P.frame 0) 0 (w τ, 0) + C)) ?_
    (fun τ => mul_nonneg (hv0 τ) (by linarith [hv0 τ, hwn0 τ])) (fun t x hx => ?_) (q := q)
    (q' := q') (x := x) (y := y) (z := z) ?_ ?_ ?_ ?_ ?_ hx hy ?_ ?_
  · have h3 (r : MonopoleFloer.Field Y → MonopoleFloer.Field Y) (x : MonopoleFloer.Field Y) :=
      datum_congr hd (hP 0) fun he u => perturbedValue he u r x
    change a + (∫ τ, v τ * (3 * v τ + fieldNorm (P.frame 0) 0 (w τ, 0) + C)) + η ≤ a' at ha
    refine (h3 q' y).trans_le (h2.trans ?_)
    have h4 := h3 q x
    linarith
  · obtain ⟨u, r, hr, hur⟩ := hcc a b hab hi
    exact ⟨r, (datum_congr hd (hP u) fun he u => IsTame he u r).mp hr, fun t ht => ⟨(hur t ht).2,
      congrArg P'.form ((hur t ht).1.trans (hur a ⟨le_rfl, hab⟩).1.symm)⟩⟩
  · refine (hv.mul (((continuous_const.mul hv).add hwn).add continuous_const)
      ).integrable_of_hasCompactSupport (.intro (isCompact_Icc (a := -L.bound) (b := L.bound))
        fun τ hτ => ?_)
    have h3 : ∀ᶠ r in 𝓝 τ, L.toFun r = L.toFun τ := by
      rcases lt_or_ge τ (-L.bound) with h3 | h3
      · filter_upwards [eventually_lt_nhds h3] with r hr
        rw [L.eq_left r hr, L.eq_left τ h3]
      · have h4 : L.bound < τ := not_le.1 fun h4 => hτ ⟨h3, h4⟩
        filter_upwards [eventually_gt_nhds h4] with r hr
        rw [L.eq_right r hr, L.eq_right τ h4]
    have h4 : timeDeriv 1 (fun τ => ((l (L.toFun τ), 0) : MonopoleFloer.Field Y)) τ = 0 := by
      refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
      · have h5 : (fun r => l (L.toFun r) y) =ᶠ[𝓝 τ] fun _ => l (L.toFun τ) y :=
          h3.mono fun r hr => congrFun (congrArg l hr) y
        simp [timeDeriv, h5.deriv_eq]
      · simp [timeDeriv]
    have h5 : v τ = 0 := (congrArg (fieldNorm (P.frame 0) 0) h4).trans (fieldNorm_zero_right 0)
    exact mul_eq_zero_of_left h5 _
  · refine (h hls (w := w) (fun t k y => ?_) t x hx).trans_eq (by ring)
    exact (datum_congr hd (hP (L.toFun t))
      fun he _ => frameCurl he (fun k y => l (L.toFun t) y k) k y).symm.trans (hlP _ k y)
  · exact (datum_congr hd (hP s) fun he u => IsTame he u q).mp hq
  · exact (datum_congr hd (hP s') fun he u => IsTame he u q').mp hq'
  · obtain ⟨A, hA⟩ := Finite.exists_ge c
    filter_upwards [eventually_lt_atBot A] with t ht
    exact ((hc t fun i => ht.trans_le (hA i)).2 t self_mem_Iic).2
  · obtain ⟨A, hA⟩ := Finite.exists_le c
    filter_upwards [eventually_gt_atTop (A + 1)] with t ht
    exact ((hc' t fun i => by linarith [hA i]).2 t self_mem_Ici).2
  · exact (datum_congr hd (hP 0) fun he u => IsFlowOn he u p univ z).mp hz
  · exact hP 0 ▸ hzx
  · exact hP 0 ▸ hzy

/-- **Near equations keep data of small values**, if the bound grows with the path of the
one-forms. -/
theorem exists_forall_keepsAllowed (P : DataPath Y) : ∃ C > 0, ∀ {P' : DataPath Y},
    (∀ t, P'.frame t = P.frame 0) → P'.direction = P.direction → ∀ {l : ℝ → Y → Fin 3 → ℝ},
      IsSmoothFunctionFamily l → (∀ t k y,
        frameCurl (P'.isLocalFrameOn t) (fun k y => l t y k) k y = P'.form t y k) →
      ∀ {M : Set ℝ}, IsCompact M → ∀ (n : ℕ) {η : ℝ}, 0 < η → ∃ ρ > 0, ∀ {s s'} {L : TimeLine s s'},
        (∀ τ, L.toFun τ ∈ M) → ∀ {q q'}
          (hq : IsTame (P'.datum s).isLocalFrameOn (P'.datum s).field q)
          (hq' : IsTame (P'.datum s').isLocalFrameOn (P'.datum s').field q') {a a' : ℝ},
          let v τ := fieldNorm (P.frame 0) 0 (timeDeriv 1 (fun τ => (l (L.toFun τ), 0)) τ)
          a + (∫ τ, v τ * (3 * v τ + fieldNorm (P.frame 0) 0 (P'.form (L.toFun τ), 0) + C)) + η ≤
            a' →
          ∀ {Q : (P'.line L).Family Unit}, Q.metric () = 1 →
            P'.IsNearTerm L q q' ρ n (Q.term ()) → Q.KeepsAllowed ((P'.toLine L).change
              ((P'.datum s).lowChange hq a) ((P'.datum s').lowChange hq' a')).ends := by
  obtain ⟨C, hC, h⟩ := exists_keepsAllowed_of_form_le P
  refine ⟨C, hC, fun {P'} hP hd {l} hl hlP {M} hM n {η} hη => ?_⟩
  obtain ⟨K, hK⟩ := (hM.prod isCompact_univ).exists_bound_of_continuousOn
    P'.contMDiff_form.continuous.continuousOn
  obtain ⟨ρ, hρ, h⟩ := h K n hη
  exact ⟨ρ, hρ, fun {s s' L} hL => h hP hd hl hlP fun τ y k =>
    (norm_le_pi_norm _ k).trans (hK (L.toFun τ, y) ⟨hL τ, mem_univ y⟩)⟩

end FurtherProofs.MonopoleKnot.DataPath
