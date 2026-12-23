/-
Ricci flows with surgery up to a horizon, from propagation and one surgery.
-/
import Canon.Lemmas.Riemannian.Elliptisation.SurgeryEffect
import Canon.Lemmas.Riemannian.HamiltonIvey.Comparison
import Canon.Lemmas.Riemannian.Surgery.Existence.Budget
import Canon.Lemmas.Riemannian.Surgery.Existence.Stability
import Canon.Lemmas.Riemannian.Surgery.Existence.Threshold

/-!
# The induction of a bubbling-off solution

A pinched metric with `R < Θ` is run by Ricci flow until `R` reaches `Θ` or the time reaches the
horizon `T`.  Along this stage canonical neighbourhoods are carried by continuous induction: their
propagation to a time, with better parameters, from all earlier times is a hypothesis, and better
parameters are an open condition.  With canonical neighbourhoods `R` needs the time `(C Θ)⁻¹` to
rise from `Θ / 2` to `Θ`, so only finitely many surgeries are needed before `T`.

Short-time existence of the flow, the propagation, canonical neighbourhoods just after a surgery
and the surgery are hypotheses, and may use a property of the first stage, such as a bound of the
entropy of the initial metric.

* `Riemannian.Surgery.exists_flow_until_threshold`: one stage.
* `Riemannian.Surgery.forall_hasCanonicalNeighbourhoods_of_propagation`: continuous induction.
* `Riemannian.Surgery.inv_le_sub_of_scal_eq`: the time between surgeries.
* `Riemannian.Surgery.induction_of_propagation_of_surgery`: the induction along the stages.
* `Riemannian.Surgery.canFlowTo_of_propagation_of_surgery`: flows with surgery up to the horizon.
* `Riemannian.Surgery.exists_history_of_propagation_of_surgery`: histories up to the horizon.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

open Coord (Space)

variable {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {G : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
  {a b Θ T ε ε' C C' r r' : ℝ}

/-- **One stage.** Let Ricci flows on `M` exist for short times, be unique and have unbounded
curvature at a finite maximal time.  From a metric pinched at the time `a` with `R < Θ` a flow
runs on some `[a, b]`, `b ≤ T`, pinched, with `R ≤ Θ`, and `R` reaches `Θ` at `b` unless
`b = T`. -/
theorem exists_flow_until_threshold [T2Space M]
    (hex : ∀ g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x),
      ∃ T > 0, ∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
          (fun x : M => TangentSpace (𝓡 3) x), IsRicciFlowOn g (Ico 0 T) ∧ g 0 = g₀)
    (huniq : ∀ (T₁ T₂ : ℝ) (g₁ g₂ : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
          (fun x : M => TangentSpace (𝓡 3) x)),
      IsRicciFlowOn g₁ (Ico 0 T₁) → IsRicciFlowOn g₂ (Ico 0 T₂) → g₁ 0 = g₂ 0 →
        ∀ t ∈ Ico 0 T₁ ∩ Ico 0 T₂, g₁ t = g₂ t)
    (hblow : ∀ (T : ℝ) (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
          (fun x : M => TangentSpace (𝓡 3) x)),
      IsMaximalRicciFlow g T → ∀ C : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ x : M, C < curvatureNorm (g t) x)
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    (ha : 0 ≤ a) (haT : a < T) (hg : HamiltonIvey.IsPinched g a)
    (hΘ : ∀ x, Global.scal g x < Θ) :
    ∃ b ∈ Ioc a T, ∃ G : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : M => TangentSpace (𝓡 3) x),
      IsRicciFlowOn G (Icc a b) ∧ G a = g ∧
      (∀ t ∈ Icc a b, HamiltonIvey.IsPinched (G t) t) ∧
      (∀ t ∈ Icc a b, ∀ x, Global.scal (G t) x ≤ Θ) ∧
      (b = T ∨ ∃ x, Global.scal (G b) x = Θ) := by
  obtain ⟨T₁, hT₁, g', hg', hg'0, hlt, hend⟩ :=
    exists_isRicciFlowOn_until_threshold hex huniq hblow g (Θ := Θ)
      (K := 12 * (|Θ| + 3) + 6 * Real.exp 4) (sub_pos.2 haT) hΘ
      fun T' k hk hk0 t ht hle x =>
        (HamiltonIvey.IsPinched.of_isRicciFlowOn_zero (g := k) (hk0 ▸ hg) ha hk
          ht).curvatureNorm_le_of_scal_le (add_nonneg ha ht.1) hle x
  have hflow : IsRicciFlowOn (fun t => g' (t - a)) (Icc a (a + T₁)) :=
    (hg'.comp_sub a).mono (fun t ht => ⟨sub_nonneg.2 ht.1, by linarith [ht.2]⟩) ordConnected_Icc
      ⟨a, left_mem_Icc.2 (by linarith [hT₁.1]), a + T₁, right_mem_Icc.2 (by linarith [hT₁.1]),
        by linarith [hT₁.1]⟩
  have hstart : (fun t => g' (t - a)) a = g := by simp only [sub_self, hg'0]
  have hend' : (∀ x, Global.scal (g' T₁) x ≤ Θ) ∧
      (a + T₁ = T ∨ ∃ x, Global.scal (g' T₁) x = Θ) := by
    rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, Or.inr h2⟩
    · exact ⟨fun x => (h2 x).le, Or.inl (by linarith)⟩
  have hga : HamiltonIvey.IsPinched ((fun t => g' (t - a)) a) a := by rw [hstart]; exact hg
  refine ⟨a + T₁, ⟨by linarith [hT₁.1], by linarith [hT₁.2]⟩, _, hflow, hstart,
    fun t ht => HamiltonIvey.IsPinched.of_isRicciFlowOn (g := fun t => g' (t - a)) hga hflow ha ht,
    fun t ht x => ?_, ?_⟩
  · rcases ht.2.lt_or_eq with h | h
    · exact (hlt (t - a) ⟨sub_nonneg.2 ht.1, by linarith⟩ x).le
    · simpa [h] using hend'.1 x
  · simpa using hend'.2

/-- **Continuous induction on a stage.** If canonical neighbourhoods at all earlier times of a
Ricci flow on a closed manifold give ones with better parameters at each time, then there are
canonical neighbourhoods at all times. -/
theorem forall_hasCanonicalNeighbourhoods_of_propagation (hG : IsRicciFlowOn G (Icc a b))
    (hε : ε' < ε) (hε2 : ε ≤ 2) (hC : C' < C) (hr0 : 0 < r) (hr : r < r')
    (hprop : ∀ t ∈ Icc a b, (∀ u ∈ Icc a b, u < t → HasCanonicalNeighbourhoods (G u) ε C r) →
      HasCanonicalNeighbourhoods (G t) ε' C' r') :
    ∀ t ∈ Icc a b, HasCanonicalNeighbourhoods (G t) ε C r := by
  have hab : a ≤ b := by
    obtain ⟨x, hx, -⟩ := hG.nontrivial
    exact hx.1.trans hx.2
  set A : Set ℝ := {t | t ∈ Icc a b ∧
    ∀ u ∈ Icc a b, u < t → HasCanonicalNeighbourhoods (G u) ε C r}
  have haA : a ∈ A := ⟨left_mem_Icc.2 hab, fun u hu h => absurd hu.1 h.not_ge⟩
  have hne : A.Nonempty := ⟨a, haA⟩
  have hbdd : BddAbove A := ⟨b, fun t ht => ht.1.2⟩
  set c := sSup A
  have hcmem : c ∈ Icc a b := ⟨le_csSup hbdd haA, csSup_le hne fun t ht => ht.1.2⟩
  have hcA : ∀ u ∈ Icc a b, u < c → HasCanonicalNeighbourhoods (G u) ε C r := fun u hu huc => by
    obtain ⟨t, ht, hut⟩ := exists_lt_of_lt_csSup hne huc
    exact ht.2 u hu hut
  have hcc := hprop c hcmem hcA
  have hcn : HasCanonicalNeighbourhoods (G c) ε C r := hcc.mono hε.le hC.le hr0 hr.le
  have hcb : c = b := by
    by_contra hne'
    have hcb : c < b := lt_of_le_of_ne hcmem.2 hne'
    obtain ⟨d, hd, hsub⟩ := Metric.mem_nhdsWithin_iff.1
      (hG.eventually_hasCanonicalNeighbourhoods hcmem hcc hε hε2 hC hr0 hr)
    set t := min b (c + d / 2)
    have hct : c < t := lt_min hcb (by linarith)
    have ht : t ∈ A := ⟨⟨hcmem.1.trans hct.le, min_le_left _ _⟩, fun u hu hut => by
      rcases lt_or_ge u c with h | h
      · exact hcA u hu h
      · refine hsub ⟨?_, hu⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
        linarith [hut.trans_le (min_le_right b (c + d / 2))]⟩
    exact (le_csSup hbdd ht).not_gt hct
  intro t ht
  rcases ht.2.lt_or_eq with h | h
  · exact hcA t ht (hcb ▸ h)
  · exact h ▸ hcb ▸ hcn

omit [CompactSpace M] in
/-- **The time between surgeries.** Along a flow with canonical neighbourhoods at the interior
times, `r⁻² ≤ Θ / 2`, the scalar curvature takes at least the time `(C Θ)⁻¹` to rise from `Θ / 2`
to `Θ`. -/
theorem inv_le_sub_of_scal_eq (hG : IsRicciFlowOn G (Icc a b))
    (hcn : ∀ t ∈ Icc a b, HasCanonicalNeighbourhoods (G t) ε C r) (hC : 0 < C)
    (hr : 0 < r) (hΘ : 2 * (r ^ 2)⁻¹ ≤ Θ) (ha : ∀ x, Global.scal (G a) x ≤ Θ / 2)
    (hb : ∃ x, Global.scal (G b) x = Θ) : (C * Θ)⁻¹ ≤ b - a := by
  obtain ⟨x, hx⟩ := hb
  have hab : a ≤ b := by
    obtain ⟨y, hy, -⟩ := hG.nontrivial
    exact hy.1.trans hy.2
  have hr2 : 0 < (r ^ 2)⁻¹ := by positivity
  have hΘ0 : 0 < Θ := by linarith
  by_contra hlt
  push Not at hlt
  have hsmall : C * (Θ / 2) * |b - a| < 1 / 2 := by
    rw [abs_of_nonneg (sub_nonneg.2 hab)]
    have := mul_lt_mul_of_pos_left hlt (mul_pos hC hΘ0)
    rw [mul_inv_cancel₀ (mul_pos hC hΘ0).ne'] at this
    linarith
  have h := scal_le_of_hasCanonicalNeighbourhoods (x := x) hG
    (fun t ht => hcn t (interior_subset ht)) hC.le (half_pos hΘ0) (by linarith)
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) (ha x) (by linarith)
  rw [hx, le_div_iff₀ (by linarith)] at h
  nlinarith [mul_lt_mul_of_pos_left (show (1 / 2 : ℝ) < 1 - C * (Θ / 2) * |b - a| by linarith) hΘ0]

/-- On the empty manifold any family of metrics is a Ricci flow. -/
theorem isRicciFlowOn_of_isEmpty {X : ClosedThree.{0}} [IsEmpty X.carrier] (G : ℝ → X.Metric)
    (h : a < b) : IsRicciFlowOn G (Icc a b) where
  ordConnected := ordConnected_Icc
  nontrivial := ⟨a, left_mem_Icc.2 h.le, b, right_mem_Icc.2 h.le, h.ne⟩
  contDiffOn_chartMetric e _ := by
    rintro ⟨t, y⟩ ⟨-, hy⟩
    exact isEmptyElim (e.symm y)
  derivWithin_inner _ _ x := isEmptyElim x

/-- **Induction along the stages up to the horizon.** Let Ricci flows exist for short times and
let the first stages have a property `p` of histories (`hp₀`).  Assume that along bubbling-off
solutions with parameters `P` and `p` canonical neighbourhoods before a time give ones with better
parameters at it (`hprop`, and `hstart` just after a surgery), and that at the threshold a surgery
can be done that keeps `p` (`hstep`).  Then a property `Ω` of a metric and a time holds at the
start if it holds at the start of a stage that reaches `P.T` and passes back over the surgeries. -/
theorem induction_of_propagation_of_surgery {P : SurgeryParams}
    (Ω : ∀ X : ClosedThree.{0}, X.Metric → ℝ → Prop) {p : ∀ S : Stage.{0}, History S → Prop}
    (hshort : ∀ X : ClosedThree.{0},
      (∀ g₀ : X.Metric, ∃ T > 0, ∃ g : ℝ → X.Metric, IsRicciFlowOn g (Ico 0 T) ∧ g 0 = g₀) ∧
      (∀ (T₁ T₂ : ℝ) (g₁ g₂ : ℝ → X.Metric),
        IsRicciFlowOn g₁ (Ico 0 T₁) → IsRicciFlowOn g₂ (Ico 0 T₂) → g₁ 0 = g₂ 0 →
          ∀ t ∈ Ico 0 T₁ ∩ Ico 0 T₂, g₁ t = g₂ t) ∧
      (∀ (T : ℝ) (g : ℝ → X.Metric), IsMaximalRicciFlow g T →
        ∀ C : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ x : X.carrier, C < curvatureNorm (g t) x))
    (hT : 0 < P.T) (hε2 : P.ε ≤ 2) (hC : 0 < P.C) (hr0 : 0 < P.r)
    (hΘ : 2 * (P.r ^ 2)⁻¹ ≤ P.Θ) {ε' C' r' ε₁ C₁ r₁ : ℝ}
    (hε₁ : ε' ≤ ε₁) (hC₁ : C' ≤ C₁) (hr₁ : r₁ ≤ r')
    (hε : ε₁ < P.ε) (hC' : C₁ < P.C) (hr : P.r < r₁)
    (hprop : ∀ {S : Stage.{0}} {H : History S}, H.IsBubblingOff P → p S H →
      ∀ b ∈ Ioc S.start S.finish, H.CanonicalBefore P b →
        HasCanonicalNeighbourhoods (S.metric b) ε' C' r')
    (hstart : ∀ {S B : Stage.{0}} {old : OpenPartialHomeomorph B.space.carrier S.space.carrier},
      IsSurgery P S B old → S.IsValid P → B.IsValid P →
      HasCanonicalNeighbourhoods (S.metric S.finish) ε' C' r' →
        HasCanonicalNeighbourhoods (B.metric B.start) ε₁ C₁ r₁)
    (hhorizon : ∀ {S : Stage.{0}} {H : History S}, H.IsBubblingOff P → p S H →
      (∀ b, H.CanonicalBefore P b) → S.finish = P.T → Ω S.space (S.metric S.start) S.start)
    (hstep : ∀ {S : Stage.{0}} {H : History S}, H.IsBubblingOff P → p S H →
      (∀ b, H.CanonicalBefore P b) → S.finish < P.T →
      (∃ x, Global.scal (S.metric S.finish) x = P.Θ) →
      ∃ (X : ClosedThree.{0}) (gB : X.Metric),
        HamiltonIvey.IsPinched gB S.finish ∧ (∀ x, Global.scal gB x ≤ P.Θ / 2) ∧
        (Ω X gB S.finish → Ω S.space (S.metric S.start) S.start) ∧
        (Ω X gB S.finish ∨ ∃ old : OpenPartialHomeomorph X.carrier S.space.carrier,
          ∀ (f : ℝ) (G : ℝ → X.Metric) (hG : IsRicciFlowOn G (Icc S.finish f)),
            G S.finish = gB → IsSurgery P S ⟨X, S.finish, f, G, hG⟩ old ∧
              p ⟨X, S.finish, f, G, hG⟩ (.surgery H _ old)))
    {A : ClosedThree.{0}} {g : A.Metric} (hg : ∀ x, curvatureNorm g x ≤ 1)
    (hgΘ : ∀ x, Global.scal g x ≤ P.Θ / 2) (hgcn : HasCanonicalNeighbourhoods g ε₁ C₁ r₁)
    (hp₀ : ∀ (f : ℝ) (G : ℝ → A.Metric) (hG : IsRicciFlowOn G (Icc 0 f)), G 0 = g →
      p ⟨A, 0, f, G, hG⟩ (.start _)) :
    Ω A g 0 := by
  have hr2 : 0 < (P.r ^ 2)⁻¹ := by positivity
  have hΘ0 : 0 < P.Θ := by linarith
  suffices key : ∀ (a : {a : ℝ // a ∈ Icc 0 P.T}) (X : ClosedThree.{0}) (g : X.Metric),
      a.1 < P.T → HamiltonIvey.IsPinched g a.1 → (∀ x, Global.scal g x ≤ P.Θ / 2) →
      (∀ (f : ℝ) (G : ℝ → X.Metric) (hG : IsRicciFlowOn G (Icc a.1 f)), G a.1 = g →
        (⟨X, a.1, f, G, hG⟩ : Stage).IsValid P →
        ∃ H : History ⟨X, a.1, f, G, hG⟩, H.IsBubblingOff P ∧ p _ H ∧
          HasCanonicalNeighbourhoods (G a.1) ε₁ C₁ r₁ ∧
          ∀ b, (∀ u ∈ Icc a.1 f, u < b → HasCanonicalNeighbourhoods (G u) P.ε P.C P.r) →
            H.CanonicalBefore P b) →
      Ω X g a.1 by
    exact key ⟨0, left_mem_Icc.2 hT.le⟩ A g hT
      (HamiltonIvey.isPinched_zero_of_curvatureNorm_le hg) hgΘ fun f G hG h0 hv =>
        ⟨.start ⟨A, 0, f, G, hG⟩, ⟨rfl, hv, fun x => by simpa [h0] using hg x⟩, hp₀ f G hG h0,
          h0.symm ▸ hgcn, fun b hb => hb⟩
  intro a
  induction a using induction_on_budget
    (inv_pos.2 (mul_pos hC hΘ0)) (budget := fun a : {a : ℝ // a ∈ Icc 0 P.T} => P.T - a.1)
    (fun a => sub_nonneg.2 a.2.2) with
  | hstep a ih => ?_
  obtain ⟨a, ha0, ha1⟩ := a
  intro X g haT hpin hgΘ' hext
  obtain ⟨hex, huniq, hblow⟩ := hshort X
  obtain ⟨b, hb, G, hG, hGa, hpinG, hscal, hend⟩ := exists_flow_until_threshold hex huniq hblow
    (Θ := P.Θ)
    ha0 haT hpin fun x => (hgΘ' x).trans_lt (by linarith)
  obtain ⟨H, hH, hp, hcna, hbefore⟩ := hext b G hG hGa ⟨ha0, hb.2, hpinG, hscal⟩
  have hcn : ∀ t ∈ Icc a b, HasCanonicalNeighbourhoods (G t) P.ε P.C P.r :=
    forall_hasCanonicalNeighbourhoods_of_propagation hG hε hε2 hC' hr0 hr fun t ht hlt => by
      rcases ht.1.eq_or_lt with h | h
      · exact h ▸ hcna
      · exact (hprop hH hp t ⟨h, ht.2⟩ (hbefore t hlt)).mono hε₁ hC₁ (hr0.trans hr) hr₁
  have hall : ∀ c, H.CanonicalBefore P c := fun c => hbefore c fun u hu _ => hcn u hu
  by_cases hbT : b = P.T
  · exact hGa ▸ hhorizon hH hp hall hbT
  obtain ⟨B, gB, hpinB, hΘB, hback, hdone | ⟨old, hsurg⟩⟩ :=
    hstep hH hp hall (lt_of_le_of_ne hb.2 hbT) (hend.resolve_left hbT)
  · exact hGa ▸ hback hdone
  have htime : (P.C * P.Θ)⁻¹ ≤ b - a :=
    inv_le_sub_of_scal_eq hG hcn hC hr0 hΘ (fun x => hGa.symm ▸ hgΘ' x) (hend.resolve_left hbT)
  exact hGa ▸ hback (ih ⟨b, ha0.trans hb.1.le, hb.2⟩ (by simp only; linarith) B gB
    (lt_of_le_of_ne hb.2 hbT) hpinB hΘB fun f G' hG' h' hv =>
      ⟨.surgery H ⟨B, b, f, G', hG'⟩ old, ⟨hH, (hsurg f G' hG' h').1, hv⟩,
        (hsurg f G' hG' h').2,
        hstart (hsurg f G' hG' h').1 hH.isValid hv (hprop hH hp b ⟨hb.1, le_rfl⟩ (hall b)),
        fun c hc => ⟨hall c, hc⟩⟩)

/-- **Flows with surgery up to the horizon.** Let Ricci flows exist for short times.  Assume that
along bubbling-off solutions with parameters `P` whose first stage has the property `p` canonical
neighbourhoods before a time after the start of a stage give ones with better parameters at it
(`hprop`), that these give better ones just after a surgery (`hstart`), and that at the threshold
a surgery can be done, after which nothing is left or the manifold shares a part with the one
before (`hstep`). Then from every metric with `|Rm| ≤ 1`, `R ≤ Θ / 2` and canonical neighbourhoods
whose flows have the property `p`, flows with surgery run up to `P.T`. -/
theorem canFlowTo_of_propagation_of_surgery {P : SurgeryParams}
    (hshort : ∀ X : ClosedThree.{0},
      (∀ g₀ : X.Metric, ∃ T > 0, ∃ g : ℝ → X.Metric, IsRicciFlowOn g (Ico 0 T) ∧ g 0 = g₀) ∧
      (∀ (T₁ T₂ : ℝ) (g₁ g₂ : ℝ → X.Metric),
        IsRicciFlowOn g₁ (Ico 0 T₁) → IsRicciFlowOn g₂ (Ico 0 T₂) → g₁ 0 = g₂ 0 →
          ∀ t ∈ Ico 0 T₁ ∩ Ico 0 T₂, g₁ t = g₂ t) ∧
      (∀ (T : ℝ) (g : ℝ → X.Metric), IsMaximalRicciFlow g T →
        ∀ C : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ x : X.carrier, C < curvatureNorm (g t) x))
    (hT : 0 < P.T) (hε2 : P.ε ≤ 2) (hC : 0 < P.C) (hr0 : 0 < P.r)
    (hΘ : 2 * (P.r ^ 2)⁻¹ ≤ P.Θ) {p : Stage.{0} → Prop} {ε' C' r' ε₁ C₁ r₁ : ℝ}
    (hε₁ : ε' ≤ ε₁) (hC₁ : C' ≤ C₁) (hr₁ : r₁ ≤ r')
    (hε : ε₁ < P.ε) (hC' : C₁ < P.C) (hr : P.r < r₁)
    (hprop : ∀ {S : Stage.{0}} {H : History S}, H.IsBubblingOff P → p H.first →
      ∀ b ∈ Ioc S.start S.finish, H.CanonicalBefore P b →
        HasCanonicalNeighbourhoods (S.metric b) ε' C' r')
    (hstart : ∀ {S B : Stage.{0}} {old : OpenPartialHomeomorph B.space.carrier S.space.carrier},
      IsSurgery P S B old → S.IsValid P → B.IsValid P →
      HasCanonicalNeighbourhoods (S.metric S.finish) ε' C' r' →
        HasCanonicalNeighbourhoods (B.metric B.start) ε₁ C₁ r₁)
    (hstep : ∀ {S : Stage.{0}} {H : History S}, H.IsBubblingOff P → p H.first →
      (∀ b, H.CanonicalBefore P b) → S.finish < P.T →
      (∃ x, Global.scal (S.metric S.finish) x = P.Θ) →
      ∃ (X : ClosedThree.{0}) (gB : X.Metric),
        HamiltonIvey.IsPinched gB S.finish ∧ (∀ x, Global.scal gB x ≤ P.Θ / 2) ∧
        Extinct.SurgeryEffect (S.metric S.finish) gB ∧
        (IsEmpty X.carrier ∨ ∃ old : OpenPartialHomeomorph X.carrier S.space.carrier,
          ∀ (f : ℝ) (G : ℝ → X.Metric) (hG : IsRicciFlowOn G (Icc S.finish f)),
            G S.finish = gB → IsSurgery P S ⟨X, S.finish, f, G, hG⟩ old))
    {A : ClosedThree.{0}} {g : A.Metric} (hg : ∀ x, curvatureNorm g x ≤ 1)
    (hgΘ : ∀ x, Global.scal g x ≤ P.Θ / 2) (hgcn : HasCanonicalNeighbourhoods g ε₁ C₁ r₁)
    (hfirst : ∀ (f : ℝ) (G : ℝ → A.Metric) (hG : IsRicciFlowOn G (Icc 0 f)), G 0 = g →
      p ⟨A, 0, f, G, hG⟩) :
    Extinct.CanFlowTo P.T A g 0 := by
  refine induction_of_propagation_of_surgery (Ω := fun X g a => Extinct.CanFlowTo P.T X g a)
    (p := fun _ H => p H.first) hshort hT hε2 hC hr0 hΘ hε₁ hC₁ hr₁ hε hC' hr hprop hstart
    (fun {S H} _ _ _ hfin => .horizon S.metric (hfin ▸ S.flow))
    (fun {S H} hH hp hcn hlt hscal => ?_) hg hgΘ hgcn hfirst
  obtain ⟨X, gB, hpin, hΘB, heff, hcase⟩ := hstep hH hp hcn hlt hscal
  refine ⟨X, gB, hpin, hΘB, Extinct.CanFlowTo.surgery S.metric gB S.flow heff, ?_⟩
  rcases hcase with hX | ⟨old, hold⟩
  · exact .inl (.horizon (fun _ => gB) (isRicciFlowOn_of_isEmpty _ hlt))
  · exact .inr ⟨old, fun f G hG h => ⟨hold f G hG h, hp⟩⟩

/-- **Histories up to the horizon.** If the surgeries keep a property `p` of histories, a history
ends at `P.T` with canonical neighbourhoods at all times and with `p`. -/
theorem exists_history_of_propagation_of_surgery {P : SurgeryParams}
    (hshort : ∀ X : ClosedThree.{0},
      (∀ g₀ : X.Metric, ∃ T > 0, ∃ g : ℝ → X.Metric, IsRicciFlowOn g (Ico 0 T) ∧ g 0 = g₀) ∧
      (∀ (T₁ T₂ : ℝ) (g₁ g₂ : ℝ → X.Metric),
        IsRicciFlowOn g₁ (Ico 0 T₁) → IsRicciFlowOn g₂ (Ico 0 T₂) → g₁ 0 = g₂ 0 →
          ∀ t ∈ Ico 0 T₁ ∩ Ico 0 T₂, g₁ t = g₂ t) ∧
      (∀ (T : ℝ) (g : ℝ → X.Metric), IsMaximalRicciFlow g T →
        ∀ C : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ x : X.carrier, C < curvatureNorm (g t) x))
    (hT : 0 < P.T) (hε2 : P.ε ≤ 2) (hC : 0 < P.C) (hr0 : 0 < P.r)
    (hΘ : 2 * (P.r ^ 2)⁻¹ ≤ P.Θ) {p : ∀ S : Stage.{0}, History S → Prop} {ε' C' r' ε₁ C₁ r₁ : ℝ}
    (hε₁ : ε' ≤ ε₁) (hC₁ : C' ≤ C₁) (hr₁ : r₁ ≤ r')
    (hε : ε₁ < P.ε) (hC' : C₁ < P.C) (hr : P.r < r₁)
    (hprop : ∀ {S : Stage.{0}} {H : History S}, H.IsBubblingOff P → p S H →
      ∀ b ∈ Ioc S.start S.finish, H.CanonicalBefore P b →
        HasCanonicalNeighbourhoods (S.metric b) ε' C' r')
    (hstart : ∀ {S B : Stage.{0}} {old : OpenPartialHomeomorph B.space.carrier S.space.carrier},
      IsSurgery P S B old → S.IsValid P → B.IsValid P →
      HasCanonicalNeighbourhoods (S.metric S.finish) ε' C' r' →
        HasCanonicalNeighbourhoods (B.metric B.start) ε₁ C₁ r₁)
    (hstep : ∀ {S : Stage.{0}} {H : History S}, H.IsBubblingOff P → p S H →
      (∀ b, H.CanonicalBefore P b) → S.finish < P.T →
      (∃ x, Global.scal (S.metric S.finish) x = P.Θ) →
      ∃ (X : ClosedThree.{0}) (gB : X.Metric),
        HamiltonIvey.IsPinched gB S.finish ∧ (∀ x, Global.scal gB x ≤ P.Θ / 2) ∧
        (∃ old : OpenPartialHomeomorph X.carrier S.space.carrier,
          ∀ (f : ℝ) (G : ℝ → X.Metric) (hG : IsRicciFlowOn G (Icc S.finish f)),
            G S.finish = gB → IsSurgery P S ⟨X, S.finish, f, G, hG⟩ old ∧
              p ⟨X, S.finish, f, G, hG⟩ (.surgery H _ old)))
    {A : ClosedThree.{0}} {g : A.Metric} (hg : ∀ x, curvatureNorm g x ≤ 1)
    (hgΘ : ∀ x, Global.scal g x ≤ P.Θ / 2) (hgcn : HasCanonicalNeighbourhoods g ε₁ C₁ r₁)
    (hp₀ : ∀ (f : ℝ) (G : ℝ → A.Metric) (hG : IsRicciFlowOn G (Icc 0 f)), G 0 = g →
      p ⟨A, 0, f, G, hG⟩ (.start _)) :
    ∃ (S : Stage.{0}) (H : History S), S.finish = P.T ∧ H.IsBubblingOff P ∧
      (∀ b, H.CanonicalBefore P b) ∧ p S H :=
  induction_of_propagation_of_surgery (p := p) (fun _ _ _ => ∃ (S : Stage.{0}) (H : History S),
      S.finish = P.T ∧ H.IsBubblingOff P ∧ (∀ b, H.CanonicalBefore P b) ∧ p S H)
    hshort hT hε2 hC hr0 hΘ hε₁ hC₁ hr₁ hε hC' hr hprop hstart
    (fun hH hp hcn hfin => ⟨_, _, hfin, hH, hcn, hp⟩)
    (fun hH hp hcn hlt hscal => by
      obtain ⟨X, gB, h1, h2, hold⟩ := hstep hH hp hcn hlt hscal
      exact ⟨X, gB, h1, h2, id, .inr hold⟩)
    hg hgΘ hgcn hp₀

end Riemannian.Surgery

end
