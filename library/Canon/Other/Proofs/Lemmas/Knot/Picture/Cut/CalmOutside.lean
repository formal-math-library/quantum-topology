import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.RimFamily
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.GeneralPosition

/-!
# Motions that are calm outside a disc

A moving link is calm outside an open disc when no event of it lies there: off the disc its shadow
is immersed and meets itself at transversal double points only. Small perturbations keep this.

## Main definitions

* `Canon.CurveFamily.IsCalmOutside`.

## Main results

* `Canon.CurveFamily.isCalmOutside_of_rest`, `Canon.CurveFamily.eventually_isCalmOutside`.
-/

noncomputable section

open Set Filter Topology

namespace Canon.CurveFamily

variable (F : CurveFamily) {c : ℝ × ℝ} {r : ℝ}

/-- At all times, off the open disc the shadow is immersed and meets itself at transversal double
points only. -/
def IsCalmOutside (c : ℝ × ℝ) (r : ℝ) : Prop :=
  ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p : Fin F.numComponents × ℝ, r ^ 2 ≤ F.sqDist c p.1 (τ, p.2) →
    partialParam (F.plane p.1) (τ, p.2) ≠ 0 ∧ (∀ q, F.IsMeeting τ p q → F.cross τ p q ≠ 0) ∧
      ∀ q q', F.IsMeeting τ p q → F.IsMeeting τ p q' → SameParam q q'

/-- A motion that rests off a smaller disc and is generic at the start is calm outside the larger
one. -/
theorem isCalmOutside_of_rest {r₁ : ℝ} (hr2 : r₁ ^ 2 < r ^ 2)
    (h₀ : (F.link (τ := 0) ⟨le_rfl, zero_le_one⟩).IsGeneric)
    (hrest : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i s, F.plane i (0, s) ∉ openRoundDisc c r₁ →
      F.plane i (τ, s) = F.plane i (0, s))
    (hin : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i s, F.plane i (0, s) ∈ openRoundDisc c r₁ →
      F.plane i (τ, s) ∈ openRoundDisc c r₁) : F.IsCalmOutside c r := fun τ hτ p hp => by
  have hI : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hstill : ∀ q : Fin F.numComponents × ℝ, r ^ 2 ≤ F.sqDist c q.1 (τ, q.2) →
      F.plane q.1 (τ, q.2) = F.plane q.1 (0, q.2) ∧
        partialParam (F.plane q.1) (τ, q.2) = partialParam (F.plane q.1) (0, q.2) := fun q hq => by
    have hout : F.plane q.1 (0, q.2) ∉ openRoundDisc c r₁ := fun hm =>
      (show F.sqDist c q.1 (τ, q.2) < _ from hin τ hτ _ _ hm).not_ge (hr2.le.trans hq)
    have he := hrest τ hτ _ _ hout
    have h0 : r₁ ^ 2 < F.sqDist c q.1 (0, q.2) := by
      have : F.sqDist c q.1 (τ, q.2) = F.sqDist c q.1 (0, q.2) := by rw [sqDist, sqDist, he]
      linarith
    have hc : Continuous fun x => F.sqDist c q.1 (0, x) := by
      have := (F.contDiff_plane q.1).continuous
      unfold sqDist
      fun_prop
    refine ⟨he, ?_⟩
    rw [← (F.hasDerivAt_plane _ τ q.2).deriv, ← (F.hasDerivAt_plane _ 0 q.2).deriv]
    exact Filter.EventuallyEq.deriv_eq ((hc.continuousAt.eventually (lt_mem_nhds h0)).mono
      fun x hx => hrest τ hτ _ x fun hm => lt_asymm hx (show F.sqDist c q.1 (0, x) < _ from hm))
  obtain ⟨hp₁, hp₂⟩ := hstill p hp
  have hmeet : ∀ q, F.IsMeeting τ p q → F.IsMeeting 0 p q ∧
      partialParam (F.plane q.1) (τ, q.2) = partialParam (F.plane q.1) (0, q.2) := fun q hq => by
    obtain ⟨hq₁, hq₂⟩ := hstill q (by rwa [sqDist, ← hq.1])
    exact ⟨⟨hp₁.symm.trans (hq.1.trans hq₁), hq.2⟩, hq₂⟩
  refine ⟨?_, fun q hq => ?_, fun q q' hq hq' => ?_⟩
  · rw [hp₂, ← deriv_link_shadow hI]
    exact h₀.immersed _ _
  · rw [cross, hp₂, (hmeet q hq).2]
    exact cross_ne_zero_of_isGeneric h₀ p q (hmeet q hq).1
  · rcases h₀.sameParam_or ((link_shadow_eq_iff hI p q).2 (hmeet q hq).1.1)
      ((link_shadow_eq_iff hI p q').2 (hmeet q' hq').1.1) with h | h | h
    exacts [absurd h hq.2, absurd h hq'.2, h]

/-- Near an immersed parameter small perturbations of the shadow are injective. -/
theorem eventually_eq_of_perturbedPlane_eq {i : Fin F.numComponents} {τ s : ℝ}
    (hne : partialParam (F.plane i) (τ, s) ≠ 0) (k : ℤ) :
    ∀ᶠ w : F.Coefficients × ℝ × ℝ × ℝ in 𝓝 (0, τ, s, s + k),
      F.perturbedPlane w.1 i (w.2.1, w.2.2.1) = F.perturbedPlane w.1 i (w.2.1, w.2.2.2) →
        w.2.2.2 = w.2.2.1 + k := by
  set v := partialParam (F.plane i) (τ, s)
  let Λ : ℝ × ℝ →L[ℝ] ℝ :=
    v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hΛv : 0 < Λ v := by
    have hv : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
      by_contra! h
      exact hne (Prod.ext h.1 h.2)
    show 0 < v.1 * v.1 + v.2 * v.2
    rcases hv with h | h <;> nlinarith [mul_self_pos.2 h, mul_self_nonneg v.1, mul_self_nonneg v.2]
  have hg : Continuous fun q : F.Coefficients × ℝ × ℝ =>
      Λ (partialParam (F.perturbedPlane q.1 i) q.2) :=
    Λ.continuous.comp (F.continuous_partialParam_perturbedPlane i)
  have hg₀ : 0 < Λ (partialParam (F.perturbedPlane 0 i) (τ, s)) := by
    rwa [F.perturbedPlane_zero]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hg.continuousAt (x := (0, τ, s))).eventually (lt_mem_nhds hg₀))
  have hmap : Tendsto (fun w : F.Coefficients × ℝ × ℝ × ℝ =>
      ((w.1, w.2.1, w.2.2.1), (w.1, w.2.1, w.2.2.2 - (k : ℝ)))) (𝓝 (0, τ, s, s + k))
      (𝓝 ((0, τ, s), (0, τ, s))) := by
    have hc : Continuous fun w : F.Coefficients × ℝ × ℝ × ℝ =>
        ((w.1, w.2.1, w.2.2.1), (w.1, w.2.1, w.2.2.2 - (k : ℝ))) := by fun_prop
    simpa using hc.tendsto (0, τ, s, s + k)
  filter_upwards [hmap.eventually (prod_mem_nhds (Metric.ball_mem_nhds _ hδ)
    (Metric.ball_mem_nhds _ hδ))] with w hw he
  obtain ⟨p, τ', a, b⟩ := w
  obtain ⟨ha, hb⟩ := hw
  dsimp only at ha hb he ⊢
  have hd : ∀ x, HasDerivAt (fun x => Λ (F.perturbedPlane p i (τ', x)))
      (Λ (partialParam (F.perturbedPlane p i) (τ', x))) x := fun x =>
    Λ.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_param ((F.contDiff_perturbedPlane p i).differentiable (by simp) _))
  simp only [← ball_prod_same, mem_prod] at ha hb hball
  have hmono : StrictMonoOn (fun x => Λ (F.perturbedPlane p i (τ', x))) (Metric.ball s δ) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_ball s δ)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt)
      fun x hx => hball (p, τ', x) ⟨ha.1, ha.2.1, interior_subset hx⟩
  have hper : F.perturbedPlane p i (τ', b - k) = F.perturbedPlane p i (τ', b) := by
    have hper : Function.Periodic (fun x => F.perturbedPlane p i (τ', x)) 1 :=
      F.periodic_perturbedPlane p i τ'
    simpa using hper.sub_int_mul_eq k (x := b)
  have := hmono.injOn ha.2.2 hb.2.2 (congrArg Λ (he.trans hper.symm))
  linarith

variable {F}

/-- Small perturbations stay calm outside. -/
theorem eventually_isCalmOutside (hF : F.IsCalmOutside c r) : ∀ᶠ p in 𝓝 (0 : F.Coefficients),
    ∀ h : F.IsAdmissible p, (F.perturb p h).IsCalmOutside c r := by
  let sq : F.Coefficients × ℝ × ℝ → Fin F.numComponents → ℝ := fun q i =>
    ((F.perturbedPlane q.1 i q.2).1 - c.1) ^ 2 + ((F.perturbedPlane q.1 i q.2).2 - c.2) ^ 2
  have hsq : ∀ i, Continuous fun q => sq q i := fun i => by
    have h := F.continuous_perturbedPlane i
    exact ((h.fst.sub continuous_const).pow 2).add ((h.snd.sub continuous_const).pow 2)
  have hsq₀ : ∀ i z, sq (0, z) i = F.sqDist c i z := fun i z => by
    simp [sq, sqDist, F.perturbedPlane_zero]
  have A : ∀ᶠ p in 𝓝 (0 : F.Coefficients), ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      r ^ 2 ≤ sq (p, z) i → partialParam (F.perturbedPlane p i) z ≠ 0 :=
    eventually_all.2 fun i => (isCompact_Icc.prod isCompact_Icc
      ).eventually_forall_of_forall_eventually fun ⟨τ, s⟩ ⟨hτ, _⟩ => by
      rcases lt_or_ge (F.sqDist c i (τ, s)) (r ^ 2) with hlt | hge
      · rw [← hsq₀] at hlt
        exact ((hsq i).continuousAt.eventually (gt_mem_nhds hlt)).mono
          fun q hq h => absurd h hq.not_ge
      · exact ((F.continuous_partialParam_perturbedPlane i).continuousAt.eventually_ne
          (by simpa [F.perturbedPlane_zero] using (hF τ hτ (i, s) hge).1)).mono fun q hq _ => hq
  have B : ∀ᶠ p in 𝓝 (0 : F.Coefficients), ∀ i j,
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), r ^ 2 ≤ sq (p, z.1, z.2.1) i →
        F.perturbedPlane p i (z.1, z.2.1) = F.perturbedPlane p j (z.1, z.2.2) →
        Link.planeCross (partialParam (F.perturbedPlane p i) (z.1, z.2.1))
          (partialParam (F.perturbedPlane p j) (z.1, z.2.2)) ≠ 0 ∨
            SameParam (i, z.2.1) (j, z.2.2) :=
    eventually_all.2 fun i => eventually_all.2 fun j => (isCompact_Icc.prod
      (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
      fun ⟨τ, s, u⟩ ⟨hτ, _, _⟩ => by
      have ci : Continuous fun w : F.Coefficients × ℝ × ℝ × ℝ => (w.1, w.2.1, w.2.2.1) := by
        fun_prop
      have cj : Continuous fun w : F.Coefficients × ℝ × ℝ × ℝ => (w.1, w.2.1, w.2.2.2) := by
        fun_prop
      rcases lt_or_ge (F.sqDist c i (τ, s)) (r ^ 2) with hlt | hge
      · rw [← hsq₀] at hlt
        exact ((((hsq i).comp ci).continuousAt (x := (0, τ, s, u))).eventually
          (gt_mem_nhds hlt)).mono fun q hq h => absurd h hq.not_ge
      by_cases he : F.plane i (τ, s) = F.plane j (τ, u)
      swap
      · have h := (((F.continuous_perturbedPlane i).comp ci).sub
          ((F.continuous_perturbedPlane j).comp cj)).continuousAt (x := (0, τ, s, u))
        exact (h.eventually_ne (by simpa [F.perturbedPlane_zero, sub_eq_zero] using he)).mono
          fun q hq _ e => absurd (sub_eq_zero.2 e) hq
      obtain ⟨himm, hcross, -⟩ := hF τ hτ (i, s) hge
      by_cases hs : SameParam (i, s) (j, u)
      · obtain ⟨hij, k, hk⟩ := hs
        dsimp only at hij hk
        subst hij hk
        filter_upwards [F.eventually_eq_of_perturbedPlane_eq himm k] with q hq _ e
        exact .inr ⟨rfl, k, hq e⟩
      · have hc : Continuous fun w : F.Coefficients × ℝ × ℝ × ℝ => Link.planeCross
            (partialParam (F.perturbedPlane w.1 i) (w.2.1, w.2.2.1))
            (partialParam (F.perturbedPlane w.1 j) (w.2.1, w.2.2.2)) := by
          have h₁ := (F.continuous_partialParam_perturbedPlane i).comp ci
          have h₂ := (F.continuous_partialParam_perturbedPlane j).comp cj
          exact (h₁.fst.mul h₂.snd).sub (h₁.snd.mul h₂.fst)
        exact ((hc.continuousAt (x := (0, τ, s, u))).eventually_ne
          (by simpa [F.perturbedPlane_zero, cross] using hcross (j, u) ⟨he, hs⟩)).mono
            fun q hq _ _ => .inl hq
  have C : ∀ᶠ p in 𝓝 (0 : F.Coefficients), ∀ i j l,
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)),
        r ^ 2 ≤ sq (p, z.1, z.2.1) i →
        F.perturbedPlane p i (z.1, z.2.1) = F.perturbedPlane p j (z.1, z.2.2.1) →
        F.perturbedPlane p i (z.1, z.2.1) = F.perturbedPlane p l (z.1, z.2.2.2) →
        SameParam (i, z.2.1) (j, z.2.2.1) ∨ SameParam (i, z.2.1) (l, z.2.2.2) ∨
          SameParam (j, z.2.2.1) (l, z.2.2.2) :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun l =>
      (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
      ).eventually_forall_of_forall_eventually fun ⟨τ, s, u, v⟩ ⟨hτ, _, _, _⟩ => by
      have ci : Continuous fun w : F.Coefficients × ℝ × ℝ × ℝ × ℝ => (w.1, w.2.1, w.2.2.1) := by
        fun_prop
      have cj : Continuous fun w : F.Coefficients × ℝ × ℝ × ℝ × ℝ =>
          (w.1, w.2.1, w.2.2.2.1) := by fun_prop
      have cl : Continuous fun w : F.Coefficients × ℝ × ℝ × ℝ × ℝ =>
          (w.1, w.2.1, w.2.2.2.2) := by fun_prop
      rcases lt_or_ge (F.sqDist c i (τ, s)) (r ^ 2) with hlt | hge
      · rw [← hsq₀] at hlt
        exact ((((hsq i).comp ci).continuousAt (x := (0, τ, s, u, v))).eventually
          (gt_mem_nhds hlt)).mono fun q hq h => absurd h hq.not_ge
      by_cases he : F.plane i (τ, s) = F.plane j (τ, u)
      swap
      · have h := (((F.continuous_perturbedPlane i).comp ci).sub
          ((F.continuous_perturbedPlane j).comp cj)).continuousAt (x := (0, τ, s, u, v))
        exact (h.eventually_ne (by simpa [F.perturbedPlane_zero, sub_eq_zero] using he)).mono
          fun q hq _ e => absurd (sub_eq_zero.2 e) hq
      by_cases he' : F.plane i (τ, s) = F.plane l (τ, v)
      swap
      · have h := (((F.continuous_perturbedPlane i).comp ci).sub
          ((F.continuous_perturbedPlane l).comp cl)).continuousAt (x := (0, τ, s, u, v))
        exact (h.eventually_ne (by simpa [F.perturbedPlane_zero, sub_eq_zero] using he')).mono
          fun q hq _ _ e => absurd (sub_eq_zero.2 e) hq
      obtain ⟨himm, -, htriple⟩ := hF τ hτ (i, s) hge
      by_cases hs : SameParam (i, s) (j, u)
      · obtain ⟨hij, k, hk⟩ := hs
        dsimp only at hij hk
        subst hij hk
        have hw : Continuous fun w : F.Coefficients × ℝ × ℝ × ℝ × ℝ =>
            (w.1, w.2.1, w.2.2.1, w.2.2.2.1) := by fun_prop
        filter_upwards [(hw.tendsto (0, τ, s, s + k, v)).eventually
          (F.eventually_eq_of_perturbedPlane_eq himm k)] with q hq _ e _
        exact .inl ⟨rfl, k, hq e⟩
      by_cases hs' : SameParam (i, s) (l, v)
      · obtain ⟨hil, k, hk⟩ := hs'
        dsimp only at hil hk
        subst hil hk
        have hw : Continuous fun w : F.Coefficients × ℝ × ℝ × ℝ × ℝ =>
            (w.1, w.2.1, w.2.2.1, w.2.2.2.2) := by fun_prop
        filter_upwards [(hw.tendsto (0, τ, s, u, s + k)).eventually
          (F.eventually_eq_of_perturbedPlane_eq himm k)] with q hq _ _ e
        exact .inr (.inl ⟨rfl, k, hq e⟩)
      obtain ⟨hjl, k, hk⟩ := htriple (j, u) (l, v) ⟨he, hs⟩ ⟨he', hs'⟩
      dsimp only at hjl hk
      subst hjl hk
      have himm' : partialParam (F.plane j) (τ, u) ≠ 0 :=
        (hF τ hτ (j, u) (by rw [sqDist, ← he]; exact hge)).1
      have hw : Continuous fun w : F.Coefficients × ℝ × ℝ × ℝ × ℝ =>
          (w.1, w.2.1, w.2.2.2.1, w.2.2.2.2) := by fun_prop
      filter_upwards [(hw.tendsto (0, τ, s, u, u + k)).eventually
        (F.eventually_eq_of_perturbedPlane_eq himm' k)] with q hq _ e e'
      exact .inr (.inr ⟨rfl, k, hq (e.symm.trans e')⟩)
  filter_upwards [A, B, C] with p hA hB hC hadm τ hτ a ha
  have hI : ∀ x : ℝ, Int.fract x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hfr : ∀ x : Fin F.numComponents × ℝ, SameParam (x.1, Int.fract x.2) x := fun x =>
    ⟨rfl, ⌊x.2⌋, (Int.fract_add_floor x.2).symm⟩
  have hpl : ∀ x : Fin F.numComponents × ℝ, F.perturbedPlane p x.1 (τ, Int.fract x.2) =
      F.perturbedPlane p x.1 (τ, x.2) := fun x =>
    (plane_eq_of_sameParam (F := F.perturb p hadm) (hfr x) τ).symm
  have hdp : ∀ x : Fin F.numComponents × ℝ, partialParam (F.perturbedPlane p x.1)
      (τ, Int.fract x.2) = partialParam (F.perturbedPlane p x.1) (τ, x.2) := fun x =>
    (partialParam_eq_of_sameParam (F := F.perturb p hadm) (hfr x) τ).symm
  have ha' : r ^ 2 ≤ sq (p, τ, Int.fract a.2) a.1 := by
    show r ^ 2 ≤ (_ - c.1) ^ 2 + (_ - c.2) ^ 2
    rw [hpl a]
    exact ha
  refine ⟨?_, fun q hq => ?_, fun q q' hq hq' => ?_⟩
  · show partialParam (F.perturbedPlane p a.1) (τ, a.2) ≠ 0
    rw [← hdp a]
    exact hA a.1 (τ, Int.fract a.2) ⟨hτ, hI _⟩ ha'
  · rcases hB a.1 q.1 (τ, Int.fract a.2, Int.fract q.2) ⟨hτ, hI _, hI _⟩ ha'
      (by rw [hpl a, hpl q]; exact hq.1) with h | h
    · rw [hdp a, hdp q] at h
      exact h
    · exact absurd ((hfr a).symm.trans (h.trans (hfr q))) hq.2
  · rcases hC a.1 q.1 q'.1 (τ, Int.fract a.2, Int.fract q.2, Int.fract q'.2)
      ⟨hτ, hI _, hI _, hI _⟩ ha' (by rw [hpl a, hpl q]; exact hq.1)
      (by rw [hpl a, hpl q']; exact hq'.1) with h | h | h
    · exact absurd ((hfr a).symm.trans (h.trans (hfr q))) hq.2
    · exact absurd ((hfr a).symm.trans (h.trans (hfr q'))) hq'.2
    · exact (hfr q).symm.trans (h.trans (hfr q'))

end Canon.CurveFamily

end
