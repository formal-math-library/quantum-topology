import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.TangentPlanes
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.CriticalLevels
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.OfAvoids

/-!
# Surfaces in Morse position

The critical points are finitely many, non-degenerate, nowhere vertical, at different times and
alone over their places, and each critical slice is otherwise in general position.

## Main definitions

* `LinkCobordism.IsMorsePosition`.

## Main results

* `LinkCobordism.isMorsePosition_of_forall_not_occursIn`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon

open SurfaceJet SurfaceDegeneration

namespace LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- A surface whose critical points and critical slices are in general position. -/
structure IsMorsePosition : Prop where
  /-- The picture at the start. -/
  generic_zero : T.IsGenericOver 0 univ
  /-- The picture at the end. -/
  generic_one : T.IsGenericOver 1 univ
  /-- The critical points are finitely many. -/
  finite_critical : {p | T.IsCriticalPoint p}.Finite
  /-- They are non-degenerate. -/
  nondegenerate : ∀ p, T.IsCriticalPoint p → T.IsNondegenerateCriticalPoint p
  /-- The surface is nowhere vertical there. -/
  noVertical : ∀ p, T.IsCriticalPoint p → T.HasNoVerticalTangent p
  /-- No two are at one time. -/
  eq_of_time : ∀ p q, T.IsCriticalPoint p → T.IsCriticalPoint q → p.2 = q.2 → p = q
  /-- Nothing lies over them. -/
  alone : ∀ p, T.IsCriticalPoint p → T.IsAloneInFibre p
  /-- The rest of each critical slice is in general position. -/
  generic_off : ∀ p, T.IsCriticalPoint p → T.IsGenericOver p.2 {shadowPoint p}ᶜ

/-- The critical points form a closed set. -/
theorem isClosed_setOf_isCriticalPoint : IsClosed {p | T.IsCriticalPoint p} := by
  refine isSeqClosed_iff_isClosed.1 fun x p hx hxp => ?_
  have hp : p ∈ T.carrier :=
    T.isCompact.isClosed.mem_of_tendsto hxp (Eventually.of_forall fun n => (hx n).1)
  refine ⟨hp, fun v hv => ?_⟩
  obtain ⟨w, hw, hwv⟩ := T.exists_tendsto_tangentSpan hp (fun n => (hx n).1) hxp hv
  exact tendsto_nhds_unique ((continuous_snd.tendsto v).comp hwv)
    (tendsto_const_nhds.congr fun n => ((hx n).2 _ (hw n)).symm)

variable {T}

/-- A non-degenerate critical point is the only one near it. -/
theorem eventually_eq_of_isNondegenerateCriticalPoint {p : SpaceTime}
    (hp : T.IsNondegenerateCriticalPoint p) :
    ∀ᶠ q in 𝓝 p, T.IsCriticalPoint q → q = p := by
  obtain ⟨n, θ, hθ⟩ := T.exists_surfaceCharts
  obtain ⟨i, hs⟩ := hθ p hp.1.1 hp.2.1
  obtain ⟨hu, he⟩ := (θ i).right_inv p hs hp.1.1
  set u := (θ i).inv p
  have hinj := (isNondegenerateCriticalPoint_iff (θ i) hu (he.symm ▸ hp.1)).1 (he.symm ▸ hp)
  have h0 := (isCriticalPoint_toFun_iff (θ i) hu).1 (he.symm ▸ hp.1)
  set g := fderiv ℝ fun y => ((θ i).toFun y).2
  have hd : HasFDerivAt g (fderiv ℝ g u) u :=
    ((((θ i).contDiffAt_toFun hu).snd).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)
      |>.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨K, -, hK⟩ := (fderiv ℝ g u).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hinj)
  have hne : ∀ᶠ y in 𝓝[≠] u, g y ≠ 0 := by
    simpa [h0] using hd.eventually_ne (c := g u)
      ⟨K, hK⟩
  have hne' : ∀ᶠ y in 𝓝 u, y ≠ u → g y ≠ 0 := eventually_nhdsWithin_iff.1 hne
  filter_upwards [(θ i).isOpen_source.mem_nhds hs,
    ((θ i).contDiffAt_inv hs).continuousAt.eventually hne'] with q hqs hq hc
  obtain ⟨hqu, hqe⟩ := (θ i).right_inv q hqs hc.1
  by_contra hqp
  exact hq (fun h => hqp (by rw [← hqe, h, he]))
    ((isCriticalPoint_toFun_iff (θ i) hqu).1 (hqe.symm ▸ hc))

/-- A horizontal tangent vector by its slope. -/
lemma exists_slope_of_horizontal (θ : SurfaceChart T.carrier) {y : ℝ × ℝ} (hy : y ∈ θ.dom)
    {z : SpaceTime} (hz : z ∈ tangentSpan T.carrier (θ.toFun y)) (hz2 : z.2 = 0) (hz0 : z ≠ 0) :
    ∃ (b : Bool) (μ c : ℝ), c ≠ 0 ∧ z = c • fderiv ℝ θ.toFun y (curveShape b μ 0 0 0) ∧
      (fderiv ℝ θ.toFun y (curveShape b μ 0 0 0)).2 = 0 := by
  rw [θ.tangentSpan_eq hy] at hz
  obtain ⟨a, rfl⟩ := hz
  obtain ⟨b, μ, c, hc, rfl⟩ := SurfaceChart.exists_slope (v := a)
    fun ha => hz0 (by simp [ha])
  have hb : curveShape b μ 0 0 0 = if b then (1, μ) else (μ, 1) := by cases b <;> rfl
  refine ⟨b, μ, c, hc, by rw [hb]; exact map_smul _ c _, ?_⟩
  simp only [ContinuousLinearMap.coe_coe, map_smul, Prod.smul_snd, smul_eq_mul, mul_eq_zero]
    at hz2
  rw [hb]
  exact hz2.resolve_left hc

variable {ι : Type*} {θ : ι → SurfaceChart T.carrier}
  (hθ : ∀ {k : ℕ} (D : SurfaceDegeneration k), D.IsExcludedAtCriticalLevels → ¬ D.OccursIn θ)
  (hcover : ∀ p ∈ T.carrier, p.2 ∈ Ioo (0 : ℝ) 1 → ∃ i, p ∈ (θ i).source)

include hθ in
/-- An excluded system has no solution. -/
lemma not_solved {k : ℕ} {D : SurfaceDegeneration k} (hD : D.IsExcludedAtCriticalLevels)
    (i : Fin k → ι) (u : Fin k → ℝ × ℝ) (z : Fin D.numUnknowns → ℝ)
    (hu : ∀ l, u l ∈ (θ (i l)).dom) (hinj : Injective fun l => (θ (i l)).toFun (u l)) :
    ¬ ∀ r, D.eqs z r (fun l => surfaceJet (bent (θ (i l)) (u l) (D.shape z l))) = 0 :=
  fun hz => hθ D hD ⟨i, u, z, hu, hinj, hz⟩

include hθ hcover

/-- Critical points are non-degenerate. -/
lemma nondegenerate_of_forall_not_occursIn {p : SpaceTime} (hp : T.IsCriticalPoint p)
    (hi : p.2 ∈ Ioo (0 : ℝ) 1) :
    T.IsNondegenerateCriticalPoint p := by
  by_contra hn
  obtain ⟨i, -, hu, he⟩ := exists_chart_at hcover p hp.1 hi
  set u := (θ i).inv p
  have hcr : T.IsCriticalPoint ((θ i).toFun u) := he.symm ▸ hp
  obtain ⟨b, μ, hnull⟩ := exists_null_slope (θ i) hu hcr (he.symm ▸ hn)
  obtain ⟨-, e1, e2⟩ := surfaceJet_bent hu (curveShape b μ 0 0)
  obtain ⟨e3, e4, -⟩ := time_surfaceJet_bent hu (curveShape b μ 0 0)
    ((isCriticalPoint_toFun_iff (θ i) hu).1 hcr)
  rw [hessian_symm (θ i) hu, hnull] at e4
  rw [hnull] at e3
  refine not_solved hθ (.degenerateCritical b) (fun _ => i)
    (fun _ => u)
    ![μ]
    (fun _ => hu)
    (fun a a' _ => Subsingleton.elim a a')
    (fun r => ?_)
  have t1 := time_fderiv_eq_zero (θ i) hu hcr
  simp only [SurfaceDegeneration.degenerateCritical] at r ⊢
  fin_cases r <;> simp [e1, e2, e3, e4, t1] at *

/-- The surface is nowhere vertical at its critical points. -/
lemma noVertical_of_forall_not_occursIn {p : SpaceTime} (hp : T.IsCriticalPoint p)
    (hi : p.2 ∈ Ioo (0 : ℝ) 1) :
    T.HasNoVerticalTangent p := by
  by_contra hn
  obtain ⟨i, -, hu, he⟩ := exists_chart_at hcover p hp.1 hi
  set u := (θ i).inv p
  have hcr : T.IsCriticalPoint ((θ i).toFun u) := he.symm ▸ hp
  obtain ⟨b, μ, -, hs0⟩ := exists_vertical_slope (θ i) hu (he.symm ▸ hn)
  obtain ⟨-, e1, e2⟩ := surfaceJet_bent hu (curveShape b μ 0 0)
  obtain ⟨hx, hy⟩ := (shadowPoint_eq_zero_iff _).1 hs0
  refine not_solved hθ (.verticalCritical b) (fun _ => i)
    (fun _ => u)
    ![μ]
    (fun _ => hu)
    (fun a a' _ => Subsingleton.elim a a')
    (fun r => ?_)
  have t1 := time_fderiv_eq_zero (θ i) hu hcr
  simp only [SurfaceDegeneration.verticalCritical] at r ⊢
  fin_cases r <;> simp [e1, e2, t1, hx, hy] at *

/-- Critical points at one time coincide. -/
lemma eq_of_time_of_forall_not_occursIn {p : SpaceTime} (hp : T.IsCriticalPoint p)
    (hi : p.2 ∈ Ioo (0 : ℝ) 1) {q : SpaceTime} (hq : T.IsCriticalPoint q)
    (hpq : p.2 = q.2) : p = q := by
  by_contra hne
  obtain ⟨i, -, hu, he⟩ := exists_chart_at hcover p hp.1 hi
  obtain ⟨j, -, hw, he'⟩ := exists_chart_at hcover q hq.1 (hpq ▸ hi)
  set u := (θ i).inv p
  set w := (θ j).inv q
  obtain ⟨e0, e1, e2⟩ := surfaceJet_bent hu straightShape
  obtain ⟨g0, g1, g2⟩ := surfaceJet_bent hw straightShape
  have t1 := time_fderiv_eq_zero (θ i) hu (he.symm ▸ hp)
  have t2 := time_fderiv_eq_zero (θ j) hw (he'.symm ▸ hq)
  refine not_solved hθ .twoCriticalAtTime ![i, j]
    ![u, w]
    ![]
    (fun l => by fin_cases l <;> assumption)
    (Function.Injective.of_lt_imp_ne fun a b hab => ?_)
    (fun r => ?_)
  · fin_cases a <;> fin_cases b <;> simp [he, he', hne] at hab ⊢
  simp only [SurfaceDegeneration.twoCriticalAtTime] at r ⊢
  fin_cases r <;> simp [e0, e1, e2, g0, g1, g2, t1, t2, he, he', hpq] at *

/-- Nothing lies over a critical point. -/
lemma alone_of_forall_not_occursIn {p : SpaceTime} (hp : T.IsCriticalPoint p)
    (hi : p.2 ∈ Ioo (0 : ℝ) 1) {q : SpaceTime} (hq : q ∈ T.carrier)
    (hqt : q.2 = p.2) (hqs : shadowPoint q = shadowPoint p) : q = p := by
  by_contra hne
  obtain ⟨i, -, hu, he⟩ := exists_chart_at hcover p hp.1 hi
  obtain ⟨j, -, hw, he'⟩ := exists_chart_at hcover q hq (hqt ▸ hi)
  set u := (θ i).inv p
  set w := (θ j).inv q
  obtain ⟨e0, e1, e2⟩ := surfaceJet_bent hu straightShape
  obtain ⟨g0, -, -⟩ := surfaceJet_bent hw straightShape
  have t1 := time_fderiv_eq_zero (θ i) hu (he.symm ▸ hp)
  simp only [shadowPoint, Prod.ext_iff] at hqs
  refine not_solved hθ .overCritical ![i, j]
    ![u, w]
    ![]
    (fun l => by fin_cases l <;> assumption)
    (Function.Injective.of_lt_imp_ne fun a b hab => ?_)
    (fun r => ?_)
  · fin_cases a <;> fin_cases b <;> simp [he, he', Ne.symm hne] at hab ⊢
  simp only [SurfaceDegeneration.overCritical] at r ⊢
  fin_cases r <;> simp [e0, e1, e2, g0, t1, he, he', hqt, hqs.1, hqs.2] at *

/-- A critical slice has no other vertical tangent. -/
lemma slice_noVertical_of_forall_not_occursIn {p : SpaceTime} (hp : T.IsCriticalPoint p)
    (hi : p.2 ∈ Ioo (0 : ℝ) 1) {q : SpaceTime} (hq : q ∈ T.carrier)
    (hqt : q.2 = p.2) (hqs : shadowPoint q ∈ ({shadowPoint p}ᶜ : Set (ℝ × ℝ))) :
    T.HasNoVerticalTangent q := by
  obtain ⟨i, -, hu, he⟩ := exists_chart_at hcover p hp.1 hi
  set u := (θ i).inv p
  obtain ⟨e0, e1, e2⟩ := surfaceJet_bent hu straightShape
  have t1 := time_fderiv_eq_zero (θ i) hu (he.symm ▸ hp)
  refine by_contra fun hv => ?_
  obtain ⟨j, -, hw, he'⟩ := exists_chart_at hcover q hq (hqt ▸ hi)
  set w := (θ j).inv q
  obtain ⟨b, μ, ht, hs0⟩ := exists_vertical_slope (θ j) hw (he'.symm ▸ hv)
  obtain ⟨g0, g1, -⟩ := surfaceJet_bent hw (curveShape b μ 0 0)
  obtain ⟨hx, hy⟩ := (shadowPoint_eq_zero_iff _).1 hs0
  have hne : p ≠ q := fun h => hqs (by rw [h]; rfl)
  refine not_solved hθ (.verticalAtCriticalTime b) ![i, j]
    ![u, w]
    ![μ]
    (fun l => by fin_cases l <;> assumption)
    (Function.Injective.of_lt_imp_ne fun a b hab => ?_)
    (fun r => ?_)
  · fin_cases a <;> fin_cases b <;> simp [he, he', hne] at hab ⊢
  simp only [SurfaceDegeneration.verticalAtCriticalTime] at r ⊢
  fin_cases r <;> simp [e0, e1, e2, g0, g1, t1, ht, hx, hy, he, he', hqt] at *

/-- Away from the critical point the branches of a critical slice cross. -/
lemma slice_crossesAt_of_forall_not_occursIn {p : SpaceTime} (hp : T.IsCriticalPoint p)
    (hi : p.2 ∈ Ioo (0 : ℝ) 1) {q r : SpaceTime} (hq : q ∈ T.carrier)
    (hqt : q.2 = p.2) (hqs : shadowPoint q ∈ ({shadowPoint p}ᶜ : Set (ℝ × ℝ))) (hr : r ∈ T.carrier)
    (hrt : r.2 = p.2) (hrs : shadowPoint r ∈ ({shadowPoint p}ᶜ : Set (ℝ × ℝ)))
    (hs : shadowPoint q = shadowPoint r) (hne : q ≠ r) : T.CrossesAt q r := by
  intro v hv w hw hv2 hw2 hcross
  have hv' := slice_noVertical_of_forall_not_occursIn hθ hcover hp hi hq hqt hqs
  obtain ⟨i, -, hu, he⟩ := exists_chart_at hcover p hp.1 hi
  set u := (θ i).inv p
  obtain ⟨e0, e1, e2⟩ := surfaceJet_bent hu straightShape
  have t1 := time_fderiv_eq_zero (θ i) hu (he.symm ▸ hp)
  by_contra hvw
  push Not at hvw
  obtain ⟨j, -, hqu, he'⟩ := exists_chart_at hcover q hq (hqt ▸ hi)
  obtain ⟨k, -, hru, he''⟩ := exists_chart_at hcover r hr (hrt ▸ hi)
  set uq := (θ j).inv q
  set ur := (θ k).inv r
  obtain ⟨b, μ, c, hc, hvc, hvt⟩ := exists_slope_of_horizontal (θ j) hqu (z := v)
    (he'.symm ▸ hv) hv2 hvw.1
  obtain ⟨b', μ', c', hc', hwc, hwt⟩ := exists_slope_of_horizontal (θ k) hru (z := w)
    (he''.symm ▸ hw) hw2 hvw.2
  obtain ⟨g0, g1, -⟩ := surfaceJet_bent hqu (curveShape b μ 0 0)
  obtain ⟨k0, k1, -⟩ := surfaceJet_bent hru (curveShape b' μ' 0 0)
  set A := fderiv ℝ (θ j).toFun uq (curveShape b μ 0 0 0)
  set B := fderiv ℝ (θ k).toFun ur (curveShape b' μ' 0 0 0)
  have hAB : A.1 0 * B.1 1 - A.1 1 * B.1 0 = 0 := by
    subst hvc hwc
    simp [Link.planeCross, shadowPoint] at hcross
    refine mul_left_cancel₀ (mul_ne_zero hc hc') ?_
    linear_combination hcross
  -- one shadow is a multiple of the other, as neither vanishes
  obtain ⟨ν, hν₀, hν₁⟩ : ∃ ν, B.1 0 = ν * A.1 0 ∧ B.1 1 = ν * A.1 1 := by
    have hA : ¬(A.1 0 = 0 ∧ A.1 1 = 0) := fun hA => by
      have h0 := hv' v hv hv2
        (by rw [hvc]; simp [shadowPoint, hA.1, hA.2])
      exact hvw.1 h0
    by_cases h0 : A.1 0 = 0
    · have h1 : A.1 1 ≠ 0 := fun h1 => hA ⟨h0, h1⟩
      have hB : B.1 0 = 0 := by
        rw [h0] at hAB
        simpa [h1] using hAB
      exact ⟨B.1 1 / A.1 1, by simp [hB, h0], by field_simp⟩
    · exact ⟨B.1 0 / A.1 0, by field_simp, by field_simp; linarith⟩
  simp only [shadowPoint, Prod.ext_iff] at hs
  have hpq : p ≠ q := fun h => hqs (by rw [h]; rfl)
  have hpr : p ≠ r := fun h => hrs (by rw [h]; rfl)
  refine not_solved hθ (.tangencyAtCriticalTime b b') ![i, j, k]
    ![u, uq, ur]
    ![μ, μ', ν]
    (fun l => by fin_cases l <;> assumption)
    (Function.Injective.of_lt_imp_ne fun a a' haa => ?_)
    (fun m => ?_)
  · fin_cases a <;> fin_cases a' <;> simp [he, he', he'', hne, hpq, hpr] at haa ⊢
  simp only [SurfaceDegeneration.tangencyAtCriticalTime] at m ⊢
  fin_cases m <;> simp [e0, e1, e2, g0, g1, k0, k1, t1, hvt, hwt, he, he', he'', hqt, hrt, hs.1,
    hs.2, hν₀,
      hν₁] at *

/-- Away from the critical point a critical slice has no triple point. -/
lemma slice_triple_of_forall_not_occursIn {p : SpaceTime} (hp : T.IsCriticalPoint p)
    (hi : p.2 ∈ Ioo (0 : ℝ) 1) {q r s : SpaceTime} (hq : q ∈ T.carrier)
    (hqt : q.2 = p.2) (hqs : shadowPoint q ∈ ({shadowPoint p}ᶜ : Set (ℝ × ℝ))) (hr : r ∈ T.carrier)
    (hrt : r.2 = p.2) (hrs : shadowPoint r ∈ ({shadowPoint p}ᶜ : Set (ℝ × ℝ))) (hs' : s ∈ T.carrier)
    (hst : s.2 = p.2) (hss : shadowPoint s ∈ ({shadowPoint p}ᶜ : Set (ℝ × ℝ)))
    (hqr : shadowPoint q = shadowPoint r) (hqs' : shadowPoint q = shadowPoint s) :
    q = r ∨ q = s ∨ r = s := by
  obtain ⟨i, -, hu, he⟩ := exists_chart_at hcover p hp.1 hi
  set u := (θ i).inv p
  obtain ⟨e0, e1, e2⟩ := surfaceJet_bent hu straightShape
  have t1 := time_fderiv_eq_zero (θ i) hu (he.symm ▸ hp)
  by_contra hne
  push Not at hne
  obtain ⟨j, -, hqu, he'⟩ := exists_chart_at hcover q hq (hqt ▸ hi)
  obtain ⟨k, -, hru, he''⟩ := exists_chart_at hcover r hr (hrt ▸ hi)
  obtain ⟨m, -, hsu, he'''⟩ := exists_chart_at hcover s hs' (hst ▸ hi)
  obtain ⟨g0, -, -⟩ := surfaceJet_bent hqu straightShape
  obtain ⟨k0, -, -⟩ := surfaceJet_bent hru straightShape
  obtain ⟨m0, -, -⟩ := surfaceJet_bent hsu straightShape
  simp only [shadowPoint, Prod.ext_iff] at hqr hqs'
  have hpq : p ≠ q := fun h => hqs (by rw [h]; rfl)
  have hpr : p ≠ r := fun h => hrs (by rw [h]; rfl)
  have hps : p ≠ s := fun h => hss (by rw [h]; rfl)
  refine not_solved hθ .tripleAtCriticalTime ![i, j, k, m]
    ![u, (θ j).inv q, (θ k).inv r, (θ m).inv s]
    ![]
    (fun l => by fin_cases l <;> assumption)
    (Function.Injective.of_lt_imp_ne fun a a' haa => ?_)
    (fun l => ?_)
  · fin_cases a <;> fin_cases a' <;>
      simp [he, he', he'', he''', hne.1, hne.2.1, hne.2.2, hpq, hpr, hps] at haa ⊢
  simp only [SurfaceDegeneration.tripleAtCriticalTime] at l ⊢
  have hrs₀ := hqr.1.symm.trans hqs'.1
  have hrs₁ := hqr.2.symm.trans hqs'.2
  fin_cases l <;>
    simp [e0, e1, e2, g0, k0, m0, t1, he, he', he'', he''', hqt, hrt, hst, hqr.1, hqr.2,
      hrs₀, hrs₁] at *

/-- A surface on which no system excluded at critical levels occurs and whose ends are in general
position is in Morse position. -/
theorem isMorsePosition_of_forall_not_occursIn (h₀ : T.IsGenericOver 0 univ)
    (h₁ : T.IsGenericOver 1 univ) : T.IsMorsePosition := by
  have hinner : ∀ p, T.IsCriticalPoint p → p.2 ∈ Ioo (0 : ℝ) 1 := fun p hp =>
    by_contra fun hi => (end_regular h₀ h₁ hp.1 hi).1 hp
  have hnd := fun p hp => nondegenerate_of_forall_not_occursIn hθ hcover hp (hinner p hp)
  have htime := fun p q hp hq hpq =>
    eq_of_time_of_forall_not_occursIn hθ hcover (p := p) hp (hinner p hp) (q := q) hq hpq
  have hcompact : IsCompact {p | T.IsCriticalPoint p} :=
    T.isCompact.of_isClosed_subset T.isClosed_setOf_isCriticalPoint fun p hp => hp.1
  refine ⟨h₀, h₁, ?_, hnd,
    fun p hp => noVertical_of_forall_not_occursIn hθ hcover hp (hinner p hp), htime,
    fun p hp q hq hqt hqs => alone_of_forall_not_occursIn hθ hcover hp (hinner p hp) hq hqt hqs,
    fun p hp => ⟨fun q ⟨hq, hqt, hqs⟩ => ⟨fun hc => hqs (by rw [htime q p hc hp hqt]; rfl),
        slice_noVertical_of_forall_not_occursIn hθ hcover hp (hinner p hp) hq hqt hqs⟩,
      fun q ⟨hq, hqt, hqs⟩ r ⟨hr, hrt, hrs⟩ hs hne =>
        slice_crossesAt_of_forall_not_occursIn hθ hcover hp (hinner p hp) hq hqt hqs hr hrt hrs
          hs hne,
      fun q ⟨hq, hqt, hqs⟩ r ⟨hr, hrt, hrs⟩ s ⟨hs', hst, hss⟩ =>
        slice_triple_of_forall_not_occursIn hθ hcover hp (hinner p hp) hq hqt hqs hr hrt hrs hs'
          hst hss⟩⟩
  obtain ⟨t, -, ht⟩ := hcompact.elim_nhds_subcover (fun p => {q | T.IsCriticalPoint q → q = p})
    fun p hp => eventually_eq_of_isNondegenerateCriticalPoint (hnd p hp)
  exact t.finite_toSet.subset fun q hq => by
    obtain ⟨p, hpt, hqp⟩ := mem_iUnion₂.1 (ht hq)
    exact (hqp hq) ▸ hpt

end LinkCobordism

end Canon
