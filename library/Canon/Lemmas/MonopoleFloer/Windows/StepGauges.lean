/-
One gauge transformation for a monopole on a short step.
-/
import Canon.Lemmas.MonopoleFloer.Lines.NearDegrees
import Canon.Lemmas.MonopoleFloer.Lines.MovingFrames
import Canon.Lemmas.MonopoleFloer.Lines.OneGauge
import Canon.Lemmas.MonopoleFloer.Signs.FixedMetric
import Canon.Lemmas.MonopoleFloer.Windows.ShortWindows

/-!
# One gauge transformation for a monopole on a short step

Let `x` be a nondegenerate irreducible monopole for one time of a path of data.  We consider short
steps near this time, with perturbations near the one-forms of the path.  A monopole of dimension
zero on such a step may have limits near `x`.  Then one gauge transformation of the step brings it
near `x` everywhere, and its limits become given monopoles near `x`.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_eventually_turn_mem_near`
-/

open Filter MonopoleFloer
open scoped ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.DataPath

open SpincBundle.Continuation

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y)

variable {P} in
/-- Solutions on a moving cylinder which are paths of pairs with given limits. -/
private theorem mem_near_of_tendsToField {s s' : ℝ} {L : TimeLine s s'} {c : (P.datum s).Change}
    {c' : (P.datum s').Change} {hr : c.datum.IsRegular} {d} {hr' : c'.datum.IsRegular} {d'}
    {W : (P.line L).Continuation (hr.counted d) (hr'.counted d')}
    (hW : W = ((P.toLine L).change c c').ends) {Q : (P.line L).Family Unit}
    (hQ : Q.IsCylindrical W) {v : ℝ × Y → PairSpace}
    (hv : (Q.problem fun _ _ => ()).IsSolution ((), v)) {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z)
    (hvz : (P.line L).theory.IsGaugeEquivalent v ((P.datum 0).pathEquiv (0, z)))
    {x : c.datum.Monopole} {y : c'.datum.Monopole} (hzx : TendsToField (P.frame s) atBot z x.1)
    (hzy : TendsToField (P.frame s') atTop z y.1) :
    (P.line L).theory.IsField ((P.datum 0).pathEquiv (0, z)) ∧ (P.datum 0).pathEquiv (0, z) ∈
      W.near (monopoles (N := hr.counted d) (N' := hr'.counted d') x y) := by
  set w := (P.datum 0).pathEquiv (0, z)
  have hC := (P.line L).theory.isCondition_of_contDiff (f := fun _ : Unit => ()) contDiff_const
  have h1 := (Q.isGaugeInvariant_problem hC).equation_eq_zero hv hvz
  have hw : (P.line L).pairs.IsSmooth w := hvz.isSmooth hv.isField.1
  obtain ⟨r, -, h2⟩ := hQ.hasEnds.isAdapted.exists_equation_eq W.isEndSystem
  have h3 (k) (t : ℝ) (q) (ht : r < (SpincBundle.Ends.toEnd W k).sign * t) :
      (P.line L).equation w ((SpincBundle.Ends.toEnd W k).map (t, q)) +
        (SpincBundle.Ends.toEnd W k).term 1 w ((SpincBundle.Ends.toEnd W k).map (t, q)) = 0 := by
    have h3 := h2 k () w _ q hw ht
    rw [← mul_assoc, (SpincBundle.Ends.toEnd W k).sign_mul_self, one_mul] at h3
    exact h3.symm.trans (congrFun h1 _)
  have h4 (t a : ℝ) {f : ℝ × Y → ℝ × Y} (hf : ∀ p, f p = (p.1 + a, p.2)) :
      (P.datum t).pathEquiv.symm (fun p => w (f p)) = (0, fun τ => z (τ + a)) := by
    refine (P.datum t).pathEquiv.symm_apply_eq.2 ((funext fun p => congrArg w (hf p)).trans ?_)
    exact (congrFun (congrArg DFunLike.coe (P.pathEquiv_datum (Q := P) rfl t 0))
      (0, fun τ => z (τ + a))).symm
  have h5 : SpincBundle.IsAsymptotic (SpincBundle.Ends.toEnd W) w
      fun k => (monopoles (N := hr.counted d) (N' := hr'.counted d') x y k).1 := by
    subst hW
    refine ⟨hw, ?_⟩
    rintro (k | k)
    · exact exists_isAsymptotic_of_tendsToField _ hw (h3 (.inl k)) hz
        (h4 s (-(L.bound + 20)) fun p => Prod.ext
          (show p.1 + -1 * 20 + -1 * L.bound = p.1 + -(L.bound + 20) by ring) rfl)
        (hr.isNondegenerate x.2.toIsMonopole) (tendsto_atBot_add_const_right _ _
          (tendsto_id.const_mul_atTop_of_neg (neg_one_lt_zero (R := ℝ)))) hzx
    · exact exists_isAsymptotic_of_tendsToField _ hw (h3 (.inr k)) hz
        (h4 s' (L.bound + 20) fun p => Prod.ext
          (show p.1 + 1 * 20 + 1 * L.bound = p.1 + (L.bound + 20) by ring) rfl)
        (hr'.isNondegenerate y.2.toIsMonopole)
        (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop one_pos)) hzy
  exact ⟨⟨hw, SpincBundle.exists_norm_le_of_isAsymptotic W.isEndSystem hw
    (Sum.rec (fun _ => x.2.smooth) fun _ => y.2.smooth) h5.2⟩, h5.mem_near⟩

/-- One gauge transformation brings a monopole of dimension zero on a short step near `x`, if its
limits are near `x`. -/
theorem exists_forall_eventually_turn_mem_near [MeasurableSpace Y] [BorelSpace Y] (t : ℝ)
    {x : MonopoleFloer.Field Y} (hx : (P.datum t).IsNondegenerate x) (hx0 : x.2 ≠ 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ {s s'}, |s - t| ≤ δ → |s' - t| ≤ δ → ∀ {q q'},
      (P.datum s).TendsToForm q (P.form s) → (P.datum s').TendsToForm q' (P.form s') →
      ∀ᶠ n in atTop, ∃ ρ > 0, ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change},
        c.perturbation = q n → c'.perturbation = q' n →
        ∀ {hr : c.datum.IsRegular} {d} {hr' : c'.datum.IsRegular} {d'},
        let W : (P.line (.step s s')).Continuation (hr.counted d) (hr'.counted d') :=
          ((P.toLine (.step s s')).change c c').ends
        ∀ {Q : (P.line (.step s s')).Family Unit}, Q.IsCylindrical W → Q.metric () = 1 →
        ∀ {b}, IsSmallForm (P.frame t) ρ ![-1, 0] b → (∀ v, (P.line (.step s s')).theory.IsField v →
            Q.term () v = ((P.comp (TimeLine.step s s').contDiff).datum 0).pathEquiv
              (0, fun r => P.stepPerturbation s s' (q n) (q' n) b r
                ((P.comp (TimeLine.step s s').contDiff).slice v r))) →
        ∀ {A : c.datum.Monopole} {A' : c'.datum.Monopole},
          fieldNorm (P.frame t) 7 (P.transfer s t A.1 - x) ≤ δ →
          fieldNorm (P.frame t) 7 (P.transfer s' t A'.1 - x) ≤ δ →
          ∀ {v}, v ∈ withLimits (SpincBundle.Ends.toEnd W) (limits A.toClass A'.toClass) →
            (Q.problem fun _ _ => ()).IsSolution ((), v) →
            (Q.problem fun _ _ => ()).HasDimension ((), v) 0 →
            ∃ g : boundedGaugeGroup (P.lineFrame (.step s s')),
              turn g v ∈ W.near (monopoles A A') ∧
              (∀ p, ‖turn g v p - (P.datum 0).pathEquiv (0, fun _ => x) p‖ ≤ ε) ∧
              ∃ z, IsSmoothFamily z ∧ (P.line (.step s s')).theory.IsGaugeEquivalent (turn g v)
                  ((P.datum 0).pathEquiv (0, z)) ∧
                ∀ τ, ∃ h ∈ gaugeGroup Y, fieldNorm (P.frame t) 7
                  (gaugeField (P.isLocalFrameOn t) (P.datum t).field h
                    (P.transfer ((TimeLine.step s s').toFun τ) t (z τ)) - x) ≤ ε := by
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨δ₁, hδ₁, h₁⟩ := P.exists_turn_mem_near t hx.1.smooth hx0 hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := P.exists_forall_eventually_windows t hx 7 (lt_min hδ₁ hε)
  obtain ⟨δ₃, hδ₃, h₃⟩ := P.exists_hasDegree_and_hasDegree t hx
  refine ⟨min (δ₁ / 4) (min δ₂ δ₃), by positivity, fun {s s'} hs hs' {q q'} hq hq' => ?_⟩
  simp only [le_min_iff] at hs hs'
  filter_upwards [h₂ hs.2.1 hs'.2.1 hq hq', h₃ hs.2.2 hs'.2.2 hq hq'] with n ⟨ρ, hρ, h₂⟩ h₃
  refine ⟨ρ, hρ, ?_⟩
  intro c c' hc hc' hr d hr' d' W Q hQ hQ1 b hb hQb A A' hA hA' v hv hvs hvd
  simp only [le_min_iff] at hA hA'
  obtain ⟨k, hk, hk'⟩ := h₃ c c' hc hc' (hr.isNondegenerate A.2.toIsMonopole)
    (hr'.isNondegenerate A'.2.toIsMonopole) hA.2.2 hA'.2.2
  obtain ⟨z, a, a', hz, hza, hza', ha, ha', hvz, hw⟩ := h₂ hc hc'
    (SpincBundle.Ends.isShift_late _ _) hQ1 hQ hb hQb A.isRepresentedBy A'.isRepresentedBy hk hk'
    ((fieldNorm_mono (by norm_num) _).trans hA.2.1)
    ((fieldNorm_mono (by norm_num) _).trans hA'.2.1) hv hvs hvd
  let B : c.datum.Monopole := ⟨a, ha.isGenerator⟩
  let B' : c'.datum.Monopole := ⟨a', ha'.isGenerator⟩
  obtain ⟨hwf, hwn⟩ := mem_near_of_tendsToField (W := W) rfl hQ hvs hz hvz (x := B) (y := B')
    hza hza'
  obtain ⟨g, hg, hgx⟩ := h₁ (L := .step s s')
    (TimeLine.isSlow_step (t := t) hs.1 hs'.1).norm_sub_le
    (A := monopoles (N := hr.counted d) (N' := hr'.counted d') B B')
    (B := monopoles (N := hr.counted d) (N' := hr'.counted d') A A')
    (Sum.rec (fun _ => B.isRepresentedBy.eq ha) fun _ => B'.isRepresentedBy.eq ha')
    ((fieldNorm_mono (by norm_num) _).trans (hA.1.trans (by linarith)))
    ((fieldNorm_mono (by norm_num) _).trans (hA'.1.trans (by linarith))) hz hza hza' rfl hwf hwn
    fun τ => (hw τ).imp fun _ h => ⟨h.1, fun r hr => (fieldNorm_mono (by norm_num) _).trans
      ((h.2 r hr).trans (min_le_left _ _))⟩
  obtain ⟨h, hh⟩ := exists_turn_eq hvs.isField (isField_turn g hwf)
    ((equivalence_isGaugeEquivalent _).trans hvz
      ⟨_, g.2.1, fun p => (g.1 p).norm_coe, rfl⟩)
  have he := equivalence_isGaugeEquivalent (P.lineFrame (.step s s'))
  exact ⟨h, hh ▸ hg, hh ▸ hgx, z, hz, he.trans (he.symm ⟨_, h.2.1, fun p => (h.1 p).norm_coe, rfl⟩)
    hvz, fun τ => (hw τ).imp fun _ h => ⟨h.1, (h.2 τ ⟨by linarith, by linarith⟩).trans
      (min_le_right _ _)⟩⟩

end FurtherProofs.MonopoleKnot.DataPath
