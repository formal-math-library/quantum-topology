/-
Propagation of canonical neighbourhoods from blow-up sequences.
-/
import Canon.Lemmas.RicciFlow.Continuation.DerivBound
import Canon.Lemmas.Riemannian.Entropy.UpperBound
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.YoungPersist
import Canon.Lemmas.Riemannian.PositiveRicci.GlobalScalars
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Setting

/-!
# Propagation from blow-up sequences

If the points of every blow-up sequence end up with canonical neighbourhoods of a constant `C'`
that depends on `ε` and the non-collapsing alone, then along bubbling-off solutions with small
parameters canonical neighbourhoods before the last time give ones with constant `C'` at it:
otherwise points of nearly maximal curvature among those without them form a blow-up sequence.
The time that has passed is bounded below, since from `|Rm| ≤ 1` the curvature stays bounded for a
definite time.

* `Riemannian.Surgery.History.exists_le_finish_of_lt_scal`: high curvature needs a definite time.
* `Riemannian.Surgery.exists_hasCanonicalNeighbourhoods_of_sequences`: the reduction.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

universe u

/-- **High curvature needs time.** There are `c > 0` and `B < e⁴` such that a bubbling-off solution
with scalar curvature above `B` somewhere at its last time lasts at least the time `c`. -/
theorem History.exists_le_finish_of_lt_scal :
    ∃ c > (0 : ℝ), ∃ B < Real.exp 4, ∀ {P : SurgeryParams} {S : Stage.{u}} {H : History S},
      H.IsBubblingOff P → ∀ x, B < Global.scal (S.metric S.finish) x → c ≤ S.finish := by
  obtain ⟨c, hc, hdbl⟩ := exists_doubling_time.{u} 3
  refine ⟨(c * √(1 ^ 2 + 1))⁻¹, by positivity, 9 * (2 * √(1 ^ 2 + 1)), ?_, fun {P S H} => ?_⟩
  · have h2 : √(1 ^ 2 + 1) ≤ (2 : ℝ) := Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h5 : (27 / 10 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
    linarith [show (9 : ℝ) * (2 * 2) < (27 / 10) ^ 4 by norm_num]
  induction H with
  | start S =>
    rintro ⟨h0, -, hnorm⟩ x hx
    by_contra hlt
    push Not at hlt
    have hlt' : S.start < S.finish := S.start_lt_finish
    rw [h0] at hlt'
    have hne : (Ico (0 : ℝ) S.finish).Nontrivial :=
      ⟨0, ⟨le_rfl, hlt'⟩, S.finish / 2, ⟨by linarith, by linarith⟩, by linarith⟩
    have hflow : IsRicciFlowOn S.metric (Ico 0 S.finish) :=
      S.flow.mono (h0 ▸ Ico_subset_Icc_self) ordConnected_Ico hne
    have hsmall : c * S.finish * √(1 ^ 2 + 1) ≤ 1 := by
      rw [lt_inv_comm₀ hlt' (by positivity)] at hlt
      have := mul_le_mul_of_nonneg_left hlt.le hlt'.le
      rw [mul_inv_cancel₀ hlt'.ne'] at this
      linarith
    have hbd : ∀ t ∈ Ico 0 S.finish, Global.scal (S.metric t) x ≤ 9 * (2 * √(1 ^ 2 + 1)) :=
      fun t ht => by
        refine (le_abs_self _).trans ((Global.abs_scal_le (S.metric t) x).trans ?_)
        have := hdbl _ S.metric S.finish 1 hflow hnorm hsmall t ht x
        norm_num at this ⊢
        linarith
    have hcont : ContinuousWithinAt (fun t => Global.scal (S.metric t) x) (Icc S.start S.finish)
        S.finish :=
      (S.flow.continuousOn_scal (S.finish, x) ⟨right_mem_Icc.2 S.start_lt_finish.le,
        mem_univ _⟩).comp (f := fun t => (t, x))
        (continuousWithinAt_id.prodMk continuousWithinAt_const) fun t ht => ⟨ht, mem_univ _⟩
    have hnb : (𝓝[Ico 0 S.finish] S.finish).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1
        (by rw [closure_Ico hlt'.ne]; exact right_mem_Icc.2 hlt'.le)
    exact (le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_mono _ (h0 ▸ Ico_subset_Icc_self)))
      (eventually_nhdsWithin_of_forall hbd)).not_gt hx
  | surgery H B old ih =>
    rintro ⟨hA, hsurg, hB⟩ x hx
    obtain ⟨y, hy⟩ := hsurg.exists_scal_eq
    refine (ih hA y ?_).trans (hsurg.time_eq.ge.trans B.start_lt_finish.le)
    rw [hy]
    exact hx.trans_le (hB.scal_le _ (right_mem_Icc.2 B.start_lt_finish.le) x)

/-- A condition at the times before `b` holds at all times of a solution that ends before `b`. -/
theorem History.forallTimes_of_finish_lt {p : Stage.{u} → ℝ → Prop} {P : SurgeryParams} {b : ℝ} :
    ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P →
      H.ForallTimes (fun S t => t < b → p S t) → S.finish < b → H.ForallTimes p
  | _, .start S, _, h, hb => fun t ht => h t ht (ht.2.trans_lt hb)
  | _, .surgery _ B _, hH, h, hb =>
    ⟨forallTimes_of_finish_lt hH.1 h.1
      ((hH.2.1.time_eq.ge.trans B.start_lt_finish.le).trans_lt hb),
      fun t ht => h.2 t ht (ht.2.trans_lt hb)⟩

/-- Conditions before the last time and at it hold at all times. -/
theorem History.forallTimes_of_before_finish {p : Stage.{u} → ℝ → Prop} {P : SurgeryParams}
    {S : Stage.{u}} {H : History S} (hH : H.IsBubblingOff P)
    (h : H.ForallTimes fun S' t => t < S.finish → p S' t) (hfin : p S S.finish) :
    H.ForallTimes p := by
  cases H with
  | start S =>
    intro t ht
    rcases ht.2.lt_or_eq with hlt | rfl
    · exact h t ht hlt
    · exact hfin
  | surgery H _ old =>
    refine ⟨forallTimes_of_finish_lt hH.1 h.1 (hH.2.1.time_eq ▸ S.start_lt_finish), fun t ht => ?_⟩
    rcases ht.2.lt_or_eq with hlt | rfl
    · exact h.2 t ht hlt
    · exact hfin

/-- **Propagation from blow-up sequences.** Assume that for small `ε` and each `κ` there is `C'`
so that in every blow-up sequence with any constant `C > C'` the points eventually have canonical
neighbourhoods with constants `ε / 2`, `C'`. Then for small parameters canonical neighbourhoods
before a time of a bubbling-off solution that is not collapsed give such ones at it. -/
theorem exists_hasCanonicalNeighbourhoods_of_sequences
    (hcore : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∃ C' > (0 : ℝ), ∀ C > C',
      ∀ Q : BlowUpSequence.{u} ε C κ, ∀ᶠ k in atTop,
        IsCanonicalAt ((Q.S k).metric (Q.S k).finish) (ε / 2) C' (Q.x k)) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∀ T > (0 : ℝ),
      ∃ C' > (0 : ℝ), ∀ C > C', ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioc 0 r₀,
      ∃ δ₀ > (0 : ℝ), ∃ h₀ > (0 : ℝ),
      ∀ P : SurgeryParams, P.ε = ε → P.C = C → P.r = r → P.T ≤ T → 0 < P.δ → P.δ ≤ δ₀ →
        0 < P.h → P.h ≤ h₀ →
      ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → H.IsNoncollapsed κ 1 →
        H.CanonicalBefore P S.finish →
          HasCanonicalNeighbourhoods (S.metric S.finish) (ε / 2) C' (2 * r) := by
  obtain ⟨ε₀, hε₀, hcore⟩ := hcore
  refine ⟨ε₀, hε₀, fun ε hε κ hκ T _ => ?_⟩
  obtain ⟨C', hC', hcore⟩ := hcore ε hε κ hκ
  refine ⟨C', hC', fun C hC => ?_⟩
  obtain ⟨θ, hθ, Bd, hyoung⟩ := History.exists_capsPersist_young.{u}
  by_contra hfail
  push Not at hfail
  have key : ∀ k : ℕ, ∃ (P : SurgeryParams) (S : Stage.{u}) (H : History S) (x : S.space.carrier),
      H.IsBubblingOff P ∧ 0 < P.δ ∧ P.δ ≤ 1 / ((k : ℝ) + 1) ∧ 0 < P.h ∧
      H.CapsPersist P θ Bd ((k : ℝ) + 1) ∧ H.IsNoncollapsed κ 1 ∧
      ((k : ℝ) + 1) ^ 2 / 4 ≤ Global.scal (S.metric S.finish) x ∧
      (H.ForallTimes fun S' t => ∀ z, 4 * Global.scal (S.metric S.finish) x ≤
        Global.scal (S'.metric t) z → IsCanonicalAt (S'.metric t) ε C z) ∧
      ¬ IsCanonicalAt (S.metric S.finish) (ε / 2) C' x := by
    intro k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨r, hr, hfail⟩ := hfail _ hk
    obtain ⟨δY, hδY, hY, hhY, hpersist⟩ := hyoung ((k : ℝ) + 1) C (hC'.trans hC) r hr.1
    obtain ⟨P, hPε, hPC, hPr, -, hδ, hδle, hh, hhle, S, H, hH, hnc, hcn, hbad⟩ :=
      hfail _ (lt_min hk hδY) hY hhY
    have hcaps : H.CapsPersist P θ Bd ((k : ℝ) + 1) := hpersist hδ (hδle.trans (min_le_right _ _))
      hh hhle (hPC.trans_ge (hC'.trans hC).le) hPC.le hPr.ge hH hcn
    replace hδle := hδle.trans (min_le_left _ _)
    set g := S.metric S.finish
    set bad : Set S.space.carrier :=
      {z | ((2 * r) ^ 2)⁻¹ ≤ Global.scal g z ∧ ¬ IsCanonicalAt g (ε / 2) C' z}
    have hne : bad.Nonempty := by
      by_contra hempty
      exact hbad fun z hz => by_contra fun hz' => hempty ⟨z, hz, hz'⟩
    have hpos : ∀ z ∈ bad, 0 < Global.scal g z := fun z hz =>
      (inv_pos.2 (pow_pos (mul_pos two_pos hr.1) 2)).trans_le hz.1
    have hbdd : BddAbove (Global.scal g '' bad) := ⟨P.Θ, forall_mem_image.2 fun z _ =>
      hH.isValid.scal_le _ (right_mem_Icc.2 S.start_lt_finish.le) z⟩
    have hsup : 0 < sSup (Global.scal g '' bad) :=
      let ⟨z, hz⟩ := hne
      (hpos z hz).trans_le (le_csSup hbdd (mem_image_of_mem _ hz))
    obtain ⟨_, ⟨x, hx, rfl⟩, hxlt⟩ := exists_lt_of_lt_csSup (hne.image _) (half_lt_self hsup)
    set Q := Global.scal g x
    have hQ : 0 < Q := hpos x hx
    have hrQ : (r ^ 2)⁻¹ ≤ 4 * Q := by
      have := hx.1
      rw [mul_pow, mul_inv] at this
      linarith
    have hfin : HasCanonicalNeighbourhoods g ε C (√(4 * Q))⁻¹ := by
      refine HasCanonicalNeighbourhoods.mono (ε := ε / 2) (C := C') (r := (√(4 * Q))⁻¹) ?_
        (by linarith [hε.1]) hC.le (inv_pos.2 (Real.sqrt_pos.2 (by linarith))) le_rfl
      intro z hz
      rw [inv_pow, inv_inv, Real.sq_sqrt (by linarith)] at hz
      by_contra hz'
      have := le_csSup hbdd (mem_image_of_mem _ (show z ∈ bad from ⟨by linarith [hx.1], hz'⟩))
      linarith
    refine ⟨P, S, H, x, hH, hδ, hδle, hh, hcaps, hnc, ?_, ?_, hx.2⟩
    · refine le_trans ?_ hx.1
      rw [le_inv_comm₀ (by positivity) (by positivity [hr.1]), inv_div]
      calc (2 * r) ^ 2 ≤ (2 * (1 / ((k : ℝ) + 1))) ^ 2 :=
            pow_le_pow_left₀ (by linarith [hr.1]) (by linarith [hr.2]) 2
        _ = 4 / ((k : ℝ) + 1) ^ 2 := by field_simp; ring
    · refine History.forallTimes_of_before_finish hH (History.ForallTimes.imp
        (fun S' t hp hlt z hz => ?_) hcn) fun z hz => hfin z ?_
      · have h := hp hlt z (by rw [hPr]; exact hrQ.trans hz)
        rwa [hPε, hPC] at h
      · rwa [inv_pow, inv_inv, Real.sq_sqrt (by linarith)]
  choose P S H x hH hδ hδle hh hcaps hnc hQ hcan hbad using key
  obtain ⟨c, hc, B, -, hB⟩ := History.exists_le_finish_of_lt_scal.{u}
  have hk : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ 2 / 4) atTop atTop :=
    (((tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ 1
      tendsto_natCast_atTop_atTop))).atTop_div_const (by norm_num)
  have hscal : Tendsto (fun k => Global.scal ((S k).metric (S k).finish) (x k)) atTop atTop :=
    tendsto_atTop_mono hQ hk
  have hmul : Tendsto (fun k => Global.scal ((S k).metric (S k).finish) (x k) * (S k).finish)
      atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hscal.atTop_mul_const hc)
    filter_upwards [hscal.eventually_gt_atTop B, hscal.eventually_gt_atTop 0] with k hkB hk0
    exact mul_le_mul_of_nonneg_left (hB (hH k) (x k) hkB) hk0.le
  have hδ0 : Tendsto (fun k => (P k).δ) atTop (𝓝 0) :=
    squeeze_zero (fun k => (hδ k).le) hδle tendsto_one_div_add_atTop_nhds_zero_nat
  have hcaps' : ∀ L : ℝ, ∀ᶠ k : ℕ in atTop, (H k).CapsPersist (P k) θ Bd L := fun L => by
    filter_upwards [(tendsto_atTop_add_const_right _ (1 : ℝ)
      tendsto_natCast_atTop_atTop).eventually_ge_atTop L] with k hkL using (hcaps k).mono hkL
  obtain ⟨k, hk'⟩ := (hcore C hC (BlowUpSequence.ofForallTimes P S H x hH hδ hδ0 hh hscal hmul
    ⟨θ, hθ.1, Bd, hcaps'⟩ hcan one_pos hnc)).exists
  exact hbad k hk'

end Riemannian.Surgery

end
