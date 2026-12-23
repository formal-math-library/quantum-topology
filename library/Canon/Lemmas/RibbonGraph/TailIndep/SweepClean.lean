/-
Where the ribbons cut along a system of a sweep meet each other and the tube of an event.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.EventOfChart
import Canon.Lemmas.RibbonGraph.TailIndep.RuledSqueeze
import Canon.Lemmas.RibbonGraph.TailIndep.SweepCut

/-!
# The cut along a system of a sweep is clean off the core of an event

At the time `s` of a sweep of a clear system of tails `τ`, consider the chart of space
`RibbonGraphB.affineChart` whose core and rows are the core of the time and the shortened rows
of the sweep, and a tube `RibbonGraphB.Diagram.eventTube` around the axis of the chart that
reaches the heights at which the cores move. Suppose that the points of the static set of `τ`
in the image of the tube lie on one ribbon cut along `τ`, at parameters of a set `W` (the core
of the window of an event), and that the arcs of the splices miss the image of the tube and the
band of the tail.

* `RibbonGraphB.Diagram.TailSystem.Sweep.cut_clean`: off the parameters of `W`, the ribbons cut
  along the system of the time `s` are embedded and pairwise disjoint, and they meet the image
  of the tube only in the image of the cable: the points of the tube at the depth `0` whose
  distance from the axis is at most a sixteenth of the half-width of the tube.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

namespace Sweep

variable {τ : D.TailSystem} {c : Fin D.graph.coupons} (S : τ.Sweep c)

/-- Outside the heights at which the cores move, the shortened rows along the cores of a sweep
lie in the band of the tail. -/
theorem atHeight_mem_image_band {μ₀ : ℝ} (h0 : 0 < μ₀) (h1 : μ₀ ≤ 1) (s : ℝ) {z : ℝ}
    (hz : z ∈ Icc 0 S.z₁) (hn : z ∉ Ioo S.b S.z₀) {ξ : ℝ}
    (hξ : ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth) :
    ∃ q ∈ (τ c).band, q.2 = z - (τ c).depth ∧
      (τ c).chart q = atHeight (S.A (s, z) + ξ • S.rows μ₀ (s, z)) z := by
  have hμ0 := squeezeProfile_pos (a := S.a) (b := S.b) (c := S.z₀) (d := S.z₁) h0 h1 z
  have hμ1 := squeezeProfile_le_one (a := S.a) (b := S.b) (c := S.z₀) (d := S.z₁) h1 z
  have hlt := S.isRuled.lt_zero
  have hz₁ := S.z₁_lt
  refine ⟨((τ c).column + ξ * squeezeProfile S.a S.b S.z₀ S.z₁ μ₀ z, z - (τ c).depth),
    ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl, ?_⟩
  · simp only
    nlinarith [hξ.1, hξ.2]
  · simp only
    nlinarith [hξ.1, hξ.2]
  · simp only
    linarith [hz.1]
  · simp only
    linarith [hz.2]
  · rw [S.isRuled.chart_eq _ (by simp only; linarith [hz.2]), ruledChart, S.eq_of_notMem (s, z) hn,
      rows, smul_smul]
    simp only [sub_add_cancel, add_sub_cancel_left]

/-- A point of the moving cable of a sweep that lies in the image of the tube of the chart of
the time is the image of a point of the cable of the tube. -/
theorem abs_sub_le_of_atHeight_eq_affineChart {μ₀ s : ℝ} {n : ℝ × ℝ → ℝ × ℝ} {x₀ r ϱ h₁ : ℝ}
    (hr : 16 * (τ c).halfWidth ≤ r)
    (hdet : ∀ z ∈ Ioc (0 : ℝ) h₁, det₂ (S.rows μ₀ (s, z)) (n (s, z)) ≠ 0) {z ξ : ℝ}
    (hξ : ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ eventTube x₀ r ϱ h₁)
    (he : atHeight (S.A (s, z) + ξ • S.rows μ₀ (s, z)) z =
      affineChart S.A (S.rows μ₀) n x₀ (s, p)) :
    |p.1 - x₀| ≤ r / 16 ∧ p.2.1 = 0 := by
  have hz : z = p.2.2 := congrArg (fun P : ℝ × ℝ × ℝ => P.2.2) he
  subst hz
  have hd := hdet p.2.2 ⟨hp.2.2.1, hp.2.2.2⟩
  have e : atHeight (S.A (s, p.2.2) + ξ • S.rows μ₀ (s, p.2.2)) p.2.2 =
      affineChart S.A (S.rows μ₀) n x₀ (s, (x₀ + ξ, 0, p.2.2)) := by
    simp only [affineChart, add_sub_cancel_left, zero_smul, add_zero]
  have hpp : p = (x₀ + ξ, 0, p.2.2) := by
    have h1 := chartCoord_affineChart (K := S.A) (x₀ := x₀) (p := p) hd
    have h2 := chartCoord_affineChart (K := S.A) (x₀ := x₀) (p := (x₀ + ξ, 0, p.2.2)) hd
    rw [← h1, ← he, e, h2]
  rw [hpp]
  simp only [add_sub_cancel_left, and_true]
  exact (abs_le.2 hξ).trans (by linarith)

/-- **The cut along a system of a sweep is clean off the core of an event.** Let the system of
tails `τ` of a diagram without annular ribbons be clear and let the splicing width `δ` be fine
for it, with the splices above the height `z₁` of the sweep. At a time `s`, let every point of
the static set in the image of the tube of the chart of the time, which reaches the heights at
which the cores move, be a point of the ribbon `ρ` cut along `τ` at a parameter of the set `W`
that is not loose, and let the arcs of the splices miss the band of the tail and the image of
the tube. Then, off the parameters of `W` of the ribbon `ρ`, the ribbons cut along the system
of the time `s` meet only at equal parameters, and they meet the image of the tube only in the
image of its cable. -/
theorem cut_clean (hτ : τ.IsClear) (hann : ∀ r, D.graph.annular r = false) {μ₀ : ℝ}
    (h0 : 0 < μ₀) (h1 : μ₀ ≤ S.bound) (s : ℝ) {δ η : ℝ} (hf : τ.IsFine δ η)
    (hδz : ∀ ℓ : D.graph.Leg, ℓ.coupon = c → S.z₁ ≤ τ.legLevel ℓ (2 * δ))
    {n : ℝ × ℝ → ℝ × ℝ} {x₀ r ϱ h₁ : ℝ} (hr : 16 * (τ c).halfWidth ≤ r) (hϱ : 0 ≤ ϱ)
    (hh₁ : S.z₀ ≤ h₁)
    (hdet : ∀ z ∈ Ioc (0 : ℝ) h₁, det₂ (S.rows μ₀ (s, z)) (n (s, z)) ≠ 0)
    {ρ : Fin D.graph.ribbons} {W : Set ℝ}
    (hW : ∀ t ∈ W, t ∈ Icc (0 : ℝ) 1 ∧ ¬τ.IsLooseAt c S.a S.z₁ ρ (τ.cutParam ρ t))
    (hset : ∀ P ∈ τ.staticSet c S.z₁, ∀ p ∈ eventTube x₀ r ϱ h₁,
      P = affineChart S.A (S.rows μ₀) n x₀ (s, p) → ∃ t ∈ W, τ.cutStrand δ ρ t = P)
    (hsplice : ∀ ℓ : D.graph.Leg, ∀ t ∈ Icc 0 (2 * δ),
      τ.splice δ ℓ t ∉ (τ c).chart '' (τ c).band ∧ ∀ p ∈ eventTube x₀ r ϱ h₁,
        τ.splice δ ℓ t ≠ affineChart S.A (S.rows μ₀) n x₀ (s, p)) :
    (∀ r' r'' t t', t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 → ¬(r' = ρ ∧ t ∈ W) →
      ¬(r'' = ρ ∧ t' ∈ W) →
      (S.system μ₀ s).cutStrand δ r' t = (S.system μ₀ s).cutStrand δ r'' t' →
        r' = r'' ∧ t = t') ∧
    ∀ r' t', t' ∈ Icc (0 : ℝ) 1 → ¬(r' = ρ ∧ t' ∈ W) → ∀ p ∈ eventTube x₀ r ϱ h₁,
      (S.system μ₀ s).cutStrand δ r' t' = affineChart S.A (S.rows μ₀) n x₀ (s, p) →
        |p.1 - x₀| ≤ r / 16 ∧ p.2.1 = 0 := by
  have hsep := hτ.isSeparated
  have hδ := hf.pos
  have hw := (τ c).halfWidth_pos
  have hlt := S.isRuled.lt_zero
  have hz₁ := S.z₁_lt
  have ha := S.a_pos
  have hab := S.a_lt
  have hbz := S.b_lt
  have hzz := S.z₀_lt
  have hμ1 : μ₀ ≤ 1 := h1.trans S.bound_le
  -- the ribbons cut along `τ` are embedded and pairwise disjoint
  have hinj : ∀ {r' r'' : Fin D.graph.ribbons} {t t' : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      t' ∈ Icc (0 : ℝ) 1 → τ.cutStrand δ r' t = τ.cutStrand δ r'' t' → r' = r'' ∧ t = t' := by
    intro r' r'' t t' ht ht' he
    obtain ⟨rfl, h⟩ := cutPath_inj hsep hf (τ.cutParam_mem r' ht) (τ.cutParam_mem r'' ht') he
    refine ⟨rfl, ?_⟩
    rcases h with h | ⟨hr', -⟩
    · exact τ.cutParam_injective r' h
    · rw [hann r'] at hr'
      exact absurd hr' (by simp)
  -- the offsets of the columns of the legs
  have hξ : ∀ ℓ : D.graph.Leg, ℓ.coupon = c →
      τ.legColumn ℓ - (τ c).column ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth := by
    intro ℓ hℓ
    have := τ.legColumn_mem ℓ
    rw [hℓ] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  -- a point of the static set in the image of the tube is a point of the core of the window
  have hstatic : ∀ {r' : Fin D.graph.ribbons} {t' : ℝ}, t' ∈ Icc (0 : ℝ) 1 →
      ¬(r' = ρ ∧ t' ∈ W) → τ.cutStrand δ r' t' ∈ τ.staticSet c S.z₁ →
      ∀ p ∈ eventTube x₀ r ϱ h₁,
        τ.cutStrand δ r' t' ≠ affineChart S.A (S.rows μ₀) n x₀ (s, p) := by
    intro r' t' ht' hcore hmem p hp he
    obtain ⟨t, ht, e⟩ := hset _ hmem p hp he
    obtain ⟨rfl, rfl⟩ := hinj (hW t ht).1 ht' e
    exact hcore ⟨rfl, ht⟩
  -- the foot part of the cable of the coupon
  have hfoot : ∀ (ℓ : D.graph.Leg), ℓ.coupon = c → ∀ z ∈ Ico 0 S.a,
      (τ c).chart (τ.legColumn ℓ, z - (τ c).depth) =
        atHeight (S.A (s, z) + (τ.legColumn ℓ - (τ c).column) • S.rows μ₀ (s, z)) z := by
    intro ℓ _ z hz
    rw [S.isRuled.chart_eq _ (by simp only; linarith [hz.2]), ruledChart,
      S.eq_of_notMem (s, z) (fun h => by have := h.1; simp only at this; linarith [hz.2]),
      S.rows_of_le μ₀ (p := (s, z)) hz.2.le]
    simp only [sub_add_cancel]
  -- a loose parameter and a parameter that is not loose and not in the core do not meet
  have hmeet : ∀ {r' r'' : Fin D.graph.ribbons} {t t' : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      t' ∈ Icc (0 : ℝ) 1 → τ.IsLooseAt c S.a S.z₁ r' (τ.cutParam r' t) →
      ¬τ.IsLooseAt c S.a S.z₁ r'' (τ.cutParam r'' t') → ¬(r'' = ρ ∧ t' ∈ W) →
      (S.system μ₀ s).cutStrand δ r' t ≠ (S.system μ₀ s).cutStrand δ r'' t' := by
    intro r' r'' t t' ht ht' hl hn hcore he
    obtain ⟨ℓ, hℓ, z, hz, e1, e2⟩ :=
      S.exists_cutStrand_system_eq_of_isLooseAt h0 h1 s hδ hδz hl
    rw [S.cutStrand_system μ₀ s hδ hn, e1] at he
    -- at the top of the moving cable the point is the point of `τ`
    by_cases hztop : z = S.z₁
    · have e3 : τ.cutStrand δ r' t = τ.cutStrand δ r'' t' := by
        rw [e2, ← he, hztop, S.eq_of_notMem (s, S.z₁) (fun h => by
          have := h.2; simp only at this; linarith),
          S.rows_of_ge μ₀ (p := (s, S.z₁)) le_rfl]
      obtain ⟨rfl, rfl⟩ := hinj ht ht' e3
      exact hn hl
    have hzlt : z < S.z₁ := lt_of_le_of_ne hz.2 hztop
    rcases cutStrand_mem_staticSet_or τ hδ (by linarith) ht' hn with
      hst | ⟨ℓ', t₀, ht₀, hsp⟩ | ⟨ℓ', hℓ', z', hz', hft⟩
    · -- a point of the static set
      rcases le_or_gt z h₁ with hzh | hzh
      · refine hstatic ht' hcore hst (x₀ + (τ.legColumn ℓ - (τ c).column), 0, z)
          ⟨?_, ?_, ?_, hzh⟩ ?_
        · simp only [add_sub_cancel_left]
          exact (abs_le.2 (hξ ℓ hℓ)).trans (by linarith)
        · simpa using hϱ
        · simp only
          linarith [hz.1]
        · rw [← he]
          simp only [affineChart, add_sub_cancel_left, zero_smul, add_zero]
      · obtain ⟨q, hq, hq2, eq⟩ := S.atHeight_mem_image_band h0 hμ1 s
          ⟨by linarith [hz.1], hz.2⟩ (fun h => by linarith [h.2]) (hξ ℓ hℓ)
        rw [← he, ← eq] at hst
        exact hτ.chart_notMem_staticSet hq (by rw [hq2]; linarith) hst
    · -- a point of the arc of a splice
      rcases le_or_gt z h₁ with hzh | hzh
      · refine (hsplice ℓ' t₀ ht₀).2 (x₀ + (τ.legColumn ℓ - (τ c).column), 0, z)
          ⟨?_, ?_, ?_, hzh⟩ ?_
        · simp only [add_sub_cancel_left]
          exact (abs_le.2 (hξ ℓ hℓ)).trans (by linarith)
        · simpa using hϱ
        · simp only
          linarith [hz.1]
        · rw [← hsp, ← he]
          simp only [affineChart, add_sub_cancel_left, zero_smul, add_zero]
      · obtain ⟨q, hq, -, eq⟩ := S.atHeight_mem_image_band h0 hμ1 s
          ⟨by linarith [hz.1], hz.2⟩ (fun h => by linarith [h.2]) (hξ ℓ hℓ)
        exact (hsplice ℓ' t₀ ht₀).1 ⟨q, hq, by rw [eq, he, hsp]⟩
    · -- a point of the foot part of the cable: at another height
      rw [hft, hfoot ℓ' hℓ' z' hz'] at he
      have := congrArg (fun P : ℝ × ℝ × ℝ => P.2.2) he
      simp only [atHeight_snd_snd] at this
      linarith [hz.1, hz'.2]
  refine ⟨fun r' r'' t t' ht ht' hc hc' he => ?_, fun r' t' ht' hc p hp he => ?_⟩
  · rcases S.cutStrand_system_inj μ₀ s hsep hf hδz ht ht' he with ⟨rfl, h⟩ | ⟨hl, hn⟩ | ⟨hn, hl⟩
    · refine ⟨rfl, ?_⟩
      rcases h with h | ⟨hr', -⟩
      · exact h
      · rw [hann r'] at hr'
        exact absurd hr' (by simp)
    · exact absurd he (hmeet ht ht' hl hn hc')
    · exact absurd he.symm (hmeet ht' ht hl hn hc)
  · by_cases hl : τ.IsLooseAt c S.a S.z₁ r' (τ.cutParam r' t')
    · obtain ⟨ℓ, hℓ, z, -, e1, -⟩ :=
        S.exists_cutStrand_system_eq_of_isLooseAt h0 h1 s hδ hδz hl
      rw [e1] at he
      exact S.abs_sub_le_of_atHeight_eq_affineChart hr hdet (hξ ℓ hℓ) hp he
    · rw [S.cutStrand_system μ₀ s hδ hl] at he
      rcases cutStrand_mem_staticSet_or τ hδ (by linarith) ht' hl with
        hst | ⟨ℓ', t₀, ht₀, hsp⟩ | ⟨ℓ', hℓ', z', hz', hft⟩
      · exact absurd he (hstatic ht' hc hst p hp)
      · exact absurd (hsp.symm.trans he) ((hsplice ℓ' t₀ ht₀).2 p hp)
      · rw [hft, hfoot ℓ' hℓ' z' hz'] at he
        exact S.abs_sub_le_of_atHeight_eq_affineChart hr hdet (hξ ℓ' hℓ') hp he

end Sweep

end TailSystem

end Diagram

end RibbonGraphB

end
