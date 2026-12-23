/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RibbonSurgery.Window
import Canon.Lemmas.Skein.RibbonSurgery.RectEnds
import Canon.Lemmas.Skein.TangleComponents
import Canon.Lemmas.Skein.RibbonSurgery.PortPairing
import Canon.Lemmas.Skein.Wall.RealisationUnique

/-!
# Sides at a crossing of two arcs

Let the bands of a tangle be cut at a crossing of standing ribbons, and let all four strips of
the cut end at ends of arcs: the two ribbons lie on two different arcs.  If the `A`-smoothing of
the crossing is swept out by a tangle, then the two ribbons have the same transverse sign
(`Skein.RibbonSurgery.IsRibbonCut.e_eq_of_forall_eq_none`).

Otherwise the strip of the port `2` run through backwards, the turning ribbon from the port `2`
to the port `1` and the strip of the port `1`, turned over, follow each other with the same
transversals, and together they are an embedded rectangle, one of whose ends is run through
upwards and the other one downwards.  This rectangle is a connected component of the smoothed
picture with boundary points, hence one of the rectangles of the tangle which sweeps out the
picture, and both ends of such a rectangle are run through upwards: this contradicts
`Skein.RibbonSurgery.not_strictAntiOn_of_image_eq`.

## Main definitions and statements

* `Skein.RibbonSurgery.stripConcat`: two strips run through one after the other.
* `Skein.RibbonSurgery.IsRibbonCut.e_eq_of_forall_eq_none`: the transverse signs agree.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace RibbonSurgery

open KRel

/-! ### Two strips run through one after the other -/

section Concat

variable {Y : Type*}

/-- Two strips `F`, `G`, defined on the rectangle `[0, 1] × [-1, 1]`, run through one after the
other, each at double speed, with the same transversal variable. -/
def stripConcat (F G : ℝ × ℝ → Y) (q : ℝ × ℝ) : Y :=
  if q.1 ≤ 1 / 2 then F (2 * q.1, q.2) else G (2 * q.1 - 1, q.2)

/-- The concatenation starts with the first end of the first strip. -/
theorem stripConcat_zero (F G : ℝ × ℝ → Y) (t : ℝ) : stripConcat F G (0, t) = F (0, t) := by
  simp [stripConcat]

/-- The concatenation ends with the second end of the second strip. -/
theorem stripConcat_one (F G : ℝ × ℝ → Y) (t : ℝ) : stripConcat F G (1, t) = G (1, t) := by
  have h : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
  simp only [stripConcat, h, if_false]
  norm_num

/-- A point of the concatenation is a point of the first strip or a point of the second one,
with the same transversal variable. -/
theorem stripConcat_cases (F G : ℝ × ℝ → Y) {q : ℝ × ℝ} (hq : q ∈ bandRect) :
    ((2 * q.1, q.2) ∈ bandRect ∧ stripConcat F G q = F (2 * q.1, q.2)) ∨
      (1 / 2 < q.1 ∧ (2 * q.1 - 1, q.2) ∈ bandRect ∧
        stripConcat F G q = G (2 * q.1 - 1, q.2)) := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := hq
  by_cases h : q.1 ≤ 1 / 2
  · exact Or.inl ⟨⟨⟨by positivity, by linarith⟩, h2⟩, if_pos h⟩
  · exact Or.inr ⟨not_le.1 h, ⟨⟨by linarith [not_le.1 h], by linarith⟩, h2⟩, if_neg h⟩

/-- The concatenation of two strips whose ends fit together is continuous. -/
theorem continuousOn_stripConcat [TopologicalSpace Y] {F G : ℝ × ℝ → Y}
    (hF : ContinuousOn F bandRect) (hG : ContinuousOn G bandRect)
    (hFG : ∀ t ∈ Icc (-1 : ℝ) 1, F (1, t) = G (0, t)) :
    ContinuousOn (stripConcat F G) bandRect := by
  have hsplit : (bandRect : Set (ℝ × ℝ)) =
      Icc (0 : ℝ) (1 / 2) ×ˢ Icc (-1 : ℝ) 1 ∪ Icc (1 / 2 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    rw [← union_prod, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rfl
  rw [hsplit]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc)
    (isClosed_Icc.prod isClosed_Icc)
  · have h1 : ContinuousOn (fun q : ℝ × ℝ => F (2 * q.1, q.2))
        (Icc (0 : ℝ) (1 / 2) ×ˢ Icc (-1 : ℝ) 1) :=
      hF.comp (by fun_prop) fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
    exact h1.congr fun q hq => if_pos hq.1.2
  · have h1 : ContinuousOn (fun q : ℝ × ℝ => G (2 * q.1 - 1, q.2))
        (Icc (1 / 2 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      hG.comp (by fun_prop) fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
    refine h1.congr fun q hq => ?_
    rcases hq.1.1.eq_or_lt with h | h
    · have e1 : (2 : ℝ) * q.1 = 1 := by linarith
      simp only [stripConcat, if_pos h.symm.le, e1, sub_self]
      exact hFG q.2 hq.2
    · exact if_neg (not_le.2 h)

/-- The concatenation of two injective strips which meet only along their common end is
injective. -/
theorem injOn_stripConcat {F G : ℝ × ℝ → Y} (hF : InjOn F bandRect) (hG : InjOn G bandRect)
    (hFG : ∀ q ∈ bandRect, ∀ q' ∈ bandRect, F q = G q' → q.1 = 1 ∧ q'.1 = 0 ∧ q.2 = q'.2) :
    InjOn (stripConcat F G) bandRect := by
  intro q hq q' hq' heq
  rcases stripConcat_cases F G hq with ⟨hm, he⟩ | ⟨hlt, hm, he⟩ <;>
    rcases stripConcat_cases F G hq' with ⟨hm', he'⟩ | ⟨hlt', hm', he'⟩ <;>
    rw [he, he'] at heq
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hF hm hm' heq)
    exact Prod.ext (by linarith [show (2 : ℝ) * q.1 = 2 * q'.1 from e1]) e2
  · obtain ⟨-, e2, -⟩ := hFG _ hm _ hm' heq
    have e2' : (2 : ℝ) * q'.1 - 1 = 0 := e2
    linarith
  · obtain ⟨-, e2, -⟩ := hFG _ hm' _ hm heq.symm
    have e2' : (2 : ℝ) * q.1 - 1 = 0 := e2
    linarith
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hG hm hm' heq)
    exact Prod.ext (by linarith [show (2 : ℝ) * q.1 - 1 = 2 * q'.1 - 1 from e1]) e2

/-- The concatenation of two strips whose ends fit together sweeps out the union of the two
strips. -/
theorem image_stripConcat {F G : ℝ × ℝ → Y} (hFG : ∀ t ∈ Icc (-1 : ℝ) 1, F (1, t) = G (0, t)) :
    stripConcat F G '' bandRect = F '' bandRect ∪ G '' bandRect := by
  apply Subset.antisymm
  · rintro _ ⟨q, hq, rfl⟩
    rcases stripConcat_cases F G hq with ⟨hm, he⟩ | ⟨-, hm, he⟩
    · exact Or.inl ⟨_, hm, he.symm⟩
    · exact Or.inr ⟨_, hm, he.symm⟩
  · rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · refine ⟨(p.1 / 2, p.2), ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩, ?_⟩
      have h : p.1 / 2 ≤ 1 / 2 := by linarith [hp.1.2]
      simp only [stripConcat, if_pos h]
      congr 2
      ring
    · rcases hp.1.1.eq_or_lt with h0 | h0
      · refine ⟨(1 / 2, p.2), ⟨⟨by norm_num, by norm_num⟩, hp.2⟩, ?_⟩
        have e1 : p = (0, p.2) := Prod.ext h0.symm rfl
        simp only [stripConcat, le_refl, if_true]
        rw [e1, ← hFG p.2 hp.2]
        norm_num
      · refine ⟨((p.1 + 1) / 2, p.2), ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩, ?_⟩
        have h : ¬ (p.1 + 1) / 2 ≤ 1 / 2 := by
          rw [not_le]
          linarith
        simp only [stripConcat, if_neg h]
        congr 2
        ring

end Concat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {e : Fin 4 → ℝ} {k : Fin 4 → Fin n ⊕ Fin m}
  {τ ε lam L : Fin 4 → ℝ} {π : Fin 4 → Option (Fin 4)}

/-! ### The strips of a cut which end at ends of arcs -/

/-- The strip of the port `d` of a cut: the band `k d`, run through from the parameter `τ d` in
the direction `ε d`. -/
private def cutStrip (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (k : Fin 4 → Fin n ⊕ Fin m) (τ ε : Fin 4 → ℝ) (d : Fin 4) (q : ℝ × ℝ) : S × ℝ :=
  Sum.elim c a (k d) (τ d + ε d * q.1, q.2)

omit [TopologicalSpace S] in
/-- The points of the strip of a port. -/
private theorem cutStrip_apply (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (k : Fin 4 → Fin n ⊕ Fin m) (τ ε : Fin 4 → ℝ) (d : Fin 4) (ξ t : ℝ) :
    cutStrip c a k τ ε d (ξ, t) = Sum.elim c a (k d) (τ d + ε d * ξ, t) :=
  rfl

namespace IsRibbonCut

omit [TopologicalSpace S] in
/-- The transverse signs have square one. -/
private theorem e_mul_e (hcut : IsRibbonCut c a φ e k τ ε lam L π) (d : Fin 4) : e d * e d = 1 := by
  rcases (abs_eq zero_le_one).1 (hcut.abs_e d) with h | h <;> rw [h] <;> norm_num

omit [TopologicalSpace S] in
/-- Multiplication by a transverse sign keeps the transversal interval. -/
private theorem e_mul_mem (hcut : IsRibbonCut c a φ e k τ ε lam L π) (d : Fin 4) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : e d * t ∈ Icc (-1 : ℝ) 1 := by
  rcases (abs_eq zero_le_one).1 (hcut.abs_e d) with h | h <;> rw [h] <;>
    constructor <;> linarith [ht.1, ht.2]

omit [TopologicalSpace S] in
/-- The parameters of a strip are parameters of its band. -/
private theorem mem_coreDom_of_mem (hcut : IsRibbonCut c a φ e k τ ε lam L π) {d : Fin 4} {ξ : ℝ}
    (hξ : ξ ∈ Icc 0 (L d)) : τ d + ε d * ξ ∈ coreDom (n := n) (m := m) (k d) :=
  hcut.mem_coreDom d ξ (by linarith [hcut.lam_pos d, hξ.1]) hξ.2

/-- The strips of a cut are continuous. -/
private theorem continuousOn_cutStrip (hcut : IsRibbonCut c a φ e k τ ε lam L π)
    (hb : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) (d : Fin 4) :
    ContinuousOn (cutStrip c a k τ ε d) (Icc 0 (L d) ×ˢ Icc (-1) 1) :=
  (hb.contMDiffOn_window (k d) (τ d) (ε d) fun _ hx => hcut.mem_coreDom_of_mem hx).continuousOn

/-- Two points of the strips of a cut, one of them on a strip which ends at an end of an arc,
coincide only if they have the same parameters on one strip. -/
private theorem eq_of_cutStrip_eq (hcut : IsRibbonCut c a φ e k τ ε lam L π)
    (hb : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) {d d' : Fin 4} (hπ : π d = none) {ξ ξ' t t' : ℝ}
    (hξ : ξ ∈ Icc 0 (L d)) (hξ' : ξ' ∈ Icc 0 (L d')) (ht : t ∈ Icc (-1 : ℝ) 1)
    (ht' : t' ∈ Icc (-1 : ℝ) 1)
    (heq : cutStrip c a k τ ε d (ξ, t) = cutStrip c a k τ ε d' (ξ', t')) :
    d = d' ∧ ξ = ξ' ∧ t = t' := by
  obtain ⟨hsp, htt⟩ := (hb.elim_eq_iff (hcut.mem_coreDom_of_mem hξ)
    (hcut.mem_coreDom_of_mem hξ') ht ht').1 heq
  rcases hcut.sameParam d d' ξ ξ' hξ hξ' hsp with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact ⟨h1, h2, htt⟩
  · rw [hπ] at h1
    exact absurd h1 (by simp)

omit [TopologicalSpace S] in
/-- A strip which ends at an end of an arc is in the ball near its port only. -/
private theorem cutStrip_mem_ball_iff (hcut : IsRibbonCut c a φ e k τ ε lam L π) {d : Fin 4}
    (hπ : π d = none) {ξ t : ℝ} (hξ : ξ ∈ Icc 0 (L d)) (ht : t ∈ Icc (-1 : ℝ) 1) :
    cutStrip c a k τ ε d (ξ, t) ∈ φ '' standardBall ↔ ξ ≤ 3 * lam d / 4 := by
  rw [cutStrip_apply, hcut.mem_ball_iff_core (k d) _ (hcut.mem_coreDom_of_mem hξ) t ht,
    hcut.mem_ball_iff d ξ hξ]
  simp [hπ]

omit [TopologicalSpace S] in
/-- Near its port a strip is the standing ribbon along the half-axis. -/
private theorem cutStrip_eq_port (hcut : IsRibbonCut c a φ e k τ ε lam L π) {d : Fin 4} {ξ t : ℝ}
    (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 3 * lam d / 4) (ht : t ∈ Icc (-1 : ℝ) 1) :
    cutStrip c a k τ ε d (ξ, t) = φ (portRibbon d (9 / 4 + ξ / lam d, e d * t)) :=
  hcut.start d ξ t (by rwa [abs_of_nonneg hξ0]) (abs_le.2 ht)

omit [TopologicalSpace S] in
/-- The points in the ball of a strip which ends at an end of an arc are points of the standing
ribbon along the half-axis of its port, beyond the port. -/
private theorem exists_port_of_mem_ball (hcut : IsRibbonCut c a φ e k τ ε lam L π) {d : Fin 4}
    (hπ : π d = none) {ξ t : ℝ} (hξ : ξ ∈ Icc 0 (L d)) (ht : t ∈ Icc (-1 : ℝ) 1)
    (hmem : cutStrip c a k τ ε d (ξ, t) ∈ φ '' standardBall) :
    ∃ r ∈ Icc (9 / 4 : ℝ) 3, ∃ σ ∈ Icc (-1 : ℝ) 1,
      cutStrip c a k τ ε d (ξ, t) = φ (portRibbon d (r, σ)) := by
  have hlam := hcut.lam_pos d
  have hξ' := (hcut.cutStrip_mem_ball_iff hπ hξ ht).1 hmem
  have h0 : 0 ≤ ξ / lam d := div_nonneg hξ.1 hlam.le
  have h1 : ξ / lam d ≤ 3 / 4 := by
    rw [div_le_iff₀ hlam]
    linarith
  exact ⟨9 / 4 + ξ / lam d, ⟨by linarith, by linarith⟩, e d * t, hcut.e_mul_mem d ht,
    hcut.cutStrip_eq_port hξ.1 hξ' ht⟩

omit [TopologicalSpace S] in
/-- The standing ribbon along a half-axis, between the port and the ball's side, is swept out
by the strip of the port. -/
private theorem port_mem_image_cutStrip (hcut : IsRibbonCut c a φ e k τ ε lam L π) (d : Fin 4)
    {r σ : ℝ} (hr : r ∈ Icc (9 / 4 : ℝ) 3) (hσ : σ ∈ Icc (-1 : ℝ) 1) :
    φ (portRibbon d (r, σ)) ∈ cutStrip c a k τ ε d '' (Icc 0 (L d) ×ˢ Icc (-1) 1) := by
  have hlam := hcut.lam_pos d
  have h0 : 0 ≤ lam d * (r - 9 / 4) := mul_nonneg hlam.le (by linarith [hr.1])
  have h1 : lam d * (r - 9 / 4) ≤ 3 * lam d / 4 := by nlinarith [hr.2]
  refine ⟨(lam d * (r - 9 / 4), e d * σ),
    ⟨⟨h0, by linarith [hcut.lt_len d]⟩, hcut.e_mul_mem d hσ⟩, ?_⟩
  rw [hcut.cutStrip_eq_port h0 h1 (hcut.e_mul_mem d hσ), ← mul_assoc, hcut.e_mul_e, one_mul,
    mul_div_cancel_left₀ _ hlam.ne']
  congr 3
  ring

/-- A point of a strip which ends at an end of an arc is a boundary point exactly at the end of
the strip. -/
private theorem cutStrip_mem_boundary_iff (hcut : IsRibbonCut c a φ e k τ ε lam L π)
    (hb : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) {d : Fin 4} (hπ : π d = none) {ξ t : ℝ}
    (hξ : ξ ∈ Icc 0 (L d)) (ht : t ∈ Icc (-1 : ℝ) 1) :
    cutStrip c a k τ ε d (ξ, t) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ ξ = L d := by
  obtain ⟨j, hj, hend⟩ := hcut.terminal d hπ
  have hlam := hcut.lam_pos d
  have hlen := hcut.lt_len d
  have hlo : τ d + ε d * (-(3 * lam d / 4)) ∈ coreDom (n := n) (m := m) (k d) :=
    hcut.mem_coreDom d _ le_rfl (by linarith)
  have hhi : τ d + ε d * L d ∈ coreDom (n := n) (m := m) (k d) :=
    hcut.mem_coreDom d _ (by linarith) le_rfl
  rw [hj] at hlo hhi
  change _ ∈ Icc (0 : ℝ) 1 at hlo hhi
  rw [cutStrip_apply, hb.elim_mem_boundary_iff (hcut.mem_coreDom_of_mem hξ) ht]
  constructor
  · rintro ⟨-, -, h01⟩
    rcases (abs_eq zero_le_one).1 (hcut.abs_eps d) with hε | hε <;> rw [hε] at hlo hhi h01 <;>
      rcases h01 with h01 | h01 <;> linarith [hlo.1, hlo.2, hhi.1, hhi.2, hξ.1, hξ.2]
  · rintro rfl
    exact ⟨j, hj, hend⟩

omit [TopologicalSpace S] in
/-- A strip which does not come back ends on an end of an arc. -/
private theorem exists_cutStrip_end (hcut : IsRibbonCut c a φ e k τ ε lam L π) {d : Fin 4}
    (hπ : π d = none) : ∃ (j : Fin m) (η : ℝ), η ∈ ({0, 1} : Set ℝ) ∧
      ∀ t, cutStrip c a k τ ε d (L d, t) = a j (η, t) := by
  obtain ⟨j, hj, hend⟩ := hcut.terminal d hπ
  refine ⟨j, τ d + ε d * L d, hend, fun t => ?_⟩
  rw [cutStrip_apply, hj]
  rfl

/-! ### Strips, turning ribbons and spectators -/

omit [TopologicalSpace S] in
/-- If a point of a strip which ends at an end of an arc lies on a turning ribbon in the ball,
then the strip is the strip of one of the two ports of the turning ribbon, and the point lies on
the standing ribbon along the half-axis of this port, with the same transversal variable up to
the transverse sign. -/
private theorem eq_of_cutStrip_eq_turn (hcut : IsRibbonCut c a φ e k τ ε lam L π)
    (hφ : InjOn φ standardBall) {d : Fin 4} (hπ : π d = none) {d₁ d₂ : Fin 4}
    (h12 : d₂ = d₁ + 1 ∨ d₂ = d₁ + 3) {ξ t θ σ : ℝ} (hξ : ξ ∈ Icc 0 (L d))
    (ht : t ∈ Icc (-1 : ℝ) 1) (hθ : |θ| ≤ 3) (hσ : σ ∈ Icc (-1 : ℝ) 1)
    (heq : cutStrip c a k τ ε d (ξ, t) = φ (turnRibbon d₁ d₂ (θ, σ))) :
    σ = e d * t ∧
      ((d = d₁ ∧ θ = -(9 / 4 + ξ / lam d)) ∨ (d = d₂ ∧ θ = 9 / 4 + ξ / lam d)) := by
  have hlam := hcut.lam_pos d
  have hturn : turnRibbon d₁ d₂ (θ, σ) ∈ standardBall :=
    (turnRibbon_mem_standardBall_iff h12 hσ).2 hθ
  have hball : cutStrip c a k τ ε d (ξ, t) ∈ φ '' standardBall :=
    heq ▸ mem_image_of_mem φ hturn
  have hξ' := (hcut.cutStrip_mem_ball_iff hπ hξ ht).1 hball
  have h0 : 0 ≤ ξ / lam d := div_nonneg hξ.1 hlam.le
  have h1 : ξ / lam d ≤ 3 / 4 := by
    rw [div_le_iff₀ hlam]
    linarith
  have het := hcut.e_mul_mem d ht
  have hport : portRibbon d (9 / 4 + ξ / lam d, e d * t) ∈ standardBall :=
    (portRibbon_mem_standardBall_iff d (by linarith) het).2 (by linarith)
  rw [hcut.cutStrip_eq_port hξ.1 hξ' ht] at heq
  exact turnRibbon_eq_portRibbon h12 (by linarith) (hφ hport hturn heq).symm

omit [TopologicalSpace S] in
/-- A strip which ends at an end of an arc lies in every picture which agrees with the tangle
outside the ball and is the `A`-smoothing inside. -/
private theorem cutStrip_mem_of_smoothing (hcut : IsRibbonCut c a φ e k τ ε lam L π) {d : Fin 4}
    (hπ : π d = none) {B' : Set (S × ℝ)}
    (hin : B' ∩ φ '' standardBall =
      φ '' (turnRibbon 2 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        turnRibbon 3 0 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    (hout : bandSystemSet c a \ φ '' standardBall = B' \ φ '' standardBall) {ξ t : ℝ}
    (hξ : ξ ∈ Icc 0 (L d)) (ht : t ∈ Icc (-1 : ℝ) 1) : cutStrip c a k τ ε d (ξ, t) ∈ B' := by
  by_cases hball : cutStrip c a k τ ε d (ξ, t) ∈ φ '' standardBall
  · obtain ⟨r, hr, σ, hσ, he⟩ := hcut.exists_port_of_mem_ball hπ hξ ht hball
    have hr' : (3 / 2 : ℝ) ≤ r := by linarith [hr.1]
    have hr'' : -r ≤ -(3 / 2 : ℝ) := by linarith
    have hm : (r, σ) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨by linarith [hr.1], hr.2⟩, hσ⟩
    have hm' : (-r, σ) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨by linarith [hr.2], by linarith [hr.1]⟩, hσ⟩
    have key : portRibbon d (r, σ) ∈ turnRibbon 2 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        turnRibbon 3 0 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
      fin_cases d
      · exact Or.inr ⟨_, hm, turnRibbon_of_ge 3 0 hr' σ⟩
      · exact Or.inl ⟨_, hm, turnRibbon_of_ge 2 1 hr' σ⟩
      · exact Or.inl ⟨_, hm', (turnRibbon_of_le 2 1 hr'' σ).trans (by rw [neg_neg]; rfl)⟩
      · exact Or.inr ⟨_, hm', (turnRibbon_of_le 3 0 hr'' σ).trans (by rw [neg_neg]; rfl)⟩
    have hmem : cutStrip c a k τ ε d (ξ, t) ∈ B' ∩ φ '' standardBall := by
      rw [hin, he]
      exact mem_image_of_mem φ key
    exact hmem.1
  · have hmem : cutStrip c a k τ ε d (ξ, t) ∈ bandSystemSet c a \ φ '' standardBall :=
      ⟨mem_bandSystemSet_iff_elim.2 ⟨k d, _, hcut.mem_coreDom_of_mem hξ, t, ht, rfl⟩, hball⟩
    rw [hout] at hmem
    exact hmem.1

/-- Outside the ball a point of the tangle lies on a strip of the cut or on a band which
carries no strip. -/
private theorem exists_cutStrip_or_spectator (hcut : IsRibbonCut c a φ e k τ ε lam L π)
    (hb : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) {y : S × ℝ} (hy : y ∈ bandSystemSet c a)
    (hball : y ∉ φ '' standardBall) :
    (∃ d, y ∈ cutStrip c a k τ ε d '' (Icc 0 (L d) ×ˢ Icc (-1) 1)) ∨
      ∃ x, (∀ d, k d ≠ x) ∧
        y ∈ Sum.elim c a x '' (coreDom (n := n) (m := m) x ×ˢ Icc (-1) 1) := by
  obtain ⟨x, s, hs, t, ht, rfl⟩ := mem_bandSystemSet_iff_elim.1 hy
  by_cases hx : ∃ d, k d = x
  · left
    have hcore : core c a x s ∉ φ '' standardBall := fun h =>
      hball ((hcut.mem_ball_iff_core x s hs t ht).2 h)
    obtain ⟨d, ξ, hξ, hsp⟩ := hcut.cover x s hs hx hcore
    exact ⟨d, (ξ, t), ⟨hξ, ht⟩,
      ((hb.elim_eq_iff hs (hcut.mem_coreDom_of_mem hξ) ht ht).2 ⟨hsp, rfl⟩).symm⟩
  · right
    exact ⟨x, fun d hd => hx ⟨d, hd⟩, (s, t), ⟨hs, ht⟩, rfl⟩

/-- Two different strips of a cut, one of which ends at an end of an arc, are disjoint. -/
private theorem disjoint_image_cutStrip (hcut : IsRibbonCut c a φ e k τ ε lam L π)
    (hb : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) {d d' : Fin 4} (hπ : π d = none) (hdd' : d ≠ d') :
    Disjoint (cutStrip c a k τ ε d '' (Icc 0 (L d) ×ˢ Icc (-1) 1))
      (cutStrip c a k τ ε d' '' (Icc 0 (L d') ×ˢ Icc (-1) 1)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', he⟩
  exact hdd' (hcut.eq_of_cutStrip_eq hb hπ hq.1 hq'.1 hq.2 hq'.2 he.symm).1

omit [TopologicalSpace S] in
/-- A strip which ends at an end of an arc misses the turning ribbons between other ports. -/
private theorem disjoint_image_cutStrip_turn (hcut : IsRibbonCut c a φ e k τ ε lam L π)
    (hφ : InjOn φ standardBall) {d : Fin 4} (hπ : π d = none) {d₁ d₂ : Fin 4}
    (h12 : d₂ = d₁ + 1 ∨ d₂ = d₁ + 3) (h1 : d ≠ d₁) (h2 : d ≠ d₂) :
    Disjoint (cutStrip c a k τ ε d '' (Icc 0 (L d) ×ˢ Icc (-1) 1))
      (φ '' (turnRibbon d₁ d₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ ⟨_, ⟨p, hp, rfl⟩, he⟩
  rcases (hcut.eq_of_cutStrip_eq_turn hφ hπ h12 hq.1 hq.2 (abs_le.2 hp.1) hp.2 he.symm).2
    with ⟨h, -⟩ | ⟨h, -⟩
  · exact h1 h
  · exact h2 h

/-- A strip of a cut misses the bands which carry no strip. -/
private theorem disjoint_image_cutStrip_spectator (hcut : IsRibbonCut c a φ e k τ ε lam L π)
    (hb : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) (d : Fin 4) {x : Fin n ⊕ Fin m}
    (hx : ∀ d, k d ≠ x) :
    Disjoint (cutStrip c a k τ ε d '' (Icc 0 (L d) ×ˢ Icc (-1) 1))
      (Sum.elim c a x '' (coreDom (n := n) (m := m) x ×ˢ Icc (-1) 1)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', he⟩
  exact hx d ((hb.elim_eq_iff hq'.1 (hcut.mem_coreDom_of_mem hq.1) hq'.2 hq.2).1 he).1.1.symm

omit [TopologicalSpace S] in
/-- The bands which carry no strip miss the ball. -/
private theorem disjoint_ball_spectator (hcut : IsRibbonCut c a φ e k τ ε lam L π)
    {x : Fin n ⊕ Fin m} (hx : ∀ d, k d ≠ x) :
    Disjoint (φ '' standardBall)
      (Sum.elim c a x '' (coreDom (n := n) (m := m) x ×ˢ Icc (-1) 1)) := by
  rw [Set.disjoint_left]
  rintro _ hball ⟨q, hq, rfl⟩
  exact hcut.spectator x hx q.1 hq.1 ((hcut.mem_ball_iff_core x q.1 hq.1 q.2 hq.2).1 hball)

/-! ### The arc of the smoothing through the ports `2` and `1` -/

end IsRibbonCut

/-- The part through the ports `2` and `1` of the `A`-smoothing of a cut crossing: the strips
of these two ports and the turning ribbon between the two ports. -/
private def sideArc (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (k : Fin 4 → Fin n ⊕ Fin m) (τ ε L : Fin 4 → ℝ) :
    Set (S × ℝ) :=
  cutStrip c a k τ ε 2 '' (Icc 0 (L 2) ×ˢ Icc (-1) 1) ∪
    φ '' (turnRibbon 2 1 '' (Icc (-(9 / 4)) (9 / 4) ×ˢ Icc (-1) 1)) ∪
    cutStrip c a k τ ε 1 '' (Icc 0 (L 1) ×ˢ Icc (-1) 1)

namespace IsRibbonCut

/-- **The rectangle through the ports `2` and `1`.**  If the strips of the ports `2` and `1` end
at ends of arcs and the transverse signs at the two ports are opposite, then the strip of the
port `2` run through backwards, the turning ribbon from the port `2` to the port `1` and the
strip of the port `1`, turned over, are the three thirds of an embedded rectangle. -/
private theorem exists_rect_image_eq_sideArc (hcut : IsRibbonCut c a φ e k τ ε lam L π)
    (hb : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) (hφc : Continuous φ) (hφi : InjOn φ standardBall)
    (hπ2 : π 2 = none) (hπ1 : π 1 = none) (he : e 1 = -e 2) :
    ∃ f : ℝ × ℝ → S × ℝ, ContinuousOn f bandRect ∧ InjOn f bandRect ∧
      f '' bandRect = sideArc c a φ k τ ε L ∧
      (∀ t, f (0, t) = cutStrip c a k τ ε 2 (L 2, t)) ∧
      ∀ t, f (1, t) = cutStrip c a k τ ε 1 (L 1, -t) := by
  have hL2 : 0 < L 2 := by linarith [hcut.lam_pos 2, hcut.lt_len 2]
  have hL1 : 0 < L 1 := by linarith [hcut.lam_pos 1, hcut.lt_len 1]
  have hlam2 := hcut.lam_pos 2
  have hlam1 := hcut.lam_pos 1
  have he2 : e 2 ≠ 0 := by
    intro h
    have h1 := hcut.abs_e 2
    rw [h, abs_zero] at h1
    exact zero_ne_one h1
  have h21 : (1 : Fin 4) = 2 + 1 ∨ (1 : Fin 4) = 2 + 3 := Or.inr rfl
  -- the three pieces
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : ℝ × ℝ → S × ℝ,
      ∀ q, F₀ q = cutStrip c a k τ ε 2 (L 2 * (1 - q.1), q.2) := ⟨_, fun _ => rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F₁ : ℝ × ℝ → S × ℝ,
      ∀ q, F₁ q = φ (turnRibbon 2 1 (9 / 2 * q.1 - 9 / 4, e 2 * q.2)) := ⟨_, fun _ => rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F₂ : ℝ × ℝ → S × ℝ,
      ∀ q, F₂ q = cutStrip c a k τ ε 1 (L 1 * q.1, -q.2) := ⟨_, fun _ => rfl⟩
  have hm0 : ∀ q ∈ bandRect, (L 2 * (1 - q.1), q.2) ∈ Icc 0 (L 2) ×ˢ Icc (-1 : ℝ) 1 :=
    fun q hq => ⟨⟨mul_nonneg hL2.le (by linarith [hq.1.2]), by nlinarith [hq.1.1]⟩, hq.2⟩
  have hm1 : ∀ q ∈ bandRect, (9 / 2 * q.1 - 9 / 4, e 2 * q.2) ∈
      Icc (-(9 / 4) : ℝ) (9 / 4) ×ˢ Icc (-1 : ℝ) 1 :=
    fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hcut.e_mul_mem 2 hq.2⟩
  have hm2 : ∀ q ∈ bandRect, (L 1 * q.1, -q.2) ∈ Icc 0 (L 1) ×ˢ Icc (-1 : ℝ) 1 :=
    fun q hq => ⟨⟨mul_nonneg hL1.le hq.1.1, by nlinarith [hq.1.2]⟩,
      ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩⟩
  have hball1 : ∀ q ∈ bandRect,
      turnRibbon 2 1 (9 / 2 * q.1 - 9 / 4, e 2 * q.2) ∈ standardBall := fun q hq =>
    (turnRibbon_mem_standardBall_iff h21 (hm1 q hq).2).2
      (abs_le.2 ⟨by linarith [(hm1 q hq).1.1], by linarith [(hm1 q hq).1.2]⟩)
  -- continuity
  have c0 : ContinuousOn F₀ bandRect := by
    have h : ContinuousOn (fun q : ℝ × ℝ => cutStrip c a k τ ε 2 (L 2 * (1 - q.1), q.2))
        bandRect := (hcut.continuousOn_cutStrip hb 2).comp (by fun_prop) hm0
    exact h.congr fun q _ => hF₀ q
  have c1 : ContinuousOn F₁ bandRect := by
    have h : Continuous fun q : ℝ × ℝ => φ (turnRibbon 2 1 (9 / 2 * q.1 - 9 / 4, e 2 * q.2)) :=
      hφc.comp ((contDiff_turnRibbon 2 1).continuous.comp (by fun_prop))
    exact h.continuousOn.congr fun q _ => hF₁ q
  have c2 : ContinuousOn F₂ bandRect := by
    have h : ContinuousOn (fun q : ℝ × ℝ => cutStrip c a k τ ε 1 (L 1 * q.1, -q.2)) bandRect :=
      (hcut.continuousOn_cutStrip hb 1).comp (by fun_prop) hm2
    exact h.congr fun q _ => hF₂ q
  -- the ends of the pieces fit together
  have j01 : ∀ t ∈ Icc (-1 : ℝ) 1, F₀ (1, t) = F₁ (0, t) := by
    intro t ht
    have h1 : cutStrip c a k τ ε 2 (0, t) = φ (portRibbon 2 (9 / 4 + 0 / lam 2, e 2 * t)) :=
      hcut.cutStrip_eq_port le_rfl (by positivity) ht
    have h2 := turnRibbon_of_le 2 1 (θ := -(9 / 4)) (by norm_num) (e 2 * t)
    rw [hF₀, hF₁]
    simp only [sub_self, mul_zero, zero_sub]
    rw [h1, h2]
    norm_num
  have j12 : ∀ t ∈ Icc (-1 : ℝ) 1, F₁ (1, t) = F₂ (0, t) := by
    intro t ht
    have h1 : cutStrip c a k τ ε 1 (0, -t) = φ (portRibbon 1 (9 / 4 + 0 / lam 1, e 1 * -t)) :=
      hcut.cutStrip_eq_port le_rfl (by positivity) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h2 := turnRibbon_of_ge 2 1 (θ := 9 / 4) (by norm_num) (e 2 * t)
    have h3 : (9 / 2 : ℝ) * 1 - 9 / 4 = 9 / 4 := by norm_num
    rw [hF₁, hF₂]
    simp only [mul_zero]
    rw [h1, h3, h2, he]
    norm_num
  -- injectivity
  have i0 : InjOn F₀ bandRect := by
    intro q hq q' hq' h
    rw [hF₀, hF₀] at h
    obtain ⟨-, h1, h2⟩ := hcut.eq_of_cutStrip_eq hb hπ2 (hm0 q hq).1 (hm0 q' hq').1
      (hm0 q hq).2 (hm0 q' hq').2 h
    have h3 := mul_left_cancel₀ hL2.ne' h1
    exact Prod.ext (by linarith) h2
  have i1 : InjOn F₁ bandRect := by
    intro q hq q' hq' h
    rw [hF₁, hF₁] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1
      (turnRibbon_injective h21 (hφi (hball1 q hq) (hball1 q' hq') h))
    have h1' : (9 / 2 : ℝ) * q.1 - 9 / 4 = 9 / 2 * q'.1 - 9 / 4 := h1
    exact Prod.ext (by linarith) (mul_left_cancel₀ he2 h2)
  have i2 : InjOn F₂ bandRect := by
    intro q hq q' hq' h
    rw [hF₂, hF₂] at h
    obtain ⟨-, h1, h2⟩ := hcut.eq_of_cutStrip_eq hb hπ1 (hm2 q hq).1 (hm2 q' hq').1
      (hm2 q hq).2 (hm2 q' hq').2 h
    exact Prod.ext (mul_left_cancel₀ hL1.ne' h1) (neg_injective h2)
  have i01 : ∀ q ∈ bandRect, ∀ q' ∈ bandRect, F₀ q = F₁ q' →
      q.1 = 1 ∧ q'.1 = 0 ∧ q.2 = q'.2 := by
    intro q hq q' hq' h
    rw [hF₀, hF₁] at h
    obtain ⟨h1, h2⟩ := hcut.eq_of_cutStrip_eq_turn hφi hπ2 h21 (hm0 q hq).1 (hm0 q hq).2
      (abs_le.2 ⟨by linarith [(hm1 q' hq').1.1], by linarith [(hm1 q' hq').1.2]⟩)
      (hm1 q' hq').2 h
    rcases h2 with ⟨-, h3⟩ | ⟨h3, -⟩
    · have hdiv : 0 ≤ L 2 * (1 - q.1) / lam 2 := div_nonneg (hm0 q hq).1.1 hlam2.le
      have hz : L 2 * (1 - q.1) / lam 2 = 0 := by linarith [hq'.1.1]
      have hz' : L 2 * (1 - q.1) = 0 := by
        rcases div_eq_zero_iff.1 hz with h | h
        · exact h
        · exact absurd h hlam2.ne'
      have hz'' : 1 - q.1 = 0 := by
        rcases mul_eq_zero.1 hz' with h | h
        · exact absurd h hL2.ne'
        · exact h
      exact ⟨by linarith, by linarith [hq'.1.1], (mul_left_cancel₀ he2 h1).symm⟩
    · exact absurd h3 (by decide)
  have i12 : ∀ q ∈ bandRect, ∀ q' ∈ bandRect, F₁ q = F₂ q' →
      q.1 = 1 ∧ q'.1 = 0 ∧ q.2 = q'.2 := by
    intro q hq q' hq' h
    rw [hF₁, hF₂] at h
    obtain ⟨h1, h2⟩ := hcut.eq_of_cutStrip_eq_turn hφi hπ1 h21 (hm2 q' hq').1 (hm2 q' hq').2
      (abs_le.2 ⟨by linarith [(hm1 q hq).1.1], by linarith [(hm1 q hq).1.2]⟩)
      (hm1 q hq).2 h.symm
    have h1' : e 2 * q.2 = e 2 * q'.2 := by
      have h1'' : e 2 * q.2 = e 1 * -q'.2 := h1
      rw [h1'', he]
      ring
    rcases h2 with ⟨h3, -⟩ | ⟨-, h3⟩
    · exact absurd h3 (by decide)
    · have hdiv : 0 ≤ L 1 * q'.1 / lam 1 := div_nonneg (hm2 q' hq').1.1 hlam1.le
      have hz : L 1 * q'.1 / lam 1 = 0 := by linarith [hq.1.2]
      have hz' : L 1 * q'.1 = 0 := by
        rcases div_eq_zero_iff.1 hz with h | h
        · exact h
        · exact absurd h hlam1.ne'
      have hz'' : q'.1 = 0 := by
        rcases mul_eq_zero.1 hz' with h | h
        · exact absurd h hL1.ne'
        · exact h
      exact ⟨by linarith [hq.1.2], hz'', mul_left_cancel₀ he2 h1'⟩
  have i02 : ∀ q ∈ bandRect, ∀ q' ∈ bandRect, F₀ q ≠ F₂ q' := by
    intro q hq q' hq' h
    rw [hF₀, hF₂] at h
    exact absurd (hcut.eq_of_cutStrip_eq hb hπ2 (hm0 q hq).1 (hm2 q' hq').1 (hm0 q hq).2
      (hm2 q' hq').2 h).1 (by decide)
  -- the images of the pieces
  have im0 : F₀ '' bandRect = cutStrip c a k τ ε 2 '' (Icc 0 (L 2) ×ˢ Icc (-1) 1) := by
    apply Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, hm0 q hq, (hF₀ q).symm⟩
    · rintro _ ⟨p, hp, rfl⟩
      have h1 : 0 ≤ p.1 / L 2 := div_nonneg hp.1.1 hL2.le
      have h2 : p.1 / L 2 ≤ 1 := (div_le_one hL2).2 hp.1.2
      refine ⟨(1 - p.1 / L 2, p.2), ⟨⟨by linarith, by linarith⟩, hp.2⟩, ?_⟩
      rw [hF₀]
      congr 2
      field_simp
      ring
  have im1 : F₁ '' bandRect =
      φ '' (turnRibbon 2 1 '' (Icc (-(9 / 4)) (9 / 4) ×ˢ Icc (-1) 1)) := by
    apply Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, ⟨_, hm1 q hq, rfl⟩, (hF₁ q).symm⟩
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨((p.1 + 9 / 4) / (9 / 2), e 2 * p.2),
        ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hcut.e_mul_mem 2 hp.2⟩, ?_⟩
      rw [hF₁, ← mul_assoc, hcut.e_mul_e, one_mul]
      congr 3
      ring
  have im2 : F₂ '' bandRect = cutStrip c a k τ ε 1 '' (Icc 0 (L 1) ×ˢ Icc (-1) 1) := by
    apply Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, hm2 q hq, (hF₂ q).symm⟩
    · rintro _ ⟨p, hp, rfl⟩
      have h1 : 0 ≤ p.1 / L 1 := div_nonneg hp.1.1 hL1.le
      have h2 : p.1 / L 1 ≤ 1 := (div_le_one hL1).2 hp.1.2
      refine ⟨(p.1 / L 1, -p.2), ⟨⟨h1, h2⟩, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩, ?_⟩
      rw [hF₂, neg_neg, mul_div_cancel₀ _ hL1.ne']
  have j12' : ∀ t ∈ Icc (-1 : ℝ) 1, stripConcat F₀ F₁ (1, t) = F₂ (0, t) := fun t ht => by
    rw [stripConcat_one]
    exact j12 t ht
  refine ⟨stripConcat (stripConcat F₀ F₁) F₂, ?_, ?_, ?_, fun t => ?_, fun t => ?_⟩
  · exact continuousOn_stripConcat (continuousOn_stripConcat c0 c1 j01) c2 j12'
  · refine injOn_stripConcat (injOn_stripConcat i0 i1 i01) i2 fun q hq q' hq' h => ?_
    rcases stripConcat_cases F₀ F₁ hq with ⟨hm, hq0⟩ | ⟨-, hm, hq1⟩
    · rw [hq0] at h
      exact absurd h (i02 _ hm _ hq')
    · rw [hq1] at h
      obtain ⟨h1, h2, h3⟩ := i12 _ hm _ hq' h
      have h1' : (2 : ℝ) * q.1 - 1 = 1 := h1
      exact ⟨by linarith, h2, h3⟩
  · rw [image_stripConcat j12', image_stripConcat j01, im0, im1, im2, sideArc]
  · rw [stripConcat_zero, stripConcat_zero, hF₀]
    simp
  · rw [stripConcat_one, hF₂]
    simp

omit [TopologicalSpace S] in
/-- The arc through the ports `2` and `1` lies in every picture which agrees with the tangle
outside the ball and is the `A`-smoothing inside. -/
private theorem sideArc_subset (hcut : IsRibbonCut c a φ e k τ ε lam L π) (hπ : ∀ d, π d = none)
    {B' : Set (S × ℝ)}
    (hin : B' ∩ φ '' standardBall =
      φ '' (turnRibbon 2 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        turnRibbon 3 0 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    (hout : bandSystemSet c a \ φ '' standardBall = B' \ φ '' standardBall) :
    sideArc c a φ k τ ε L ⊆ B' := by
  rintro y ((⟨q, hq, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) | ⟨q, hq, rfl⟩)
  · exact hcut.cutStrip_mem_of_smoothing (hπ 2) hin hout hq.1 hq.2
  · have hmem : φ (turnRibbon 2 1 p) ∈ B' ∩ φ '' standardBall := by
      rw [hin]
      exact mem_image_of_mem φ
        (Or.inl ⟨p, ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩, rfl⟩)
    exact hmem.1
  · exact hcut.cutStrip_mem_of_smoothing (hπ 1) hin hout hq.1 hq.2

/-- The arc through the ports `2` and `1` is cut off from the rest of the smoothed picture: the
other two strips, the other turning ribbon and the bands which carry no strip form a closed set
which is disjoint from the arc and covers, together with the arc, every picture which agrees
with the tangle outside the ball and is the `A`-smoothing inside. -/
private theorem exists_isClosed_disjoint_sideArc [T2Space S]
    (hcut : IsRibbonCut c a φ e k τ ε lam L π) (hp : IsTangleParam I X c a)
    (hφc : Continuous φ) (hφi : InjOn φ standardBall)
    (hπ : ∀ d, π d = none) {B' : Set (S × ℝ)}
    (hin : B' ∩ φ '' standardBall =
      φ '' (turnRibbon 2 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        turnRibbon 3 0 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    (hout : bandSystemSet c a \ φ '' standardBall = B' \ φ '' standardBall) :
    ∃ T : Set (S × ℝ), IsClosed T ∧ B' ⊆ sideArc c a φ k τ ε L ∪ T ∧
      Disjoint (sideArc c a φ k τ ε L) T := by
  have hb := hp.1
  have h21 : (1 : Fin 4) = 2 + 1 ∨ (1 : Fin 4) = 2 + 3 := Or.inr rfl
  have h30 : (0 : Fin 4) = 3 + 1 ∨ (0 : Fin 4) = 3 + 3 := Or.inl rfl
  have hK : ∀ d, IsCompact (Icc 0 (L d) ×ˢ Icc (-1 : ℝ) 1) := fun d =>
    isCompact_Icc.prod isCompact_Icc
  have hmid : φ '' (turnRibbon 2 1 '' (Icc (-(9 / 4) : ℝ) (9 / 4) ×ˢ Icc (-1 : ℝ) 1)) ⊆
      φ '' (turnRibbon 2 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) :=
    image_mono (image_mono (prod_mono (Icc_subset_Icc (by norm_num) (by norm_num)) subset_rfl))
  have hturn : ∀ {d₁ d₂ : Fin 4}, (d₂ = d₁ + 1 ∨ d₂ = d₁ + 3) →
      φ '' (turnRibbon d₁ d₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ⊆ φ '' standardBall := by
    rintro d₁ d₂ h12 _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact mem_image_of_mem φ ((turnRibbon_mem_standardBall_iff h12 hp.2).2 (abs_le.2 hp.1))
  refine ⟨cutStrip c a k τ ε 0 '' (Icc 0 (L 0) ×ˢ Icc (-1) 1) ∪
    cutStrip c a k τ ε 3 '' (Icc 0 (L 3) ×ˢ Icc (-1) 1) ∪
    φ '' (turnRibbon 3 0 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ∪
    ⋃ x ∈ {x | ∀ d, k d ≠ x}, Sum.elim c a x '' (coreDom (n := n) (m := m) x ×ˢ Icc (-1) 1),
    ?_, ?_, ?_⟩
  · -- the rest is closed
    refine ((((hK 0).image_of_continuousOn (hcut.continuousOn_cutStrip hb 0)).isClosed.union
      ((hK 3).image_of_continuousOn (hcut.continuousOn_cutStrip hb 3)).isClosed).union
      ?_).union ?_
    · exact (((isCompact_Icc.prod isCompact_Icc).image
        (contDiff_turnRibbon 3 0).continuous).image hφc).isClosed
    · refine (Set.toFinite _).isClosed_biUnion fun x _ => ?_
      rcases x with i | j
      · exact (hb.1.isCompact_band i).isClosed
      · exact (hp.isCompact_arc j).isClosed
  · -- the arc and the rest cover the picture
    intro y hy
    by_cases hball : y ∈ φ '' standardBall
    · have hmem : y ∈ B' ∩ φ '' standardBall := ⟨hy, hball⟩
      rw [hin] at hmem
      obtain ⟨_, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, rfl⟩ := hmem
      · obtain ⟨θ, σ⟩ := p
        rcases lt_or_ge θ (-(9 / 4)) with h1 | h1
        · have hmem := hcut.port_mem_image_cutStrip 2 (r := -θ) (σ := σ)
            ⟨by linarith, by linarith [hp.1.1]⟩ hp.2
          rw [← turnRibbon_of_le 2 1 (by linarith) σ] at hmem
          exact Or.inl (Or.inl (Or.inl hmem))
        · rcases lt_or_ge (9 / 4) θ with h2 | h2
          · have hmem := hcut.port_mem_image_cutStrip 1 (r := θ) (σ := σ) ⟨h2.le, hp.1.2⟩ hp.2
            rw [← turnRibbon_of_ge 2 1 (by linarith) σ] at hmem
            exact Or.inl (Or.inr hmem)
          · exact Or.inl (Or.inl (Or.inr ⟨_, ⟨(θ, σ), ⟨⟨h1, h2⟩, hp.2⟩, rfl⟩, rfl⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨_, ⟨p, hp, rfl⟩, rfl⟩))
    · have hy' : y ∈ bandSystemSet c a \ φ '' standardBall := by
        rw [hout]
        exact ⟨hy, hball⟩
      rcases hcut.exists_cutStrip_or_spectator hb hy'.1 hball with ⟨d, hd⟩ | ⟨x, hx, hxy⟩
      · fin_cases d
        · exact Or.inr (Or.inl (Or.inl (Or.inl hd)))
        · exact Or.inl (Or.inr hd)
        · exact Or.inl (Or.inl (Or.inl hd))
        · exact Or.inr (Or.inl (Or.inl (Or.inr hd)))
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨x, hx, hxy⟩))
  · -- the arc and the rest are disjoint
    have hV : Disjoint (φ '' (turnRibbon 2 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
        (φ '' (turnRibbon 3 0 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))) := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨_, ⟨p', hp', rfl⟩, he⟩
      exact turnRibbon_ne 2 p p' (hφi
        ((turnRibbon_mem_standardBall_iff h30 hp'.2).2 (abs_le.2 hp'.1))
        ((turnRibbon_mem_standardBall_iff h21 hp.2).2 (abs_le.2 hp.1)) he).symm
    rw [Set.disjoint_left]
    rintro y hy (((hT | hT) | hT) | hT)
    · rcases hy with (hy | hy) | hy
      · exact Set.disjoint_left.1 (hcut.disjoint_image_cutStrip hb (hπ 2) (by decide)) hy hT
      · exact Set.disjoint_left.1 (hcut.disjoint_image_cutStrip_turn hφi (hπ 0) h21
          (by decide) (by decide)) hT (hmid hy)
      · exact Set.disjoint_left.1 (hcut.disjoint_image_cutStrip hb (hπ 1) (by decide)) hy hT
    · rcases hy with (hy | hy) | hy
      · exact Set.disjoint_left.1 (hcut.disjoint_image_cutStrip hb (hπ 2) (by decide)) hy hT
      · exact Set.disjoint_left.1 (hcut.disjoint_image_cutStrip_turn hφi (hπ 3) h21
          (by decide) (by decide)) hT (hmid hy)
      · exact Set.disjoint_left.1 (hcut.disjoint_image_cutStrip hb (hπ 1) (by decide)) hy hT
    · rcases hy with (hy | hy) | hy
      · exact Set.disjoint_left.1 (hcut.disjoint_image_cutStrip_turn hφi (hπ 2) h30
          (by decide) (by decide)) hy hT
      · exact Set.disjoint_left.1 hV (hmid hy) hT
      · exact Set.disjoint_left.1 (hcut.disjoint_image_cutStrip_turn hφi (hπ 1) h30
          (by decide) (by decide)) hy hT
    · obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 hT
      rcases hy with (hy | hy) | hy
      · exact Set.disjoint_left.1 (hcut.disjoint_image_cutStrip_spectator hb 2 hx) hy hxy
      · exact Set.disjoint_left.1 (hcut.disjoint_ball_spectator hx) (hturn h21 (hmid hy)) hxy
      · exact Set.disjoint_left.1 (hcut.disjoint_image_cutStrip_spectator hb 1 hx) hy hxy

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- **Sides, two arcs.**  Let all four strips of a cut of the tangle `c`, `a` end at ends of
arcs.  If the `A`-smoothing of the crossing is swept out by a tangle `c'`, `a'`, then the
transverse signs of the two ribbons agree: otherwise the arc of the smoothing through the ports
`2` and `1` is a rectangle one of whose ends is run through downwards
(`not_strictAntiOn_of_image_eq`). -/
theorem e_eq_of_forall_eq_none [T2Space S]
    (hp : IsTangleParam I X c a) (hφ : IsImmersedBall (I.prod 𝓘(ℝ, ℝ)) φ)
    (hcut : IsRibbonCut c a φ e k τ ε lam L π) (hπ : ∀ d, π d = none) {n' m' : ℕ}
    {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}
    (hp' : IsTangleParam I X c' a')
    (hin : bandSystemSet c' a' ∩ φ '' standardBall =
      φ '' (turnRibbon 2 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        turnRibbon 3 0 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    (hout : bandSystemSet c a \ φ '' standardBall = bandSystemSet c' a' \ φ '' standardBall) :
    e 2 = e 1 := by
  by_contra hne
  have hb := hp.1
  have hφc : Continuous φ := hφ.contMDiff.continuous
  have hφi : InjOn φ standardBall := hφ.injOn
  have he1 : e 1 = -e 2 := by
    rcases (abs_eq zero_le_one).1 (hcut.abs_e 1) with h1 | h1 <;>
      rcases (abs_eq zero_le_one).1 (hcut.abs_e 2) with h2 | h2
    · exact absurd (h2.trans h1.symm) hne
    · rw [h1, h2, neg_neg]
    · rw [h1, h2]
    · exact absurd (h2.trans h1.symm) hne
  obtain ⟨f, hfc, hfi, hfimg, hf0, hf1⟩ :=
    hcut.exists_rect_image_eq_sideArc hb hφc hφi (hπ 2) (hπ 1) he1
  have hsub : f '' bandRect ⊆ bandSystemSet c' a' := hfimg ▸ hcut.sideArc_subset hπ hin hout
  obtain ⟨T, hTc, hcov, hdisj⟩ := hcut.exists_isClosed_disjoint_sideArc hp hφc hφi hπ hin hout
  rw [← hfimg] at hcov hdisj
  have hbd : ∀ {d : Fin 4} {ξ t : ℝ}, ξ ∈ Icc 0 (L d) → t ∈ Icc (-1 : ℝ) 1 →
      (cutStrip c a k τ ε d (ξ, t) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ ξ = L d) :=
    fun hξ ht => hcut.cutStrip_mem_boundary_iff hb (hπ _) hξ ht
  have hL2 : L 2 ∈ Icc 0 (L 2) := ⟨by linarith [hcut.lam_pos 2, hcut.lt_len 2], le_rfl⟩
  have hL1 : L 1 ∈ Icc 0 (L 1) := ⟨by linarith [hcut.lam_pos 1, hcut.lt_len 1], le_rfl⟩
  have hneg : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → -t ∈ Icc (-1 : ℝ) 1 := fun ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm00 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, h00⟩
  -- the first end of the rectangle consists of boundary points: it lies on an arc `a' j'`
  have hy0 : f (0, 0) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
    rw [hf0]
    exact (hbd hL2 h00).2 rfl
  have hy0T : f (0, 0) ∈ f '' bandRect := mem_image_of_mem f hm00
  obtain ⟨x', s', hs', t', ht', hx'⟩ := mem_bandSystemSet_iff_elim.1 (hsub hy0T)
  obtain ⟨j', rfl, -⟩ := (hp'.1.elim_mem_boundary_iff hs' ht').1 (hx' ▸ hy0)
  have hy0A : f (0, 0) ∈ a' j' '' bandRect := ⟨(s', t'), ⟨hs', ht'⟩, hx'⟩
  -- the rectangle is this arc
  have hpre : IsPreconnected (f '' bandRect) :=
    (isPreconnected_Icc.prod isPreconnected_Icc).image f hfc
  have himg1 : f '' bandRect ⊆ a' j' '' bandRect := fun y hy =>
    hp'.mem_arc_of_joined hy0A (Joined.of_isPreconnected hpre hsub hy0T hy)
  have himg2 : a' j' '' bandRect ⊆ f '' bandRect := by
    by_contra hcon
    obtain ⟨y, hyA, hyT⟩ := not_subset.1 hcon
    have hA : IsPreconnected (a' j' '' bandRect) := hp'.isPreconnected_strip j' le_rfl le_rfl
    have hAsub : a' j' '' bandRect ⊆ f '' bandRect ∪ T := fun z hz =>
      hcov (strip_subset_bandSystemSet c' a' j' le_rfl le_rfl hz)
    have hfcl : IsClosed (f '' bandRect) :=
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hfc).isClosed
    obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.1 hA _ _ hfcl hTc hAsub
      ⟨_, hy0A, hy0T⟩ ⟨y, hyA, (hAsub hyA).resolve_left hyT⟩
    exact Set.disjoint_left.1 hdisj hz1 hz2
  have himg : f '' bandRect = a' j' '' bandRect := himg1.antisymm himg2
  -- the ends of the rectangle are the ends of the arc
  have hgb : ∀ p ∈ bandRect, (a' j' p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔
      p.1 = 0 ∨ p.1 = 1) := hp'.1.2.2.2.2.1 j'
  have h01 : ∀ {u : ℝ}, u ∈ ({0, 1} : Set ℝ) → u ∈ Icc (0 : ℝ) 1 := by
    rintro u (rfl | rfl)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hends : f '' (({0, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) =
      a' j' '' (({0, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) := by
    apply Subset.antisymm
    · rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
      obtain ⟨p, hp, hpq⟩ := himg1 (mem_image_of_mem f ⟨h01 hq1, hq2⟩)
      have hfb : f q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
        rcases hq1 with h | h
        · have hq : q = (0, q.2) := Prod.ext h rfl
          rw [hq, hf0]
          exact (hbd hL2 hq2).2 rfl
        · have hq : q = (1, q.2) := Prod.ext h rfl
          rw [hq, hf1]
          exact (hbd hL1 (hneg hq2)).2 rfl
      exact ⟨p, ⟨(hgb p hp).1 (hpq ▸ hfb), hp.2⟩, hpq⟩
    · rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
      have hpm : p ∈ bandRect := ⟨h01 hp1, hp2⟩
      have hgbd := (hgb p hpm).2 hp1
      have hmem : a' j' p ∈ sideArc c a φ k τ ε L := hfimg ▸ himg2 (mem_image_of_mem _ hpm)
      rcases hmem with (⟨q, hq, hqe⟩ | ⟨_, ⟨q, hq, rfl⟩, hqe⟩) | ⟨q, hq, hqe⟩
      · have hq1 : q.1 = L 2 := (hbd hq.1 hq.2).1 (hqe ▸ hgbd)
        refine ⟨(0, q.2), ⟨Or.inl rfl, hq.2⟩, ?_⟩
        rw [hf0, ← hqe, ← hq1]
      · exact absurd hgbd
          (hqe ▸ Set.disjoint_left.1 hφ.disjoint_boundary (mem_range_self _))
      · have hq1 : q.1 = L 1 := (hbd hq.1 hq.2).1 (hqe ▸ hgbd)
        refine ⟨(1, -q.2), ⟨Or.inr rfl, hneg hq.2⟩, ?_⟩
        rw [hf1, neg_neg, ← hqe, ← hq1]
  -- the ends of the arcs are run through upwards
  obtain ⟨j₂, η₂, hη₂, hend₂⟩ := hcut.exists_cutStrip_end (hπ 2)
  obtain ⟨j₁, η₁, hη₁, hend₁⟩ := hcut.exists_cutStrip_end (hπ 1)
  have hgi : InjOn (a' j') bandRect := fun p hp q hq h =>
    (hp'.1.2.2.2.1 j' j' p hp q hq h).2
  refine not_strictAntiOn_of_image_eq (H := Prod.snd) (η := false) hfc
    (hp'.1.2.1 j').continuousOn hfi hgi himg hends (hp'.2.2.1 j' 0 (Or.inl rfl))
    (hp'.2.2.1 j' 1 (Or.inr rfl)) ?_ ?_
  · simp only [Bool.false_eq_true, if_false]
    exact (hp.2.2.1 j₂ η₂ hη₂).congr fun t _ => by rw [hf0, hend₂]
  · simp only [Bool.false_eq_true, if_false]
    intro t ht t' ht' hlt
    change (f (1, t')).2 < (f (1, t)).2
    rw [hf1, hf1, hend₁, hend₁]
    exact hp.2.2.1 j₁ η₁ hη₁ (hneg ht') (hneg ht) (neg_lt_neg hlt)

end IsRibbonCut

end RibbonSurgery

end Skein
