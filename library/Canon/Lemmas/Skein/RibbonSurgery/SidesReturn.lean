/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RibbonSurgery.Window
import Canon.Lemmas.Skein.TanglePieceCount
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.RibbonSurgery.PortPairing
import Canon.Lemmas.Topology.TwistedNecklace

/-!
# The sides of two ribbons of a crossing which lie on one band

Let the bands of a tangle be cut at a crossing of standing ribbons
(`Skein.RibbonSurgery.IsRibbonCut`), and let the strip which leaves the crossing at the port `d`
come back to it at a neighbouring port `d'`.  In the smoothing of the crossing which joins the
ports `d'` and `d` inside the ball, this strip and the turning ribbon between the two ports
close up.  If the transverse signs of the cut at the two ports were different, the strip and the
turning ribbon would form a Möbius band.  This Möbius band is closed, connected and disjoint
from the rest of the picture, so it would be a whole band of every tangle sweeping out the
picture: an embedded annulus, since it has no boundary points.  But a Möbius band made of two
rectangles is not an annulus (`Necklace.not_twisted`).

## Main result

* `Skein.RibbonSurgery.IsRibbonCut.e_eq_of_returns`: the transverse signs at the two ports
  agree.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace RibbonSurgery

open KauffmanSphere (axis)
open KRel

/-! ### The four ports -/

/-- The arithmetic of two neighbouring ports `d`, `d'`: the two other ports are `d + 2` and
`d' + 2`. -/
private theorem port_cases : ∀ d d' : Fin 4, (d' = d + 1 ∨ d' = d + 3) →
    (d = d' + 1 ∨ d = d' + 3) ∧ (d + 2 = d' + 2 + 1 ∨ d + 2 = d' + 2 + 3) ∧
      d + 2 ≠ d ∧ d' + 2 ≠ d ∧ d + 2 ≠ d' ∧ d' + 2 ≠ d' ∧
      ∀ d₁ : Fin 4, d = d₁ ∨ d' = d₁ ∨ d₁ = d + 2 ∨ d₁ = d' + 2 := by
  decide

/-- The turning ribbon between two neighbouring ports misses the turning ribbon between the two
other ports. -/
private theorem turnRibbon_ne_opposite {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3)
    (p q : ℝ × ℝ) : turnRibbon d d' p ≠ turnRibbon (d + 2) (d' + 2) q := by
  rcases h with rfl | rfl
  · have h1 : d + 1 + 3 = d := by revert d; decide
    have h2 : d + 1 + 1 = d + 2 := by revert d; decide
    have h := turnRibbon_ne (d + 1) (-p.1, p.2) q
    rwa [h1, h2, turnRibbon_comm d (d + 1) (-p.1) p.2, neg_neg] at h
  · have h1 : d + 3 + 2 = d + 1 := by revert d; decide
    have h := turnRibbon_ne d p (-q.1, q.2)
    rwa [turnRibbon_comm (d + 2) (d + 1) (-q.1) q.2, neg_neg, ← h1] at h

/-! ### The strips of a cut -/

section Strips

variable {M : Type*} {n m : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}

/-- The same parameter of a system of bands gives the same points. -/
private theorem elim_eq_of_sameParam {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [ChartedSpace H' M] (hc : IsBandFamily J c) {x x' : Fin n ⊕ Fin m} {s s' : ℝ}
    (h : SameParam x x' s s') (t : ℝ) : Sum.elim c a x (s, t) = Sum.elim c a x' (s', t) := by
  obtain ⟨rfl, rfl | ⟨hl, z, rfl⟩⟩ := h
  · rfl
  · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hl
    exact (hc.apply_add_int i s t z).symm

end Strips

section Aux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {e : Fin 4 → ℝ} {k : Fin 4 → Fin n ⊕ Fin m} {τ ε lam L : Fin 4 → ℝ}
  {π : Fin 4 → Option (Fin 4)}

omit [TopologicalSpace S] in
/-- The points of a band of a tangle are its points at the parameters of the core and the
transversal parameters in `[-1, 1]`. -/
private theorem mem_tangleBand_iff {x : Fin n ⊕ Fin m} {y : S × ℝ} :
    y ∈ tangleBand c a x ↔ ∃ s ∈ coreDom (n := n) (m := m) x, ∃ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim c a x (s, t) = y := by
  rcases x with i | j
  · constructor
    · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨s, mem_univ s, t, ht, rfl⟩
    · rintro ⟨s, -, t, ht, rfl⟩
      exact ⟨(s, t), ⟨mem_univ s, ht⟩, rfl⟩
  · constructor
    · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      exact ⟨s, hs, t, ht, rfl⟩
    · rintro ⟨s, hs, t, ht, rfl⟩
      exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩

/-- A strip which comes back to the crossing at the port `d'` is the strip of `d'` run through
backwards. -/
private theorem IsRibbonCut.elim_returns (hcut : IsRibbonCut c a φ e k τ ε lam L π)
    (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c) {d d' : Fin 4} (hπ : π d = some d') (ξ t : ℝ) :
    Sum.elim c a (k d') (τ d' + ε d' * ξ, t) =
      Sum.elim c a (k d) (τ d + ε d * (L d - ξ), t) := by
  obtain ⟨-, -, hk, hε, -, -, hsame⟩ := hcut.returns d d' hπ
  rw [hk, hε]
  refine elim_eq_of_sameParam hc ⟨rfl, ?_⟩ t
  rcases hsame.2 with h | ⟨hl, z, hz⟩
  · exact Or.inl (by linear_combination h)
  · exact Or.inr ⟨hl, z, by linear_combination hz⟩

/-- The part in the ball of a strip of a cut lies on the standing ribbon along the half-axis of
its port, or on the one of its port of return. -/
private theorem IsRibbonCut.elim_eq_portRibbon_of_mem_ball
    (hcut : IsRibbonCut c a φ e k τ ε lam L π) (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c)
    (d : Fin 4) {ξ t : ℝ} (hξ : ξ ∈ Icc 0 (L d)) (ht : t ∈ Icc (-1 : ℝ) 1)
    (hB : Sum.elim c a (k d) (τ d + ε d * ξ, t) ∈ φ '' standardBall) :
    (ξ ≤ 3 * lam d / 4 ∧ Sum.elim c a (k d) (τ d + ε d * ξ, t) =
        φ (portRibbon d (9 / 4 + ξ / lam d, e d * t))) ∨
      ∃ d', π d = some d' ∧ L d - 3 * lam d' / 4 ≤ ξ ∧
        Sum.elim c a (k d) (τ d + ε d * ξ, t) =
          φ (portRibbon d' (9 / 4 + (L d - ξ) / lam d', e d' * t)) := by
  have hs : τ d + ε d * ξ ∈ coreDom (n := n) (m := m) (k d) :=
    hcut.mem_coreDom d ξ (by linarith [hξ.1, hcut.lam_pos d]) hξ.2
  have hcore := (hcut.mem_ball_iff_core (k d) _ hs t ht).1 hB
  rcases (hcut.mem_ball_iff d ξ hξ).1 hcore with h | ⟨d', hπ, h⟩
  · refine Or.inl ⟨h, hcut.start d ξ t ?_ (abs_le.2 ht)⟩
    rwa [abs_of_nonneg hξ.1]
  · refine Or.inr ⟨d', hπ, h, ?_⟩
    have h1 := hcut.elim_returns hc hπ (L d - ξ) t
    rw [sub_sub_cancel] at h1
    rw [← h1]
    refine hcut.start d' (L d - ξ) t ?_ (abs_le.2 ht)
    rw [abs_of_nonneg (by linarith [hξ.2])]
    linarith

omit [TopologicalSpace S] in
/-- The strips of a cut have positive length. -/
private theorem IsRibbonCut.len_pos (hcut : IsRibbonCut c a φ e k τ ε lam L π) (d : Fin 4) :
    0 < L d := by
  linarith [hcut.lt_len d, hcut.lam_pos d]

omit [TopologicalSpace S] in
/-- The parameters of a strip of a cut are parameters of its band. -/
private theorem IsRibbonCut.mem_coreDom_of_mem_Icc (hcut : IsRibbonCut c a φ e k τ ε lam L π)
    (d : Fin 4) {ξ : ℝ} (hξ : ξ ∈ Icc 0 (L d)) :
    τ d + ε d * ξ ∈ coreDom (n := n) (m := m) (k d) :=
  hcut.mem_coreDom d ξ (by linarith [hξ.1, hcut.lam_pos d]) hξ.2

omit [TopologicalSpace S] in
/-- A transverse sign of a cut maps the transversal parameters to themselves. -/
private theorem IsRibbonCut.mul_mem_Icc (hcut : IsRibbonCut c a φ e k τ ε lam L π) (d : Fin 4)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : e d * t ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_Icc, ← abs_le, abs_mul, hcut.abs_e, one_mul]
  exact abs_le.2 ht

omit [TopologicalSpace S] in
/-- A transverse sign of a cut is its own inverse. -/
private theorem IsRibbonCut.mul_mul_cancel (hcut : IsRibbonCut c a φ e k τ ε lam L π)
    (d : Fin 4) (σ : ℝ) : e d * (e d * σ) = σ := by
  rw [← mul_assoc, ← abs_mul_abs_self, hcut.abs_e, one_mul, one_mul]

/-! ### The strip and the turning ribbon -/

/-- The strip of a cut which leaves the crossing at the port `d`, run through in unit time. -/
private def stripRect (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (k : Fin 4 → Fin n ⊕ Fin m) (τ ε L : Fin 4 → ℝ) (d : Fin 4) (p : ℝ × ℝ) : S × ℝ :=
  Sum.elim c a (k d) (τ d + ε d * (L d * p.1), p.2)

/-- The part between the two ports of the turning ribbon from the port `d'` to the port `d`,
run through in unit time, with the transverse sign of the cut at the port `d'`. -/
private def turnRect (φ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (e : Fin 4 → ℝ) (d' d : Fin 4)
    (p : ℝ × ℝ) : S × ℝ :=
  φ (turnRibbon d' d (-(9 / 4) + 9 / 2 * p.1, e d' * p.2))

/-- The band made of a strip of a cut from the port `d` to the port `d'` and of the turning
ribbon from `d'` to `d`. -/
private def returnBand (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (e : Fin 4 → ℝ) (k : Fin 4 → Fin n ⊕ Fin m)
    (τ ε L : Fin 4 → ℝ) (d d' : Fin 4) : Set (S × ℝ) :=
  stripRect c a k τ ε L d '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
    turnRect φ e d' d '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)

/-- The lengthwise parameters of the unit rectangle are parameters of the strip. -/
private theorem mul_mem_Icc_of_mem {l u : ℝ} (hl : 0 < l) (hu : u ∈ Icc (0 : ℝ) 1) :
    l * u ∈ Icc 0 l :=
  ⟨mul_nonneg hl.le hu.1, mul_le_of_le_one_right hl.le hu.2⟩

/-- The lengthwise parameters of the turning rectangle lie between the two ports. -/
private theorem abs_turn_le {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |-(9 / 4) + 9 / 2 * u| ≤ 9 / 4 := by
  rw [abs_le]
  constructor <;> linarith [hu.1, hu.2]

omit [TopologicalSpace S] in
/-- The turning rectangle lies in the ball. -/
private theorem IsRibbonCut.turnRibbon_mem_standardBall
    (hcut : IsRibbonCut c a φ e k τ ε lam L π) {d d' : Fin 4} (hdd : d = d' + 1 ∨ d = d' + 3)
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    turnRibbon d' d (-(9 / 4) + 9 / 2 * p.1, e d' * p.2) ∈ standardBall :=
  (turnRibbon_mem_standardBall_iff hdd (hcut.mul_mem_Icc d' hp.2)).2
    ((abs_turn_le hp.1).trans (by norm_num))

omit [TopologicalSpace S] in
/-- The points of the strip of the port `d` lie on the rectangle of the strip. -/
private theorem IsRibbonCut.mem_image_stripRect (hcut : IsRibbonCut c a φ e k τ ε lam L π)
    (d : Fin 4) {ξ t : ℝ} (hξ : ξ ∈ Icc 0 (L d)) (ht : t ∈ Icc (-1 : ℝ) 1) :
    Sum.elim c a (k d) (τ d + ε d * ξ, t) ∈
      stripRect c a k τ ε L d '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have hL := hcut.len_pos d
  refine ⟨(ξ / L d, t), ⟨⟨div_nonneg hξ.1 hL.le, (div_le_one hL).2 hξ.2⟩, ht⟩, ?_⟩
  have h : L d * (ξ / L d) = ξ := by field_simp
  simp only [stripRect, h]

/-- The points of the strip of the port of return lie on the rectangle of the strip. -/
private theorem IsRibbonCut.mem_image_stripRect_of_returns
    (hcut : IsRibbonCut c a φ e k τ ε lam L π) (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c)
    {d d' : Fin 4} (hπ : π d = some d') {ξ t : ℝ} (hξ : ξ ∈ Icc 0 (L d'))
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    Sum.elim c a (k d') (τ d' + ε d' * ξ, t) ∈
      stripRect c a k τ ε L d '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  rw [hcut.elim_returns hc hπ ξ t]
  have hL := (hcut.returns d d' hπ).2.2.2.2.1
  exact hcut.mem_image_stripRect d ⟨by linarith [hξ.2], by linarith [hξ.1]⟩ ht

/-- A point of the strip which lies in the ball lies on one of the two ends of the turning
ribbon between the two ports. -/
private theorem IsRibbonCut.stripRect_eq_turnRibbon
    (hcut : IsRibbonCut c a φ e k τ ε lam L π) (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c)
    {d d' : Fin 4} (hπ : π d = some d') {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) (hB : stripRect c a k τ ε L d (u, t) ∈ φ '' standardBall) :
    (stripRect c a k τ ε L d (u, t) = φ (portRibbon d (9 / 4 + L d * u / lam d, e d * t)) ∧
        0 ≤ L d * u / lam d ∧ L d * u / lam d ≤ 3 / 4) ∨
      (stripRect c a k τ ε L d (u, t) =
          φ (portRibbon d' (9 / 4 + (L d - L d * u) / lam d', e d' * t)) ∧
        0 ≤ (L d - L d * u) / lam d' ∧ (L d - L d * u) / lam d' ≤ 3 / 4) := by
  have hξ := mul_mem_Icc_of_mem (hcut.len_pos d) hu
  have hlam := hcut.lam_pos d
  have hlam' := hcut.lam_pos d'
  rcases hcut.elim_eq_portRibbon_of_mem_ball hc d hξ ht hB with ⟨hle, h⟩ | ⟨d'', hπ'', hge, h⟩
  · refine Or.inl ⟨h, div_nonneg hξ.1 hlam.le, ?_⟩
    rw [div_le_iff₀ hlam]
    linarith
  · obtain rfl : d' = d'' := Option.some.inj (hπ.symm.trans hπ'')
    refine Or.inr ⟨h, div_nonneg (by linarith [hξ.2]) hlam'.le, ?_⟩
    rw [div_le_iff₀ hlam']
    linarith

/-- The strip of a cut is a continuous injective rectangle. -/
private theorem IsRibbonCut.continuousOn_injOn_stripRect (hBS : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a)
    (hcut : IsRibbonCut c a φ e k τ ε lam L π) {d d' : Fin 4} (hπ : π d = some d') :
    ContinuousOn (stripRect c a k τ ε L d) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      InjOn (stripRect c a k τ ε L d) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have hL := hcut.len_pos d
  constructor
  · have h1 : ContinuousOn (fun q : ℝ × ℝ => Sum.elim c a (k d) (τ d + ε d * q.1, q.2))
        (Icc 0 (L d) ×ˢ Icc (-1) 1) :=
      (hBS.contMDiffOn_window (k d) (τ d) (ε d)
        fun ξ hξ => hcut.mem_coreDom_of_mem_Icc d hξ).continuousOn
    have h2 : ContinuousOn (fun p : ℝ × ℝ => (L d * p.1, p.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := Continuous.continuousOn (by fun_prop)
    exact h1.comp h2 fun p hp => ⟨mul_mem_Icc_of_mem hL hp.1, hp.2⟩
  · rintro ⟨u, t⟩ ⟨hu, ht⟩ ⟨u', t'⟩ ⟨hu', ht'⟩ heq
    have hξ : L d * u ∈ Icc 0 (L d) := mul_mem_Icc_of_mem hL hu
    have hξ' : L d * u' ∈ Icc 0 (L d) := mul_mem_Icc_of_mem hL hu'
    have heq' : Sum.elim c a (k d) (τ d + ε d * (L d * u), t) =
        Sum.elim c a (k d) (τ d + ε d * (L d * u'), t') := heq
    obtain ⟨hsp, rfl⟩ := (hBS.elim_eq_iff (hcut.mem_coreDom_of_mem_Icc d hξ)
      (hcut.mem_coreDom_of_mem_Icc d hξ') ht ht').1 heq'
    rcases hcut.sameParam d d _ _ hξ hξ' hsp with ⟨-, h⟩ | ⟨h, -⟩
    · rw [mul_right_inj' hL.ne'] at h
      rw [h]
    · rw [hπ] at h
      exact absurd (Option.some.inj h) (hcut.returns d d' hπ).1

/-- The turning ribbon between two neighbouring ports is a continuous injective rectangle. -/
private theorem IsRibbonCut.continuousOn_injOn_turnRect
    (hcut : IsRibbonCut c a φ e k τ ε lam L π) (hφc : Continuous φ) (hinj : InjOn φ standardBall)
    {d d' : Fin 4} (hdd : d = d' + 1 ∨ d = d' + 3) :
    ContinuousOn (turnRect φ e d' d) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      InjOn (turnRect φ e d' d) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  constructor
  · exact (hφc.comp ((contDiff_turnRibbon d' d).continuous.comp (by fun_prop))).continuousOn
  · rintro ⟨u, t⟩ hp ⟨u', t'⟩ hp' heq
    have h := turnRibbon_injective hdd
      (hinj (hcut.turnRibbon_mem_standardBall hdd hp) (hcut.turnRibbon_mem_standardBall hdd hp')
        heq)
    rw [Prod.mk.injEq] at h
    have he0 : e d' ≠ 0 := fun h0 => by
      have h := hcut.abs_e d'
      rw [h0, abs_zero] at h
      exact zero_ne_one h
    rw [Prod.mk.injEq]
    exact ⟨by linarith [h.1], mul_left_cancel₀ he0 h.2⟩

/-- If the transverse signs at the two ports are opposite, the strip and the turning ribbon are
glued along their ends with a half twist. -/
private theorem IsRibbonCut.stripRect_eq_turnRect (hcut : IsRibbonCut c a φ e k τ ε lam L π)
    (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c) {d d' : Fin 4} (hπ : π d = some d')
    (he' : e d' = -e d) :
    (∀ t ∈ Icc (-1 : ℝ) 1, stripRect c a k τ ε L d (1, t) = turnRect φ e d' d (0, t)) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, turnRect φ e d' d (1, t) = stripRect c a k τ ε L d (0, -t) := by
  have hlam := hcut.lam_pos d
  have hlam' := hcut.lam_pos d'
  constructor
  · intro t ht
    simp only [stripRect, turnRect, mul_one, mul_zero, add_zero]
    have h1 := hcut.elim_returns hc hπ 0 t
    have h2 := hcut.start d' 0 t (by rw [abs_zero]; linarith) (abs_le.2 ht)
    rw [sub_zero] at h1
    rw [← h1, h2, zero_div, add_zero, turnRibbon_of_le d' d (by norm_num) (e d' * t), neg_neg]
  · intro t ht
    simp only [stripRect, turnRect, mul_one, mul_zero, add_zero]
    have h2 := hcut.start d 0 (-t) (by rw [abs_zero]; linarith)
      (by rw [abs_neg]; exact abs_le.2 ht)
    rw [mul_zero, add_zero, zero_div, add_zero] at h2
    have h3 : (-(9 / 4) + 9 / 2 : ℝ) = 9 / 4 := by norm_num
    rw [h2, turnRibbon_of_ge d' d (by norm_num) (e d' * t), he', h3, neg_mul, mul_neg]

/-- The strip meets the turning ribbon only along its two ends. -/
private theorem IsRibbonCut.eq_zero_or_eq_one_of_stripRect_eq
    (hcut : IsRibbonCut c a φ e k τ ε lam L π) (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c)
    (hinj : InjOn φ standardBall) {d d' : Fin 4} (hπ : π d = some d')
    (hdd : d = d' + 1 ∨ d = d' + 3) {u t u' t' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (-1 : ℝ) 1)
    (heq : stripRect c a k τ ε L d (u, t) = turnRect φ e d' d (u', t')) : u = 0 ∨ u = 1 := by
  have hL := hcut.len_pos d
  have hd'd := (hcut.returns d d' hπ).1
  have hq := hcut.turnRibbon_mem_standardBall hdd (p := (u', t')) ⟨hu', ht'⟩
  have hθ := abs_le.1 (abs_turn_le hu')
  have hB : stripRect c a k τ ε L d (u, t) ∈ φ '' standardBall := by
    rw [heq]
    exact mem_image_of_mem _ hq
  rcases hcut.stripRect_eq_turnRibbon hc hπ hu ht hB with ⟨h, hr0, hr⟩ | ⟨h, hr0, hr⟩
  · left
    rw [heq] at h
    have hpB : portRibbon d (9 / 4 + L d * u / lam d, e d * t) ∈ standardBall :=
      (portRibbon_mem_standardBall_iff d (by linarith) (hcut.mul_mem_Icc d ht)).2 (by linarith)
    obtain ⟨-, ⟨hd, -⟩ | ⟨-, hr'⟩⟩ := turnRibbon_eq_portRibbon hdd (by linarith)
      (hinj hq hpB h)
    · exact absurd hd.symm hd'd
    · have h0 : L d * u / lam d = 0 := by linarith [hθ.2]
      rcases div_eq_zero_iff.1 h0 with h | h
      · exact (mul_eq_zero.1 h).resolve_left hL.ne'
      · exact absurd h (hcut.lam_pos d).ne'
  · right
    rw [heq] at h
    have hpB : portRibbon d' (9 / 4 + (L d - L d * u) / lam d', e d' * t) ∈ standardBall :=
      (portRibbon_mem_standardBall_iff d' (by linarith) (hcut.mul_mem_Icc d' ht)).2
        (by linarith)
    obtain ⟨-, ⟨-, hr'⟩ | ⟨hd, -⟩⟩ := turnRibbon_eq_portRibbon hdd (by linarith)
      (hinj hq hpB h)
    · have h0 : (L d - L d * u) / lam d' = 0 := by linarith [hθ.1]
      rcases div_eq_zero_iff.1 h0 with h | h
      · have h' : L d * (1 - u) = 0 := by linarith
        linarith [(mul_eq_zero.1 h').resolve_left hL.ne']
      · exact absurd h (hcut.lam_pos d').ne'
    · exact absurd hd hd'd

/-- The whole turning ribbon between the two ports lies on the band. -/
private theorem IsRibbonCut.turnRibbon_mem_returnBand
    (hcut : IsRibbonCut c a φ e k τ ε lam L π) (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c)
    {d d' : Fin 4} (hπ : π d = some d') {q : ℝ × ℝ}
    (hq : q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) :
    φ (turnRibbon d' d q) ∈ returnBand c a φ e k τ ε L d d' := by
  obtain ⟨θ, σ⟩ := q
  obtain ⟨hθ3, hσ⟩ := hq
  have hlam := hcut.lam_pos d
  have hlam' := hcut.lam_pos d'
  rcases le_or_gt θ (-(9 / 4)) with hθ1 | hθ1
  · left
    have hξ : lam d' * (-θ - 9 / 4) ∈ Icc 0 (L d') :=
      ⟨mul_nonneg hlam'.le (by linarith), by nlinarith [hθ3.1, hcut.lt_len d']⟩
    have h := hcut.start d' (lam d' * (-θ - 9 / 4)) (e d' * σ)
      (by rw [abs_of_nonneg hξ.1]; nlinarith [hθ3.1]) (abs_le.2 (hcut.mul_mem_Icc d' hσ))
    rw [mul_div_cancel_left₀ _ hlam'.ne', hcut.mul_mul_cancel] at h
    have h' : (9 / 4 + (-θ - 9 / 4) : ℝ) = -θ := by ring
    rw [turnRibbon_of_le d' d (by linarith) σ, ← h', ← h]
    exact hcut.mem_image_stripRect_of_returns hc hπ hξ (hcut.mul_mem_Icc d' hσ)
  · rcases le_or_gt (9 / 4) θ with hθ2 | hθ2
    · left
      have hξ : lam d * (θ - 9 / 4) ∈ Icc 0 (L d) :=
        ⟨mul_nonneg hlam.le (by linarith), by nlinarith [hθ3.2, hcut.lt_len d]⟩
      have h := hcut.start d (lam d * (θ - 9 / 4)) (e d * σ)
        (by rw [abs_of_nonneg hξ.1]; nlinarith [hθ3.2]) (abs_le.2 (hcut.mul_mem_Icc d hσ))
      rw [mul_div_cancel_left₀ _ hlam.ne', hcut.mul_mul_cancel] at h
      have h' : (9 / 4 + (θ - 9 / 4) : ℝ) = θ := by ring
      rw [turnRibbon_of_ge d' d (by linarith) σ]
      nth_rewrite 1 [← h']
      rw [← h]
      exact hcut.mem_image_stripRect d hξ (hcut.mul_mem_Icc d hσ)
    · right
      refine ⟨((θ + 9 / 4) / (9 / 2), e d' * σ),
        ⟨⟨div_nonneg (by linarith) (by norm_num), ?_⟩, hcut.mul_mem_Icc d' hσ⟩, ?_⟩
      · rw [div_le_one (by norm_num)]
        linarith
      · have h : (-(9 / 4) + 9 / 2 * ((θ + 9 / 4) / (9 / 2)) : ℝ) = θ := by
          field_simp
          ring
        simp only [turnRect, h, hcut.mul_mul_cancel]

variable {n' m' : ℕ} {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

/-- The band consists of points of the picture in which the two ports are joined inside the
ball. -/
private theorem IsRibbonCut.returnBand_subset (hcut : IsRibbonCut c a φ e k τ ε lam L π)
    (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c) {d d' : Fin 4} (hπ : π d = some d')
    (hin : bandSystemSet c' a' ∩ φ '' standardBall =
      φ '' (turnRibbon d' d '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        turnRibbon (d' + 2) (d + 2) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    (hout : bandSystemSet c a \ φ '' standardBall = bandSystemSet c' a' \ φ '' standardBall) :
    returnBand c a φ e k τ ε L d d' ⊆ bandSystemSet c' a' := by
  have hB : ∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1,
      φ (turnRibbon d' d q) ∈ bandSystemSet c' a' := fun q hq =>
    (hin ▸ mem_image_of_mem φ (Or.inl (mem_image_of_mem _ hq)) :
      φ (turnRibbon d' d q) ∈ bandSystemSet c' a' ∩ φ '' standardBall).1
  rintro y (⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩ | ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩)
  · by_cases hy : stripRect c a k τ ε L d (u, t) ∈ φ '' standardBall
    · rcases hcut.stripRect_eq_turnRibbon hc hπ hu ht hy with ⟨h, hr0, hr⟩ | ⟨h, hr0, hr⟩
      · rw [h, ← turnRibbon_of_ge d' d (by linarith) (e d * t)]
        exact hB _ ⟨⟨by linarith, by linarith⟩, hcut.mul_mem_Icc d ht⟩
      · have h' := turnRibbon_of_le d' d
          (θ := -(9 / 4 + (L d - L d * u) / lam d')) (by linarith) (e d' * t)
        rw [neg_neg] at h'
        rw [h, ← h']
        exact hB _ ⟨⟨by linarith, by linarith⟩, hcut.mul_mem_Icc d' ht⟩
    · have hy' : stripRect c a k τ ε L d (u, t) ∈ bandSystemSet c a \ φ '' standardBall := by
        refine ⟨?_, hy⟩
        rw [bandSystemSet_eq_iUnion_tangleBand]
        exact mem_iUnion.2 ⟨k d, mem_tangleBand_iff.2 ⟨_, hcut.mem_coreDom_of_mem_Icc d
          (mul_mem_Icc_of_mem (hcut.len_pos d) hu), t, ht, rfl⟩⟩
      rw [hout] at hy'
      exact hy'.1
  · have hθ := abs_le.1 (abs_turn_le hu)
    exact hB _ ⟨⟨by linarith [hθ.1], by linarith [hθ.2]⟩, hcut.mul_mem_Icc d' ht⟩

/-- The band misses the strips of the two other ports. -/
private theorem IsRibbonCut.ne_of_mem_returnBand (hBS : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a)
    (hcut : IsRibbonCut c a φ e k τ ε lam L π) (hinj : InjOn φ standardBall) {d d' : Fin 4}
    (hπ : π d = some d') (hdd : d = d' + 1 ∨ d = d' + 3) {d₂ : Fin 4} (hd₂ : d₂ ≠ d)
    (hd₂' : d₂ ≠ d') {y : S × ℝ} (hy : y ∈ returnBand c a φ e k τ ε L d d') {ξ₂ t₂ : ℝ}
    (hξ₂ : ξ₂ ∈ Icc 0 (L d₂)) (ht₂ : t₂ ∈ Icc (-1 : ℝ) 1) :
    y ≠ Sum.elim c a (k d₂) (τ d₂ + ε d₂ * ξ₂, t₂) := by
  have hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c := hBS.1
  rcases hy with ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩ | ⟨⟨u, t⟩, hp, rfl⟩
  · intro heq
    have hξ := mul_mem_Icc_of_mem (hcut.len_pos d) hu
    obtain ⟨hsp, -⟩ := (hBS.elim_eq_iff (hcut.mem_coreDom_of_mem_Icc d hξ)
      (hcut.mem_coreDom_of_mem_Icc d₂ hξ₂) ht ht₂).1 heq
    rcases hcut.sameParam d d₂ _ _ hξ hξ₂ hsp with ⟨h, -⟩ | ⟨h, -⟩
    · exact hd₂ h.symm
    · exact hd₂' (Option.some.inj (h.symm.trans hπ))
  · intro heq
    have hq := hcut.turnRibbon_mem_standardBall hdd hp
    have hB : Sum.elim c a (k d₂) (τ d₂ + ε d₂ * ξ₂, t₂) ∈ φ '' standardBall := by
      rw [← heq]
      exact mem_image_of_mem _ hq
    have hlam₂ := hcut.lam_pos d₂
    rcases hcut.elim_eq_portRibbon_of_mem_ball hc d₂ hξ₂ ht₂ hB with
      ⟨hle, h⟩ | ⟨d₃, hπ₃, hge, h⟩
    · rw [← heq] at h
      have hr0 : 0 ≤ ξ₂ / lam d₂ := div_nonneg hξ₂.1 hlam₂.le
      have hr : ξ₂ / lam d₂ ≤ 3 / 4 := by
        rw [div_le_iff₀ hlam₂]
        linarith
      have hpB : portRibbon d₂ (9 / 4 + ξ₂ / lam d₂, e d₂ * t₂) ∈ standardBall :=
        (portRibbon_mem_standardBall_iff d₂ (by linarith) (hcut.mul_mem_Icc d₂ ht₂)).2
          (by linarith)
      obtain ⟨-, ⟨hd, -⟩ | ⟨hd, -⟩⟩ := turnRibbon_eq_portRibbon hdd (by linarith)
        (hinj hq hpB h)
      · exact hd₂' hd
      · exact hd₂ hd
    · rw [← heq] at h
      have hlam₃ := hcut.lam_pos d₃
      have hr0 : 0 ≤ (L d₂ - ξ₂) / lam d₃ := div_nonneg (by linarith [hξ₂.2]) hlam₃.le
      have hr : (L d₂ - ξ₂) / lam d₃ ≤ 3 / 4 := by
        rw [div_le_iff₀ hlam₃]
        linarith
      have hpB : portRibbon d₃ (9 / 4 + (L d₂ - ξ₂) / lam d₃, e d₃ * t₂) ∈ standardBall :=
        (portRibbon_mem_standardBall_iff d₃ (by linarith) (hcut.mul_mem_Icc d₃ ht₂)).2
          (by linarith)
      have hπ₃' := (hcut.returns d₂ d₃ hπ₃).2.1
      obtain ⟨-, ⟨hd, -⟩ | ⟨hd, -⟩⟩ := turnRibbon_eq_portRibbon hdd (by linarith)
        (hinj hq hpB h)
      · rw [hd, (hcut.returns d d' hπ).2.1] at hπ₃'
        exact hd₂ (Option.some.inj hπ₃').symm
      · rw [hd, hπ] at hπ₃'
        exact hd₂' (Option.some.inj hπ₃').symm

/-- The band misses the bands of the tangle which miss the ball. -/
private theorem IsRibbonCut.notMem_tangleBand_of_mem_returnBand
    (hBS : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) (hcut : IsRibbonCut c a φ e k τ ε lam L π)
    {d d' : Fin 4} (hdd : d = d' + 1 ∨ d = d' + 3) {y : S × ℝ}
    (hy : y ∈ returnBand c a φ e k τ ε L d d') {x : Fin n ⊕ Fin m} (hx : ∀ d₁, k d₁ ≠ x) :
    y ∉ tangleBand c a x := by
  intro hyx
  obtain ⟨s, hs, t, ht, rfl⟩ := mem_tangleBand_iff.1 hyx
  rcases hy with ⟨⟨u, t'⟩, ⟨hu, ht'⟩, heq⟩ | ⟨⟨u, t'⟩, hp, heq⟩
  · obtain ⟨hsp, -⟩ := (hBS.elim_eq_iff (hcut.mem_coreDom_of_mem_Icc d
      (mul_mem_Icc_of_mem (hcut.len_pos d) hu)) hs ht' ht).1 heq
    exact hx d hsp.1
  · refine hcut.spectator x hx s hs ((hcut.mem_ball_iff_core x s hs t ht).1 ?_)
    rw [← heq]
    exact mem_image_of_mem _ (hcut.turnRibbon_mem_standardBall hdd hp)

/-- The band misses the turning ribbon between the two other ports. -/
private theorem IsRibbonCut.ne_turnRibbon_of_mem_returnBand
    (hcut : IsRibbonCut c a φ e k τ ε lam L π) (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c)
    (hinj : InjOn φ standardBall) {d d' : Fin 4} (hπ : π d = some d')
    (hdd' : d' = d + 1 ∨ d' = d + 3) {y : S × ℝ} (hy : y ∈ returnBand c a φ e k τ ε L d d')
    {q : ℝ × ℝ} (hq : q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) :
    y ≠ φ (turnRibbon (d' + 2) (d + 2) q) := by
  obtain ⟨hdd, hdd2, h1, h2, h3, h4, -⟩ := port_cases d d' hdd'
  obtain ⟨θ₂, σ₂⟩ := q
  have hq₂ : turnRibbon (d' + 2) (d + 2) (θ₂, σ₂) ∈ standardBall :=
    (turnRibbon_mem_standardBall_iff hdd2 hq.2).2 (abs_le.2 hq.1)
  rcases hy with ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩ | ⟨⟨u, t⟩, hp, rfl⟩
  · intro heq
    have hB : stripRect c a k τ ε L d (u, t) ∈ φ '' standardBall := by
      rw [heq]
      exact mem_image_of_mem _ hq₂
    rcases hcut.stripRect_eq_turnRibbon hc hπ hu ht hB with ⟨h, hr0, hr⟩ | ⟨h, hr0, hr⟩
    · rw [heq] at h
      have hpB : portRibbon d (9 / 4 + L d * u / lam d, e d * t) ∈ standardBall :=
        (portRibbon_mem_standardBall_iff d (by linarith) (hcut.mul_mem_Icc d ht)).2
          (by linarith)
      obtain ⟨-, ⟨hd, -⟩ | ⟨hd, -⟩⟩ := turnRibbon_eq_portRibbon hdd2 (by linarith)
        (hinj hq₂ hpB h)
      · exact h2 hd.symm
      · exact h1 hd.symm
    · rw [heq] at h
      have hpB : portRibbon d' (9 / 4 + (L d - L d * u) / lam d', e d' * t) ∈ standardBall :=
        (portRibbon_mem_standardBall_iff d' (by linarith) (hcut.mul_mem_Icc d' ht)).2
          (by linarith)
      obtain ⟨-, ⟨hd, -⟩ | ⟨hd, -⟩⟩ := turnRibbon_eq_portRibbon hdd2 (by linarith)
        (hinj hq₂ hpB h)
      · exact h4 hd.symm
      · exact h3 hd.symm
  · intro heq
    exact turnRibbon_ne_opposite hdd _ _
      (hinj (hcut.turnRibbon_mem_standardBall hdd hp) hq₂ heq)

/-- The rest of the picture: a closed set which misses the band and covers, with the band, the
picture in which the two ports are joined inside the ball. -/
private theorem IsRibbonCut.exists_isClosed_disjoint_returnBand [T2Space S]
    (hp : IsTangleParam I X c a) (hcut : IsRibbonCut c a φ e k τ ε lam L π)
    (hφc : Continuous φ) (hinj : InjOn φ standardBall) {d d' : Fin 4} (hπ : π d = some d')
    (hdd' : d' = d + 1 ∨ d' = d + 3)
    (hin : bandSystemSet c' a' ∩ φ '' standardBall =
      φ '' (turnRibbon d' d '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        turnRibbon (d' + 2) (d + 2) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    (hout : bandSystemSet c a \ φ '' standardBall = bandSystemSet c' a' \ φ '' standardBall) :
    ∃ K', IsClosed K' ∧ Disjoint (returnBand c a φ e k τ ε L d d') K' ∧
      bandSystemSet c' a' ⊆ returnBand c a φ e k τ ε L d d' ∪ K' := by
  have hBS : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a := hp.1
  have hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c := hBS.1
  obtain ⟨hdd, -, h1, h2, h3, h4, hports⟩ := port_cases d d' hdd'
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin 4 → Set (S × ℝ), Q = fun d₁ =>
      (fun q : ℝ × ℝ => Sum.elim c a (k d₁) (τ d₁ + ε d₁ * q.1, q.2)) ''
        (Icc 0 (L d₁) ×ˢ Icc (-1) 1) := ⟨_, rfl⟩
  have hQcl : ∀ d₁, IsClosed (Q d₁) := fun d₁ => by
    rw [hQ]
    exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (hBS.contMDiffOn_window (k d₁) (τ d₁) (ε d₁)
        fun ξ hξ => hcut.mem_coreDom_of_mem_Icc d₁ hξ).continuousOn).isClosed
  have hQdisj : ∀ d₂, d₂ ≠ d → d₂ ≠ d' → ∀ y ∈ returnBand c a φ e k τ ε L d d', y ∉ Q d₂ := by
    intro d₂ hd₂ hd₂' y hy hy₂
    rw [hQ] at hy₂
    obtain ⟨⟨ξ₂, t₂⟩, ⟨hξ₂, ht₂⟩, rfl⟩ := hy₂
    exact hcut.ne_of_mem_returnBand hBS hinj hπ hdd hd₂ hd₂' hy hξ₂ ht₂ rfl
  refine ⟨(⋃ x ∈ {x : Fin n ⊕ Fin m | ∀ d₁, k d₁ ≠ x}, tangleBand c a x) ∪ Q (d + 2) ∪
    Q (d' + 2) ∪ φ '' (turnRibbon (d' + 2) (d + 2) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)),
    ?_, ?_, ?_⟩
  · refine ((IsClosed.union ?_ (hQcl _)).union (hQcl _)).union ?_
    · exact (Set.toFinite _).isClosed_biUnion fun x _ => hp.isClosed_tangleBand x
    · exact (((isCompact_Icc.prod isCompact_Icc).image
        (contDiff_turnRibbon _ _).continuous).image hφc).isClosed
  · rw [Set.disjoint_left]
    rintro y hy (((hy' | hy') | hy') | hy')
    · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy'
      exact hcut.notMem_tangleBand_of_mem_returnBand hBS hdd hy hx hyx
    · exact hQdisj _ h1 h3 y hy hy'
    · exact hQdisj _ h2 h4 y hy hy'
    · obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hy'
      exact hcut.ne_turnRibbon_of_mem_returnBand hc hinj hπ hdd' hy hq rfl
  · intro y hy
    by_cases hB : y ∈ φ '' standardBall
    · have hy' : y ∈ bandSystemSet c' a' ∩ φ '' standardBall := ⟨hy, hB⟩
      rw [hin] at hy'
      obtain ⟨q, ⟨p, hp, rfl⟩ | hq, rfl⟩ := hy'
      · exact Or.inl (hcut.turnRibbon_mem_returnBand hc hπ hp)
      · exact Or.inr (Or.inr (mem_image_of_mem _ hq))
    · have hy' : y ∈ bandSystemSet c a \ φ '' standardBall := hout ▸ ⟨hy, hB⟩
      have hy'' := hy'.1
      rw [bandSystemSet_eq_iUnion_tangleBand] at hy''
      obtain ⟨x, hx⟩ := mem_iUnion.1 hy''
      obtain ⟨s, hs, t, ht, rfl⟩ := mem_tangleBand_iff.1 hx
      have hcore : core c a x s ∉ φ '' standardBall := fun h =>
        hB ((hcut.mem_ball_iff_core x s hs t ht).2 h)
      by_cases hx' : ∃ d₁, k d₁ = x
      · obtain ⟨d₁, ξ, hξ, hsp⟩ := hcut.cover x s hs hx' hcore
        rw [elim_eq_of_sameParam hc hsp t]
        rcases hports d₁ with rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl (hcut.mem_image_stripRect d hξ ht))
        · exact Or.inl (Or.inl (hcut.mem_image_stripRect_of_returns hc hπ hξ ht))
        · refine Or.inr (Or.inl (Or.inl (Or.inr ?_)))
          rw [hQ]
          exact ⟨(ξ, t), ⟨hξ, ht⟩, rfl⟩
        · refine Or.inr (Or.inl (Or.inr ?_))
          rw [hQ]
          exact ⟨(ξ, t), ⟨hξ, ht⟩, rfl⟩
      · exact Or.inr (Or.inl (Or.inl (Or.inl
          (mem_biUnion (fun d₁ h => hx' ⟨d₁, h⟩) hx))))

/-- The band has no boundary points. -/
private theorem IsRibbonCut.notMem_boundary_of_mem_returnBand
    (hBS : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) (hcut : IsRibbonCut c a φ e k τ ε lam L π)
    (hφ : Disjoint (range φ) ((I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ))) {d d' : Fin 4}
    (hπ : π d = some d') {y : S × ℝ} (hy : y ∈ returnBand c a φ e k τ ε L d d') :
    y ∉ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
  intro hbd
  obtain ⟨-, -, hk, hε, hL, -, hsame⟩ := hcut.returns d d' hπ
  have hlam := hcut.lam_pos d
  have hlam' := hcut.lam_pos d'
  rcases hy with ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩ | ⟨⟨u, t⟩, hp, rfl⟩
  · have hξ : L d * u ∈ Icc 0 (L d) := mul_mem_Icc_of_mem (hcut.len_pos d) hu
    obtain ⟨j, hkj, h01⟩ :=
      (hBS.elim_mem_boundary_iff (hcut.mem_coreDom_of_mem_Icc d hξ) ht).1 hbd
    have hτ : τ d' = τ d + ε d * L d := by
      rcases hsame.2 with h | ⟨hl, -⟩
      · exact h
      · rw [hkj] at hl
        exact absurd hl (by simp)
    have key : ∀ η, -(3 * lam d / 4) ≤ η → η ≤ L d + 3 * lam d' / 4 →
        τ d + ε d * η ∈ Icc (0 : ℝ) 1 := by
      intro η h1 h2
      rcases le_or_gt η (L d) with h | h
      · have := hcut.mem_coreDom d η h1 h
        rwa [hkj] at this
      · have := hcut.mem_coreDom d' (L d - η) (by linarith) (by linarith [hcut.len_pos d])
        rw [hk, hkj, hε, hτ] at this
        have h' : τ d + ε d * L d + -ε d * (L d - η) = τ d + ε d * η := by ring
        rwa [h'] at this
    obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 3 * lam d / 4 ∧ δ ≤ 3 * lam d' / 4 :=
      ⟨min (3 * lam d / 4) (3 * lam d' / 4), lt_min (by linarith) (by linarith),
        min_le_left _ _, min_le_right _ _⟩
    have k1 := key (L d * u - δ) (by linarith [hξ.1]) (by linarith [hξ.2])
    have k2 := key (L d * u + δ) (by linarith [hξ.1]) (by linarith [hξ.2])
    rcases (abs_eq zero_le_one).1 (hcut.abs_eps d) with hε1 | hε1
    · rw [hε1] at k1 k2 h01
      rcases h01 with h | h
      · linarith [k1.1]
      · linarith [k2.2]
    · rw [hε1] at k1 k2 h01
      rcases h01 with h | h
      · linarith [k2.1]
      · linarith [k1.2]
  · exact Set.disjoint_left.1 hφ (mem_range_self _) hbd

end Aux

/-! ### The sides -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- **Sides, one band.**  Let a strip of a cut of the tangle `c`, `a` join, outside the ball,
the port `d` to a neighbouring port `d'`.  If the picture in which the two ports are joined
inside the ball by a turning ribbon is swept out by a tangle `c'`, `a'`, then the transverse
signs at the two ports agree: otherwise the strip and the turning ribbon form a Möbius band,
which is a connected component of the picture (`Necklace.not_twisted`). -/
theorem IsRibbonCut.e_eq_of_returns [T2Space S]
    (hp : IsTangleParam I X c a) (hφ : IsImmersedBall (I.prod 𝓘(ℝ, ℝ)) φ)
    {e : Fin 4 → ℝ} {k : Fin 4 → Fin n ⊕ Fin m} {τ ε lam L : Fin 4 → ℝ}
    {π : Fin 4 → Option (Fin 4)} (hcut : IsRibbonCut c a φ e k τ ε lam L π)
    {d d' : Fin 4} (hπ : π d = some d') (hdd' : d' = d + 1 ∨ d' = d + 3) {n' m' : ℕ}
    {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}
    (hp' : IsTangleParam I X c' a')
    (hin : bandSystemSet c' a' ∩ φ '' standardBall =
      φ '' (turnRibbon d' d '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        turnRibbon (d' + 2) (d + 2) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    (hout : bandSystemSet c a \ φ '' standardBall = bandSystemSet c' a' \ φ '' standardBall) :
    e d = e d' := by
  by_contra hne
  have hBS : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a := hp.1
  have hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c := hBS.1
  have hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c' := hp'.1.1
  have hdd := (port_cases d d' hdd').1
  have hφc : Continuous φ := hφ.contMDiff.continuous
  have hinj : InjOn φ standardBall := hφ.injOn
  have he' : e d' = -e d := by
    rcases (abs_eq zero_le_one).1 (hcut.abs_e d) with h | h <;>
      rcases (abs_eq zero_le_one).1 (hcut.abs_e d') with h' | h'
    · exact absurd (h.trans h'.symm) hne
    · rw [h, h']
    · rw [h, h', neg_neg]
    · exact absurd (h.trans h'.symm) hne
  -- the strip and the turning ribbon form a Möbius band `K`
  obtain ⟨hc₀, hi₀⟩ := hcut.continuousOn_injOn_stripRect hBS hπ
  obtain ⟨hc₁, hi₁⟩ := hcut.continuousOn_injOn_turnRect hφc hinj hdd
  obtain ⟨hj, hj'⟩ := hcut.stripRect_eq_turnRect (φ := φ) hc hπ he'
  obtain ⟨K, hK⟩ : ∃ K, K = returnBand c a φ e k τ ε L d d' := ⟨_, rfl⟩
  have hR : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hRc : IsConnected (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (isConnected_Icc zero_le_one).prod (isConnected_Icc (by norm_num))
  have hKcl : IsClosed K := by
    rw [hK]
    exact (hR.image_of_continuousOn hc₀).isClosed.union (hR.image_of_continuousOn hc₁).isClosed
  have hKconn : IsConnected K := by
    rw [hK]
    have h11 : ((1 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨zero_le_one, le_rfl⟩, ⟨by norm_num, by norm_num⟩⟩
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, by norm_num⟩⟩
    refine IsConnected.union ⟨stripRect c a k τ ε L d (1, 0), mem_image_of_mem _ h11, ?_⟩
      (hRc.image _ hc₀) (hRc.image _ hc₁)
    rw [hj 0 h11.2]
    exact mem_image_of_mem _ h00
  -- which is closed, connected and disjoint from the rest `K'` of the picture
  obtain ⟨K', hK'cl, hdisj, hcover⟩ :=
    hcut.exists_isClosed_disjoint_returnBand hp hφc hinj hπ hdd' hin hout
  rw [← hK] at hdisj hcover
  have hKsub : K ⊆ bandSystemSet c' a' := hK ▸ hcut.returnBand_subset hc hπ hin hout
  -- so `K` is a band of the tangle `c'`, `a'`
  obtain ⟨x, hx⟩ := FinitePieces.exists_subset hp'.isClosed_tangleBand
    hp'.pairwise_disjoint_tangleBand hKconn
    (by rw [← bandSystemSet_eq_iUnion_tangleBand]; exact hKsub)
  have hxK : tangleBand c' a' x ⊆ K := by
    have hsub : tangleBand c' a' x ⊆ K ∪ K' := fun y hy =>
      hcover ((bandSystemSet_eq_iUnion_tangleBand c' a').symm ▸ mem_iUnion.2 ⟨x, hy⟩)
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp
      (hp'.isConnected_tangleBand x).isPreconnected K K' hKcl hK'cl hsub
      (by rw [hdisj.inter_eq, inter_empty]) with h' | h'
    · exact h'
    · obtain ⟨y, hy⟩ := hKconn.nonempty
      exact absurd (h' (hx hy)) (Set.disjoint_left.mp hdisj hy)
  have hKeq : K = tangleBand c' a' x := subset_antisymm hx hxK
  rcases x with i | j
  · -- an annulus: but a Möbius band is not an annulus
    refine Necklace.not_twisted (hb'.annulus i) (hb'.annulus_injective i)
      (stripRect c a k τ ε L d) (turnRect φ e d' d) hc₀ hc₁ hi₀ hi₁ hj hj'
      (fun u hu t ht u' hu' t' ht' heq =>
        hcut.eq_zero_or_eq_one_of_stripRect_eq hc hinj hπ hdd hu ht hu' ht' heq) ?_
    rw [hK] at hKeq
    rw [hb'.range_annulus]
    exact hKeq
  · -- a rectangle: but a rectangle has boundary points
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect :=
      ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, by norm_num⟩⟩
    refine hcut.notMem_boundary_of_mem_returnBand hBS hφ.disjoint_boundary hπ
      (y := a' j (0, 0)) ?_ ((hp'.1.2.2.2.2.1 j (0, 0) h0).2 (Or.inl rfl))
    rw [← hK, hKeq]
    exact mem_image_of_mem _ h0

end RibbonSurgery

end Skein
