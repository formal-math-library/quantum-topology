/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RibbonSurgery.PieceSystem
import Canon.Lemmas.Skein.RibbonSurgery.SurgeryTangle
import Canon.Lemmas.Skein.RibbonSurgery.Window
import Canon.Lemmas.Skein.RibbonSurgery.TurnRibbon
import Canon.Lemmas.Skein.RibbonSurgery.FlipStates
import Canon.Lemmas.Skein.RibbonSurgery.SidesReturn
import Canon.Lemmas.Skein.RibbonSurgery.SidesArcs
import Canon.Lemmas.Skein.RibbonSurgery.SmoothingPieces
import Canon.Lemmas.Skein.RibbonSurgery.Cut
import Canon.Lemmas.Skein.RibbonPictures
import Canon.Lemmas.Skein.MarkedEnds

/-!
# Parametrisations of the members of a skein triple which run along each other

The three members of a skein triple of stated tangles coincide outside the ball of the crossing.
This file gives them parametrisations which *run along each other* there
(`Skein.KRel.RunsAlongAt`): the bands of the two smoothings are obtained from the bands of the
crossing by surgery at the four ports of the crossing (`Skein.RibbonSurgery`).

## Main statements

* `Skein.KRel.RunsAlongAt.trans`: running along is transitive.
* `Skein.RibbonSurgery.exists_param_strips_same_sign`: the tangle of a crossing has a
  parametrisation in which the two ribbons of the crossing have the same transverse sign.
* `Skein.StatedTangle.exists_param_runsAlong_standing_of_isSkeinTriple`: the parametrisations of
  the three members, with the transversals in the ball.
* `Skein.StatedTangle.exists_param_runsAlong_of_isSkeinTriple`: the parametrisations of the
  three members.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace KRel

/-- Bands which run along bands which run along a third system of bands run along the third
system. -/
theorem RunsAlongAt.trans {M : Type*} {n m n' m' n'' m'' : ℕ} {c : Fin n → ℝ × ℝ → M}
    {a : Fin m → ℝ × ℝ → M} {c' : Fin n' → ℝ × ℝ → M} {a' : Fin m' → ℝ × ℝ → M}
    {c'' : Fin n'' → ℝ × ℝ → M} {a'' : Fin m'' → ℝ × ℝ → M} {k : Fin n ⊕ Fin m} {s : ℝ}
    (h : RunsAlongAt c a c' a' k s)
    (h' : ∀ k' s', s' ∈ interior (coreDom (n := n') (m := m') k') →
      Sum.elim c' a' k' (s', 0) = Sum.elim c a k (s, 0) → RunsAlongAt c' a' c'' a'' k' s') :
    RunsAlongAt c a c'' a'' k s := by
  obtain ⟨k', s', hs', hl⟩ := h
  have hpt : Sum.elim c' a' k' (s', 0) = Sum.elim c a k (s, 0) := by
    obtain ⟨w, -, hev⟩ := hl
    have := hev.self_of_nhds 0 ⟨by norm_num, by norm_num⟩
    simpa using this
  obtain ⟨k'', s'', hs'', hl'⟩ := h' k' s' hs' hpt
  exact ⟨k'', s'', hs'', hl.trans hl'⟩

end KRel

namespace RibbonSurgery

open KRel

/-! ### Cross strips in terms of the components -/

section Strip

variable {M : Type*} {n m : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {ρ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A cross strip on a closed band or on an arc is a lengthwise piece of a component of the
system of bands. -/
theorem exists_strip_of_isCrossStrip (h : IsCrossStrip c φ ρ ∨ IsArcCrossStrip a φ ρ) :
    ∃ (k : Fin n ⊕ Fin m) (s₀ v e : ℝ), v ≠ 0 ∧ |e| = 1 ∧
      ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        s₀ + v * x ∈ coreDom (n := n) (m := m) k ∧
          Sum.elim c a k (s₀ + v * x, e * s) = φ (ρ (x, s)) := by
  rcases h with ⟨i, s₀, v, e, hv, he, h⟩ | ⟨j, s₀, v, e, hv, he, h⟩
  · exact ⟨Sum.inl i, s₀, v, e, hv, he, fun x hx s hs => ⟨mem_univ _, h x hx s hs⟩⟩
  · exact ⟨Sum.inr j, s₀, v, e, hv, he, fun x hx s hs =>
      ⟨⟨(h x hx s hs).1, (h x hx s hs).2.1⟩, (h x hx s hs).2.2⟩⟩

/-- A lengthwise piece of a component of a system of bands is a cross strip on a closed band or
on an arc. -/
theorem isCrossStrip_or_of_strip {k : Fin n ⊕ Fin m} {s₀ v e : ℝ} (hv : v ≠ 0) (he : |e| = 1)
    (h : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      s₀ + v * x ∈ coreDom (n := n) (m := m) k ∧
        Sum.elim c a k (s₀ + v * x, e * s) = φ (ρ (x, s))) :
    IsCrossStrip c φ ρ ∨ IsArcCrossStrip a φ ρ := by
  rcases k with i | j
  · exact Or.inl ⟨i, s₀, v, e, hv, he, fun x hx s hs => (h x hx s hs).2⟩
  · exact Or.inr ⟨j, s₀, v, e, hv, he, fun x hx s hs =>
      ⟨(h x hx s hs).1.1, (h x hx s hs).1.2, (h x hx s hs).2⟩⟩

end Strip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-! ### The transverse signs of the two ribbons -/

/-- The image of the square `[-3, 3] × [-1, 1]` under a turning ribbon does not depend on the
direction in which the ribbon is run through. -/
theorem turnRibbon_image_comm (d d' : Fin 4) :
    turnRibbon d' d '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) =
      turnRibbon d d' '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  have key : ∀ d d' : Fin 4, turnRibbon d' d '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ⊆
      turnRibbon d d' '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
    rintro d d' _ ⟨⟨θ, σ⟩, ⟨hθ, hσ⟩, rfl⟩
    refine ⟨(-θ, σ), ⟨⟨by linarith [hθ.2], by linarith [hθ.1]⟩, hσ⟩, ?_⟩
    rw [turnRibbon_comm d d' θ σ]
  exact (key d d').antisymm (key d' d)

/-- **The transverse signs of the two ribbons.**  Let a tangle cross in the ball of the chart
`φ`, the two ribbons of the crossing being lengthwise pieces of bands of a parametrisation, and
let the two smoothings of the crossing be swept out by tangles.  Then the tangle has a
parametrisation in which the two ribbons are lengthwise pieces with the same transverse sign.
If the signs differ and the two ribbons lie on different bands, one of them closed, this band is
turned over; the other cases are impossible: a smoothing would contain a Möbius band
(`Skein.RibbonSurgery.IsRibbonCut.e_eq_of_returns`) or a rectangle with one end turned over
(`Skein.RibbonSurgery.IsRibbonCut.e_eq_of_forall_eq_none`). -/
theorem exists_param_strips_same_sign [T2Space S]
    (hφ : IsImmersedBall (I.prod 𝓘(ℝ, ℝ)) φ) {Tp : Set (S × ℝ)}
    (hpar : ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ),
      IsTangleParam I X c a ∧ Tp = bandSystemSet c a ∧
      (IsCrossStrip c φ overRibbon ∨ IsArcCrossStrip a φ overRibbon) ∧
      (IsCrossStrip c φ underRibbon ∨ IsArcCrossStrip a φ underRibbon))
    (hp : Tp ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall))
    {nA mA : ℕ} {cA : Fin nA → ℝ × ℝ → S × ℝ} {aA : Fin mA → ℝ × ℝ → S × ℝ}
    (hpA : IsTangleParam I X cA aA)
    (hA : bandSystemSet cA aA ∩ φ '' standardBall = φ '' (ribbonASmoothing ∩ standardBall))
    (houtA : Tp \ φ '' standardBall = bandSystemSet cA aA \ φ '' standardBall)
    {nB mB : ℕ} {cB : Fin nB → ℝ × ℝ → S × ℝ} {aB : Fin mB → ℝ × ℝ → S × ℝ}
    (hpB : IsTangleParam I X cB aB)
    (hB : bandSystemSet cB aB ∩ φ '' standardBall = φ '' (ribbonBSmoothing ∩ standardBall))
    (houtB : Tp \ φ '' standardBall = bandSystemSet cB aB \ φ '' standardBall) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
      (ko ku : Fin n ⊕ Fin m) (so co su cu e : ℝ),
      IsTangleParam I X c a ∧ Tp = bandSystemSet c a ∧ co ≠ 0 ∧ cu ≠ 0 ∧ |e| = 1 ∧
      (∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        so + co * x ∈ coreDom (n := n) (m := m) ko ∧
          Sum.elim c a ko (so + co * x, e * s) = φ (overRibbon (x, s))) ∧
      ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        su + cu * y ∈ coreDom (n := n) (m := m) ku ∧
          Sum.elim c a ku (su + cu * y, e * s) = φ (underRibbon (y, s)) := by
  obtain ⟨n, m, c, a, hpar, rfl, hov, hun⟩ := hpar
  obtain ⟨ko, so, co, eo, hco, heo, hover⟩ := exists_strip_of_isCrossStrip hov
  obtain ⟨ku, su, cu, eu, hcu, heu, hunder⟩ := exists_strip_of_isCrossStrip hun
  by_cases hee : eo = eu
  · subst hee
    exact ⟨n, m, c, a, ko, ku, so, co, su, cu, eo, hpar, rfl, hco, hcu, heo, hover, hunder⟩
  have heu' : eu = -eo := by
    rcases (abs_eq zero_le_one).1 heo with h | h <;> rcases (abs_eq zero_le_one).1 heu with h' | h'
    · exact absurd (h.trans h'.symm) hee
    · rw [h, h']
    · rw [h, h', neg_neg]
    · exact absurd (h.trans h'.symm) hee
  have hbd : Disjoint (φ '' standardBall) ((I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) :=
    hφ.disjoint_boundary.mono_left (image_subset_range _ _)
  by_cases hk : ko = ku
  · -- one band through the two ribbons: a smoothing would contain a Möbius band
    exfalso
    obtain ⟨k, τ, ε, lam, L, π, hcut, hret, -⟩ :=
      exists_isRibbonCut hpar hφ.injOn hbd hco hcu heo heu hover hunder hp
    have hA01 : bandSystemSet cA aA ∩ φ '' standardBall =
        φ '' (turnRibbon 3 0 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
          turnRibbon 1 2 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
      rw [hA, ribbonASmoothing_inter_standardBall, turnRibbon_image_comm 1 2, union_comm]
    have hB01 : bandSystemSet cB aB ∩ φ '' standardBall =
        φ '' (turnRibbon 1 0 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
          turnRibbon 3 2 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
      rw [hB, ribbonBSmoothing_inter_standardBall, turnRibbon_image_comm 1 0, union_comm]
    rcases hret hk with h | h | h | h
    · exact hee (hcut.e_eq_of_returns hpar hφ h (Or.inl rfl) hpB hB01 houtB)
    · exact hee (hcut.e_eq_of_returns hpar hφ h (Or.inr rfl) hpA hA01 houtA)
    · refine hee (hcut.e_eq_of_returns hpar hφ h (Or.inr rfl) hpA ?_ houtA)
      rw [hA01, union_comm]
      rfl
    · refine hee (hcut.e_eq_of_returns hpar hφ h (Or.inl rfl) hpB ?_ houtB)
      rw [hB01, union_comm]
      rfl
  rcases ku with i | j
  · -- the lower ribbon lies on a closed band, which is turned over
    obtain ⟨hflip, hset⟩ := hpar.update_flip i
    refine ⟨n, m, Function.update c i fun q => c i (q.1, -q.2), a, ko, Sum.inl i, so, co, su,
      cu, eo, hflip, hset.symm, hco, hcu, heo, fun x hx s hs => ?_, fun y hy s hs => ?_⟩
    · obtain ⟨h1, h2⟩ := hover x hx s hs
      refine ⟨h1, ?_⟩
      rw [← h2]
      rcases ko with i' | j'
      · have hne : i' ≠ i := fun h => hk (by rw [h])
        simp [Function.update_of_ne hne]
      · rfl
    · obtain ⟨h1, h2⟩ := hunder y hy s hs
      refine ⟨h1, ?_⟩
      rw [← h2, heu']
      simp
  rcases ko with i | j'
  · -- the upper ribbon lies on a closed band, which is turned over
    obtain ⟨hflip, hset⟩ := hpar.update_flip i
    have heo' : eo = -eu := by rw [heu', neg_neg]
    refine ⟨n, m, Function.update c i fun q => c i (q.1, -q.2), a, Sum.inl i, Sum.inr j, so, co,
      su, cu, eu, hflip, hset.symm, hco, hcu, heu, fun x hx s hs => ?_, fun y hy s hs => ?_⟩
    · obtain ⟨h1, h2⟩ := hover x hx s hs
      refine ⟨h1, ?_⟩
      rw [← h2, heo']
      simp
    · obtain ⟨h1, h2⟩ := hunder y hy s hs
      exact ⟨h1, h2⟩
  · -- two different arcs: the smoothing would contain a rectangle with one end turned over
    exfalso
    obtain ⟨k, τ, ε, lam, L, π, hcut, -, harcs⟩ :=
      exists_isRibbonCut hpar hφ.injOn hbd hco hcu heo heu hover hunder hp
    have hπ := harcs hk ⟨j', rfl⟩ ⟨j, rfl⟩
    refine hee (hcut.e_eq_of_forall_eq_none hpar hφ hπ hpA ?_ houtA)
    rw [hA, ribbonASmoothing_inter_standardBall]

/-! ### The transversals of the crossing in the ball -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- **The transversals of a crossing in the ball.**  Let the bands of a tangle meet the ball of
the chart `φ` in the standard crossing of two ribbons, which are lengthwise pieces of bands with
the transverse sign `e`.  Then the transversal at a parameter whose core point is in the ball is
a standing segment of the chart, run through with the sign `e`. -/
theorem exists_standing_of_strips (hp : IsTangleParam I X c a) {ko ku : Fin n ⊕ Fin m}
    {so co su cu e : ℝ} (he : |e| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      so + co * x ∈ coreDom (n := n) (m := m) ko ∧
        Sum.elim c a ko (so + co * x, e * s) = φ (overRibbon (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      su + cu * y ∈ coreDom (n := n) (m := m) ku ∧
        Sum.elim c a ku (su + cu * y, e * s) = φ (underRibbon (y, s)))
    (hball : bandSystemSet c a ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall))
    {x : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) x)
    (hcore : core c a x s ∈ φ '' standardBall) :
    ∃ q ∈ standardBall, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim c a x (s, t) = φ !₂[q 0, q 1, q 2 + e * t / 4] := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hee : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
  have hmul : ∀ t ∈ Icc (-1 : ℝ) 1, e * t ∈ Icc (-1 : ℝ) 1 := by
    intro t ht
    refine abs_le.1 ?_
    rw [abs_mul, he, one_mul]
    exact abs_le.2 ht
  have hmem : core c a x s ∈ bandSystemSet c a ∩ φ '' standardBall :=
    ⟨RibbonSurgery.core_eq_elim (c := c) (a := a) x s ▸ elim_mem_bandSystemSet hs h0, hcore⟩
  rw [hball, ribbonCrossing_inter_standardBall, image_union] at hmem
  -- the common argument for the two ribbons
  have key : ∀ (σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (k₀ : Fin n ⊕ Fin m) (s₀ v : ℝ),
      (∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        s₀ + v * x ∈ coreDom (n := n) (m := m) k₀ ∧
          Sum.elim c a k₀ (s₀ + v * x, e * s) = φ (σ (x, s))) →
      core c a x s ∈ φ '' (σ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) →
      ∃ x₁ ∈ Icc (-3 : ℝ) 3, ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c a x (s, t) = φ (σ (x₁, e * t)) := by
    rintro σ k₀ s₀ v hσ ⟨_, ⟨⟨x₁, s₁⟩, ⟨hx₁, hs₁⟩, rfl⟩, heq⟩
    obtain ⟨h1, h2⟩ := hσ x₁ hx₁ s₁ hs₁
    rw [RibbonSurgery.core_eq_elim] at heq
    obtain ⟨hsame, -⟩ := (hp.1.elim_eq_iff h1 hs (hmul s₁ hs₁) h0).1 (h2.trans heq)
    refine ⟨x₁, hx₁, fun t ht => ?_⟩
    have h3 := (hp.1.elim_eq_iff h1 hs ht ht).2 ⟨hsame, rfl⟩
    rw [← h3, ← (hσ x₁ hx₁ (e * t) (hmul t ht)).2, ← mul_assoc, hee, one_mul]
  rcases hmem with hmem | hmem
  · obtain ⟨x₁, hx₁, h⟩ := key overRibbon ko so co hover hmem
    refine ⟨overRibbon (x₁, 0), overRibbon_mem_standardBall ⟨hx₁, h0⟩, fun t ht => ?_⟩
    rw [h t ht]
    congr 1
    simp [overRibbon]
  · obtain ⟨x₁, hx₁, h⟩ := key underRibbon ku su cu hunder hmem
    refine ⟨underRibbon (x₁, 0), underRibbon_mem_standardBall ⟨hx₁, h0⟩, fun t ht => ?_⟩
    rw [h t ht]
    congr 1
    simp [underRibbon]

/-! ### A smoothing of a crossing -/

/-- **A smoothing of a crossing.**  Let the bands of a tangle be cut at a crossing, with the same
transverse sign `e₀` on both ribbons.  Each of the two smoothings (`d₀ = 2`: the `A`-smoothing,
`d₀ = 3`: the `B`-smoothing) is swept out by a parametrisation of a boundary tangle with the
same ends; its transversals through points of the ball lie in the ball and are standing
segments of the chart, run through with the sign `e₀`; and outside the ball (and off the
boundary) the new parametrisation and the old one run along each other. -/
theorem IsRibbonCut.exists_param_smoothing
    (hp : IsTangleParam I X c a) (hφ : IsImmersedBall (I.prod 𝓘(ℝ, ℝ)) φ) {e₀ : ℝ}
    {k : Fin 4 → Fin n ⊕ Fin m} {τ ε lam L : Fin 4 → ℝ} {π : Fin 4 → Option (Fin 4)}
    (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π)
    (d₀ : Fin 4) {Λ : Type*} (σ : Fin m → Bool → Λ) :
    ∃ (n' m' : ℕ) (c' : Fin n' → ℝ × ℝ → S × ℝ) (a' : Fin m' → ℝ × ℝ → S × ℝ)
      (σ' : Fin m' → Bool → Λ), IsTangleParam I X c' a' ∧
      bandSystemSet c' a' = bandSystemSet c a \ φ '' standardBall ∪
        φ '' (turnRibbon d₀ (d₀ + 3) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
          turnRibbon (d₀ + 1) (d₀ + 2) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ∧
      bandEnds a' σ' = bandEnds a σ ∧
      (∀ x, ∀ s ∈ coreDom (n := n') (m := m') x, ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim c' a' x (s, t) ∈ φ '' standardBall →
        ∀ t' ∈ Icc (-1 : ℝ) 1, Sum.elim c' a' x (s, t') ∈ φ '' standardBall) ∧
      (∀ x, ∀ s ∈ coreDom (n := n') (m := m') x, core c' a' x s ∈ φ '' standardBall →
        ∃ q ∈ standardBall, q 2 = 0 ∧
          ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c' a' x (s, t) = φ !₂[q 0, q 1, e₀ * t / 4]) ∧
      (∀ x, ∀ s ∈ coreDom (n := n') (m := m') x, core c' a' x s ∉ φ '' standardBall →
        (core c' a' x s).1 ∉ I.boundary S → RunsAlongAt c' a' c a x s) ∧
      ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, core c a x s ∉ φ '' standardBall →
        (core c a x s).1 ∉ I.boundary S → RunsAlongAt c a c' a' x s := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨P, hP, R, ℓ, mate, ρ, hsur, hstand⟩ := hcut.exists_isSurgeryPieces hp hφ d₀
  obtain ⟨n', m', c', a', σ', hp', hset, hends, htr, hrun, hrun'⟩ :=
    hsur.exists_isTangleParam_of hp σ (exists_isBandSystem_of_isPieceSystem hsur.isPieceSystem)
  refine ⟨n', m', c', a', σ', hp', hset, hends, fun x s hs t ht hmem t' ht' => ?_,
    fun x s hs hcore => ?_, hrun, hrun'⟩
  · obtain ⟨p, y, hy, hpy⟩ := htr x s hs
    rw [hpy t ht] at hmem
    rw [hpy t' ht']
    rcases hsur.old_or_mem p with ⟨k₁, τ₁, ε₁, -, hdom, hR⟩ | hB
    · rw [hR] at hmem ⊢
      exact (hcut.mem_ball_iff_core k₁ _ (hdom y hy) t' ht').2
        ((hcut.mem_ball_iff_core k₁ _ (hdom y hy) t ht).1 hmem)
    · exact hB y hy t' ht'
  · obtain ⟨p, y, hy, hpy⟩ := htr x s hs
    have hc0 : core c' a' x s = R p (y, 0) := by
      rw [RibbonSurgery.core_eq_elim]
      exact hpy 0 h0
    obtain ⟨q, hq, hq2, hqt⟩ := hstand p y hy (hc0 ▸ hcore)
    exact ⟨q, hq, hq2, fun t ht => (hpy t ht).trans (hqt t ht)⟩

end RibbonSurgery

namespace StatedTangle

open KRel RibbonSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **With the transversals in the ball.**  The three members of a skein triple with the
ball `φ` have parametrisations which run along each other at all parameters whose core point is
outside the ball; the transversals through the points of the ball lie in the ball; the two
ribbons of the crossing are lengthwise pieces of the parametrisation of the first member; and
the transversals of the three members at the parameters whose core point `φ q` is in the ball
are the standing segments `t ↦ φ (q + (e t / 4) e₂)` of the chart, with one sign `e` for the
three members; for the two smoothings the point `q` is in the plane of the picture. -/
theorem exists_param_runsAlong_standing_of_isSkeinTriple [T2Space S]
    {o : Manifold.Orientation I S}
    {Tp TA TB : StatedSurfaceTangle I S} {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hpar : ∃ (n m : ℕ) (cl : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ),
      IsTangleParam I (I.boundary S) cl a ∧ Tp.1.1 = bandSystemSet cl a ∧
      (IsCrossStrip cl φ overRibbon ∨ IsArcCrossStrip a φ overRibbon) ∧
      (IsCrossStrip cl φ underRibbon ∨ IsArcCrossStrip a φ underRibbon))
    (hp : Tp.1.1 ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall))
    (hA : TA.1.1 ∩ φ '' standardBall = φ '' (ribbonASmoothing ∩ standardBall))
    (hB : TB.1.1 ∩ φ '' standardBall = φ '' (ribbonBSmoothing ∩ standardBall))
    (houtA : Tp.1.1 \ φ '' standardBall = TA.1.1 \ φ '' standardBall)
    (houtB : Tp.1.1 \ φ '' standardBall = TB.1.1 \ φ '' standardBall)
    (heA : Tp.1.2 = TA.1.2) (heB : Tp.1.2 = TB.1.2) :
    ∃ (n m : Fin 3 → ℕ) (c : ∀ k, Fin (n k) → ℝ × ℝ → S × ℝ)
      (a : ∀ k, Fin (m k) → ℝ × ℝ → S × ℝ) (σ : ∀ k, Fin (m k) → Bool → ℤˣ)
      (hc : ∀ k, IsTangleParam I (I.boundary S) (c k) (a k)),
      Tp = StatedTangle.ofParam (hc 0) (σ 0) ∧ TA = StatedTangle.ofParam (hc 1) (σ 1) ∧
      TB = StatedTangle.ofParam (hc 2) (σ 2) ∧
      (IsCrossStrip (c 0) φ overRibbon ∨ IsArcCrossStrip (a 0) φ overRibbon) ∧
      (IsCrossStrip (c 0) φ underRibbon ∨ IsArcCrossStrip (a 0) φ underRibbon) ∧
      (∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x, ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim (c k) (a k) x (s, t) ∈ φ '' standardBall →
        ∀ t' ∈ Icc (-1 : ℝ) 1, Sum.elim (c k) (a k) x (s, t') ∈ φ '' standardBall) ∧
      (∀ k l x, ∀ s ∈ coreDom (n := n k) (m := m k) x,
        core (c k) (a k) x s ∉ φ '' standardBall →
        (core (c k) (a k) x s).1 ∉ I.boundary S → RunsAlongAt (c k) (a k) (c l) (a l) x s) ∧
      ∃ e : ℝ, |e| = 1 ∧ ∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x,
        core (c k) (a k) x s ∈ φ '' standardBall →
        ∃ q ∈ standardBall, (k ≠ 0 → q 2 = 0) ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
          Sum.elim (c k) (a k) x (s, t) = φ !₂[q 0, q 1, q 2 + e * t / 4] := by
  -- the two ribbons with the same transverse sign
  obtain ⟨nA', mA', cA', aA', σA', hpA', hsetA', -⟩ := TA.2
  obtain ⟨nB', mB', cB', aB', σB', hpB', hsetB', -⟩ := TB.2
  obtain ⟨n₀, m₀, c₀, a₀, ko, ku, so, co, su, cu, e, hp₀, hset₀, hco, hcu, he, hover, hunder⟩ :=
    exists_param_strips_same_sign (.of_isOrientedBall hφ) hpar hp hpA' (by rw [← hsetA']; exact hA)
      (by rw [← hsetA']; exact houtA) hpB' (by rw [← hsetB']; exact hB)
      (by rw [← hsetB']; exact houtB)
  have hball : bandSystemSet c₀ a₀ ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall) := by
    rw [← hset₀]
    exact hp
  -- the cut at the four ports
  obtain ⟨k, τ, ε, lam, L, π, hcut, -, -⟩ := exists_isRibbonCut hp₀ hφ.2.2
    (hφ.disjoint_boundary.mono_left (image_subset_range _ _)) hco hcu he he hover hunder hball
  have hcut' : IsRibbonCut c₀ a₀ φ (fun _ => e) k τ ε lam L π := by
    have hfun : (![e, e, e, e] : Fin 4 → ℝ) = fun _ => e := by
      funext d
      fin_cases d <;> rfl
    rwa [hfun] at hcut
  -- the states of the first member
  obtain ⟨n', m', c', a', σ', hp', hB', he'⟩ := Tp.2
  obtain ⟨σ₀, hσ₀⟩ := hp₀.exists_bandEnds_eq hp' (hset₀.symm.trans hB') σ'
  -- the two smoothings
  obtain ⟨nA, mA, cA, aA, σA, hpA, hsetA, hendsA, hballA, hstA, hrunA, hrunA'⟩ :=
    hcut'.exists_param_smoothing hp₀ (.of_isOrientedBall hφ) 2 σ₀
  obtain ⟨nB, mB, cB, aB, σB, hpB, hsetB, hendsB, hballB, hstB, hrunB, hrunB'⟩ :=
    hcut'.exists_param_smoothing hp₀ (.of_isOrientedBall hφ) 3 σ₀
  have hTp : Tp = StatedTangle.ofParam hp₀ σ₀ :=
    Subtype.ext (Prod.ext hset₀ (he'.trans hσ₀.symm))
  have hTA : TA = StatedTangle.ofParam hpA σA := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · calc TA.1.1 = TA.1.1 \ φ '' standardBall ∪ TA.1.1 ∩ φ '' standardBall :=
            (sdiff_union_inter _ _).symm
        _ = bandSystemSet c₀ a₀ \ φ '' standardBall ∪
            φ '' (turnRibbon 2 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
              turnRibbon 3 0 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
            rw [← houtA, hset₀, hA, ribbonASmoothing_inter_standardBall]
        _ = bandSystemSet cA aA := hsetA.symm
    · exact heA.symm.trans (he'.trans (hσ₀.symm.trans hendsA.symm))
  have hTB : TB = StatedTangle.ofParam hpB σB := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · calc TB.1.1 = TB.1.1 \ φ '' standardBall ∪ TB.1.1 ∩ φ '' standardBall :=
            (sdiff_union_inter _ _).symm
        _ = bandSystemSet c₀ a₀ \ φ '' standardBall ∪
            φ '' (turnRibbon 3 2 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
              turnRibbon 0 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
            rw [← houtB, hset₀, hB, ribbonBSmoothing_inter_standardBall]
        _ = bandSystemSet cB aB := hsetB.symm
    · exact heB.symm.trans (he'.trans (hσ₀.symm.trans hendsB.symm))
  -- running along itself
  have hrefl : ∀ {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      IsTangleParam I (I.boundary S) c a → ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x,
      (core c a x s).1 ∉ I.boundary S → RunsAlongAt c a c a x s := by
    intro n m c a hc x s hs hbd
    refine RunsAlongAt.refl c a (mem_interior_coreDom hc.1 hs fun hmem => hbd ?_)
    rw [ModelWithCorners.boundary_of_boundaryless_right, ← RibbonSurgery.core_eq_elim] at hmem
    exact hmem.1
  -- running along through the first member
  have htrans : ∀ {n₁ m₁ n₂ m₂ : ℕ} {c₁ : Fin n₁ → ℝ × ℝ → S × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → S × ℝ}
      {c₂ : Fin n₂ → ℝ × ℝ → S × ℝ} {a₂ : Fin m₂ → ℝ × ℝ → S × ℝ},
      (∀ x, ∀ s ∈ coreDom (n := n₁) (m := m₁) x, core c₁ a₁ x s ∉ φ '' standardBall →
        (core c₁ a₁ x s).1 ∉ I.boundary S → RunsAlongAt c₁ a₁ c₀ a₀ x s) →
      (∀ x, ∀ s ∈ coreDom (n := n₀) (m := m₀) x, core c₀ a₀ x s ∉ φ '' standardBall →
        (core c₀ a₀ x s).1 ∉ I.boundary S → RunsAlongAt c₀ a₀ c₂ a₂ x s) →
      ∀ x, ∀ s ∈ coreDom (n := n₁) (m := m₁) x, core c₁ a₁ x s ∉ φ '' standardBall →
        (core c₁ a₁ x s).1 ∉ I.boundary S → RunsAlongAt c₁ a₁ c₂ a₂ x s := by
    intro n₁ m₁ n₂ m₂ c₁ a₁ c₂ a₂ h1 h2 x s hs hcore hbd
    refine (h1 x s hs hcore hbd).trans fun k' s' hs' hpt => ?_
    have hpt' : core c₀ a₀ k' s' = core c₁ a₁ x s := by
      rw [RibbonSurgery.core_eq_elim, RibbonSurgery.core_eq_elim]
      exact hpt
    exact h2 k' s' (interior_subset hs') (hpt' ▸ hcore) (hpt' ▸ hbd)
  -- the three members
  let D : Fin 3 → Σ n m : ℕ, (Fin n → ℝ × ℝ → S × ℝ) × (Fin m → ℝ × ℝ → S × ℝ) ×
      (Fin m → Bool → ℤˣ) :=
    ![⟨n₀, m₀, c₀, a₀, σ₀⟩, ⟨nA, mA, cA, aA, σA⟩, ⟨nB, mB, cB, aB, σB⟩]
  have hD : ∀ k, IsTangleParam I (I.boundary S) (D k).2.2.1 (D k).2.2.2.1 := by
    intro k
    fin_cases k
    exacts [hp₀, hpA, hpB]
  refine ⟨fun k => (D k).1, fun k => (D k).2.1, fun k => (D k).2.2.1, fun k => (D k).2.2.2.1,
    fun k => (D k).2.2.2.2, hD, hTp, hTA, hTB, isCrossStrip_or_of_strip hco he hover,
    isCrossStrip_or_of_strip hcu he hunder, fun k => ?_, fun k l => ?_, e, he, fun k => ?_⟩
  · fin_cases k
    · exact fun x s hs t ht hmem t' ht' => (hcut'.mem_ball_iff_core x s hs t' ht').2
        ((hcut'.mem_ball_iff_core x s hs t ht).1 hmem)
    · exact hballA
    · exact hballB
  · fin_cases k <;> fin_cases l
    · exact fun x s hs _ hbd => hrefl hp₀ x s hs hbd
    · exact hrunA'
    · exact hrunB'
    · exact hrunA
    · exact fun x s hs _ hbd => hrefl hpA x s hs hbd
    · exact htrans hrunA hrunB'
    · exact hrunB
    · exact htrans hrunB hrunA'
    · exact fun x s hs _ hbd => hrefl hpB x s hs hbd
  · fin_cases k
    · intro x s hs hcore
      obtain ⟨q, hq, hqt⟩ := exists_standing_of_strips hp₀ he hover hunder hball hs hcore
      exact ⟨q, hq, fun h => absurd rfl h, hqt⟩
    · intro x s hs hcore
      obtain ⟨q, hq, hq2, hqt⟩ := hstA x s hs hcore
      exact ⟨q, hq, fun _ => hq2, fun t ht => (hqt t ht).trans (by rw [hq2, zero_add])⟩
    · intro x s hs hcore
      obtain ⟨q, hq, hq2, hqt⟩ := hstB x s hs hcore
      exact ⟨q, hq, fun _ => hq2, fun t ht => (hqt t ht).trans (by rw [hq2, zero_add])⟩

/-- The three members of a skein triple with the ball `φ` have parametrisations
which run along each other at all parameters whose core point is outside the ball; the
transversals through the points of the ball lie in the ball; and the two ribbons of the
crossing are lengthwise pieces of the parametrisation of the first member. -/
theorem exists_param_runsAlong_of_isSkeinTriple [T2Space S] {o : Manifold.Orientation I S}
    {Tp TA TB : StatedSurfaceTangle I S} {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hpar : ∃ (n m : ℕ) (cl : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ),
      IsTangleParam I (I.boundary S) cl a ∧ Tp.1.1 = bandSystemSet cl a ∧
      (IsCrossStrip cl φ overRibbon ∨ IsArcCrossStrip a φ overRibbon) ∧
      (IsCrossStrip cl φ underRibbon ∨ IsArcCrossStrip a φ underRibbon))
    (hp : Tp.1.1 ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall))
    (hA : TA.1.1 ∩ φ '' standardBall = φ '' (ribbonASmoothing ∩ standardBall))
    (hB : TB.1.1 ∩ φ '' standardBall = φ '' (ribbonBSmoothing ∩ standardBall))
    (houtA : Tp.1.1 \ φ '' standardBall = TA.1.1 \ φ '' standardBall)
    (houtB : Tp.1.1 \ φ '' standardBall = TB.1.1 \ φ '' standardBall)
    (heA : Tp.1.2 = TA.1.2) (heB : Tp.1.2 = TB.1.2) :
    ∃ (n m : Fin 3 → ℕ) (c : ∀ k, Fin (n k) → ℝ × ℝ → S × ℝ)
      (a : ∀ k, Fin (m k) → ℝ × ℝ → S × ℝ) (σ : ∀ k, Fin (m k) → Bool → ℤˣ)
      (hc : ∀ k, IsTangleParam I (I.boundary S) (c k) (a k)),
      Tp = StatedTangle.ofParam (hc 0) (σ 0) ∧ TA = StatedTangle.ofParam (hc 1) (σ 1) ∧
      TB = StatedTangle.ofParam (hc 2) (σ 2) ∧
      (IsCrossStrip (c 0) φ overRibbon ∨ IsArcCrossStrip (a 0) φ overRibbon) ∧
      (IsCrossStrip (c 0) φ underRibbon ∨ IsArcCrossStrip (a 0) φ underRibbon) ∧
      (∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x, ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim (c k) (a k) x (s, t) ∈ φ '' standardBall →
        ∀ t' ∈ Icc (-1 : ℝ) 1, Sum.elim (c k) (a k) x (s, t') ∈ φ '' standardBall) ∧
      ∀ k l x, ∀ s ∈ coreDom (n := n k) (m := m k) x,
        core (c k) (a k) x s ∉ φ '' standardBall →
        (core (c k) (a k) x s).1 ∉ I.boundary S → RunsAlongAt (c k) (a k) (c l) (a l) x s := by
  obtain ⟨n, m, c, a, σ, hc, h1, h2, h3, h4, h5, h6, h7, -⟩ :=
    exists_param_runsAlong_standing_of_isSkeinTriple hφ hpar hp hA hB houtA houtB heA heB
  exact ⟨n, m, c, a, σ, hc, h1, h2, h3, h4, h5, h6, h7⟩

end StatedTangle

end Skein
