/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RibbonSurgery.PortLine

/-!
# The four strips of a port line

The parameters of the two ribbons of a crossing of a tangle, read from the four ports, form a
port line (`Skein.RibbonSurgery.IsPortLine`).  From each port the parameters run on, away from
the crossing, until they first meet a parameter of a ribbon or an end of an arc.  This file shows
that these four runs are the strips of a cut: a run which stops at a ribbon stops at another
port, from which the same run starts in the opposite direction; the runs have no common
parameters otherwise; and they cover the parameters outside the ribbons of the components which
carry a port.

## Main results

* `Skein.RibbonSurgery.IsPortLine.exists_cut`: the lengths and the returns of the four strips of
  a port line, with all clauses of `Skein.RibbonSurgery.IsRibbonCut` which speak of parameters.
-/

open Set

noncomputable section

namespace Skein

namespace RibbonSurgery

open KRel

variable {n m : ℕ} {k : Fin 4 → Fin n ⊕ Fin m} {τ ε lam : Fin 4 → ℝ}

/-! ### Parameters which are the same point -/

/-- Two parameters are the same point of the tangle exactly when they lie on one component and
differ by an integer, which is zero on an arc. -/
theorem sameParam_iff_exists_int {x x' : Fin n ⊕ Fin m} {s s' : ℝ} :
    SameParam x x' s s' ↔ x = x' ∧ ∃ z : ℤ, s' = s + z ∧ (x.isLeft ∨ z = 0) := by
  constructor
  · rintro ⟨rfl, rfl | ⟨hk, z, rfl⟩⟩
    · exact ⟨rfl, 0, by simp, Or.inr rfl⟩
    · exact ⟨rfl, z, rfl, Or.inl hk⟩
  · rintro ⟨rfl, z, rfl, hk | rfl⟩
    · exact ⟨rfl, Or.inr ⟨hk, z, rfl⟩⟩
    · exact ⟨rfl, Or.inl (by simp)⟩

/-- A parameter which is the same point of the tangle as a parameter of a component is a
parameter of its component. -/
theorem _root_.Skein.KRel.SameParam.mem_coreDom {x x' : Fin n ⊕ Fin m} {s s' : ℝ}
    (h : SameParam x x' s s') (hs' : s' ∈ coreDom (n := n) (m := m) x') :
    s ∈ coreDom (n := n) (m := m) x := by
  obtain ⟨rfl, rfl | ⟨hk, z, rfl⟩⟩ := h
  · exact hs'
  · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hk
    exact mem_univ _

/-- On an arc, parameters which are the same point of the tangle are equal. -/
theorem _root_.Skein.KRel.SameParam.eq_of_inr {j : Fin m} {x' : Fin n ⊕ Fin m} {s s' : ℝ}
    (h : SameParam (Sum.inr j) x' s s') : s = s' := by
  obtain ⟨-, h | ⟨hk, -⟩⟩ := h
  · exact h
  · exact absurd hk (by simp)

/-- On a closed component, parameters which differ by an integer are the same point of the
tangle. -/
theorem sameParam_add_intCast (i : Fin n) (s : ℝ) (z : ℤ) :
    SameParam (m := m) (Sum.inl i) (Sum.inl i) s (s + z) :=
  ⟨rfl, Or.inr ⟨rfl, z, rfl⟩⟩

/-! ### The parameters of the ribbons -/

/-- Membership in the parameters of the ribbons, spelled out. -/
theorem mem_ribbonParams_iff {x : Fin n ⊕ Fin m} {s : ℝ} :
    s ∈ ribbonParams k τ ε lam x ↔
      ∃ d, ∃ r ∈ Icc (-3 : ℝ) 3, SameParam x (k d) s (portParam τ ε lam d r) :=
  Iff.rfl

/-- In `Fin 4`, the opposite of a port is another port. -/
theorem port_add_two_ne (d : Fin 4) : d + 2 ≠ d := by
  revert d
  decide

/-- The parameter of a ribbon is an affine function of the distance. -/
theorem portParam_add (τ ε lam : Fin 4 → ℝ) (d : Fin 4) (r u : ℝ) :
    portParam τ ε lam d (r + u) = portParam τ ε lam d r + ε d * (lam d * u) := by
  unfold portParam
  ring

/-- The parameters of a strip, read from the point where the ribbon leaves the ball. -/
theorem add_mul_eq_portParam_three (τ ε lam : Fin 4 → ℝ) (d : Fin 4) (ξ : ℝ) :
    τ d + ε d * ξ = portParam τ ε lam d 3 + ε d * (ξ - 3 * lam d / 4) := by
  unfold portParam
  ring

/-- The parameters of a ribbon depend continuously on the distance. -/
theorem continuous_portParam (τ ε lam : Fin 4 → ℝ) (d : Fin 4) :
    Continuous (portParam τ ε lam d) := by
  unfold portParam
  fun_prop

namespace IsPortLine

variable (h : IsPortLine k τ ε lam)
include h

/-- A direction is `1` or `-1`. -/
theorem eps_eq (d : Fin 4) : ε d = 1 ∨ ε d = -1 :=
  eq_or_eq_neg_of_abs_eq (h.abs_eps d)

/-- The square of a direction is `1`. -/
theorem eps_mul_eps (d : Fin 4) : ε d * ε d = 1 := by
  rcases h.eps_eq d with h1 | h1 <;> rw [h1] <;> norm_num

/-- The ribbon through the opposite port is the same ribbon, read backwards. -/
theorem portParam_add_two (d : Fin 4) (r : ℝ) :
    portParam τ ε lam (d + 2) r = portParam τ ε lam d (-r) := by
  unfold portParam
  rw [h.tau_add, h.eps_add, h.lam_add]
  ring

/-- The parameters of a ribbon are parameters of its component. -/
theorem portParam_mem_coreDom (d : Fin 4) {r : ℝ} (hr : r ∈ Icc (-3 : ℝ) 3) :
    portParam τ ε lam d r ∈ coreDom (n := n) (m := m) (k d) := by
  rcases hk : k d with i | j
  · exact mem_univ _
  · exact Ioo_subset_Icc_self (h.mem_Ioo d j hk r hr)

omit h in
/-- A parameter which is the same point of the tangle as a parameter of a ribbon is a parameter
of a ribbon. -/
theorem _root_.Skein.RibbonSurgery.mem_ribbonParams_of_sameParam {x x' : Fin n ⊕ Fin m}
    {s s' : ℝ} (hsame : SameParam x x' s s') (hs' : s' ∈ ribbonParams k τ ε lam x') :
    s ∈ ribbonParams k τ ε lam x := by
  obtain ⟨d, r, hr, hsame'⟩ := mem_ribbonParams_iff.1 hs'
  exact ⟨d, r, hr, hsame.trans hsame'⟩

omit h in
/-- The parameters of a ribbon are parameters of the ribbons. -/
theorem _root_.Skein.RibbonSurgery.portParam_mem_ribbonParams (k : Fin 4 → Fin n ⊕ Fin m)
    (τ ε lam : Fin 4 → ℝ) (d : Fin 4) {r : ℝ} (hr : r ∈ Icc (-3 : ℝ) 3) :
    portParam τ ε lam d r ∈ ribbonParams k τ ε lam (k d) :=
  ⟨d, r, hr, SameParam.rfl⟩

/-- On an arc the parameters of the ribbons are not ends. -/
theorem mem_Ioo_of_mem_ribbonParams {j : Fin m} {s : ℝ}
    (hs : s ∈ ribbonParams k τ ε lam (Sum.inr j)) : s ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨d, r, hr, hsame⟩ := mem_ribbonParams_iff.1 hs
  rw [hsame.eq_of_inr]
  exact h.mem_Ioo d j hsame.1.symm r hr

/-- A ribbon on a closed component is shorter than the component. -/
theorem six_mul_lam_lt_one {d : Fin 4} {i : Fin n} (hk : k d = Sum.inl i) : 6 * lam d < 1 := by
  by_contra hcon
  have hlam := h.lam_pos d
  have hr' : -3 + 1 / lam d ∈ Icc (-3 : ℝ) 3 := by
    have : 1 / lam d ≤ 6 := by
      rw [div_le_iff₀ hlam]
      linarith
    exact ⟨by have := one_div_pos.2 hlam; linarith, by linarith⟩
  have hsame : SameParam (k d) (k d) (portParam τ ε lam d (-3))
      (portParam τ ε lam d (-3 + 1 / lam d)) := by
    rw [portParam_add, hk]
    have he : ε d * (lam d * (1 / lam d)) = ε d := by
      field_simp
    rw [he]
    rcases h.eps_eq d with h1 | h1
    · simpa [h1] using sameParam_add_intCast (m := m) i (portParam τ ε lam d (-3)) 1
    · simpa [h1] using sameParam_add_intCast (m := m) i (portParam τ ε lam d (-3)) (-1)
  rcases h.inj d d (-3) (-3 + 1 / lam d) ⟨le_rfl, by norm_num⟩ hr' hsame with ⟨-, h1⟩ | ⟨h1, -⟩
  · have := one_div_pos.2 hlam
    linarith
  · exact port_add_two_ne d h1.symm

/-! ### The ribbons are closed, and they end at the ports -/

omit h in
/-- The parameters of a component which are points of one ribbon form a closed set. -/
theorem _root_.Skein.RibbonSurgery.isClosed_setOf_sameParam_portParam
    (k : Fin 4 → Fin n ⊕ Fin m) (τ ε lam : Fin 4 → ℝ) (x : Fin n ⊕ Fin m) (d : Fin 4) :
    IsClosed {s | ∃ r ∈ Icc (-3 : ℝ) 3, SameParam x (k d) s (portParam τ ε lam d r)} := by
  by_cases hx : x = k d
  · have hK : IsCompact (portParam τ ε lam d '' Icc (-3 : ℝ) 3) :=
      isCompact_Icc.image (continuous_portParam τ ε lam d)
    have hZ : IsClosed {w : ℝ | ∃ z : ℤ, w = z ∧ (x.isLeft ∨ z = 0)} := by
      by_cases hl : x.isLeft
      · have hset : {w : ℝ | ∃ z : ℤ, w = z ∧ (x.isLeft ∨ z = 0)} = range ((↑) : ℤ → ℝ) := by
          ext w
          constructor
          · rintro ⟨z, rfl, -⟩
            exact ⟨z, rfl⟩
          · rintro ⟨z, rfl⟩
            exact ⟨z, rfl, Or.inl hl⟩
        rw [hset]
        exact Int.isClosedEmbedding_coe_real.isClosed_range
      · have hset : {w : ℝ | ∃ z : ℤ, w = z ∧ (x.isLeft ∨ z = 0)} = {0} := by
          ext w
          constructor
          · rintro ⟨z, rfl, hl' | rfl⟩
            · exact absurd hl' hl
            · simp
          · rintro rfl
            exact ⟨0, by simp, Or.inr rfl⟩
        rw [hset]
        exact isClosed_singleton
    convert hZ.add_left_of_isCompact hK using 1
    ext s
    constructor
    · rintro ⟨r, hr, hsame⟩
      obtain ⟨-, z, hz, hl⟩ := sameParam_iff_exists_int.1 hsame
      exact ⟨_, ⟨r, hr, rfl⟩, _, ⟨-z, rfl, hl.imp_right (by simp)⟩, by rw [hz]; push_cast; ring⟩
    · rintro ⟨_, ⟨r, hr, rfl⟩, _, ⟨z, rfl, hl⟩, rfl⟩
      exact ⟨r, hr, sameParam_iff_exists_int.2
        ⟨hx, -z, by push_cast; ring, hl.imp_right (by simp)⟩⟩
  · convert isClosed_empty
    ext s
    refine ⟨fun hs => ?_, fun hs => absurd hs (notMem_empty s)⟩
    obtain ⟨r, -, hsame⟩ := hs
    exact hx hsame.1

omit h in
/-- The parameters of a component which are points of the ribbons form a closed set. -/
theorem _root_.Skein.RibbonSurgery.isClosed_ribbonParams (k : Fin 4 → Fin n ⊕ Fin m)
    (τ ε lam : Fin 4 → ℝ) (x : Fin n ⊕ Fin m) : IsClosed (ribbonParams k τ ε lam x) := by
  have hset : ribbonParams k τ ε lam x =
      ⋃ d, {s | ∃ r ∈ Icc (-3 : ℝ) 3, SameParam x (k d) s (portParam τ ε lam d r)} := by
    ext s
    simp [mem_ribbonParams_iff]
  rw [hset]
  exact isClosed_iUnion_of_finite fun d => isClosed_setOf_sameParam_portParam k τ ε lam x d

/-- **A ribbon ends at a port.**  A parameter of the ribbons which is approached, in the
direction `σ`, by parameters off the ribbons is the point where a ribbon leaves the ball through
a port of direction `σ`. -/
theorem exists_portParam_three_of_forall_exists_notMem {x : Fin n ⊕ Fin m} {u σ : ℝ}
    (hσ : |σ| = 1) (hu : u ∈ ribbonParams k τ ε lam x)
    (hlim : ∀ δ > 0, ∃ ζ ∈ Ioo 0 δ, u + σ * ζ ∉ ribbonParams k τ ε lam x) :
    ∃ d, ε d = σ ∧ SameParam x (k d) u (portParam τ ε lam d 3) := by
  -- the parameter, read from the port of direction `σ` of its ribbon
  obtain ⟨d, r, hr, hε, hsame⟩ : ∃ d, ∃ r ∈ Icc (-3 : ℝ) 3, ε d = σ ∧
      SameParam x (k d) u (portParam τ ε lam d r) := by
    obtain ⟨d, r, hr, hsame⟩ := mem_ribbonParams_iff.1 hu
    have hopp : SameParam x (k (d + 2)) u (portParam τ ε lam (d + 2) (-r)) := by
      rw [h.k_add, h.portParam_add_two, neg_neg]
      exact hsame
    have hr' : -r ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    rcases h.eps_eq d with h1 | h1 <;> rcases eq_or_eq_neg_of_abs_eq hσ with h2 | h2
    · exact ⟨d, r, hr, by rw [h1, h2], hsame⟩
    · exact ⟨d + 2, -r, hr', by rw [h.eps_add, h1, h2], hopp⟩
    · exact ⟨d + 2, -r, hr', by rw [h.eps_add, h1, h2, neg_neg], hopp⟩
    · exact ⟨d, r, hr, by rw [h1, h2], hsame⟩
  refine ⟨d, hε, ?_⟩
  have hlam := h.lam_pos d
  have hr3 : r = 3 := by
    by_contra hne
    have hlt : r < 3 := lt_of_le_of_ne hr.2 hne
    obtain ⟨ζ, hζ, hnot⟩ := hlim (lam d * (3 - r)) (mul_pos hlam (by linarith))
    apply hnot
    refine mem_ribbonParams_of_sameParam (hsame.add_right (σ * ζ)) ?_
    have he : portParam τ ε lam d r + σ * ζ = portParam τ ε lam d (r + ζ / lam d) := by
      rw [portParam_add, hε]
      field_simp
    rw [he]
    have h1 : 0 < ζ / lam d := div_pos hζ.1 hlam
    have h2 : ζ / lam d < 3 - r := by
      rw [div_lt_iff₀ hlam]
      linarith [hζ.2]
    exact portParam_mem_ribbonParams k τ ε lam d ⟨by linarith [hr.1], by linarith⟩
  rw [← hr3]
  exact hsame

/-- **Beyond a port the ribbons stop.**  The parameters just beyond the point where a ribbon
leaves the ball are not parameters of the ribbons. -/
theorem exists_pos_forall_notMem (d : Fin 4) :
    ∃ δ > 0, ∀ η ∈ Ioo 0 δ,
      portParam τ ε lam d 3 + ε d * η ∉ ribbonParams k τ ε lam (k d) := by
  have hlam := h.lam_pos d
  -- the ribbon of the port itself
  have hown : ∃ δ > 0, ∀ η ∈ Ioo 0 δ, ¬ ∃ r ∈ Icc (-3 : ℝ) 3,
      SameParam (k d) (k d) (portParam τ ε lam d 3 + ε d * η) (portParam τ ε lam d r) := by
    have key : ∀ η, 0 < η → ∀ r ∈ Icc (-3 : ℝ) 3, ∀ z : ℤ,
        portParam τ ε lam d r = portParam τ ε lam d 3 + ε d * η + z →
        z ≠ 0 ∧ (|z| : ℝ) ≤ η + 6 * lam d := by
      intro η hη r hr z hz
      have h3 : portParam τ ε lam d r = portParam τ ε lam d 3 + ε d * (lam d * (r - 3)) := by
        rw [← portParam_add]
        ring_nf
      have h4 : (z : ℝ) * ε d = -(η + lam d * (3 - r)) := by
        have : (z : ℝ) = ε d * (lam d * (r - 3)) - ε d * η := by linarith
        rw [this]
        linear_combination (lam d * (r - 3) - η) * h.eps_mul_eps d
      have h5 : 0 < η + lam d * (3 - r) := by
        have := mul_nonneg hlam.le (by linarith [hr.2] : (0 : ℝ) ≤ 3 - r)
        linarith
      refine ⟨fun h0 => ?_, ?_⟩
      · rw [h0] at h4
        simp only [Int.cast_zero, zero_mul] at h4
        linarith
      · have h6 : |(z : ℝ)| = η + lam d * (3 - r) := by
          have : |(z : ℝ) * ε d| = η + lam d * (3 - r) := by
            rw [h4, abs_neg, abs_of_pos h5]
          rwa [abs_mul, h.abs_eps d, mul_one] at this
        rw [h6]
        nlinarith [hr.1]
    rcases hk : k d with i | j
    · have h6 := h.six_mul_lam_lt_one hk
      refine ⟨1 - 6 * lam d, by linarith, ?_⟩
      rintro η hη ⟨r, hr, hsame⟩
      obtain ⟨-, z, hz, -⟩ := sameParam_iff_exists_int.1 hsame
      obtain ⟨hz0, hzle⟩ := key η hη.1 r hr z hz
      have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by
        have := Int.one_le_abs hz0
        exact_mod_cast this
      linarith [hη.2]
    · refine ⟨1, one_pos, ?_⟩
      rintro η hη ⟨r, hr, hsame⟩
      obtain ⟨-, z, hz, hl⟩ := sameParam_iff_exists_int.1 hsame
      obtain ⟨hz0, -⟩ := key η hη.1 r hr z hz
      rcases hl with hl | hl
      · simp at hl
      · exact hz0 hl
  -- every ribbon
  have hall : ∀ d', ∃ δ > 0, ∀ η ∈ Ioo 0 δ, ¬ ∃ r ∈ Icc (-3 : ℝ) 3,
      SameParam (k d) (k d') (portParam τ ε lam d 3 + ε d * η) (portParam τ ε lam d' r) := by
    intro d'
    by_cases h1 : d' = d
    · rw [h1]
      exact hown
    by_cases h2 : d' = d + 2
    · obtain ⟨δ, hδ, hfree⟩ := hown
      refine ⟨δ, hδ, ?_⟩
      rintro η hη ⟨r, hr, hsame⟩
      rw [h2, h.k_add, h.portParam_add_two] at hsame
      exact hfree η hη ⟨-r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, hsame⟩
    · have hnot : portParam τ ε lam d 3 ∉ {s | ∃ r ∈ Icc (-3 : ℝ) 3,
          SameParam (k d) (k d') s (portParam τ ε lam d' r)} := by
        rintro ⟨r, hr, hsame⟩
        rcases h.inj d d' 3 r ⟨by norm_num, le_rfl⟩ hr hsame with ⟨h3, -⟩ | ⟨h3, -⟩
        · exact h1 h3.symm
        · exact h2 h3
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
        (isClosed_setOf_sameParam_portParam k τ ε lam (k d) d').isOpen_compl _ hnot
      refine ⟨δ, hδ, fun η hη hmem => ?_⟩
      refine hball (?_ : portParam τ ε lam d 3 + ε d * η ∈ Metric.ball _ δ) hmem
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, h.abs_eps d, one_mul,
        abs_of_pos hη.1]
      exact hη.2
  choose δ hδ hfree using hall
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δ, (Finset.lt_inf'_iff _).2 fun d' _ => hδ d',
    ?_⟩
  rintro η hη hmem
  obtain ⟨d', r, hr, hsame⟩ := mem_ribbonParams_iff.1 hmem
  exact hfree d' η ⟨hη.1, lt_of_lt_of_le hη.2 (Finset.inf'_le δ (Finset.mem_univ d'))⟩
    ⟨r, hr, hsame⟩

/-! ### The run from a port -/

/-- **The run from a port.**  From the point where a ribbon leaves the ball through a port, the
parameters run on in the direction of the port, off the ribbons and inside their component, for
a positive length `ℓ`, and then stop: at an end of an arc, or at the point where a ribbon leaves
the ball through a port of the opposite direction. -/
theorem exists_run (d : Fin 4) :
    ∃ ℓ > 0, ∃ o : Option (Fin 4),
      (∀ η ∈ Ioo 0 ℓ, portParam τ ε lam d 3 + ε d * η ∉ ribbonParams k τ ε lam (k d) ∧
        ∀ j, k d = Sum.inr j → portParam τ ε lam d 3 + ε d * η ∈ Ioo (0 : ℝ) 1) ∧
      (o = none → ∃ j, k d = Sum.inr j ∧
        (portParam τ ε lam d 3 + ε d * ℓ = 0 ∨ portParam τ ε lam d 3 + ε d * ℓ = 1)) ∧
      ∀ d', o = some d' → ε d' = -ε d ∧
        SameParam (k d) (k d') (portParam τ ε lam d 3 + ε d * ℓ) (portParam τ ε lam d' 3) := by
  have h3 : (3 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, le_rfl⟩
  have hpB : portParam τ ε lam d 3 ∈ ribbonParams k τ ε lam (k d) :=
    portParam_mem_ribbonParams k τ ε lam d h3
  obtain ⟨δ, hδ, hfree⟩ := h.exists_pos_forall_notMem d
  by_cases hZ : {η | 0 < η ∧
      portParam τ ε lam d 3 + ε d * η ∈ ribbonParams k τ ε lam (k d)}.Nonempty
  · -- the run stops at a ribbon
    have hZsub : {η | 0 < η ∧ portParam τ ε lam d 3 + ε d * η ∈ ribbonParams k τ ε lam (k d)} ⊆
        Ici δ := fun η hη => by
      by_contra hlt
      exact hfree η ⟨hη.1, not_le.1 hlt⟩ hη.2
    have hZeq : {η | 0 < η ∧ portParam τ ε lam d 3 + ε d * η ∈ ribbonParams k τ ε lam (k d)} =
        Ici δ ∩ (fun η => portParam τ ε lam d 3 + ε d * η) ⁻¹' ribbonParams k τ ε lam (k d) := by
      ext η
      exact ⟨fun hη => ⟨hZsub hη, hη.2⟩, fun hη => ⟨lt_of_lt_of_le hδ hη.1, hη.2⟩⟩
    have hZcl : IsClosed {η | 0 < η ∧
        portParam τ ε lam d 3 + ε d * η ∈ ribbonParams k τ ε lam (k d)} := by
      rw [hZeq]
      exact isClosed_Ici.inter ((isClosed_ribbonParams k τ ε lam (k d)).preimage (by fun_prop))
    have hbdd : BddBelow {η | 0 < η ∧
        portParam τ ε lam d 3 + ε d * η ∈ ribbonParams k τ ε lam (k d)} :=
      ⟨δ, fun η hη => hZsub hη⟩
    have hℓ := hZcl.csInf_mem hZ hbdd
    set ℓ := sInf {η | 0 < η ∧
      portParam τ ε lam d 3 + ε d * η ∈ ribbonParams k τ ε lam (k d)} with hℓdef
    have hfreeℓ : ∀ η ∈ Ioo 0 ℓ,
        portParam τ ε lam d 3 + ε d * η ∉ ribbonParams k τ ε lam (k d) := fun η hη hmem =>
      absurd (csInf_le hbdd (show η ∈ {η | 0 < η ∧
        portParam τ ε lam d 3 + ε d * η ∈ ribbonParams k τ ε lam (k d)} from ⟨hη.1, hmem⟩))
        (not_le.2 hη.2)
    -- the stop is a port
    obtain ⟨d', hε', hsame⟩ := h.exists_portParam_three_of_forall_exists_notMem (σ := -ε d)
      (by rw [abs_neg]; exact h.abs_eps d) hℓ.2 (by
        intro δ' hδ'
        have hmin : 0 < min δ' ℓ := lt_min hδ' hℓ.1
        refine ⟨min δ' ℓ / 2, ⟨by linarith, by linarith [min_le_left δ' ℓ]⟩, ?_⟩
        have he : portParam τ ε lam d 3 + ε d * ℓ + -ε d * (min δ' ℓ / 2) =
            portParam τ ε lam d 3 + ε d * (ℓ - min δ' ℓ / 2) := by ring
        rw [he]
        exact hfreeℓ _ ⟨by linarith [min_le_right δ' ℓ], by linarith⟩)
    refine ⟨ℓ, hℓ.1, some d', fun η hη => ⟨hfreeℓ η hη, fun j hj => ?_⟩, by simp,
      fun d'' hd'' => ?_⟩
    · -- on an arc the run stays inside
      have h1 : portParam τ ε lam d 3 ∈ Ioo (0 : ℝ) 1 := h.mem_Ioo d j hj 3 h3
      have h2 : portParam τ ε lam d 3 + ε d * ℓ ∈ Ioo (0 : ℝ) 1 :=
        h.mem_Ioo_of_mem_ribbonParams (j := j) (by rw [← hj]; exact hℓ.2)
      rcases h.eps_eq d with h4 | h4 <;> rw [h4] at h2 ⊢ <;> constructor <;>
        linarith [hη.1, hη.2, h1.1, h1.2, h2.1, h2.2]
    · obtain rfl : d' = d'' := by simpa using hd''
      exact ⟨hε', hsame⟩
  · -- the run stops at an end of an arc
    have hfreeAll : ∀ η, 0 < η →
        portParam τ ε lam d 3 + ε d * η ∉ ribbonParams k τ ε lam (k d) := fun η hη hmem =>
      hZ ⟨η, hη, hmem⟩
    rcases hk : k d with i | j
    · -- a closed component: the run comes back to its ribbon
      exfalso
      refine hfreeAll 1 one_pos (mem_ribbonParams_of_sameParam (x' := k d) ?_ hpB)
      rw [hk, mul_one]
      rcases h.eps_eq d with h1 | h1
      · rw [h1]
        simpa using (sameParam_add_intCast (m := m) i (portParam τ ε lam d 3) 1).symm
      · rw [h1]
        simpa using (sameParam_add_intCast (m := m) i (portParam τ ε lam d 3) (-1)).symm
    · have h1 : portParam τ ε lam d 3 ∈ Ioo (0 : ℝ) 1 := h.mem_Ioo d j hk 3 h3
      rcases h.eps_eq d with h4 | h4
      · refine ⟨1 - portParam τ ε lam d 3, by linarith [h1.2], none,
          fun η hη => ⟨?_, fun j' _ => ?_⟩, fun _ => ⟨j, rfl, Or.inr (by rw [h4]; ring)⟩,
          by simp⟩
        · rw [← hk]
          exact hfreeAll η hη.1
        · rw [h4]
          constructor <;> linarith [hη.1, hη.2, h1.1, h1.2]
      · refine ⟨portParam τ ε lam d 3, h1.1, none,
          fun η hη => ⟨?_, fun j' _ => ?_⟩, fun _ => ⟨j, rfl, Or.inl (by rw [h4]; ring)⟩,
          by simp⟩
        · rw [← hk]
          exact hfreeAll η hη.1
        · rw [h4]
          constructor <;> linarith [hη.1, hη.2, h1.1, h1.2]

end IsPortLine

/-! ### The runs from the four ports -/

/-- **The runs from the four ports** of a port line.  The run from the port `d` starts at the
point where the ribbon leaves the ball through the port and goes on, in the direction of the
port, for the length `ℓ d`.  Before it stops it is off the ribbons and, on an arc, off the ends
of the arc.  It stops at an end of an arc (`π d = none`), or at the point where a ribbon leaves
the ball through a port `d'` of the opposite direction (`π d = some d'`); the run from `d'` is
then the same run backwards. -/
structure IsRunSystem (k : Fin 4 → Fin n ⊕ Fin m) (τ ε lam ℓ : Fin 4 → ℝ)
    (π : Fin 4 → Option (Fin 4)) : Prop where
  /-- The runs have positive lengths. -/
  pos : ∀ d, 0 < ℓ d
  /-- Before it stops a run is off the ribbons. -/
  notMem : ∀ d, ∀ η ∈ Ioo 0 (ℓ d),
    portParam τ ε lam d 3 + ε d * η ∉ ribbonParams k τ ε lam (k d)
  /-- Before it stops a run on an arc is off the ends of the arc. -/
  mem_Ioo : ∀ d j, k d = Sum.inr j → ∀ η ∈ Ioo 0 (ℓ d),
    portParam τ ε lam d 3 + ε d * η ∈ Ioo (0 : ℝ) 1
  /-- A run which does not come back to the ribbons stops at an end of an arc. -/
  terminal : ∀ d, π d = none → ∃ j, k d = Sum.inr j ∧
    (portParam τ ε lam d 3 + ε d * ℓ d = 0 ∨ portParam τ ε lam d 3 + ε d * ℓ d = 1)
  /-- A run which comes back to the ribbons stops where a ribbon leaves the ball through a port
  of the opposite direction, and the run from that port is the same run backwards. -/
  returns : ∀ d d', π d = some d' → ε d' = -ε d ∧ π d' = some d ∧ ℓ d' = ℓ d ∧
    SameParam (k d) (k d') (portParam τ ε lam d 3 + ε d * ℓ d) (portParam τ ε lam d' 3)

/-- **The runs from the four ports exist.**  The runs from the four ports of a port line, each
up to its first stop, form a system of runs: a run which stops at a port is the run from that
port backwards. -/
theorem IsPortLine.exists_isRunSystem (h : IsPortLine k τ ε lam) :
    ∃ (ℓ : Fin 4 → ℝ) (π : Fin 4 → Option (Fin 4)), IsRunSystem k τ ε lam ℓ π := by
  choose ℓ hℓ π hfree hnone hsome using h.exists_run
  have h3 : (3 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, le_rfl⟩
  -- the run from the port of return, read from the port of departure
  have hback : ∀ d d', π d = some d' → ∀ η, SameParam (k d') (k d)
      (portParam τ ε lam d' 3 + ε d' * η) (portParam τ ε lam d 3 + ε d * (ℓ d - η)) := by
    intro d d' hd η
    obtain ⟨hε, hsame⟩ := hsome d d' hd
    have hs := hsame.symm.add_right (ε d' * η)
    have he : portParam τ ε lam d 3 + ε d * ℓ d + ε d' * η =
        portParam τ ε lam d 3 + ε d * (ℓ d - η) := by
      rw [hε]
      ring
    rwa [he] at hs
  -- the two runs have the same length
  have hlen : ∀ d d', π d = some d' → ℓ d' = ℓ d := by
    intro d d' hd
    have hk : k d' = k d := (hsome d d' hd).2.1.symm
    rcases lt_trichotomy (ℓ d') (ℓ d) with hlt | heq | hgt
    · exfalso
      have hs := hback d d' hd (ℓ d')
      have hf := hfree d (ℓ d - ℓ d') ⟨by linarith, by linarith [hℓ d']⟩
      rcases hπ : π d' with _ | d''
      · obtain ⟨j, hj, hend⟩ := hnone d' hπ
        have hmem := hf.2 j (by rw [← hk]; exact hj)
        have heq : portParam τ ε lam d' 3 + ε d' * ℓ d' =
            portParam τ ε lam d 3 + ε d * (ℓ d - ℓ d') := by
          rw [hj] at hs
          exact hs.eq_of_inr
        rw [heq] at hend
        rcases hend with h0 | h1
        · linarith [hmem.1]
        · linarith [hmem.2]
      · exact hf.1 (mem_ribbonParams_of_sameParam (hs.symm.trans (hsome d' d'' hπ).2)
          (portParam_mem_ribbonParams k τ ε lam d'' h3))
    · exact heq
    · exfalso
      have hs := hback d d' hd (ℓ d)
      rw [sub_self, mul_zero, add_zero] at hs
      exact (hfree d' (ℓ d) ⟨hℓ d, hgt⟩).1 (mem_ribbonParams_of_sameParam hs
        (portParam_mem_ribbonParams k τ ε lam d h3))
  -- the run from the port of return comes back to the port of departure
  have hsymm : ∀ d d', π d = some d' → π d' = some d := by
    intro d d' hd
    have hk : k d' = k d := (hsome d d' hd).2.1.symm
    have hs := hback d d' hd (ℓ d)
    rw [sub_self, mul_zero, add_zero] at hs
    rcases hπ : π d' with _ | d''
    · exfalso
      obtain ⟨j, hj, hend⟩ := hnone d' hπ
      rw [hlen d d' hd] at hend
      have heq : portParam τ ε lam d' 3 + ε d' * ℓ d = portParam τ ε lam d 3 := by
        rw [hj] at hs
        exact hs.eq_of_inr
      rw [heq] at hend
      have hmem := h.mem_Ioo d j (by rw [← hk]; exact hj) 3 h3
      rcases hend with h0 | h1
      · linarith [hmem.1]
      · linarith [hmem.2]
    · have hsame'' := (hsome d' d'' hπ).2
      rw [hlen d d' hd] at hsame''
      rcases h.inj d d'' 3 3 h3 h3 (hs.symm.trans hsame'') with ⟨h1, -⟩ | ⟨-, h1⟩
      · rw [h1]
      · norm_num at h1
  exact ⟨ℓ, π, hℓ, fun d η hη => (hfree d η hη).1, fun d j hj η hη => (hfree d η hη).2 j hj,
    hnone, fun d d' hd => ⟨(hsome d d' hd).1, hsymm d d' hd, hlen d d' hd, (hsome d d' hd).2⟩⟩

end RibbonSurgery

end Skein
