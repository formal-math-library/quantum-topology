/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.Param
import Canon.Lemmas.Skein.BigonWallExchange.FreeRegion
import Canon.Lemmas.Skein.BigonRules.CollarAgree
import Canon.Lemmas.Skein.Wall.ArcLengthwise
import Canon.Lemmas.Skein.Wall.GermOfTangle

/-!
# The cap in the collar of the second germ of an exchange of states

The second system of the parametrised form of an exchange of states at a wall of the strip
(`Skein.Bigon.IsExchangeParam`) has the standard cap as an affine window of one of its
components.  Here this window is followed into the collar at the time `1` of the germ of the
system, its arcs reparametrised lengthwise: for every small width the cap is a window of the
same component of the collar, the squeeze onto the middle third of the standard cap, run
through by a smooth monotone or antitone cap parameter; and the collar has no other core point
in the squeeze of the part `x₀ ≤ 231/100` of the half-ball of the picture.

## Main statements

* `Skein.Bigon.IsExchangeParam.exists_window`: the window of the cap in the second system, as
  an interval of parameters with a cap parameter.
* `Skein.Bigon.IsExchangeParam.exists_collar_window`: the window of the cap in the collar.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {r : Bool} {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f q : ℝ → ℝ}
  {n₁ m₁ n₃ m₃ : ℕ} {c₁ : Fin n₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₁ : Fin m₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {c₃ : Fin n₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₃ : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ju jl : Fin m₁} {eu el : Bool}
  {μu μl : ℝ} {k₃ : Fin n₃ ⊕ Fin m₃} {s₀ w : ℝ}

/-- Along the window of an exchange parametrisation the cap parameter stays in
`[-9/10, 9/10]`. -/
theorem IsExchangeParam.capParam_mem
    (hx : IsExchangeParam r ψ f q c₁ a₁ c₃ a₃ ju jl eu el μu μl k₃ s₀ w) {x : ℝ}
    (hx0 : x ∈ Icc (0 : ℝ) 1) : q x ∈ Icc (-(9 / 10) : ℝ) (9 / 10) := by
  have hmono : Monotone q := (strictMono_of_deriv_pos hx.deriv_pos).monotone
  exact ⟨hx.left ▸ hmono hx0.1, hx.right ▸ hmono hx0.2⟩

/-- The window of the cap of an exchange parametrisation is run through injectively. -/
theorem IsExchangeParam.window_injOn
    (hx : IsExchangeParam r ψ f q c₁ a₁ c₃ a₃ ju jl eu el μu μl k₃ s₀ w) {x x' : ℝ}
    (hx0 : x ∈ Icc (0 : ℝ) 1) (hx1 : x' ∈ Icc (0 : ℝ) 1)
    (h : Sum.elim c₃ a₃ k₃ (s₀ + w * x, 0) = Sum.elim c₃ a₃ k₃ (s₀ + w * x', 0)) : x = x' := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsq : ∀ y ∈ Icc (0 : ℝ) 1, q y ^ 2 ≤ 3 / 2 := fun y hy => by
    obtain ⟨h1, h2⟩ := hx.capParam_mem hy
    nlinarith
  rw [hx.window x hx0 0 h0, hx.window x' hx1 0 h0] at h
  have h1 := injOn_capPiece hx.strand.chart.2.2.1 hx.strand.height.2 hx.deriv_pos
    (show ((x, 0) : ℝ × ℝ) ∈ {p : ℝ × ℝ | q p.1 ^ 2 ≤ 3 / 2 ∧ p.2 ∈ Icc (-1 : ℝ) 1} from
      ⟨hsq x hx0, h0⟩)
    (show ((x', 0) : ℝ × ℝ) ∈ {p : ℝ × ℝ | q p.1 ^ 2 ≤ 3 / 2 ∧ p.2 ∈ Icc (-1 : ℝ) 1} from
      ⟨hsq x' hx1, h0⟩) h
  exact (Prod.mk.inj h1).1

/-- **The window of the cap in the second system of an exchange parametrisation.**  There is an
interval `[u₀, u₁]` of interior parameters of the component `k₃` along which the band is the
standard cap at the cap parameter `ρ u`, where `ρ` is a smooth function with nowhere vanishing
derivative, increasing from `-9/10` to `9/10` or decreasing from `9/10` to `-9/10` along the
interval; a core point of the system in the part `x₀ ≤ 231/100` of the half-ball is a point of
the window; and the window is shorter than the period of a closed component. -/
theorem IsExchangeParam.exists_window
    (hx : IsExchangeParam r ψ f q c₁ a₁ c₃ a₃ ju jl eu el μu μl k₃ s₀ w) :
    ∃ (ρ : ℝ → ℝ) (u₀ u₁ : ℝ), ContDiff ℝ ∞ ρ ∧ u₀ < u₁ ∧
      Icc u₀ u₁ ⊆ interior (coreDom (n := n₃) (m := m₃) k₃) ∧ (∀ u, deriv ρ u ≠ 0) ∧
      ((Monotone ρ ∧ ρ u₀ = -(9 / 10) ∧ ρ u₁ = 9 / 10) ∨
        (Antitone ρ ∧ ρ u₀ = 9 / 10 ∧ ρ u₁ = -(9 / 10))) ∧
      (∀ u ∈ Icc u₀ u₁, ∀ s ∈ Icc (-1 : ℝ) 1,
        Sum.elim c₃ a₃ k₃ (u, s) = capRibbon ψ f (ρ u, s)) ∧
      (∀ k, ∀ u ∈ coreDom (n := n₃) (m := m₃) k,
        core c₃ a₃ k u ∈ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100}) →
        ∃ u' ∈ Icc u₀ u₁, SameParam k k₃ u u') ∧
      (k₃.isLeft → u₁ - u₀ < 1) := by
  have hmono : Monotone q := (strictMono_of_deriv_pos hx.deriv_pos).monotone
  have hg := hx.param₃.isTangleGerm_clampArc
  have hw := hx.speed
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- the cap parameter as a function of the parameter of the component
  have hρs : ContDiff ℝ ∞ fun u : ℝ => q ((u - s₀) / w) :=
    hx.smooth.comp ((contDiff_id.sub contDiff_const).div_const w)
  have hρd : ∀ u, deriv (fun u : ℝ => q ((u - s₀) / w)) u ≠ 0 := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => (u - s₀) / w) (1 / w) u :=
      ((hasDerivAt_id u).sub_const s₀).div_const w
    have h2 : HasDerivAt q (deriv q ((u - s₀) / w)) ((u - s₀) / w) :=
      (hx.smooth.differentiable (by simp) _).hasDerivAt
    have h3 : HasDerivAt (fun u : ℝ => q ((u - s₀) / w)) (deriv q ((u - s₀) / w) * (1 / w)) u :=
      h2.comp u h1
    rw [h3.deriv]
    exact mul_ne_zero (hx.deriv_pos _).ne' (one_div_ne_zero hw)
  have hρ0 : q ((s₀ - s₀) / w) = -(9 / 10) := by
    rw [sub_self, zero_div, hx.left]
  have hρ1 : q ((s₀ + w - s₀) / w) = 9 / 10 := by
    rw [add_sub_cancel_left, div_self hw, hx.right]
  have hueq : ∀ u : ℝ, s₀ + w * ((u - s₀) / w) = u := fun u => by
    rw [mul_div_cancel₀ _ hw]
    ring
  -- the cap along the window
  have hwin : ∀ u : ℝ, (u - s₀) / w ∈ Icc (0 : ℝ) 1 → ∀ s ∈ Icc (-1 : ℝ) 1,
      Sum.elim c₃ a₃ k₃ (u, s) = capRibbon ψ f (q ((u - s₀) / w), s) := by
    intro u hu s hs
    have h := hx.window _ hu s hs
    rwa [hueq] at h
  have hmem : ∀ u : ℝ, (u - s₀) / w ∈ Icc (0 : ℝ) 1 →
      u ∈ interior (coreDom (n := n₃) (m := m₃) k₃) := by
    intro u hu
    have h := hx.window_mem _ hu
    rwa [hueq] at h
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · -- the window is run through backwards
    have hw' : 0 < -w := neg_pos.2 hneg
    have hxof : ∀ u ∈ Icc (s₀ + w) s₀, (u - s₀) / w ∈ Icc (0 : ℝ) 1 := by
      intro u hu
      refine ⟨?_, ?_⟩
      · rw [le_div_iff_of_neg hneg]
        linarith [hu.2]
      · rw [div_le_iff_of_neg hneg]
        linarith [hu.1]
    refine ⟨fun u => q ((u - s₀) / w), s₀ + w, s₀, hρs, by linarith, fun u hu => hmem u (hxof u hu),
      hρd, Or.inr ⟨fun u u' huu' => hmono ?_, hρ1, hρ0⟩, fun u hu => hwin u (hxof u hu), ?_, ?_⟩
    · rw [div_le_div_right_of_neg hneg]
      linarith
    · intro k u hu hK
      obtain ⟨x, hx', hsame⟩ := hx.zone₃ k u hu hK
      refine ⟨s₀ + w * x, ⟨?_, ?_⟩, hsame⟩
      · nlinarith [hx'.2]
      · nlinarith [hx'.1]
    · intro hleft
      obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hleft
      by_contra hcon
      have hcon' : 1 ≤ -w := by
        have h1 : ¬ (s₀ - (s₀ + w) < 1) := hcon
        linarith
      have h1 : 0 < 1 / -w := one_div_pos.2 hw'
      have hx'mem : 1 / -w ∈ Icc (0 : ℝ) 1 := ⟨h1.le, by rw [div_le_iff₀ hw']; linarith⟩
      have hper := apply_add_int_of_periodic (hg.closed.2.1 i) 1 (s₀ + w * (1 / -w)) 0
      have hsum : s₀ + w * (1 / -w) + ((1 : ℤ) : ℝ) = s₀ + w * 0 := by
        push_cast
        field_simp
        ring
      rw [hsum] at hper
      have h3 := hx.window_injOn h01 hx'mem hper
      linarith
  · -- the window is run through forwards
    have hxof : ∀ u ∈ Icc s₀ (s₀ + w), (u - s₀) / w ∈ Icc (0 : ℝ) 1 := by
      intro u hu
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hpos]
        linarith [hu.1]
      · rw [div_le_iff₀ hpos]
        linarith [hu.2]
    refine ⟨fun u => q ((u - s₀) / w), s₀, s₀ + w, hρs, by linarith, fun u hu => hmem u (hxof u hu),
      hρd, Or.inl ⟨fun u u' huu' => hmono ?_, hρ0, hρ1⟩, fun u hu => hwin u (hxof u hu), ?_, ?_⟩
    · rw [div_le_div_iff_of_pos_right hpos]
      linarith
    · intro k u hu hK
      obtain ⟨x, hx', hsame⟩ := hx.zone₃ k u hu hK
      refine ⟨s₀ + w * x, ⟨?_, ?_⟩, hsame⟩
      · nlinarith [hx'.1]
      · nlinarith [hx'.2]
    · intro hleft
      obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hleft
      by_contra hcon
      have hcon' : 1 ≤ w := by
        have h1 : ¬ (s₀ + w - s₀ < 1) := hcon
        linarith
      have h1 : 0 < 1 / w := one_div_pos.2 hpos
      have hx'mem : 1 / w ∈ Icc (0 : ℝ) 1 := ⟨h1.le, by rw [div_le_iff₀ hpos]; linarith⟩
      have hper := apply_add_int_of_periodic (hg.closed.2.1 i) 1 (s₀ + w * 0) 0
      have hsum : s₀ + w * 0 + ((1 : ℤ) : ℝ) = s₀ + w * (1 / w) := by
        push_cast
        rw [mul_one_div_cancel hw]
        ring
      rw [hsum] at hper
      have h3 := hx.window_injOn hx'mem h01 hper
      linarith

/-- **The cap in the collar of the second germ of an exchange parametrisation**, its arcs
reparametrised lengthwise by increasing diffeomorphisms `θ j` of `[0, 1]`.  For every small
width the cap is a window `[t₀, t₁]` of the component `k₃` of the collar at the time `1`: the
squeeze of the standard cap at the cap parameter `ρ t`, where `ρ` is smooth, monotone or
antitone on the line, with nonzero derivative on the window, and runs between `-9/10` and
`9/10` along the window; and a point of a core of the collar in the squeeze of the part
`x₀ ≤ 231/100` of the half-ball is a point of the window. -/
theorem IsExchangeParam.exists_collar_window
    (hx : IsExchangeParam r ψ f q c₁ a₁ c₃ a₃ ju jl eu el μu μl k₃ s₀ w)
    {θ : Fin m₃ → ℝ → ℝ} (hθ : ∀ j, ContDiff ℝ ∞ (θ j)) (hθ' : ∀ j t, 0 < deriv (θ j) t)
    (hθ0 : ∀ j, θ j 0 = 0) (hθ1 : ∀ j, θ j 1 = 1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
      ∃ (ρ : ℝ → ℝ) (t₀ t₁ : ℝ), ContDiff ℝ ∞ ρ ∧ t₀ < t₁ ∧ t₁ - t₀ < 1 ∧
        Icc t₀ t₁ ⊆ interior (coreDom (n := n₃) (m := m₃) k₃) ∧
        (∀ t ∈ Icc t₀ t₁, deriv ρ t ≠ 0) ∧
        ((Monotone ρ ∧ ρ t₀ = -(9 / 10) ∧ ρ t₁ = 9 / 10) ∨
          (Antitone ρ ∧ ρ t₀ = 9 / 10 ∧ ρ t₁ = -(9 / 10))) ∧
        (∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
          Sum.elim (fun i => collarClosed 1 (c₃ i))
            (fun j => collarArc δ 1 (clampArc (fun j p => a₃ j (θ j p.1, p.2)) j)) k₃ (t, s) =
              collarPt (capRibbon ψ f (ρ t, s))) ∧
        ∀ k, ∀ s ∈ coreDom (n := n₃) (m := m₃) k,
          core (fun i => collarClosed 1 (c₃ i))
            (fun j => collarArc δ 1 (clampArc (fun j p => a₃ j (θ j p.1, p.2)) j)) k s ∈
              collarPt '' (Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100})) →
          ∃ t ∈ Icc t₀ t₁, SameParam k k₃ s t := by
  obtain ⟨ρ₀, u₀, u₁, hρ₀, hu, hint, hρ₀d, hends, hwin, hzone, hper⟩ := hx.exists_window
  have hbij := fun j => MonotoneInterpolation.bijOn_Icc_of_deriv_pos (hθ j) (hθ' j) (hθ0 j)
    (hθ1 j)
  have hθm : ∀ j, StrictMono (θ j) := fun j => strictMono_of_deriv_pos (hθ' j)
  have hK : IsClosed (Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100})) :=
    (isCompact_image_standardHalfBall_inter hx.strand.chart.1.continuous
      hx.strand.height.1.continuous _).isClosed
  -- the germ of the reparametrised system, and its ends outside the zone
  have hg := (IsTangleParam.comp_lengthwise.{0, 0, 0, 0} hx.param₃ hθ hθ' hθ0
    hθ1).1.isTangleGerm_clampArc
  have hend : ∀ (j : Fin m₃) (e : Bool),
      clampArc (fun j p => a₃ j (θ j p.1, p.2)) j (Skein.endParam e, 0) ∉
        Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100}) := by
    intro j e hmem
    rw [clampArc_zero] at hmem
    have he : θ j (Skein.endParam e) = Skein.endParam e := by
      cases e
      · exact hθ0 j
      · exact hθ1 j
    have hmem' : core c₃ a₃ (Sum.inr j) (Skein.endParam e) ∈
        Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100}) := by
      have h1 : a₃ j (θ j (Skein.endParam e), 0) ∈
          Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100}) := hmem
      rwa [he] at h1
    have hdom : Skein.endParam e ∈ coreDom (n := n₃) (m := m₃) (Sum.inr j) := by
      cases e
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    obtain ⟨u', hu', hk, h | ⟨hl, -⟩⟩ := hzone _ _ hdom hmem'
    · subst hk
      have h2 := hint hu'
      rw [coreDom_inr, interior_Icc, ← h] at h2
      cases e
      · exact lt_irrefl _ h2.1
      · exact lt_irrefl _ h2.2
    · exact Bool.false_ne_true hl
  obtain ⟨δF, hδF, hδF1, hfree⟩ := exists_forall_collarArc_mem_collarPt_image hg hK hend
  -- the core points of the collar in the squeeze of the zone, read in the second system
  have hzone' : ∀ δ ∈ Ioc (0 : ℝ) δF, ∀ k, ∀ s ∈ coreDom (n := n₃) (m := m₃) k,
      core (fun i => collarClosed 1 (c₃ i))
        (fun j => collarArc δ 1 (clampArc (fun j p => a₃ j (θ j p.1, p.2)) j)) k s ∈
          collarPt '' (Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100})) →
      ∃ u ∈ Icc u₀ u₁, (∃ i, k = Sum.inl i ∧ SameParam k k₃ s u) ∨
        ∃ j, k = Sum.inr j ∧ k₃ = Sum.inr j ∧ s ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧
          θ j (collarParam δ 1 s) = u := by
    intro δ hδ k s hs hmem
    have hδ' : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ.2.trans hδF1⟩
    rcases k with i | j
    · have h1 : collarPt (c₃ i (s, 0)) ∈
          collarPt '' (Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100})) := by
        rw [← collarClosed_one]
        exact hmem
      obtain ⟨u, hu', hsame⟩ := hzone (Sum.inl i) s hs ((collarPt_injective.mem_set_image).1 h1)
      exact ⟨u, hu', Or.inl ⟨i, rfl, hsame⟩⟩
    · obtain ⟨hs4, hmem'⟩ := hfree δ hδ j s hs hmem
      rw [clampArc_zero] at hmem'
      have hdom : θ j (collarParam δ 1 s) ∈ coreDom (n := n₃) (m := m₃) (Sum.inr j) :=
        (hbij j).mapsTo (collarParam_mem hδ' 1 hs)
      obtain ⟨u, hu', hk, h | ⟨hl, -⟩⟩ := hzone (Sum.inr j) _ hdom hmem'
      · exact ⟨u, hu', Or.inr ⟨j, rfl, hk.symm, hs4, h⟩⟩
      · exact absurd hl Bool.false_ne_true
  rcases k₃ with i | j
  · -- the cap is on a closed component
    refine ⟨δF, hδF, hδF1, fun δ hδ => ⟨ρ₀, u₀, u₁, hρ₀, hu, hper rfl, hint,
      fun t _ => hρ₀d t, hends, fun t ht s hs => ?_, fun k s hs hmem => ?_⟩⟩
    · show collarClosed 1 (c₃ i) (t, s) = _
      rw [collarClosed_one]
      exact congrArg collarPt (hwin t ht s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    · obtain ⟨u, hu', ⟨i', -, hsame⟩ | ⟨j, -, hk, -⟩⟩ := hzone' δ hδ k s hs hmem
      · exact ⟨u, hu', hsame⟩
      · exact absurd hk (by simp)
  · -- the cap is on an arc
    have hint' : Icc u₀ u₁ ⊆ Ioo (0 : ℝ) 1 := by
      have h := hint
      rwa [coreDom_inr, interior_Icc] at h
    have h0 : 0 < u₀ := (hint' (left_mem_Icc.2 hu.le)).1
    have h1 : u₁ < 1 := (hint' (right_mem_Icc.2 hu.le)).2
    obtain ⟨v₀, hv₀, hθv₀⟩ := (hbij j).surjOn (⟨h0.le, (hu.trans h1).le⟩ : u₀ ∈ Icc (0 : ℝ) 1)
    obtain ⟨v₁, hv₁, hθv₁⟩ := (hbij j).surjOn (⟨(h0.trans hu).le, h1.le⟩ : u₁ ∈ Icc (0 : ℝ) 1)
    have hv₀pos : 0 < v₀ := (hθm j).lt_iff_lt.1 (by rw [hθ0 j, hθv₀]; exact h0)
    have hv₁lt : v₁ < 1 := (hθm j).lt_iff_lt.1 (by rw [hθ1 j, hθv₁]; exact h1)
    have hv : v₀ < v₁ := (hθm j).lt_iff_lt.1 (by rw [hθv₀, hθv₁]; exact hu)
    refine ⟨min (min v₀ (1 - v₁)) δF, lt_min (lt_min hv₀pos (by linarith)) hδF,
      (min_le_right _ _).trans hδF1, fun δ hδ => ?_⟩
    have hδF' : δ ∈ Ioc (0 : ℝ) δF := ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
    have hδ1 : δ ∈ Ioc (0 : ℝ) 1 := ⟨hδ.1, hδF'.2.trans hδF1⟩
    have hδ' : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ1.2⟩
    have hδv₀ : δ ≤ v₀ := hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hδv₁ : δ ≤ 1 - v₁ := hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
    -- the window in the parameter of the collar
    have hP4 : collarParam δ 1 (1 / 4) ≤ δ :=
      collarParam_le_of_le hδ' (by norm_num) (by norm_num) le_rfl
    have himg := image_collarParam_one_Icc hδ1
    obtain ⟨t₀, ht₀, hPt₀⟩ : v₀ ∈ collarParam δ 1 '' Icc (1 / 4 : ℝ) (3 / 4) := by
      rw [himg]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨t₁, ht₁, hPt₁⟩ : v₁ ∈ collarParam δ 1 '' Icc (1 / 4 : ℝ) (3 / 4) := by
      rw [himg]
      exact ⟨by linarith, by linarith⟩
    have hPm : Monotone (collarParam δ 1) := monotone_collarParam hδ' 1
    have hPs : StrictMonoOn (collarParam δ 1) (Icc (1 / 8 : ℝ) (7 / 8)) :=
      strictMonoOn_collarParam hδ1 1
    have hsub : Icc (1 / 4 : ℝ) (3 / 4) ⊆ Icc (1 / 8 : ℝ) (7 / 8) :=
      Icc_subset_Icc (by norm_num) (by norm_num)
    have ht : t₀ < t₁ := by
      by_contra hcon
      have h2 := hPm (not_lt.1 hcon)
      rw [hPt₀, hPt₁] at h2
      linarith
    have hPsm : ContDiff ℝ ∞ (collarParam δ 1) :=
      contDiff_collarParam.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    have hmemu : ∀ t ∈ Icc t₀ t₁, θ j (collarParam δ 1 t) ∈ Icc u₀ u₁ := by
      intro t ht'
      rw [← hθv₀, ← hθv₁, ← hPt₀, ← hPt₁]
      exact ⟨(hθm j).monotone (hPm ht'.1), (hθm j).monotone (hPm ht'.2)⟩
    refine ⟨fun t => ρ₀ (θ j (collarParam δ 1 t)), t₀, t₁, hρ₀.comp ((hθ j).comp hPsm), ht,
      by linarith [ht₀.1, ht₁.2], fun t ht' => ?_, fun t ht' => ?_, ?_, fun t ht' s hs => ?_,
      fun k s hs hmem => ?_⟩
    · rw [coreDom_inr, interior_Icc]
      exact ⟨by linarith [ht₀.1, ht'.1], by linarith [ht₁.2, ht'.2]⟩
    · have hd1 : HasDerivAt (collarParam δ 1) (deriv (collarParam δ 1) t) t :=
        (hasDerivAt_collarParam δ 1 t).differentiableAt.hasDerivAt
      have hd2 : HasDerivAt (θ j) (deriv (θ j) (collarParam δ 1 t)) (collarParam δ 1 t) :=
        ((hθ j).differentiable (by simp) _).hasDerivAt
      have hd3 : HasDerivAt ρ₀ (deriv ρ₀ (θ j (collarParam δ 1 t))) (θ j (collarParam δ 1 t)) :=
        (hρ₀.differentiable (by simp) _).hasDerivAt
      have hd : HasDerivAt (fun t => ρ₀ (θ j (collarParam δ 1 t)))
          (deriv ρ₀ (θ j (collarParam δ 1 t)) *
            (deriv (θ j) (collarParam δ 1 t) * deriv (collarParam δ 1) t)) t :=
        hd3.comp t (hd2.comp t hd1)
      have hpos : 0 < deriv (collarParam δ 1) t :=
        deriv_collarParam_pos_of_mem hδ1 1
          ⟨by linarith [ht₀.1, ht'.1], by linarith [ht₁.2, ht'.2]⟩
      rw [hd.deriv]
      exact mul_ne_zero (hρ₀d _) (mul_ne_zero (hθ' j _).ne' hpos.ne')
    · rcases hends with ⟨hm, he0, he1⟩ | ⟨hm, he0, he1⟩
      · refine Or.inl ⟨hm.comp ((hθm j).monotone.comp hPm), ?_, ?_⟩
        · show ρ₀ (θ j (collarParam δ 1 t₀)) = _
          rw [hPt₀, hθv₀, he0]
        · show ρ₀ (θ j (collarParam δ 1 t₁)) = _
          rw [hPt₁, hθv₁, he1]
      · refine Or.inr ⟨hm.comp_monotone ((hθm j).monotone.comp hPm), ?_, ?_⟩
        · show ρ₀ (θ j (collarParam δ 1 t₀)) = _
          rw [hPt₀, hθv₀, he0]
        · show ρ₀ (θ j (collarParam δ 1 t₁)) = _
          rw [hPt₁, hθv₁, he1]
    · show collarArc δ 1 (clampArc (fun j p => a₃ j (θ j p.1, p.2)) j) (t, s) = _
      rw [collarArc_one_of_mem δ _ ⟨by linarith [ht₀.1, ht'.1], by linarith [ht₁.2, ht'.2]⟩ s,
        clampArc_of_abs_le _ _ _ (abs_le.2 ⟨by linarith [hs.1], hs.2⟩)]
      exact congrArg collarPt (hwin _ (hmemu t ht') s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    · obtain ⟨u, hu', ⟨i', hk, hsame⟩ | ⟨j', hk, hk₃, hs4, hθu⟩⟩ := hzone' δ hδF' k s hs hmem
      · exact absurd hsame.1 (by rw [hk]; simp)
      · obtain rfl : j = j' := Sum.inr.inj hk₃
        subst hk
        refine ⟨s, ⟨?_, ?_⟩, SameParam.rfl⟩
        · refine (hPs.le_iff_le (hsub ht₀) (hsub hs4)).1 ?_
          rw [hPt₀]
          refine (hθm j).le_iff_le.1 ?_
          rw [hθv₀, hθu]
          exact hu'.1
        · refine (hPs.le_iff_le (hsub hs4) (hsub ht₁)).1 ?_
          rw [hPt₁]
          refine (hθm j).le_iff_le.1 ?_
          rw [hθv₁, hθu]
          exact hu'.2

end Skein.Bigon
