/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.Collar
import Canon.Lemmas.Skein.BigonWallExchange.FreeParam
import Canon.Lemmas.Skein.BigonWallExchange.Preform
import Canon.Lemmas.Skein.BigonWallExchange.PreformEnds
import Canon.Lemmas.Skein.BigonWallExchange.PreformTurn
import Canon.Lemmas.Skein.BigonWallExchange.ThinGerm
import Canon.Lemmas.Skein.BigonWallExchange.CapPieceZone
import Canon.Lemmas.Skein.BigonWallExchange.StraightStrands
import Canon.Lemmas.Skein.BigonWallExchange.CapTurn
import Canon.Lemmas.Skein.RibbonSurgery.SurgeryTangle

/-!
# From an exchange parametrisation to the normal form of an exchange at a wall

An exchange parametrisation (`Skein.Bigon.IsExchangeParam`) of the members of an exchange of
states of the thickened strip gives a pair of germs in the normal form of an exchange at the
wall of the picture (`Skein.Bigon.IsWallExchangeForm`), with the values of the two clamped
germs transported.

The two systems are collared with one width (`Skein.Bigon.IsExchangeParam.exists_collar`).
The two strands of the collar of the first germ are straightened
(`Skein.KRel.IsStrandParam.exists_straightStrands`), and the cap of the collar of the second is
moved to a turn of the strip between the two straight legs
(`Skein.Bigon.exists_stripTurn_of_capWindow`).  Both moves stay in the free region of the
picture (`Skein.Bigon.exchangeFree`), off which the two collars have the same transversals;
in the region the bands of the first germ are straight bands of the two legs and straightened
bands of the two squeezed strands, and those of the second germ are the same bands before the
feet of the turn, and the bands of the turn.  So the pair is in the normal form up to a width
(`Skein.Bigon.isWallExchangePreform_of_legs`), and its thinner bands are in the normal form.

## Main statement

* `Skein.Bigon.IsExchangeParam.exists_wallExchangeForm`
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {R : Type*} [CommRing R] {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}

/-- The level of the point of the thickened strip with given coordinates. -/
private theorem stripPt_level {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (y h : ℝ) :
    ((stripPt v y h).1.1 : ℝ) = v := by
  simp [stripPt, projIcc_of_mem zero_le_one hv]

/-- Two germs which coincide off an arc of a component have the same band at every parameter
whose core point, for the first germ, lies outside a region which contains the core of the
arc. -/
private theorem elim_eq_of_eqOffArc_of_notMem {n m : ℕ}
    {c c' : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a a' : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {k₀ : Fin n ⊕ Fin m} {s₁ s₂ : ℝ}
    (h : EqOffArc c c' a a' k₀ s₁ s₂)
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    {P : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)}
    (hP : ∀ x ∈ Icc s₁ s₂, core c a k₀ x ∈ P) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) (hn : core c a k s ∉ P) (t : ℝ) :
    Sum.elim c a k (s, t) = Sum.elim c' a' k (s, t) :=
  h k s hs (fun ⟨s', hs', hsame⟩ => hn (by rw [hsame.core_eq hg]; exact hP s' hs')) t

/-- A point of the core of the squeezed cap, for a cap parameter of `[-9/10, 9/10]`, lies in
the squeeze of the part `x₀ ≤ 231/100` of the half-ball. -/
private theorem collarPt_capRibbon_mem (hψ : InjOn ψ standardHalfDisc)
    (hf' : ∀ h, 0 < deriv f h) {p : ℝ} (hp : p ^ 2 ≤ 81 / 100) :
    collarPt (capRibbon ψ f (p, 0)) ∈
      collarPt '' (Prod.map ψ f '' (standardHalfBall ∩ {z | z.1.1 0 ≤ 231 / 100})) := by
  refine mem_image_of_mem _ ?_
  have h := (capPiece_mem_image_halfBall_le_iff (q := id) hψ hf' (w := p) (t := 0)
    (by simp only [id]; linarith) ⟨by norm_num, by norm_num⟩ (231 / 100)).2
    (by simp only [id]; linarith)
  exact h

variable {r : Bool} {g : ℝ → ℝ} {n₁ m₁ n₃ m₃ : ℕ}
  {c₁ : Fin n₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₁ : Fin m₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {c₃ : Fin n₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₃ : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ju jl : Fin m₁} {eu el : Bool} {μu μl : ℝ}
  {k₃ : Fin n₃ ⊕ Fin m₃} {s₀ v : ℝ}

/-- **From an exchange parametrisation to the normal form.**  An exchange parametrisation
gives a pair of germs in the normal form of an exchange at the wall of the picture: every value
of the clamped germ of the first (second) system is a value of the first (second) germ of the
pair, for the same words; the ends of the second germ are the ends of the second system, and
the two ends of the picture are the ends of the lower and of the upper strand, at the heights
`f 0` and `f 1`. -/
theorem IsExchangeParam.exists_wallExchangeForm
    (hx : IsExchangeParam r ψ f g c₁ a₁ c₃ a₃ ju jl eu el μu μl k₃ s₀ v) (w : Rˣ) :
    ∃ (C₁ : Fin n₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (A₁ : Fin m₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (C₃ : Fin n₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (A₃ : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (e₀ e₁ : ℝ × ℝ) (ξ m ε : ℝ),
      IsWallExchangeForm r C₁ A₁ C₃ A₃ ju jl eu el e₀ e₁ ξ m ε ∧
      (∀ (s t : List ℤˣ) (x : R), IsGermValue w false c₁ (clampArc a₁) s t x →
        IsGermValue w false C₁ A₁ s t x) ∧
      (∀ (s t : List ℤˣ) (x : R), IsGermValue w false c₃ (clampArc a₃) s t x →
        IsGermValue w false C₃ A₃ s t x) ∧
      (∀ (j : Fin m₃) (b : Bool), A₃ j (Skein.endParam b, 0) = a₃ j (Skein.endParam b, 0)) ∧
      e₀ = ((ψ (halfPlanePt 0 1)).2, f 0) ∧ e₁ = ((ψ (halfPlanePt 0 (-1))).2, f 1) := by
  obtain rfl : μu = 20 := hx.speed_upper
  obtain rfl : μl = 20 := hx.speed_lower
  have hs := hx.strand
  have hψ : IsOrientedHalfDisc orientation ψ := hs.chart
  have hf : IsHeightChange f := hs.height
  -- the collars
  obtain ⟨a₃', δc, ε, hδc, hδcε, hδc1, hg₃', hend₃, hSE, hE₁, hcol⟩ := hx.exists_collar w false
  -- the rectangle of the picture and the free regions
  obtain ⟨y₀, y₁, h₀, h₁, η, δf, hy₀, hy₁, hh₀, hh₁, hη, hδf, -, htrace, hbox, hfree₃, hfree₁⟩ :=
    hx.exists_rect_free hg₃' hend₃ (β := 231 / 100) (by norm_num)
  have hK : IsPictureRect ψ f y₀ y₁ h₀ h₁ := ⟨hy₀, hy₁, hh₀, hh₁, htrace⟩
  -- the level of the third germ
  obtain ⟨lam₀, hlam₀, hG3⟩ := exists_stripTurn_of_capWindow hψ hf hx.wall hK hη hbox w false
  -- the strands of the first germ
  obtain ⟨δg, hδg, -, hG1⟩ := hs.exists_straightStrands r hx.wall hK w false hlam₀
  -- the width of the collars
  obtain ⟨δ, hδ0, hδc', hδf', hδg'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ∈ Ioc (0 : ℝ) δc ∧
      δ ∈ Ioc (0 : ℝ) δf ∧ δ ∈ Ioc (0 : ℝ) δg :=
    ⟨min δc (min δf δg), lt_min hδc (lt_min hδf hδg),
      ⟨lt_min hδc (lt_min hδf hδg), min_le_left _ _⟩,
      ⟨lt_min hδc (lt_min hδf hδg), (min_le_right _ _).trans (min_le_left _ _)⟩,
      ⟨lt_min hδc (lt_min hδf hδg), (min_le_right _ _).trans (min_le_right _ _)⟩⟩
  obtain ⟨hw₁, hw₃, hval₁, hval₃, ⟨ρ, t₀, t₁, hρ, ht01, hlt1, hwin, hρ', hρends, hcap, hfreeC⟩,
    hT₁, hT₃⟩ := hcol δ hδc'
  have hδ1 : δ ≤ 1 := hδc'.2.trans hδc1
  -- the first germ: the strands straightened
  obtain ⟨A', θ, lamb, lams, σ₁, hcut, hlamb, hσ₁, hg₁, hvalA, hstr, hunch, hlist₁, hocc₁s,
    hocc₁d, hfreeA⟩ := hG1 δ hδg' hw₁ (hfree₁ δ hδf')
  have hlamb' : cond r (lam₀ ≤ lamb) (lamb ≤ lam₀) := by
    cases r <;> exact le_of_lt hlamb
  -- the free region of the collar of the third germ
  have hfree3 : ∀ k, ∀ s ∈ coreDom (n := n₃) (m := m₃) k,
      core (fun i => collarClosed 1 (c₃ i)) (fun j => collarArc δ 1 (a₃' j)) k s ∈
        exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁) → ∃ t ∈ Icc t₀ t₁, SameParam k k₃ s t := by
    intro k s hs hmem
    rcases hmem with hz | hb
    · exact hfreeC k s hs hz
    · exact absurd hb (hfree₃ δ hδf' k s hs)
  -- the third germ: the cap moved to a turn of the strip
  obtain ⟨c', a', ξ, mm, σ₃, hg₃, hσ₃, hvalC, hEq, hlevel, hlist₃, hocc₃t, hocc₃s, hocc₃d,
    hfreeW⟩ := hG3 θ lamb lams hcut hlamb' hw₃.isTangleGerm hρ ht01 hlt1 hwin hρ' hρends hcap
      hfree3
  -- the ends
  have hA1 : ∀ (j : Fin m₁), ∀ t ∈ Icc (0 : ℝ) 1,
      ¬(j = ju ∧ ∃ τ ∈ Icc (1 / 8 : ℝ) (3 / 4), t = fromEnd eu τ) →
      ¬(j = jl ∧ ∃ τ ∈ Icc (1 / 8 : ℝ) (3 / 4), t = fromEnd el τ) →
      ∀ s, A' j (t, s) = collarArc δ 1 (clampArc a₁ j) (t, s) := by
    intro j t ht h1 h2
    refine hunch j t ht fun bb τ hτ h8 hj => ?_
    cases bb
    · exact h2 ⟨hj.1, τ, ⟨h8, hτ.1.2⟩, hj.2⟩
    · exact h1 ⟨hj.1, τ, ⟨h8, hτ.1.2⟩, hj.2⟩
  obtain ⟨hlow, hup, hht, hpos, ⟨ε', hε', hends₃, hends₁⟩, hord, hgap⟩ :=
    hx.exists_preform_ends (a₃' := a₃') (ε := ε) (δ := δ) ⟨hδ0, hδ1⟩ (hδc'.2.trans hδcε) hend₃
      hSE hE₁ (A₁ := A') hA1 (C₃ := c') (A₃ := a') ht01.le hwin hEq
  -- the width
  obtain ⟨ρw, hρw, hρw1, hρw3, hρw2⟩ : ∃ ρw : ℝ, 0 < ρw ∧ ρw ≤ σ₁ ∧ ρw ≤ σ₃ ∧ ρw ≤ 1 / 2 :=
    ⟨min (min σ₁ σ₃) (1 / 2), lt_min (lt_min hσ₁ hσ₃) (by norm_num),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  -- shared facts
  have hψinj : InjOn ψ standardHalfDisc := hψ.2.2.1
  have hf' : ∀ h, 0 < deriv f h := hf.2
  have hhalf : ∀ t : ℝ, |t| ≤ ρw → t ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
    intro t ht
    rw [abs_le] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h00 : (0 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  -- the window of the collar of the third germ lies in the free region
  have hwinP : ∀ x ∈ Icc t₀ t₁,
      core (fun i => collarClosed 1 (c₃ i)) (fun j => collarArc δ 1 (a₃' j)) k₃ x ∈
        exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁) := by
    intro x hx
    rw [core_eq_elim, hcap x hx 0 h00]
    have hρx : ρ x ∈ Icc (-(9 / 10) : ℝ) (9 / 10) := by
      rcases hρends with ⟨hm, h0, h1⟩ | ⟨hm, h0, h1⟩
      · exact ⟨h0 ▸ hm hx.1, h1 ▸ hm hx.2⟩
      · exact ⟨h1 ▸ hm hx.2, h0 ▸ hm hx.1⟩
    refine Or.inl (collarPt_capRibbon_mem hψinj hf' ?_)
    nlinarith [mul_nonneg (sub_nonneg.2 hρx.2) (by linarith [hρx.1] : (0 : ℝ) ≤ ρ x + 9 / 10)]
  have hfreeW' : ∀ x ∈ Icc t₀ t₁, core c' a' k₃ x ∈
      exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁) := by
    intro x hx
    rw [core_eq_elim]
    exact hfreeW x hx
  -- the band of the first germ is the band of its collar off the changed parts of the strands
  have hA'eq : ∀ k, ∀ s ∈ coreDom (n := n₁) (m := m₁) k,
      (∀ bb : Bool, ∀ τ ∈ strandZone δ, 1 / 8 ≤ τ →
        ¬(k = Sum.inr (cond bb ju jl) ∧ s = fromEnd (cond bb eu el) τ)) →
      ∀ t, Sum.elim (fun i => collarClosed 1 (c₁ i)) A' k (s, t) =
        Sum.elim (fun i => collarClosed 1 (c₁ i)) (fun j => collarArc δ 1 (clampArc a₁ j)) k
          (s, t) := by
    intro k s hs hno t
    rcases k with i | j
    · rfl
    · exact hunch j s hs (fun bb τ hτ h8 hj => hno bb τ hτ h8 ⟨congrArg Sum.inr hj.1, hj.2⟩) t
  -- levels
  have hside01 : ∀ v : ℝ, cond r (2 / 3 ≤ v ∧ v ≤ 1) (0 ≤ v ∧ v ≤ 1 / 3) →
      v ∈ Icc (0 : ℝ) 1 := by
    intro v hv
    cases r
    · exact ⟨hv.1, by linarith [hv.2]⟩
    · exact ⟨by linarith [hv.1], hv.2⟩
  have hzone_or : ∀ v : ℝ, cond r (2 / 3 ≤ v ∧ v ≤ 1) (0 ≤ v ∧ v ≤ 1 / 3) →
      cond r (ξ + mm ≤ v) (v ≤ ξ + mm) ∨
        cond r (2 / 3 ≤ v ∧ v < ξ + mm) (ξ + mm < v ∧ v ≤ 1 / 3) := by
    intro v hv
    cases r
    · rcases le_or_gt v (ξ + mm) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hv.2⟩
    · rcases le_or_gt (ξ + mm) v with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hv.1, h⟩
  have hside_of_lt : ∀ v : ℝ, cond r (2 / 3 ≤ v ∧ v < ξ + mm) (ξ + mm < v ∧ v ≤ 1 / 3) →
      cond r (2 / 3 ≤ v ∧ v ≤ 1) (0 ≤ v ∧ v ≤ 1 / 3) := by
    intro v hv
    cases r
    · exact ⟨by linarith [hv.1, hlevel.1, hlevel.2.2], hv.2⟩
    · exact ⟨hv.1, by linarith [hv.2, hlevel.1, hlevel.2.2]⟩
  have hlt_not : ∀ v : ℝ, cond r (2 / 3 ≤ v ∧ v < ξ + mm) (ξ + mm < v ∧ v ≤ 1 / 3) →
      ¬cond r (ξ + mm ≤ v) (v ≤ ξ + mm) := by
    intro v hv h
    cases r
    · exact absurd h (not_le.2 hv.1)
    · exact absurd h (not_le.2 hv.2)
  have hmid : ∀ v : ℝ, v ∈ Icc (1 / 3 : ℝ) (2 / 3) → ¬cond r (ξ + mm ≤ v) (v ≤ ξ + mm) := by
    intro v hv h
    cases r
    · have h' : v ≤ ξ + mm := h
      linarith [hlevel.2.1, hv.1]
    · have h' : ξ + mm ≤ v := h
      linarith [hlevel.2.1, hv.2]
  have hoffwall : ∀ v : ℝ, cond r (2 / 3 ≤ v ∧ v ≤ 1) (0 ≤ v ∧ v ≤ 1 / 3) → ∀ y h : ℝ,
      (stripPt v y h).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) →
        cond r (2 / 3 ≤ v ∧ v < 1) (0 < v ∧ v ≤ 1 / 3) := by
    intro v hv y h hbd
    have hl := stripPt_level (hside01 v hv) y h
    cases r
    · exact ⟨lt_of_le_of_ne hv.1 fun h0 =>
        hbd ((mem_boundary_strip_iff _).2 (Or.inl (by rw [hl]; exact h0.symm))), hv.2⟩
    · exact ⟨hv.1, lt_of_le_of_ne hv.2 fun h1 =>
        hbd ((mem_boundary_strip_iff _).2 (Or.inr (by rw [hl]; exact h1)))⟩
  -- the straight bands pass through the points of the two legs
  have hleg0 : ∀ (bb : Bool) (v : ℝ), v ∈ Icc (0 : ℝ) 1 →
      stripPt v (pictureEnd ψ f bb).1 (pictureEndHeight f bb 0) =
        segPt (pictureEnd ψ f bb)
          ((stripPt v (pictureEnd ψ f bb).1 (pictureEndHeight f bb 0)).1.1 : ℝ) := by
    intro bb v hv
    rw [stripPt_level hv, pictureEndHeight_zero ψ f bb]
    rfl
  -- the points of the turn
  have hturn_pt : ∀ τ : ℝ,
      ((stripTurnPt (pictureEnd ψ f false) (pictureEnd ψ f true) ξ mm τ).1,
        (1 - Real.smoothTransition ((τ + 1) / 2)) * pictureEndHeight f false 0 +
          Real.smoothTransition ((τ + 1) / 2) * pictureEndHeight f true 0) =
      stripTurnPt ((ψ (halfPlanePt 0 1)).2, f 0) ((ψ (halfPlanePt 0 (-1))).2, f 1) ξ mm τ := by
    intro τ
    refine Prod.ext rfl ?_
    show _ = f 0 + Real.smoothTransition ((τ + 1) / 2) * (f 1 - f 0)
    simp only [pictureEndHeight, cond_false, cond_true, zero_div, add_zero]
    ring
  have hpre : IsWallExchangePreform r (fun i => collarClosed 1 (c₁ i)) A' c' a' ju jl eu el
      ((ψ (halfPlanePt 0 1)).2, f 0) ((ψ (halfPlanePt 0 (-1))).2, f 1) ξ mm ε' ρw := by
    refine isWallExchangePreform_of_legs hg₁ hg₃ hstr hlow hup hht hpos hlevel hε' hρw hends₃
      hends₁ hord hgap (P := exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁))
      (𝓛 := {g | (∃ (bb : Bool) (v : ℝ), cond r (2 / 3 ≤ v ∧ v ≤ 1) (0 ≤ v ∧ v ≤ 1 / 3) ∧
          g = fun s => stripPt v (pictureEnd ψ f bb).1 (pictureEndHeight f bb s)) ∨
        ∃ (bb : Bool), ∃ d ∈ Icc (0 : ℝ) (231 / 100),
          g = fun s => straightStrand θ ψ f bb (d, s)}) ?hZP ?hoff₁ ?hoff₃ ?hin₁ ?hin₃ ?hleg₁
      ?hleg₃ ?hlegZ ?hturn ?hwall₃
    case hZP => exact fun p hp => mem_exchangeFree_or_of_mem_exchangeZone hK hht.le hlevel hp
    case hoff₁ =>
      intro k s hs hnP hbd
      -- the band is the band of the collar
      have hun := hA'eq k s hs fun bb τ hτ h8 hks => hnP (by
        obtain ⟨rfl, rfl⟩ := hks
        exact (hfreeA bb τ hτ (by linarith)).1)
      have hg0 : Sum.elim (fun i => collarClosed 1 (c₁ i))
          (fun j => collarArc δ 1 (clampArc a₁ j)) k (s, 0) =
          core (fun i => collarClosed 1 (c₁ i)) A' k s := by
        rw [← hun 0, core_eq_elim]
      -- it is a transversal of the collar of the third germ
      obtain ⟨k', s', hs', hk'⟩ := hT₁ _ (isTransversal_elim (fun i => collarClosed 1 (c₁ i))
        (fun j => collarArc δ 1 (clampArc a₁ j)) k hs)
        (fun hz => hnP (by rw [← hg0]; exact Or.inl hz)) (fun t ht => by
          have hz : t ∈ strandZone δ := ⟨⟨ht.1, by linarith [ht.2]⟩, Or.inl ht.2⟩
          have key : ∀ bb : Bool, Sum.elim (fun i => collarClosed 1 (c₁ i))
              (fun j => collarArc δ 1 (clampArc a₁ j)) k (s, 0) ≠
              collarArc δ 1 (clampArc a₁ (cond bb ju jl)) (fromEnd (cond bb eu el) t, 0) := by
            intro bb heq
            rcases eq_or_lt_of_le ht.1 with h0 | h0
            · apply hbd
              rw [← hg0, heq, ← h0, fromEnd_zero]
              exact (hw₁.isTangleGerm.end_vertical (cond bb ju jl)
                (Skein.endParam (cond bb eu el))
                (by cases (cond bb eu el) <;> simp [Skein.endParam]) 0).2
            · exact hnP (by rw [← hg0, heq]; exact (hfreeA bb t hz h0).2)
          exact ⟨key true, key false⟩)
      have hc3 : core (fun i => collarClosed 1 (c₃ i)) (fun j => collarArc δ 1 (a₃' j)) k' s' =
          core (fun i => collarClosed 1 (c₁ i)) A' k s := by
        rw [core_eq_elim, hk' 0 h00]
        exact hg0
      have heq3 := elim_eq_of_eqOffArc_of_notMem hEq.symm hw₃.isTangleGerm hwinP hs'
        (by rw [hc3]; exact hnP)
      refine ⟨k', s', hs', fun t ht => ?_⟩
      rw [hun t, ← heq3 t, hk' t (hhalf t ht)]
    case hoff₃ =>
      intro k s hs hnP hbd
      have heq3 := elim_eq_of_eqOffArc_of_notMem hEq hg₃ hfreeW' hs hnP
      have hg0 : Sum.elim (fun i => collarClosed 1 (c₃ i)) (fun j => collarArc δ 1 (a₃' j)) k
          (s, 0) = core c' a' k s := by
        rw [← heq3 0, core_eq_elim]
      obtain ⟨k', s', hs', hk'⟩ := hT₃ _ (isTransversal_elim (fun i => collarClosed 1 (c₃ i))
        (fun j => collarArc δ 1 (a₃' j)) k hs) (fun hz => hnP (by rw [← hg0]; exact Or.inl hz))
      have hc1 : core (fun i => collarClosed 1 (c₁ i))
          (fun j => collarArc δ 1 (clampArc a₁ j)) k' s' = core c' a' k s := by
        rw [core_eq_elim, hk' 0 h00]
        exact hg0
      have hun := hA'eq k' s' hs' fun bb τ hτ h8 hks => hnP (by
        obtain ⟨rfl, rfl⟩ := hks
        rw [← hc1]
        exact (hfreeA bb τ hτ (by linarith)).2)
      refine ⟨k', s', hs', fun t ht => ?_⟩
      rw [hun t, hk' t (hhalf t ht), heq3 t]
    case hin₁ =>
      intro k s hs hP
      obtain ⟨bb, τ, hτ, rfl, rfl⟩ : ∃ (bb : Bool) (τ : ℝ), τ ∈ strandZone δ ∧
          k = Sum.inr (cond bb ju jl) ∧ s = fromEnd (cond bb eu el) τ := by
        by_cases hch : ∃ (bb : Bool) (τ : ℝ), τ ∈ strandZone δ ∧ 1 / 8 ≤ τ ∧
            k = Sum.inr (cond bb ju jl) ∧ s = fromEnd (cond bb eu el) τ
        · obtain ⟨bb, τ, hτ, -, hk, hs'⟩ := hch
          exact ⟨bb, τ, hτ, hk, hs'⟩
        · have hun := hA'eq k s hs fun bb τ hτ h8 hks => hch ⟨bb, τ, hτ, h8, hks.1, hks.2⟩
          have hc : core (fun i => collarClosed 1 (c₁ i))
              (fun j => collarArc δ 1 (clampArc a₁ j)) k s ∈
              exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁) := by
            rw [core_eq_elim, ← hun 0, ← core_eq_elim]
            exact hP
          rcases hfree₁ δ hδf' k s hs hc with ⟨hk, τ, hτ, hs', h⟩ | ⟨hk, τ, hτ, hs', h⟩
          · exact ⟨true, τ, ⟨hτ, h⟩, hk, hs'⟩
          · exact ⟨false, τ, ⟨hτ, h⟩, hk, hs'⟩
      rcases hlist₁ bb τ hτ with ⟨v, hv, hband⟩ | ⟨d, hd, hband⟩
      · exact ⟨_, Or.inl ⟨bb, v, hv, rfl⟩, fun t ht => hband t (ht.trans hρw1)⟩
      · exact ⟨_, Or.inr ⟨bb, d, hd, rfl⟩, fun t ht => hband t (ht.trans hρw1)⟩
    case hin₃ =>
      intro k s hs hP
      obtain ⟨x, hx, hsame⟩ : ∃ x ∈ Icc t₀ t₁, SameParam k k₃ s x := by
        by_contra hno
        have h := hEq k s hs hno
        exact hno (hfree3 k s hs (by rw [core_eq_elim, ← h 0, ← core_eq_elim]; exact hP))
      have hb : ∀ t, Sum.elim c' a' k (s, t) = Sum.elim c' a' k₃ (x, t) :=
        RibbonSurgery.elim_eq_of_sameParam hg₃.closed.2.1 hsame
      have h0 : |(0 : ℝ)| ≤ σ₃ := by simpa using hσ₃.le
      rcases hlist₃ x hx with ⟨τ, hτ, hband⟩ | ⟨bb, v, hv, hband⟩ | ⟨bb, d, hd, hband⟩
      · left
        refine ⟨τ, hτ, ?_⟩
        rw [core_eq_elim, hb 0, hband 0 h0]
        exact hturn_pt τ
      · right
        refine ⟨_, Or.inl ⟨bb, v, hside_of_lt v hv, rfl⟩, fun hz => ?_,
          fun t ht => (hb t).trans (hband t (ht.trans hρw3))⟩
        have hl : cond r (ξ + mm ≤ ((stripPt v (pictureEnd ψ f bb).1
            (pictureEndHeight f bb 0)).1.1 : ℝ)) (((stripPt v (pictureEnd ψ f bb).1
            (pictureEndHeight f bb 0)).1.1 : ℝ) ≤ ξ + mm) := hz.1
        rw [stripPt_level (hside01 v (hside_of_lt v hv))] at hl
        exact hlt_not v hv hl
      · right
        refine ⟨_, Or.inr ⟨bb, d, hd, rfl⟩, fun hz => ?_,
          fun t ht => (hb t).trans (hband t (ht.trans hρw3))⟩
        exact hmid _ (straightStrand_fst_mem θ ψ f bb (d, 0)) hz.1
    case hleg₁ =>
      rintro g (⟨bb, v, hv, rfl⟩ | ⟨bb, d, hd, rfl⟩) hz hbd
      · obtain ⟨τ, hτ, hband⟩ := hocc₁s bb v (hoffwall v hv _ _ hbd)
        exact ⟨Sum.inr (cond bb ju jl), fromEnd (cond bb eu el) τ,
          fromEnd_mem_Icc _ ⟨hτ.1.1, by linarith [hτ.1.2]⟩, fun t ht => hband t (ht.trans hρw1)⟩
      · obtain ⟨τ, hτ, hband⟩ := hocc₁d bb d hd
        exact ⟨Sum.inr (cond bb ju jl), fromEnd (cond bb eu el) τ,
          fromEnd_mem_Icc _ ⟨hτ.1.1, by linarith [hτ.1.2]⟩, fun t ht => hband t (ht.trans hρw1)⟩
    case hleg₃ =>
      rintro g (⟨bb, v, hv, rfl⟩ | ⟨bb, d, hd, rfl⟩) hz hbd
      · rcases hzone_or v hv with h | h
        · exfalso
          apply hz
          refine ⟨?_, ?_⟩
          · have hl := stripPt_level (hside01 v hv) (pictureEnd ψ f bb).1
              (pictureEndHeight f bb 0)
            show cond r (ξ + mm ≤ ((stripPt v (pictureEnd ψ f bb).1
              (pictureEndHeight f bb 0)).1.1 : ℝ)) (((stripPt v (pictureEnd ψ f bb).1
              (pictureEndHeight f bb 0)).1.1 : ℝ) ≤ ξ + mm)
            rw [hl]
            exact h
          · cases bb
            · exact Or.inl (hleg0 false v (hside01 v hv))
            · exact Or.inr (Or.inl (hleg0 true v (hside01 v hv)))
        · obtain ⟨x, hx, hband⟩ := hocc₃s bb v h
          exact ⟨k₃, x, interior_subset (hwin hx), fun t ht => hband t (ht.trans hρw3)⟩
      · obtain ⟨x, hx, hband⟩ := hocc₃d bb d hd
        exact ⟨k₃, x, interior_subset (hwin hx), fun t ht => hband t (ht.trans hρw3)⟩
    case hlegZ =>
      rintro g (⟨bb, v, hv, rfl⟩ | ⟨bb, d, hd, rfl⟩) hz
      · cases bb
        · exact Or.inl (hleg0 false v (hside01 v hv))
        · exact Or.inr (hleg0 true v (hside01 v hv))
      · exact absurd hz.1 (hmid _ (straightStrand_fst_mem θ ψ f bb (d, 0)))
    case hturn =>
      exact fun τ hτ => exists_core_eq_stripTurnPt hf hρw hρw3 hwin hocc₃t hτ
    case hwall₃ => exact fun k s hs => core_ne_segPt_wallX hg₃ hht hgap k hs
  have hform := hpre.thinBand (η := 2 * ρw) (by positivity) le_rfl
  refine ⟨_, _, _, _, _, _, ξ, mm, ε', hform, fun s t x hv => ?_, fun s t x hv => ?_,
    fun j b => ?_, rfl, rfl⟩
  · exact (hvalA s t x (hval₁ s t x hv)).thinBand hg₁ (by positivity)
  · exact (hvalC s t x (hval₃ s t x hv)).thinBand hg₃ (by positivity)
  · rw [thinBand_apply_zero]
    have hmem : Skein.endParam b ∈ coreDom (n := n₃) (m := m₃) (Sum.inr j) := by
      cases b <;> simp [Skein.endParam]
    have h := hEq (Sum.inr j) (Skein.endParam b) hmem ?_ 0
    · simp only [Sum.elim_inr] at h
      rw [h, collarArc_endParam, hend₃]
    · rintro ⟨s', hs', hk, hss⟩
      have hint := hwin hs'
      rw [← hk] at hint
      simp only [coreDom, Sum.elim_inr, interior_Icc] at hint
      rcases hss with rfl | ⟨hl, -⟩
      · cases b <;> simp [Skein.endParam] at hint
      · simp at hl

end Skein.Bigon
