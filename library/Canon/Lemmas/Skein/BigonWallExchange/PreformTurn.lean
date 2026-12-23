/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.LevelCut
import Canon.Lemmas.Skein.BigonWallExchange.FreeRegion
import Canon.Lemmas.Skein.BigonCollarEnds
import Canon.Lemmas.Skein.Wall.OffWall

/-!
# The turn, the wall and the zone of the normal form of an exchange

Three clauses of the normal form of an exchange of states at a wall of the strip
(`Skein.Bigon.isWallExchangePreform_of_legs`), for a germ whose window has the bands of the turn
between the transversals of the two ends of a picture:

* `Skein.Bigon.exists_core_eq_stripTurnPt`: the points of the turn are core points of the germ,
  whose bands there are vertical and run through upwards;
* `Skein.Bigon.core_ne_segPt_wallX`: the two end points of the picture are not core points of a
  germ whose ends on the wall are below the first or above the second;
* `Skein.Bigon.mem_exchangeFree_or_of_mem_exchangeZone`: the zone of the picture lies, except
  for its points on the wall, in the free region over a rectangle of the picture.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {r : Bool} {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {k₃ : Fin n ⊕ Fin m} {t₀ t₁ ξ mm σ ρ : ℝ} {e₀ e₁ : ℝ × ℝ}

/-- **The points of the turn are core points of the window.**  Let every band of the turn from
the lower to the upper end of the picture `(ψ, f)`, with the turning level `ξ`, vertical with
the heights ruled between the transversals of the two ends, be up to the width `σ` a band of
the window `[t₀, t₁]` of the component `k₃` of a system of bands.  Then every point of the
turn, for the turn parameters of `[-1, 1]`, is a point of a core of the system, whose band is
vertical up to the width `ρ ≤ σ` and run through upwards. -/
theorem exists_core_eq_stripTurnPt (hf : IsHeightChange f) (hρ : 0 < ρ) (hρσ : ρ ≤ σ)
    (hwin : Icc t₀ t₁ ⊆ interior (coreDom (n := n) (m := m) k₃))
    (hocc : ∀ τ ∈ Icc (-1 : ℝ) 1, ∃ x ∈ Icc t₀ t₁, ∀ s, |s| ≤ σ →
      Sum.elim c a k₃ (x, s) =
        ((stripTurnPt (pictureEnd ψ f false) (pictureEnd ψ f true) ξ mm τ).1,
          (1 - Real.smoothTransition ((τ + 1) / 2)) * pictureEndHeight f false s +
            Real.smoothTransition ((τ + 1) / 2) * pictureEndHeight f true s))
    {τ : ℝ} (hτ : τ ∈ Icc (-1 : ℝ) 1) :
    ∃ k, ∃ s ∈ coreDom (n := n) (m := m) k,
      core c a k s = stripTurnPt (pictureEnd ψ f false) (pictureEnd ψ f true) ξ mm τ ∧
      (∀ t, |t| ≤ ρ → (Sum.elim c a k (s, t)).1 = (core c a k s).1) ∧
      0 < deriv (fun t => (Sum.elim c a k (s, t)).2) 0 := by
  obtain ⟨x, hx, hband⟩ := hocc τ hτ
  have hσ : 0 < σ := hρ.trans_le hρσ
  have h0 : |(0 : ℝ)| ≤ σ := by rw [abs_zero]; exact hσ.le
  set S := Real.smoothTransition ((τ + 1) / 2) with hS
  have hS0 : 0 ≤ S := Real.smoothTransition.nonneg _
  have hS1 : S ≤ 1 := Real.smoothTransition.le_one _
  have hcore : core c a k₃ x =
      stripTurnPt (pictureEnd ψ f false) (pictureEnd ψ f true) ξ mm τ := by
    rw [core_eq_elim, hband 0 h0]
    refine Prod.ext rfl ?_
    simp only [stripTurnPt, segPt, stripPt, pictureEndHeight, pictureEnd, cond_false, cond_true,
      zero_div, add_zero, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    ring
  refine ⟨k₃, x, interior_subset (hwin hx), hcore, fun t ht => ?_, ?_⟩
  · rw [hband t (ht.trans hρσ), hcore]
  · have hev : (fun t => (Sum.elim c a k₃ (x, t)).2) =ᶠ[nhds 0]
        fun t => (1 - S) * f (t / 4) + S * f (1 + t / 4) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hσ] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      rw [hband t ht.le]
      rfl
    have hd : ∀ y : ℝ, HasDerivAt f (deriv f y) y := fun y =>
      (hf.1.differentiable (by simp) y).hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ => f (t / 4)) (deriv f (0 / 4) * (1 / 4)) 0 := by
      have hi : HasDerivAt (fun t : ℝ => t / 4) (1 / 4) 0 := (hasDerivAt_id 0).div_const 4
      exact (hd (0 / 4)).comp 0 hi
    have h2 : HasDerivAt (fun t : ℝ => f (1 + t / 4)) (deriv f (1 + 0 / 4) * (1 / 4)) 0 := by
      have hi : HasDerivAt (fun t : ℝ => 1 + t / 4) (1 / 4) 0 :=
        ((hasDerivAt_id 0).div_const 4).const_add 1
      exact (hd (1 + 0 / 4)).comp 0 hi
    have hder : HasDerivAt (fun t => (1 - S) * f (t / 4) + S * f (1 + t / 4))
        ((1 - S) * (deriv f (0 / 4) * (1 / 4)) + S * (deriv f (1 + 0 / 4) * (1 / 4))) 0 :=
      (h1.const_mul (1 - S)).add (h2.const_mul S)
    rw [hev.deriv_eq, hder.deriv]
    have hp0 := hf.2 (0 / 4)
    have hp1 := hf.2 (1 + 0 / 4)
    rcases eq_or_lt_of_le hS0 with h | h
    · rw [← h]
      simpa using hp0
    · nlinarith [mul_pos h hp1, mul_nonneg (sub_nonneg.2 hS1) hp0.le]

/-- **The end points of the picture are not core points of the second germ.**  If every end on
the wall `r` of the arcs of a germ of tangles of the strip is below the point `e₀` or above the
point `e₁` of the wall, of which `e₀` is the lower one, then the points of the wall over `e₀`
and `e₁` are not points of the cores of the germ. -/
theorem core_ne_segPt_wallX
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) (hht : e₀.2 < e₁.2)
    (hgap : ∀ (j : Fin m) (b : Bool), ((a j (Skein.endParam b, 0)).1.1 : ℝ) = wallX r →
      ((a j (Skein.endParam b, 0)).2 < e₀.2 ∧ (a j (Skein.endParam b, 0)).1.2 < min e₀.1 e₁.1) ∨
        (e₁.2 < (a j (Skein.endParam b, 0)).2 ∧ max e₀.1 e₁.1 < (a j (Skein.endParam b, 0)).1.2))
    (k : Fin n ⊕ Fin m) {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k) :
    core c a k s ≠ segPt e₀ (wallX r) ∧ core c a k s ≠ segPt e₁ (wallX r) := by
  have hwI : wallX r ∈ Icc (0 : ℝ) 1 := by
    cases r
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have key : ∀ e : ℝ × ℝ, e₀.2 ≤ e.2 → e.2 ≤ e₁.2 → core c a k s ≠ segPt e (wallX r) := by
    intro e he₀ he₁ heq
    have hlev : ((core c a k s).1.1 : ℝ) = wallX r := by
      rw [heq]
      exact congrArg Subtype.val (projIcc_of_mem zero_le_one hwI)
    have hbd : core c a k s ∈ (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary
        ((Icc (0 : ℝ) 1 × ℝ) × ℝ) := by
      rw [mem_boundary_thickStrip_iff, hlev]
      cases r
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases k with i | j
    · have hint := hg.closed.2.2.2.2 i s
      rw [← ModelWithCorners.compl_interior] at hbd
      exact hbd hint
    · have hsI : s ∈ Icc (0 : ℝ) 1 := hs
      have hend : s = 0 ∨ s = 1 := (hg.mem_boundary_iff j s hsI 0).1 hbd
      obtain ⟨b, rfl⟩ : ∃ b : Bool, s = Skein.endParam b := by
        rcases hend with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
      have hh : (a j (Skein.endParam b, 0)).2 = e.2 := by
        change (core c a (Sum.inr j) (Skein.endParam b)).2 = e.2
        rw [heq]
        rfl
      rcases hgap j b hlev with h | h
      · linarith [h.1]
      · linarith [h.1]
  exact ⟨key e₀ le_rfl hht.le, key e₁ hht.le le_rfl⟩

/-- **The zone of the picture lies in the open box at the wall, except for its points on the
wall.**  If the two points `e₀`, `e₁` of the wall lie in a convex set `K` of points of the
wall, and the turn lies in the zone of the straight legs, then a point of the zone of the
picture of the exchange is a point of the wall or a point of the open box at the wall
over `K`. -/
theorem mem_collarWallBox_or_of_mem_exchangeZone {K : Set (ℝ × ℝ)} (hK : Convex ℝ K)
    (h₀ : e₀ ∈ K) (h₁ : e₁ ∈ K)
    (level : cond r (mm < 0 ∧ 5 / 6 < ξ + mm ∧ ξ < 1) (0 < mm ∧ ξ + mm < 1 / 6 ∧ 0 < ξ))
    {p : (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hp : p ∈ exchangeZone r e₀ e₁ ξ mm) :
    p ∈ collarWallBox r K ∨ (p.1.1 : ℝ) = wallX r := by
  obtain ⟨hlev, hform⟩ := hp
  have hmemK : (p.1.2, p.2) ∈ K := by
    rcases hform with h | h | ⟨τ, rfl⟩
    · rw [h]
      exact h₀
    · rw [h]
      exact h₁
    · exact hK.add_smul_sub_mem h₀ h₁
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hx := p.1.1.2
  cases r
  · simp only [cond_false] at hlev level
    rcases eq_or_lt_of_le hx.1 with h | h
    · exact Or.inr h.symm
    · exact Or.inl ⟨⟨h, by linarith [level.2.1]⟩, hmemK⟩
  · simp only [cond_true] at hlev level
    rcases eq_or_lt_of_le hx.2 with h | h
    · exact Or.inr h
    · exact Or.inl ⟨⟨by linarith [level.2.1], h⟩, hmemK⟩

/-- The two ends of a picture lie in every rectangle of the picture. -/
theorem IsPictureRect.pictureEnd_mem {y₀ y₁ h₀ h₁ : ℝ} (hK : IsPictureRect ψ f y₀ y₁ h₀ h₁)
    (hf : f 0 ≤ f 1) (b : Bool) : pictureEnd ψ f b ∈ Icc y₀ y₁ ×ˢ Icc h₀ h₁ := by
  have h1 := hK.lt_snd
  have h2 := hK.snd_lt
  have h3 := hK.lt_height
  have h4 := hK.height_lt
  have ha := min_le_left (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2
  have hb := min_le_right (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2
  have hc := le_max_left (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2
  have hd := le_max_right (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2
  cases b
  · exact ⟨⟨by simp only [pictureEnd, cond_false]; linarith,
      by simp only [pictureEnd, cond_false]; linarith⟩,
      ⟨by simp only [pictureEnd, cond_false]; linarith,
        by simp only [pictureEnd, cond_false]; linarith⟩⟩
  · exact ⟨⟨by simp only [pictureEnd, cond_true]; linarith,
      by simp only [pictureEnd, cond_true]; linarith⟩,
      ⟨by simp only [pictureEnd, cond_true]; linarith,
        by simp only [pictureEnd, cond_true]; linarith⟩⟩

/-- **The zone of the picture lies in the free region, except for its points on the wall.**
For a rectangle `K` of the picture `(ψ, f)` and a turn in the zone of the straight legs, a
point of the zone of the picture of the exchange between the two ends of the picture is a
point of the free region over `K` or a point of the wall. -/
theorem mem_exchangeFree_or_of_mem_exchangeZone {y₀ y₁ h₀ h₁ : ℝ}
    (hK : IsPictureRect ψ f y₀ y₁ h₀ h₁) (hf : f 0 ≤ f 1)
    (level : cond r (mm < 0 ∧ 5 / 6 < ξ + mm ∧ ξ < 1) (0 < mm ∧ ξ + mm < 1 / 6 ∧ 0 < ξ))
    {p : (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hp : p ∈ exchangeZone r (pictureEnd ψ f false) (pictureEnd ψ f true) ξ mm) :
    p ∈ exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁) ∨ (p.1.1 : ℝ) = wallX r :=
  (mem_collarWallBox_or_of_mem_exchangeZone ((convex_Icc y₀ y₁).prod (convex_Icc h₀ h₁))
    (hK.pictureEnd_mem hf false) (hK.pictureEnd_mem hf true) level hp).imp_left Or.inr

end Skein.Bigon
