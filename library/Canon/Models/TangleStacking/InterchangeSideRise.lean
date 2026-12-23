import Canon.Models.TangleStacking.InterchangeSideLoop
import Canon.Models.TangleStacking.SideEdgeFar

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The side coordinate after `ρ`, constant `c` on the side circle, with a monotone angle lift
there, is `0` or `1`: for `0 < c < 1` the points off the side circle, a preconnected set, would be
sent onto both sides of the level circle `c` and not onto it. -/
theorem side_const_zero_or_one (ρ : Circle × I ≃ₜ Circle × I) (c : I)
    (hc : ∀ z, (ρ (z, 0)).2 = c)
    (hmono : ∀ Θ : C(ℝ × I, ℝ), (∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) →
      Monotone fun w : I => Θ (2 * Real.pi * (w : ℝ), 0)) :
    c = 0 ∨ c = 1 := by
  by_contra hne
  push Not at hne
  obtain ⟨hne0, hne1⟩ := hne
  have hc0 : (0 : ℝ) < c := lt_of_le_of_ne c.2.1 (fun h => hne0 (Subtype.ext h.symm))
  have hc1 : (c : ℝ) < 1 := lt_of_le_of_ne c.2.2 (fun h => hne1 (Subtype.ext h))
  refine hne0 (Subtype.ext ?_)
  have hrise : ∃ (z₀ : Circle) (s₁ : I), (0 : ℝ) < s₁ ∧ (c : ℝ) ≤ (ρ (z₀, s₁)).2 := by
    obtain ⟨Θ, hΘ⟩ := exists_angle_lift ρ
    have h00 : Θ (2 * Real.pi, 0) = Θ (0, 0) + 2 * Real.pi :=
      lift_turns_once_of_side ρ Θ hΘ 0 (fun x y => by rw [hc, hc]) (hmono Θ hΘ)
    obtain ⟨θ, hθ⟩ := exists_side_preimage_of_const ρ c hc Θ hΘ h00 1
    obtain ⟨q, hq⟩ := ρ.surjective (1, 1)
    have hq0 : (0 : ℝ) < q.2 := by
      rcases eq_or_lt_of_le q.2.2.1 with h | h
      · exfalso
        have e : q = (q.1, 0) := Prod.ext rfl (Subtype.ext h.symm)
        have := hc q.1
        rw [← e, hq] at this
        have h1 := congrArg Subtype.val this
        simp only [Set.Icc.coe_one] at h1
        linarith
      · exact h
    refine ⟨q.1, q.2, hq0, ?_⟩
    rw [show ((q.1, q.2) : Circle × I) = q from rfl, hq]
    simp only [Set.Icc.coe_one]
    exact hc1.le
  have := side_zero_of_side_const ρ c hc hmono hrise 1
  rw [hc] at this
  simp [this]

/-- The lower placing by a juxtaposition's horizontal map is injective. -/
theorem lowPlace_injective {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hfpos : ∀ p, 0 < fderiv ℝ f p (1, 0)) : Function.Injective (lowPlace f) := by
  rintro ⟨x, y, h⟩ ⟨x', y', h'⟩ e
  simp only [lowPlace, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  have hh : h = h' := by linarith
  subst hh
  rw [(strictMono_level hf hfpos h).injective e1, e2]

/-- The upper placing by a juxtaposition's horizontal map is injective. -/
theorem highPlace_injective {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hfpos : ∀ p, 0 < fderiv ℝ f p (1, 0)) : Function.Injective (highPlace f) := by
  rintro ⟨x, y, h⟩ ⟨x', y', h'⟩ e
  simp only [highPlace, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  have hh : h = h' := by linarith
  subst hh
  rw [(strictMono_level hf hfpos h).injective e1, e2]

/-- The height of a band point at an end of its band is `0` or `1`. -/
theorem height_of_end (T : RibbonTangle Lab) (b : Fin T.bands) (e : Bool) (s : I) :
    (T.toFun (.inl (b, if e then 1 else 0, s))).2.2 = 0 ∨
      (T.toFun (.inl (b, if e then 1 else 0, s))).2.2 = 1 := by
  have hsp := T.slot_spec b e
  rcases hk : T.slot (b, e) with k | k
  · rw [hk] at hsp
    left
    rw [hsp.2 s]
    rfl
  · rw [hk] at hsp
    right
    rw [hsp.2 s]
    rfl

/-- A band parameter `t` at an end is `if e then 1 else 0` for some `e`. -/
theorem exists_end_of_not_mem_Ioo {t : I} (ht : ¬ ((0 : ℝ) < t ∧ (t : ℝ) < 1)) :
    ∃ e : Bool, t = if e then 1 else 0 := by
  rcases eq_or_lt_of_le t.2.1 with h | h
  · exact ⟨false, Subtype.ext (by simp [← h])⟩
  · have h1 : (t : ℝ) = 1 := le_antisymm t.2.2 (not_lt.1 fun h' => ht ⟨h, h'⟩)
    exact ⟨true, Subtype.ext (by simp [h1])⟩

/-- A point of the side circle of `R`, off the middle plane, that is a point of the lower factor
is not sent by the reparametrisation to the far circle. -/
theorem not_far_of_low {R L T T' TT : RibbonTangle Lab} {P f f' φ : ℝ × ℝ → ℝ} {η n : ℝ}
    (hP : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P) (hPpos : ∀ p, 0 < fderiv ℝ P p (1, 0))
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfpos : ∀ p, 0 < fderiv ℝ f p (1, 0))
    (hη : 0 < η) (hη2 : 4 * η ≤ 1 / 2) (hTT : T.IsStacking T' TT) (hT : T.target = T'.source)
    (eTT : ∀ X, φ (P ((TT.toFun X).1, (TT.toFun X).2.2), (TT.toFun X).2.2) =
      seamBlend f f' n η ((TT.toFun X).1, (TT.toFun X).2.2))
    (hsubT : flagMap (lowPlace fun q => P (q.1, q.2 / 2)) '' ⋃ c, T.flagsOf c ⊆
      ⋃ c, R.flagsOf c)
    (hsubT' : flagMap (highPlace fun q => P (q.1, (1 + q.2) / 2)) '' ⋃ c, T'.flagsOf c ⊆
      ⋃ c, R.flagsOf c)
    (hsubL : flagMap (lowPlace f) '' ⋃ c, T.flagsOf c ⊆ ⋃ c, L.flagsOf c)
    (hεT : StraightAt T (4 * η)) (hεT' : StraightAt T' (4 * η))
    (hrow : ∀ h, 1 - 4 * η < h → h ≤ 1 → ∀ k : Fin T.target.length,
      f ((k : ℝ) - 1 / 4, h) = (k : ℝ) - 1 / 4 + n ∧ f ((k : ℝ) + 1 / 4, h) = (k : ℝ) + 1 / 4 + n)
    {j : Fin R.annuli} {j' : Fin L.annuli} {ρ : Circle × I ≃ₜ Circle × I}
    (hρ : ∀ q, levelMap φ (R.toFun (.inr (j, q))) = L.toFun (.inr (j', ρ q)))
    {z : Circle} (hc1 : (ρ (z, 0)).2 = 1) (hmid : (R.toFun (.inr (j, z, 0))).2.2 ≠ 1 / 2)
    (W : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I))
    (he : R.toFun (.inr (j, z, 0)) = lowPlace (fun q => P (q.1, q.2 / 2)) (T.toFun W)) :
    False := by
  have hex := side_circle_low_exact hP hPpos hη hη2 hTT hT eTT hsubT hsubT' hεT hεT' hrow W he
  have hL : L.toFun (.inr (j', (ρ (z, 0)).1, 1)) = lowPlace f (T.toFun W) := by
    have e1 : ρ (z, 0) = ((ρ (z, 0)).1, 1) := Prod.ext rfl hc1
    rw [← e1, ← hρ, he, hex]
  rcases W with ⟨b, t, s⟩ | ⟨i, w, s⟩
  · have ht : (0 : ℝ) < t ∧ (t : ℝ) < 1 := by
      by_contra hnt
      obtain ⟨e, rfl⟩ := exists_end_of_not_mem_Ioo hnt
      have hIoo : (R.toFun (.inr (j, z, 0))).2.2 ∈ Ioo (0 : ℝ) 1 := by
        rcases R.mem_Ioo (.inr (j, z, 0)) with h | ⟨b', e', s', h⟩
        · exact h
        · exact absurd h (by simp)
      rw [he] at hIoo hmid
      simp only [lowPlace] at hIoo hmid
      rcases height_of_end T b e s with h | h <;> rw [h] at hIoo hmid
      · simp at hIoo
      · exact hmid (by norm_num)
    have hs0 := side_edge_of_side_circle (lowPlace_half_injective hP hPpos) hsubT ht.1 he
    have hs1 := far_edge_of_far_circle (lowPlace_injective hf hfpos) hsubL ht.2 hL
    rw [hs0] at hs1
    exact absurd (congrArg Subtype.val hs1) (by simp)
  · have hs0 := side_ann_of_side_circle (lowPlace_half_injective hP hPpos) hsubT he
    have hs1 := far_ann_of_far_circle (lowPlace_injective hf hfpos) hsubL hL
    rw [hs0] at hs1
    exact absurd (congrArg Subtype.val hs1) (by simp)

/-- A point of the side circle of `R`, off the middle plane, that is a point of the upper factor
is not sent by the reparametrisation to the far circle. -/
theorem not_far_of_high {R L T T' TT : RibbonTangle Lab} {P f f' φ : ℝ × ℝ → ℝ} {η n : ℝ}
    (hP : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P) (hPpos : ∀ p, 0 < fderiv ℝ P p (1, 0))
    (hf' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f') (hfpos' : ∀ p, 0 < fderiv ℝ f' p (1, 0))
    (hη : 0 < η) (hη2 : 4 * η ≤ 1 / 2) (hTT : T.IsStacking T' TT) (hT : T.target = T'.source)
    (eTT : ∀ X, φ (P ((TT.toFun X).1, (TT.toFun X).2.2), (TT.toFun X).2.2) =
      seamBlend f f' n η ((TT.toFun X).1, (TT.toFun X).2.2))
    (hsubT : flagMap (lowPlace fun q => P (q.1, q.2 / 2)) '' ⋃ c, T.flagsOf c ⊆
      ⋃ c, R.flagsOf c)
    (hsubT' : flagMap (highPlace fun q => P (q.1, (1 + q.2) / 2)) '' ⋃ c, T'.flagsOf c ⊆
      ⋃ c, R.flagsOf c)
    (hsubL : flagMap (highPlace f') '' ⋃ c, T'.flagsOf c ⊆ ⋃ c, L.flagsOf c)
    (hεT : StraightAt T (4 * η)) (hεT' : StraightAt T' (4 * η))
    (hrow' : ∀ h, 0 ≤ h → h < 4 * η → ∀ k : Fin T'.source.length,
      f' ((k : ℝ) - 1 / 4, h) = (k : ℝ) - 1 / 4 + n ∧
        f' ((k : ℝ) + 1 / 4, h) = (k : ℝ) + 1 / 4 + n)
    {j : Fin R.annuli} {j' : Fin L.annuli} {ρ : Circle × I ≃ₜ Circle × I}
    (hρ : ∀ q, levelMap φ (R.toFun (.inr (j, q))) = L.toFun (.inr (j', ρ q)))
    {z : Circle} (hc1 : (ρ (z, 0)).2 = 1) (hmid : (R.toFun (.inr (j, z, 0))).2.2 ≠ 1 / 2)
    (W : (Fin T'.bands × I × I) ⊕ (Fin T'.annuli × Circle × I))
    (he : R.toFun (.inr (j, z, 0)) =
      highPlace (fun q => P (q.1, (1 + q.2) / 2)) (T'.toFun W)) :
    False := by
  have hex := side_circle_high_exact hP hPpos hη hη2 hTT hT eTT hsubT hsubT' hεT hεT' hrow' W he
  have hL : L.toFun (.inr (j', (ρ (z, 0)).1, 1)) = highPlace f' (T'.toFun W) := by
    have e1 : ρ (z, 0) = ((ρ (z, 0)).1, 1) := Prod.ext rfl hc1
    rw [← e1, ← hρ, he, hex]
  rcases W with ⟨b, t, s⟩ | ⟨i, w, s⟩
  · have ht : (0 : ℝ) < t ∧ (t : ℝ) < 1 := by
      by_contra hnt
      obtain ⟨e, rfl⟩ := exists_end_of_not_mem_Ioo hnt
      have hIoo : (R.toFun (.inr (j, z, 0))).2.2 ∈ Ioo (0 : ℝ) 1 := by
        rcases R.mem_Ioo (.inr (j, z, 0)) with h | ⟨b', e', s', h⟩
        · exact h
        · exact absurd h (by simp)
      rw [he] at hIoo hmid
      simp only [highPlace] at hIoo hmid
      rcases height_of_end T' b e s with h | h <;> rw [h] at hIoo hmid
      · exact hmid (by norm_num)
      · simp at hIoo
    have hs0 := side_edge_of_side_circle (highPlace_half_injective hP hPpos) hsubT' ht.1 he
    have hs1 := far_edge_of_far_circle (highPlace_injective hf' hfpos') hsubL ht.2 hL
    rw [hs0] at hs1
    exact absurd (congrArg Subtype.val hs1) (by simp)
  · have hs0 := side_ann_of_side_circle (highPlace_half_injective hP hPpos) hsubT' he
    have hs1 := far_ann_of_far_circle (highPlace_injective hf' hfpos') hsubL hL
    rw [hs0] at hs1
    exact absurd (congrArg Subtype.val hs1) (by simp)

/-- For an annulus of `R` whose side circle leaves the middle plane somewhere, the side coordinate
after the reparametrisation induced by the level map of the interchange law is `0` on the side
circle, so it does not fall anywhere off it. -/
theorem interchange_side_rise_of_off {A B A' B' AB A'B' L AA' BB' R : RibbonTangle Lab}
    {f₁ f₂ f₁' f₂' F₁ F₂ φ : ℝ × ℝ → ℝ} {gAB gA'B' : C(ℝ, ℝ)}
    (hf₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₁) (hf₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₂)
    (hf₁' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₁')
    (hf₂' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₂')
    (hF₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₁) (hF₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₂)
    (hp₁ : ∀ p, 0 < fderiv ℝ f₁ p (1, 0)) (hp₂ : ∀ p, 0 < fderiv ℝ f₂ p (1, 0))
    (hp₁' : ∀ p, 0 < fderiv ℝ f₁' p (1, 0)) (hp₂' : ∀ p, 0 < fderiv ℝ f₂' p (1, 0))
    (hP₁ : ∀ p, 0 < fderiv ℝ F₁ p (1, 0)) (hP₂ : ∀ p, 0 < fderiv ℝ F₂ p (1, 0))
    (hs₁ : ∀ x, f₁ ((A.toFun x).1, (A.toFun x).2.2) < gAB (A.toFun x).2.2)
    (hs₂ : ∀ x, gAB (B.toFun x).2.2 < f₂ ((B.toFun x).1, (B.toFun x).2.2))
    (hs₁' : ∀ x, f₁' ((A'.toFun x).1, (A'.toFun x).2.2) < gA'B' (A'.toFun x).2.2)
    (hs₂' : ∀ x, gA'B' (B'.toFun x).2.2 < f₂' ((B'.toFun x).1, (B'.toFun x).2.2))
    (hABa : AB.IsAssembledFrom ((flagMap (fun p => (f₁ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, A.flagsOf c) ∪ (flagMap (fun p => (f₂ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, B.flagsOf c)))
    (hA'B'a : A'B'.IsAssembledFrom ((flagMap (fun p => (f₁' (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, A'.flagsOf c) ∪ (flagMap (fun p => (f₂' (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, B'.flagsOf c)))
    (hL : AB.IsStacking A'B' L) (hAA' : A.IsStacking A' AA') (hBB' : B.IsStacking B' BB')
    (hRa : R.IsAssembledFrom ((flagMap (fun p => (F₁ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, AA'.flagsOf c) ∪ (flagMap (fun p => (F₂ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, BB'.flagsOf c)))
    (hA : A.target = A'.source) (hB : B.target = B'.source)
    (hABt : AB.target = A.target ++ B.target) (hA'B's : A'B'.source = A'.source ++ B'.source)
    {η : ℝ} (hη : 0 < η) (hη2 : 4 * η ≤ 1 / 2) (hεA : StraightAt A (4 * η))
    (hεA' : StraightAt A' (4 * η)) (hεB : StraightAt B (4 * η)) (hεB' : StraightAt B' (4 * η))
    (hεAB : StraightAt AB (4 * η)) (hεA'B' : StraightAt A'B' (4 * η))
    (eA : ∀ x, φ (F₁ ((AA'.toFun x).1, (AA'.toFun x).2.2), (AA'.toFun x).2.2) =
      seamBlend f₁ f₁' 0 η ((AA'.toFun x).1, (AA'.toFun x).2.2))
    (eB : ∀ y, φ (F₂ ((BB'.toFun y).1, (BB'.toFun y).2.2), (BB'.toFun y).2.2) =
      seamBlend f₂ f₂' (A.target.length : ℝ) η ((BB'.toFun y).1, (BB'.toFun y).2.2))
    (j : Fin R.annuli) (j' : Fin L.annuli) (ρ : Circle × I ≃ₜ Circle × I)
    (hρ : ∀ q, levelMap φ (R.toFun (.inr (j, q))) = L.toFun (.inr (j', ρ q)))
    (hoff : ∃ z, (R.toFun (.inr (j, z, 0))).2.2 ≠ 1 / 2) :
    ∃ (z₀ : Circle) (s₁ : I), (0 : ℝ) < s₁ ∧ ((ρ (1, 0)).2 : ℝ) ≤ (ρ (z₀, s₁)).2 := by
  have hpf := interchange_sideLoopForward hf₁ hf₂ hf₁' hf₂' hF₁ hF₂ hp₁ hp₂ hp₁' hp₂' hP₁ hP₂
    hs₁ hs₂ hs₁' hs₂' hABa hA'B'a hL hAA' hBB' hRa hA hB hABt hA'B's hη hη2 hεA hεA' hεB hεB'
    hεAB hεA'B' eA eB j j' ρ hρ
  have hc := side_const_of_sideLoopForward hpf
  rcases side_const_zero_or_one ρ _ hc (fun Θ hΘ => lift_monotone_of_sideLoopForward hpf Θ hΘ)
    with h0 | h1
  · refine ⟨1, 1, by norm_num, ?_⟩
    rw [h0]
    exact (ρ (1, 1)).2.2.1
  exfalso
  obtain ⟨z, hz⟩ := hoff
  have hc1 : (ρ (z, 0)).2 = 1 := (hc z).trans h1
  have hLG := isAssembledFrom_of_isStacking_juxt hABa hA'B'a hL
  have hRG := isAssembledFrom_of_isJuxt_stack hAA' hBB' hRa
  have hlenA : A.target.length = A'.source.length := congrArg List.length hA
  have hrowA : ∀ h, 1 - 4 * η < h → h ≤ 1 → ∀ k : Fin A.target.length,
      f₁ ((k : ℝ) - 1 / 4, h) = (k : ℝ) - 1 / 4 + 0 ∧
        f₁ ((k : ℝ) + 1 / 4, h) = (k : ℝ) + 1 / 4 + 0 := fun h hh h1 k => by
    obtain ⟨-, hl, hr⟩ :=
      (juxt_row_high hf₁ hf₂ hp₁ hp₂ hs₁ hs₂ hABa hABt hεA hεB hεAB hη2 hh h1).1 k
    exact ⟨by rw [hl]; ring, by rw [hr]; ring⟩
  have hrowB : ∀ h, 1 - 4 * η < h → h ≤ 1 → ∀ k : Fin B.target.length,
      f₂ ((k : ℝ) - 1 / 4, h) = (k : ℝ) - 1 / 4 + (A.target.length : ℝ) ∧
        f₂ ((k : ℝ) + 1 / 4, h) = (k : ℝ) + 1 / 4 + (A.target.length : ℝ) := fun h hh h1 k => by
    obtain ⟨-, hl, hr⟩ :=
      (juxt_row_high hf₁ hf₂ hp₁ hp₂ hs₁ hs₂ hABa hABt hεA hεB hεAB hη2 hh h1).2 k
    refine ⟨by rw [hl]; push_cast; ring, by rw [hr]; push_cast; ring⟩
  have hrowA' : ∀ h, 0 ≤ h → h < 4 * η → ∀ k : Fin A'.source.length,
      f₁' ((k : ℝ) - 1 / 4, h) = (k : ℝ) - 1 / 4 + 0 ∧
        f₁' ((k : ℝ) + 1 / 4, h) = (k : ℝ) + 1 / 4 + 0 := fun h h0 hh k => by
    obtain ⟨-, hl, hr⟩ :=
      (juxt_row_low hf₁' hf₂' hp₁' hp₂' hs₁' hs₂' hA'B'a hA'B's hεA' hεB' hεA'B' hη2 h0 hh).1 k
    exact ⟨by rw [hl]; ring, by rw [hr]; ring⟩
  have hrowB' : ∀ h, 0 ≤ h → h < 4 * η → ∀ k : Fin B'.source.length,
      f₂' ((k : ℝ) - 1 / 4, h) = (k : ℝ) - 1 / 4 + (A.target.length : ℝ) ∧
        f₂' ((k : ℝ) + 1 / 4, h) = (k : ℝ) + 1 / 4 + (A.target.length : ℝ) :=
    fun h h0 hh k => by
      obtain ⟨-, hl, hr⟩ :=
        (juxt_row_low hf₁' hf₂' hp₁' hp₂' hs₁' hs₂' hA'B'a hA'B's hεA' hεB' hεA'B' hη2 h0 hh).2 k
      refine ⟨by rw [hl, hlenA]; push_cast; ring, by rw [hr, hlenA]; push_cast; ring⟩
  rcases const_mem_of_isAssembledFrom hRG (.inr (j, z, 0)) with (h | h) | (h | h)
  · obtain ⟨W, hW, -⟩ := exists_of_const_mem_image h
    exact not_far_of_low hF₁ hP₁ hf₁ hp₁ hη hη2 hAA' hA eA
      (fun q hq => hRG.1 (Or.inl (Or.inl hq))) (fun q hq => hRG.1 (Or.inr (Or.inl hq)))
      (fun q hq => hLG.1 (Or.inl (Or.inl hq))) hεA hεA' hrowA hρ hc1 hz W hW
  · obtain ⟨W, hW, -⟩ := exists_of_const_mem_image h
    exact not_far_of_low hF₂ hP₂ hf₂ hp₂ hη hη2 hBB' hB eB
      (fun q hq => hRG.1 (Or.inl (Or.inr hq))) (fun q hq => hRG.1 (Or.inr (Or.inr hq)))
      (fun q hq => hLG.1 (Or.inl (Or.inr hq))) hεB hεB' hrowB hρ hc1 hz W hW
  · obtain ⟨W, hW, -⟩ := exists_of_const_mem_image h
    exact not_far_of_high hF₁ hP₁ hf₁' hp₁' hη hη2 hAA' hA eA
      (fun q hq => hRG.1 (Or.inl (Or.inl hq))) (fun q hq => hRG.1 (Or.inr (Or.inl hq)))
      (fun q hq => hLG.1 (Or.inr (Or.inl hq))) hεA hεA' hrowA' hρ hc1 hz W hW
  · obtain ⟨W, hW, -⟩ := exists_of_const_mem_image h
    exact not_far_of_high hF₂ hP₂ hf₂' hp₂' hη hη2 hBB' hB eB
      (fun q hq => hRG.1 (Or.inl (Or.inr hq))) (fun q hq => hRG.1 (Or.inr (Or.inr hq)))
      (fun q hq => hLG.1 (Or.inr (Or.inr hq))) hεB hεB' hrowB' hρ hc1 hz W hW

end TangleStacking
