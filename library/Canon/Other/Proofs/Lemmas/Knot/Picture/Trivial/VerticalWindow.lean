import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.CriticalSheet
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.MorseKind
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.RegularFibre
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.SaddleLine
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.VerticalAxes

/-!
# Morse windows about vertical critical points

A vertical critical point of a nice surface is alone over its place. Over a small disc the slices
just beside its time are a saddle or a circle on one side and nothing on the other; in Morse axes
of which the second is vertical these descend if run with increasing second coordinate, or
upwards from the first axis for the circle. All is one layer; the sign of the first coordinate is
that of a linear form of the plane on the hyperbolas and at the rim.

## Main results

* `LinkCobordism.exists_isLayeredWindow_of_vertical`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {p : SpaceTime}

/-- Pieces given in the coordinates that meet in the projection only the higher in the second
coordinate later form a steady listing, if the height follows that coordinate over a place and no
point of them has a vertical tangent vector. -/
private lemma isSteadyListing_of_coordinates (D : T.MorseData p) {N : Set (ℝ × ℝ)}
    (hgood : ∀ w ∈ N, ContDiffAt ℝ ∞ D.map w ∧ D.point w ∈ T.carrier ∧
      (w ≠ 0 → ¬ T.IsCriticalPoint (D.point w) ∧ T.HasNoVerticalTangent (D.point w)))
    (horder : ∀ a ∈ N, ∀ b ∈ N, (D.map a 0, D.map a 1) = (D.map b 0, D.map b 1) →
      |a.1 - b.1| ≤ |a.2 - b.2| / 2 ∧ (a.2 < b.2 → D.map a 2 < D.map b 2))
    {τ r : ℝ} (hτ : τ ≠ p.2) {W : Set (ℝ × ℝ)}
    (hnear : ∀ q ∈ T.carrier, q.2 = τ → shadowPoint q ∈ roundDisc (shadowPoint p) r →
      ∃ w ∈ W, D.point w = q)
    {m : ℕ} (closed : Finset (Fin m)) (c : Fin m → ℝ → ℝ × ℝ) (hc : ∀ i, Continuous (c i))
    (hpt : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, c i s ∈ N ∧ (D.point (c i s)).2 = τ ∧
      shadowPoint (D.point (c i s)) ∈ roundDisc (shadowPoint p) r)
    (hcov : ∀ w ∈ W, (D.point w).2 = τ → shadowPoint (D.point w) ∈ roundDisc (shadowPoint p) r →
      ∃ i, w ∈ c i '' Icc 0 1)
    (hinj : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, c i s = c j u →
      i = j ∧ (s = u ∨ i ∈ closed ∧ (s = 0 ∧ u = 1 ∨ s = 1 ∧ u = 0)))
    (hclosed : ∀ i ∈ closed, c i 0 = c i 1)
    (hrim : ∀ i ∉ closed, ∀ s ∈ ({0, 1} : Set ℝ),
      distSq (shadowPoint p) (D.map (c i s)) = r ^ 2)
    (hlater : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, (i < j ∨ i = j ∧ s < u) →
      (D.map (c i s) 0, D.map (c i s) 1) = (D.map (c j u) 0, D.map (c j u) 1) → c i s ≠ c j u →
        (c i s).2 < (c j u).2) :
    T.IsSteadyListing τ (shadowPoint p) r closed (fun i s => D.map (c i s)) := by
  have hmapinj : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      D.map (c i s) = D.map (c j u) → c i s = c j u := fun i j s hs u hu h => by
    obtain ⟨h₁, h₂⟩ := horder _ (hpt i s hs).1 _ (hpt j u hu).1 (by rw [h])
    obtain ⟨-, h₃⟩ := horder _ (hpt j u hu).1 _ (hpt i s hs).1 (by rw [h])
    have e : (c i s).2 = (c j u).2 := by
      rcases lt_trichotomy (c i s).2 (c j u).2 with g | g | g
      exacts [absurd (h₂ g) (by rw [h]; exact lt_irrefl _), g,
        absurd (h₃ g) (by rw [h]; exact lt_irrefl _)]
    rw [e, sub_self, abs_zero, zero_div, abs_nonpos_iff, sub_eq_zero] at h₁
    exact Prod.ext h₁ e
  have hpoint : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, D.point (c i s) = (D.map (c i s), τ) := fun i s hs =>
    Prod.ext rfl (hpt i s hs).2.1
  refine ⟨
    { continuousOn := fun i s hs =>
        ((hgood _ (hpt i s hs).1).1.continuousAt.comp (hc i).continuousAt).continuousWithinAt
      cover := Set.ext fun y => ⟨fun ⟨hy, hd⟩ => ?_, fun hy => ?_⟩
      eq_imp := fun i j s hs u hu h => hinj i j s hs u hu (hmapinj i j s hs u hu h)
      closed_eq := fun i hi => congrArg D.map (hclosed i hi)
      rim := hrim
      later_higher := fun i j s hs u hu hij hsh hne => (horder _ (hpt i s hs).1 _ (hpt j u hu).1
        hsh).2 (hlater i j s hs u hu hij hsh fun e => hne (congrArg D.map e)) },
    fun i s hs => .inl ?_⟩
  · obtain ⟨w, hw, hwy⟩ := hnear (y, τ) hy rfl hd
    obtain ⟨i, s, hs, rfl⟩ := hcov w hw (by rw [hwy]) (by rw [hwy]; exact hd)
    exact mem_iUnion.2 ⟨i, s, hs, congrArg Prod.fst hwy⟩
  · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hy
    exact ⟨hpoint i s hs ▸ (hgood _ (hpt i s hs).1).2.1, (hpt i s hs).2.2⟩
  · rw [← hpoint i s hs]
    refine ((hgood _ (hpt i s hs).1).2.2 fun e => hτ ?_).2
    rw [← (hpt i s hs).2.1, e, D.point_zero]

/-- A vertical non-degenerate critical point of a nice surface has arbitrarily small layered Morse
windows. -/
theorem exists_isLayeredWindow_of_vertical (hT : T.IsNice) (hp : T.IsNondegenerateCriticalPoint p)
    (hv : ¬ T.HasNoVerticalTangent p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r a b : ℝ, r < δ ∧ p.2 - δ < a ∧ a < p.2 ∧ p.2 < b ∧ b < p.2 + δ ∧
      T.IsLayeredWindow (shadowPoint p) r a b := by
  obtain ⟨D, hker0, hker1, hup, ha, hcap⟩ := exists_verticalAxes hT hp hv
  obtain ⟨N, hN, hgood, horder, hopp⟩ := D.exists_verticalEstimates hker0 hker1 hup ha hcap
  obtain ⟨-, -, -, halone⟩ := hT.vertical_critical p hp.1 hv
  have hσ0 : D.σ ≠ 0 := by rcases D.sign_σ with a | a <;> simp [a]
  set x := shadowPoint p with hx
  have hnear : ∀ W ∈ 𝓝 (0 : ℝ × ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ τ in 𝓝 p.2, ∀ q ∈ T.carrier,
      q.2 = τ → shadowPoint q ∈ roundDisc x r → ∃ w ∈ W, D.point w = q := fun W hW => by
    have hU : ∀ q : T.fibre x p.2, {y | y ∈ T.carrier → ∃ w ∈ W, D.point w = y} ∈ 𝓝 q.1 := by
      rintro ⟨q, hq⟩
      obtain rfl : q = p := halone q hq.1 hq.2.1 hq.2.2
      exact eventually_nhdsWithin_iff.1 (D.cover W hW)
    filter_upwards [T.eventually_near_fibre _ hU] with r hr
    filter_upwards [hr] with τ hτ q hq hqτ hd
    obtain ⟨-, h⟩ := hτ q hq hqτ hd
    exact h hq
  have hdir : ∀ c₁ c₂ : ℝ, c₁ ≠ 0 →
      (fderiv ℝ D.map 0 (c₁, c₂) 0, fderiv ℝ D.map 0 (c₁, c₂) 1) ≠ (0 : ℝ × ℝ) := by
    intro c₁ c₂ hc₁ h
    rw [show (c₁, c₂) = c₁ • ((1 : ℝ), (0 : ℝ)) + c₂ • ((0 : ℝ), (1 : ℝ)) by simp, map_add,
      map_smul, map_smul] at h
    obtain ⟨h0, h1⟩ := Prod.mk_eq_zero.1 h
    simp [hker0, hker1, hc₁] at h0 h1
    exact ha (Prod.mk_eq_zero.2 ⟨h0, h1⟩)
  suffices h : ∃ W ∈ 𝓝 (0 : ℝ × ℝ), W ⊆ N ∧
      (∃ (κ : Type) (_ : Fintype κ) (B : κ → T.Branch x p.2),
        (∀ w ∈ W, D.σ * w.1 ^ 2 + D.ρ * w.2 ^ 2 = 0 → w ≠ 0 →
          ∃ i, ∃ s ∈ Icc (-(B i).width) (B i).width, (B i).curve s = D.map w) ∧
        ∀ i j, ∀ s ∈ Icc (-(B i).width) (B i).width, ∀ u ∈ Icc (-(B j).width) (B j).width,
          (B i).curve s = (B j).curve u → i = j ∨ s = 0) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ θ in 𝓝[>] (0 : ℝ),
        (∀ q ∈ T.carrier, q.2 ∈ Icc (p.2 - θ) (p.2 + θ) → shadowPoint q ∈ roundDisc x r →
            ∃ w ∈ W, D.point w = q) →
          D.ρ = D.σ ∧ T.HasSeparateLayers (p.2 + D.σ * θ) x r 1 ∅ ∧
              T.HasSeparateLayers (p.2 - D.σ * θ) x r 0 ∅ ∨
            D.ρ ≠ D.σ ∧ T.HasPairLayers x r (p.2 - θ) (p.2 + θ) ∅ by
    obtain ⟨W, hW, hWN, ⟨κ, _, B, hBcov, hBdisj⟩, hsides⟩ := h
    have hclean := T.frequently_rim_clean hT.contact B (by
      filter_upwards [hnear W hW, self_mem_nhdsWithin] with r hr (hr0 : 0 < r) y hy hyt hrim
      obtain ⟨w, hw, rfl⟩ := hr.self_of_nhds y hy hyt (le_of_eq hrim)
      exact hBcov w hw (by simp only [MorseData.point] at hyt; linarith) fun h => by
        rw [h, D.point_zero, hx] at hrim
        simp [shadowPoint] at hrim
        exact hr0.ne' (pow_eq_zero_iff two_ne_zero |>.1 hrim.symm)) hBdisj
    refine D.exists_isLayeredWindow_of_steady hp hδ ((hclean.and_eventually
      ((hnear W hW).and hsides)).mono fun r ⟨hclean, hnear, hsides⟩ =>
        ⟨?_, ∅, .of_forall fun τ q _ _ _ => Finset.notMem_empty _, ?_⟩)
    · filter_upwards [hclean, hnear] with τ hcl hn
      refine ⟨hcl.1, hcl.2, fun y hy hyτ hd hc => ?_⟩
      obtain ⟨w, hw, rfl⟩ := hn y hy hyτ hd
      by_cases hw0 : w = 0
      · rw [hw0, D.point_zero]
      · exact absurd hc ((hgood w (hWN hw)).2.2 hw0).1
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
    filter_upwards [hsides, Ioo_mem_nhdsGT hη] with θ hθ hθη
    refine hθ fun q hq hqt hd => hball q.2 ?_ q hq rfl hd
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hqt.1, hθη.2], by linarith [hqt.2, hθη.2]⟩
  have htimes : ∀ θ : ℝ, 0 < θ → p.2 + D.σ * θ ∈ Icc (p.2 - θ) (p.2 + θ) ∧
      p.2 - D.σ * θ ∈ Icc (p.2 - θ) (p.2 + θ) := fun θ hθ => by
    rcases D.sign_σ with h | h <;> rw [h] <;> constructor <;> constructor <;> linarith
  by_cases hρ : D.ρ = D.σ
  · -- an extremum
    refine ⟨N, hN, subset_rfl, ⟨PEmpty, inferInstance, PEmpty.elim,
      fun w _ hw hne => absurd ?_ hne, fun i => i.elim⟩, ?_⟩
    · rw [hρ, ← mul_add] at hw
      have := (mul_eq_zero.1 hw).resolve_left hσ0
      exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg w.2]))
        (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg w.1]))
    filter_upwards [D.eventually_circle hN] with r hr
    filter_upwards [hr, self_mem_nhdsWithin] with θ hcirc (hθ : 0 < θ) hnear
    have hne : D.σ * θ ≠ 0 := mul_ne_zero hσ0 hθ.ne'
    obtain ⟨hplus, hminus⟩ := htimes θ hθ
    refine .inl ⟨hρ, ?_, ?_⟩
    · obtain ⟨c, hc, hq, h01, hinjc, hsurj, hlow⟩ := exists_circleParam hθ
      refine ⟨1, Finset.univ, fun _ s => D.map (c s), rfl, isSteadyListing_of_coordinates D hgood
        horder (fun e => hne (by linarith)) (fun q hq hqt => hnear q hq (hqt ▸ hplus)) Finset.univ
        (fun _ => c) (fun _ => hc)
        (fun _ s _ => ⟨(hcirc _ (hq s)).1, ?_, (hcirc _ (hq s)).2⟩)
        (fun w _ hwτ _ => ⟨0, hsurj w ?_⟩) (fun i j s hs u hu h => ⟨Subsingleton.elim i j, ?_⟩)
        (fun _ _ => h01) (fun i hi => absurd (Finset.mem_univ i) hi)
        (fun i j s hs u hu hij hsh hsu => ?_), Subsingleton.strictMono _⟩
      · simp only [MorseData.point, hρ]
        rw [← hq s]; ring
      · simp only [MorseData.point, hρ] at hwτ
        exact mul_left_cancel₀ hσ0 (by linarith)
      · rcases hs.2.lt_or_eq with hs1 | rfl <;> rcases hu.2.lt_or_eq with hu1 | rfl
        · exact .inl (hinjc ⟨hs.1, hs1⟩ ⟨hu.1, hu1⟩ h)
        · exact .inr ⟨Finset.mem_univ i, .inl ⟨hinjc ⟨hs.1, hs1⟩ ⟨le_rfl, zero_lt_one⟩
            (h.trans h01.symm), rfl⟩⟩
        · exact .inr ⟨Finset.mem_univ i, .inr ⟨rfl, hinjc ⟨hu.1, hu1⟩ ⟨le_rfl, zero_lt_one⟩
            (h.symm.trans h01.symm)⟩⟩
        · exact .inl rfl
      · have hsu' : s < u := hij.elim (fun h => absurd (Subsingleton.elim i j) h.ne) And.right
        have hneg := hopp _ (hcirc _ (hq s)).1 _ (hcirc _ (hq u)).1 hsu hsh
          ((hq s).trans (hq u).symm)
        rcases mul_neg_iff.1 hneg with ⟨g, g'⟩ | ⟨g, g'⟩
        · exact absurd (hlow u hu s hs g' g) (not_lt.2 hsu'.le)
        · exact g.trans g'
    · refine ⟨0, ∅, _, rfl, isSteadyListing_of_coordinates D hgood horder (m := 0)
        (fun e => hne (by linarith)) (fun q hq hqt => hnear q hq (hqt ▸ hminus)) ∅
        (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun w _ hwτ _ => ?_)
        (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0),
        Subsingleton.strictMono _⟩
      exfalso
      simp only [MorseData.point, hρ] at hwτ
      have : w.1 ^ 2 + w.2 ^ 2 = -θ := mul_left_cancel₀ hσ0 (by linarith)
      nlinarith [sq_nonneg w.1, sq_nonneg w.2]
  -- a saddle
  have hρ' : D.ρ = -D.σ := by
    rcases D.sign_σ with a | a <;> rcases D.sign_ρ with b | b <;> simp [a, b] at hρ ⊢
  have hswap : Continuous fun w : ℝ × ℝ => (w.2, w.1) := by fun_prop
  obtain ⟨ψ, hψa⟩ := SeparatingDual.exists_eq_one (R := ℝ) ha
  have hψ : ∀ u, ψ (fderiv ℝ D.map 0 u 0, fderiv ℝ D.map 0 u 1) = u.1 := fun u => by
    have e : (fderiv ℝ D.map 0 u 0, fderiv ℝ D.map 0 u 1) =
        u.1 • (fderiv ℝ D.map 0 (1, 0) 0, fderiv ℝ D.map 0 (1, 0) 1) := by
      conv_lhs => rw [show u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) by
        simp, map_add, map_smul, map_smul]
      simp [hker0, hker1]
    rw [e, map_smul, hψa, smul_eq_mul, mul_one]
  obtain ⟨Wl, hWl, hsign⟩ := D.exists_saddleLine hψ
  obtain ⟨W₁, hW₁, hW₁N, harcs₁⟩ := D.exists_saddleArcs (fun e _ => hdir 1 e one_ne_zero)
    (inter_mem hN hWl)
  obtain ⟨W₂, hW₂, -, harcs₂⟩ := D.swap.exists_saddleArcs
    (V := (fun w => (w.2, w.1)) ⁻¹' (N ∩ Wl))
    (fun e he => by
      rw [D.fderiv_swap]
      exact hdir e 1 (by rcases he with rfl | rfl <;> norm_num))
    ((hswap.tendsto' 0 0 rfl).eventually (inter_mem hN hWl))
  obtain ⟨B, W₀, hW₀, hBcov, -, hBdisj⟩ := D.exists_saddleBranches hρ'
    (fun e he => hdir e 1 (by rcases he with rfl | rfl <;> norm_num)) hN fun a ha b hb h => by
      obtain ⟨h₁, h₂⟩ := horder a ha b hb (by rw [h])
      obtain ⟨-, h₃⟩ := horder b hb a ha (by rw [h])
      have e : a.2 = b.2 := by
        rcases lt_trichotomy a.2 b.2 with g | g | g
        exacts [absurd (h₂ g) (by rw [h]; exact lt_irrefl _), g,
          absurd (h₃ g) (by rw [h]; exact lt_irrefl _)]
      rw [e, sub_self, abs_zero, zero_div, abs_nonpos_iff, sub_eq_zero] at h₁
      exact Prod.ext h₁ e
  refine ⟨W₁ ∩ (fun w => (w.2, w.1)) ⁻¹' W₂ ∩ W₀,
    inter_mem (inter_mem hW₁ ((hswap.tendsto' 0 0 rfl).eventually hW₂)) hW₀,
    fun w hw => (hW₁N hw.1.1).1, ⟨Bool, inferInstance, B, fun w hw hq _ => hBcov w hw.2 hq, hBdisj⟩,
    ?_⟩
  filter_upwards [harcs₁, harcs₂, self_mem_nhdsWithin] with r hr₁ hr₂ (hr : 0 < r)
  filter_upwards [hr₁, hr₂, hsign r hr, self_mem_nhdsWithin] with θ h₁ h₂ hsgn' (hθ : 0 < θ) hnear
  have hne : D.σ * θ ≠ 0 := mul_ne_zero hσ0 hθ.ne'
  obtain ⟨hplus, hminus⟩ := htimes θ hθ
  have htime : ∀ w : ℝ × ℝ, |(D.point w).2 - p.2| = |w.1 ^ 2 - w.2 ^ 2| := fun w => by
    rw [show (D.point w).2 - p.2 = D.σ * (w.1 ^ 2 - w.2 ^ 2) by
      simp only [MorseData.point, hρ']; ring, abs_mul]
    rcases D.sign_σ with h | h <;> simp [h]
  have hbool : ∀ i j : Fin 2, i < j → finTwoEquiv i = false ∧ finTwoEquiv j = true := by decide
  have hpair : ∀ {τ : ℝ} {γ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)},
      T.IsSteadyListing τ x r ∅ γ → T.IsPairListing τ x r ∅ 0 γ 1 0 := fun h =>
    ⟨h, by decide, by simp [LinkCobordism.layer], by simp [LinkCobordism.layer],
      fun i j hij => .inr (.inr (by revert hij; revert i j; decide))⟩
  obtain ⟨c, hc, hcov, hpt, hrim, hsgn, hmono, -⟩ := h₁
  obtain ⟨d, hd₀, hcov', hpt', hrim', hsgn₂, hmono', hends⟩ := h₂
  refine .inr ⟨hρ, 0, ψ, ψ x, fun q hq hqr _ e => ?_, p.2 + D.σ * θ, p.2 - D.σ * θ, ?_, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := hnear q hq.1 hq.2.2 hq.2.1
    have h := hsgn' w (hW₁N hw.1.1).2
      (.inl ⟨htime w ▸ abs_le.2 ⟨by linarith [hq.2.2.1], by linarith [hq.2.2.2]⟩, hqr⟩)
    have e' : ψ (D.map w 0, D.map w 1) = ψ x := e
    simp [e', hx] at h
  · rcases D.sign_σ with h | h <;> rw [h]
    exacts [.inr ⟨by ring, by ring⟩, .inl ⟨by ring, by ring⟩]
  constructor
  · refine ⟨2, _, 1, 0, hpair (isSteadyListing_of_coordinates D hgood horder
      (fun e => hne (by linarith)) (fun q hq hqt => hnear q hq (hqt ▸ hplus)) ∅
      (fun i => c (finTwoEquiv i)) (fun i => hc _)
      (fun i s hs => ⟨(hpt _ s hs).1.1, ?_, (hpt _ s hs).2.2⟩) (fun w hw hwτ hd => ?_)
      (fun i j s hs u hu h => ?_) (fun i hi => absurd hi (Finset.notMem_empty i))
      (fun i _ => hrim _) (fun i j s hs u hu hij hsh hsu => ?_)), fun s hs => ?_, fun s hs => ?_⟩
    · simp only [MorseData.point, hρ']
      rw [← (hpt _ s hs).2.1]; ring
    · simp only [MorseData.point, hρ'] at hwτ
      obtain ⟨b, hb⟩ := mem_iUnion.1 (hcov w hw.1.1 (mul_left_cancel₀ hσ0 (by linarith)) hd)
      exact ⟨finTwoEquiv.symm b, by rwa [Equiv.apply_symm_apply]⟩
    · have hb : finTwoEquiv i = finTwoEquiv j := by
        have g₁ := hsgn s u
        have g₂ := hsgn u s
        have := congrArg Prod.fst h
        revert this
        cases finTwoEquiv i <;> cases finTwoEquiv j <;> intro this <;>
          first | rfl | linarith [g₁.1, g₁.2, g₂.1, g₂.2]
      rw [hb] at h
      exact ⟨finTwoEquiv.injective hb, .inl ((hmono _).injective (congrArg Prod.snd h))⟩
    · rcases hij with hij | ⟨rfl, hlt⟩
      · -- two points of different arcs are never over one place
        obtain ⟨ei, ej⟩ := hbool i j hij
        obtain ⟨hd, -⟩ := horder _ (hpt _ s hs).1.1 _ (hpt _ u hu).1.1 hsh
        simp only [ei, ej] at hd
        exfalso
        have q₁ : |(c false s).2| < -(c false s).1 :=
          abs_lt_of_sq_lt_sq (by nlinarith [(hpt false s hs).2.1]) (by linarith [(hsgn s u).1])
        have q₂ : |(c true u).2| < (c true u).1 :=
          abs_lt_of_sq_lt_sq (by nlinarith [(hpt true u hu).2.1]) (hsgn s u).2.le
        have := (neg_le_abs ((c false s).1 - (c true u).1)).trans hd
        have := abs_sub (c false s).2 (c true u).2
        linarith [abs_nonneg ((c false s).2 - (c true u).2)]
      · exact hmono _ hlt
    · exact (sub_pos.1 (pos_of_mul_pos_right
        (hsgn' _ (hpt true s hs).1.2 (.inr (hpt true s hs).2.1)) (hsgn s s).2.le))
    · exact (sub_neg.1 (neg_of_mul_pos_right
        (hsgn' _ (hpt false s hs).1.2 (.inr (hpt false s hs).2.1)) (hsgn s s).1.le))
  -- one arc is seen injectively
  have harc : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      (D.map ((d b s).2, (d b s).1) 0, D.map ((d b s).2, (d b s).1) 1) =
        (D.map ((d b u).2, (d b u).1) 0, D.map ((d b u).2, (d b u).1) 1) → d b s = d b u := by
    intro b s hs u hu hsh
    obtain ⟨hd, -⟩ := horder _ (hpt' b s hs).1.1 _ (hpt' b u hu).1.1 hsh
    set a₁ := (d b s).1
    set a₂ := (d b s).2
    set b₁ := (d b u).1
    set b₂ := (d b u).2
    have q₁ : a₁ ^ 2 - a₂ ^ 2 = θ := (hpt' b s hs).2.1
    have q₂ : b₁ ^ 2 - b₂ ^ 2 = θ := (hpt' b u hu).2.1
    have habs : |a₂| < |a₁| := sq_lt_sq.1 (by nlinarith)
    have habs' : |b₂| < |b₁| := sq_lt_sq.1 (by nlinarith)
    have hsum : |a₁ + b₁| = |a₁| + |b₁| := by
      have g₁ := hsgn₂ s s
      have g₂ := hsgn₂ u u
      simp only [a₁, b₁]
      cases b
      · rw [abs_of_neg g₁.1, abs_of_neg g₂.1, abs_of_neg (by linarith [g₁.1, g₂.1])]; ring
      · rw [abs_of_pos g₁.2, abs_of_pos g₂.2, abs_of_pos (by linarith [g₁.2, g₂.2])]
    have he : |a₁ - b₁| * |a₁ + b₁| = |a₂ - b₂| * |a₂ + b₂| := by
      rw [← abs_mul, ← abs_mul]; congr 1; linear_combination q₁ - q₂
    have hlt : |a₂ + b₂| < |a₁ + b₁| := by
      rw [hsum]; exact (abs_add_le _ _).trans_lt (add_lt_add habs habs')
    change |a₂ - b₂| ≤ |a₁ - b₁| / 2 at hd
    have hzero : |a₂ - b₂| = 0 := by
      nlinarith [abs_nonneg (a₂ - b₂), abs_nonneg (a₁ - b₁), abs_nonneg (a₂ + b₂)]
    rw [hzero, zero_mul, mul_eq_zero] at he
    have h₁ : a₁ = b₁ := sub_eq_zero.1 (abs_eq_zero.1 (he.resolve_right (by
      linarith [abs_nonneg (a₂ + b₂)])))
    exact Prod.ext h₁ (sub_eq_zero.1 (abs_eq_zero.1 hzero))
  refine ⟨2, _, 1, 0, hpair (isSteadyListing_of_coordinates D hgood horder
    (fun e => hne (by linarith)) (fun q hq hqt => hnear q hq (hqt ▸ hminus)) ∅
    (fun i s => ((d (finTwoEquiv i) s).2, (d (finTwoEquiv i) s).1)) (fun i => ?_)
    (fun i s hs => ⟨(hpt' _ s hs).1.1, ?_, (hpt' _ s hs).2.2⟩) (fun w hw hwτ hd => ?_)
    (fun i j s hs u hu h => ?_) (fun i hi => absurd hi (Finset.notMem_empty i))
    (fun i _ => hrim' _) (fun i j s hs u hu hij hsh hsu => ?_)), fun i _ => ?_⟩
  · exact hswap.comp (hd₀ _)
  · simp only [MorseData.point, hρ']
    rw [← (hpt' _ s hs).2.1]; ring
  · simp only [MorseData.point, hρ'] at hwτ
    obtain ⟨b, s, hs, hb⟩ := mem_iUnion.1
      (hcov' (w.2, w.1) hw.1.2 (mul_left_cancel₀ hσ0 (by linarith)) hd)
    exact ⟨finTwoEquiv.symm b, s, hs, by simp [hb]⟩
  · obtain ⟨h₂', h₁'⟩ := Prod.ext_iff.1 h
    simp only at h₁' h₂'
    have hb : finTwoEquiv i = finTwoEquiv j := by
      have g₁ := hsgn₂ s u
      have g₂ := hsgn₂ u s
      revert h₁'
      cases finTwoEquiv i <;> cases finTwoEquiv j <;> intro h₁' <;>
        first | rfl | linarith [g₁.1, g₁.2, g₂.1, g₂.2]
    rw [hb] at h₂'
    exact ⟨finTwoEquiv.injective hb, .inl ((hmono' _).injective h₂')⟩
  · rcases hij with hij | ⟨rfl, -⟩
    · obtain ⟨ei, ej⟩ := hbool i j hij
      simp only [ei, ej]
      linarith [(hsgn₂ s u).1, (hsgn₂ s u).2]
    · exact absurd (harc _ s hs u hu hsh) fun e => hsu (by rw [e])
  refine ⟨fun s hs u hu h => (hmono' _).injective (congrArg Prod.snd (harc _ s hs u hu h)),
    fun s hs => ?_, ?_⟩
  · have hpoint := (hpt' (finTwoEquiv i) s hs)
    have htime' : (D.point ((d (finTwoEquiv i) s).2, (d (finTwoEquiv i) s).1)).2 =
        p.2 - D.σ * θ := by
      simp only [MorseData.point, hρ']
      rw [← hpoint.2.1]; ring
    rw [show ((D.map ((d (finTwoEquiv i) s).2, (d (finTwoEquiv i) s).1), p.2 - D.σ * θ) :
      SpaceTime) = D.point ((d (finTwoEquiv i) s).2, (d (finTwoEquiv i) s).1) from
      Prod.ext rfl htime'.symm]
    refine ((hgood _ hpoint.1.1).2.2 fun e => hne ?_).2
    rw [show ((d (finTwoEquiv i) s).2, (d (finTwoEquiv i) s).1) = 0 from e, D.point_zero] at htime'
    linarith
  · -- at the rim the form has the sign of the first coordinate
    have key : ∀ s ∈ ({0, 1} : Set ℝ), 0 < (d (finTwoEquiv i) s).2 *
        (ψ (D.map ((d (finTwoEquiv i) s).2, (d (finTwoEquiv i) s).1) 0,
          D.map ((d (finTwoEquiv i) s).2, (d (finTwoEquiv i) s).1) 1) - ψ x) := fun s hs => by
      obtain ⟨hm, hq, -⟩ := hpt' (finTwoEquiv i) s
        (by rcases hs with rfl | rfl <;> constructor <;> norm_num)
      exact hsgn' _ hm.2 (.inl ⟨le_of_eq (by rw [abs_sub_comm, hq, abs_of_pos hθ]),
        hrim' _ s hs⟩)
    exact mul_neg_of_neg_of_pos (neg_of_mul_pos_right (key 0 (.inl rfl)) (hends _).1.le)
      (pos_of_mul_pos_right (key 1 (.inr rfl)) (hends _).2.le)

end Canon.LinkCobordism
