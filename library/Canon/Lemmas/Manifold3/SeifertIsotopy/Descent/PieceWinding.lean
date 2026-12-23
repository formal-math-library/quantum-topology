/-
The winding of a piece in a part with a crossing of given level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StripEnds

/-!
# The winding of a piece

Cut a piece of a part at the bottom circle into passages. If some passage across a strip of the
part has the level `j` then, in the height less `j` times the position, the piece moves by one at
most, as the fractions at the bottom circle cancel. So with `x` the net number of strips crossed
its winding is `x` times that of the level plus the multiplicity times that move. An essential
piece of winding zero then crosses as many strips as the multiplicity, and the level winds once.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.exists_winding_of_level`
* `Manifold3.SeifertIsotopy.LevelFrame.natAbs_of_winding_eq_zero`
-/

open Set Function Filter Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M}
  {α β : Fin 3 → ℤ} {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)}

omit [T2Space M] in
/-- A passage between two points of the sides beside the level `j` moves by one at most. -/
theorem IsPassage.step_of_gaps {k : ℤ} {u w : ℝ} {c : ℝ → ℂ}
    (hγ : IsCrossingCircle (D := D) γ) (hS : IsStripRel (F.crossingEnds γ k)) {j : ℤ}
    (hj : HasLevel (F.crossingEnds γ k) j) (h : F.IsPassage γ k u w c) (hu : c u ∉ spots)
    (hw : c w ∉ spots) :
    ∃ x d : ℤ, |d| ≤ 1 ∧ 2 * ((c w).re - (c u).re) = x ∧
      (⌊(c w).im⌋ : ℝ) - ⌊(c u).im⌋ = j * x + d := by
  have hgap : ∀ {τ}, c τ ∈ stripSides k → c τ ∉ spots → IsGap (c τ).im := fun {τ} hτ hs => by
    rcases hτ with g | g
    exacts [isGap_of_notMem_spots (m := k) g hs,
      isGap_of_notMem_spots (m := k + 1) (by simpa using g) hs]
  -- the ends on one side are in neighbouring gaps
  have hside : ∀ {e e' : ℂ}, (e = c u ∨ e = c w) → (e' = c u ∨ e' = c w) → e'.re = e.re →
      e.re = k / 2 ∨ e.re = (k + 1) / 2 → ⌊e'.im⌋ ≤ ⌊e.im⌋ + 1 := by
    intro e e' he he' hre hsd
    by_contra hlt
    rcases hsd with g | g
    · obtain ⟨⟨y, z⟩, hp, hy, -, hy1, -⟩ := hS.exists_level_at hj (⌊e.im⌋ + 1)
      simp only at hy1
      exact IsPassage.not_separated hγ hp h he he'
        (.inl ⟨g, (Int.floor_mono.reflect_lt (show ⌊e.im⌋ < ⌊y⌋ by omega))⟩)
        (.inl ⟨hre.trans g, (Int.floor_mono.reflect_lt (show ⌊y⌋ < ⌊e'.im⌋ by omega))⟩)
    · obtain ⟨⟨y, z⟩, hp, -, hz, -, hz1⟩ := hS.exists_level_at hj (⌊e.im⌋ + 1 - j)
      simp only at hz1
      exact IsPassage.not_separated hγ hp h he he'
        (.inr ⟨g, (Int.floor_mono.reflect_lt (show ⌊e.im⌋ < ⌊z⌋ by omega))⟩)
        (.inr ⟨hre.trans g, (Int.floor_mono.reflect_lt (show ⌊z⌋ < ⌊e'.im⌋ by omega))⟩)
  rcases h.left_mem with g | g <;> rcases h.right_mem with g' | g'
  · have a1 := hside (.inl rfl) (.inr rfl) (g'.trans g.symm) (.inl g)
    have a2 := hside (.inr rfl) (.inl rfl) (g.trans g'.symm) (.inl g')
    exact ⟨0, ⌊(c w).im⌋ - ⌊(c u).im⌋, abs_le.2 ⟨by omega, by omega⟩, by rw [g, g']; simp,
      by push_cast; ring⟩
  · have hl : HasLevel (F.crossingEnds γ k) (⌊(c w).im⌋ - ⌊(c u).im⌋) :=
      ⟨((c u).im, (c w).im), ⟨u, w, c, h, .inl ⟨Complex.ext g rfl, Complex.ext g' rfl⟩⟩,
        hgap h.left_mem hu, hgap h.right_mem hw, by simp⟩
    have a1 := hS.level_sub_le_one hl hj
    have a2 := hS.level_sub_le_one hj hl
    exact ⟨1, ⌊(c w).im⌋ - ⌊(c u).im⌋ - j, abs_le.2 ⟨by omega, by omega⟩,
      by rw [g, g']; push_cast; ring, by push_cast; ring⟩
  · have hl : HasLevel (F.crossingEnds γ k) (⌊(c u).im⌋ - ⌊(c w).im⌋) :=
      ⟨((c w).im, (c u).im), ⟨u, w, c, h, .inr ⟨Complex.ext g rfl, Complex.ext g' rfl⟩⟩,
        hgap h.right_mem hw, hgap h.left_mem hu, by simp⟩
    have a1 := hS.level_sub_le_one hl hj
    have a2 := hS.level_sub_le_one hj hl
    exact ⟨-1, ⌊(c w).im⌋ - ⌊(c u).im⌋ + j, abs_le.2 ⟨by omega, by omega⟩,
      by rw [g, g']; push_cast; ring, by push_cast; ring⟩
  · have a1 := hside (.inl rfl) (.inr rfl) (g'.trans g.symm) (.inr g)
    have a2 := hside (.inr rfl) (.inl rfl) (g.trans g'.symm) (.inr g')
    exact ⟨0, ⌊(c w).im⌋ - ⌊(c u).im⌋, abs_le.2 ⟨by omega, by omega⟩, by rw [g, g']; simp,
      by push_cast; ring⟩

omit [T2Space M] in
/-- The crossings with the bottom circle in an open period are finitely many. -/
theorem IsCrossingCircle.finite_times (hγ : IsCrossingCircle (D := D) γ) {a b : ℝ}
    (hlen : b ≤ a + 1) : {t | t ∈ Ioo a b ∧ (γ t : M) ∈ D}.Finite := by
  refine Finite.of_finite_image (hγ.finite.subset ?_) (fun s hs t ht e => hγ.eq_of_abs_lt e
    (abs_lt.2 ⟨by linarith [hs.1.2, ht.1.1], by linarith [hs.1.1, ht.1.2]⟩))
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨mem_range_self t, ht.2⟩

omit [TopologicalSpace M] [T2Space M] in
/-- Two strips of one part are periods apart. -/
theorem exists_eq_add_two_mul {k k₀ : ℤ} (h : stripPart k = stripPart k₀) :
    ∃ m, k = k₀ + 2 * m := by
  have hev : Even (k - k₀) := by
    unfold stripPart at h
    split_ifs at h with g1 g2 g2 <;>
      first
      | exact absurd h (by decide)
      | exact g1.sub g2
      | exact Int.even_sub.2 (iff_of_false g1 g2)
  obtain ⟨m, hm⟩ := hev
  exact ⟨m, by omega⟩

omit [T2Space M] in
/-- The strips of one part have the same passages across. -/
theorem crossingEnds_eq_of_stripPart {k k₀ : ℤ} (h : stripPart k = stripPart k₀) :
    F.crossingEnds γ k = F.crossingEnds γ k₀ := by
  obtain ⟨m, rfl⟩ := exists_eq_add_two_mul h
  rw [crossingEnds_add_two_mul]

/-- **A passage of a piece**, from one crossing with the bottom circle to the next, or to an end of
the piece: it has a spot at the crossings and none at the ends. -/
theorem IsPiece.exists_passage_between (hγ : IsCrossingCircle (D := D) γ) {p : ℝ} (hp : (γ p : M) ∈ D) {i : Fin 3}
    (hi : i ≠ 0) {a b u w : ℝ} (hpiece : F.IsPiece (fun t => (γ t : M)) i a b) (hau : a ≤ u)
    (huw : u < w) (hwb : w ≤ b) (hoff : ∀ t ∈ Ioo u w, (γ t : M) ∉ D)
    (hu : u = a ∨ (γ u : M) ∈ D) (hw : w = b ∨ (γ w : M) ∈ D) :
    ∃ k c, F.IsPassage γ k u w c ∧ stripPart k = i ∧ (c u ∈ spots ↔ (γ u : M) ∈ D) ∧
      (c w ∈ spots ↔ (γ w : M) ∈ D) := by
  have hin : ∀ t ∈ Ioo u w, t ∈ Ioo a b := fun t ht =>
    ⟨hau.trans_lt ht.1, ht.2.trans_le hwb⟩
  obtain ⟨k, c, hc⟩ := exists_passage (F := F) hγ hp huw
    (hu.elim (fun e => .inr (by rw [e]; exact hpiece.start_mem)) .inl)
    (hw.elim (fun e => .inr (by rw [e]; exact hpiece.end_mem)) .inl)
    fun t ht h => h.elim (hoff t ht) (hpiece.notMem t (hin t ht))
  have hend : ∀ τ, (τ = u ∨ τ = w) → (c τ ∈ spots ↔ (γ τ : M) ∈ D) := fun τ hτ =>
    ⟨hc.mem_disc_of_spot hτ, fun hD => by
      by_contra hs
      exact (F.chart_mem hs).2 (hc.eq_chart_end hτ hs ▸ hD)⟩
  refine ⟨k, c, hc, ?_, hend u (.inl rfl), hend w (.inr rfl)⟩
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 huw
  exact F.eq_of_mem_part (by unfold stripPart; split_ifs <;> decide) hi (hc.mem_part hx)
    (hpiece.mapsTo (Ioo_subset_Icc_self (hin x hx))).1 (hpiece.notMem x (hin x hx))

/-- **The winding of a piece beside a level.** -/
theorem exists_winding_of_level (hγ : IsCrossingCircle (D := D) γ)
    (hcross : ∀ t, (γ t : M) ∈ D' → ∃ d : OpenPartialHomeomorph L ℂ, γ t ∈ d.source ∧
      d (γ t) = 0 ∧ d '' (range γ ∩ d.source) = {z | z.im = 0} ∩ d.target ∧
      d '' ((Subtype.val ⁻¹' D') ∩ d.source) = {z | z.re = 0} ∩ d.target)
    (htriple : ∀ t, (γ t : M) ∈ D → (γ t : M) ∉ D') {p : ℝ} (hp : (γ p : M) ∈ D)
    (hnull : ∀ k u w c, F.IsPassage γ k u w c → c u ≠ c w) {i : Fin 3} (hi : i ≠ 0)
    {G : M → Circle × Circle} {R : M → ℝ} {W : M → Circle}
    (hG : ContinuousOn G (F.part i ∩ L)) (hG1 : ∀ x ∈ F.part i ∩ L, G x = 1 ↔ x ∈ D')
    (hGD : ∀ x ∈ F.part i ∩ D ∩ L, (G x).1 = 1)
    (hR : ContinuousOn R (F.part i ∩ L)) (hR0 : ∀ x ∈ F.part i ∩ D' ∩ L, R x = 0)
    (hWG : ∀ x ∈ F.part i ∩ L,
      W x = Circle.exp (2 * π * R x) * (G x).1 ^ α i * (G x).2 ^ β i)
    (hGchart : ∀ k, stripPart k = i → ∀ z ∈ spotStrip k \ spots,
      G (F.chart z) = (Circle.exp (2 * π * (2 * z.re)), Circle.exp (2 * π * partHeight z)))
    {k₀ j : ℤ} (hk₀ : stripPart k₀ = i) (hj : HasLevel (F.crossingEnds γ k₀) j) {a b : ℝ}
    (hpiece : F.IsPiece (fun t => (γ t : M)) i a b) (hlen : b ≤ a + 1)
    (hess : ∀ θ : ℝ → ℂ, ContinuousOn θ (Icc a b) → (∀ t ∈ Icc a b, G (γ t) =
      (Circle.exp (2 * π * (θ t).re), Circle.exp (2 * π * (θ t).im))) → θ a ≠ θ b) :
    ∃ x d : ℤ, |d| ≤ 1 ∧ (x = 0 → d ≠ 0) ∧
      HasWinding W (fun t => (γ t : M)) a b ((α i + β i * j) * x + β i * d) ∧
      ∃ θ : ℝ → ℂ, ContinuousOn θ (Icc a b) ∧ (∀ t ∈ Icc a b, G (γ t) =
        (Circle.exp (2 * π * (θ t).re), Circle.exp (2 * π * (θ t).im))) ∧
        (θ b).re - (θ a).re = x := by
  classical
  have hGγ : ContinuousOn (fun t => G (γ t)) (Icc a b) := hG.comp hpiece.continuousOn hpiece.mapsTo
  obtain ⟨θ₁, hθ₁, he₁⟩ := exists_real_lift hpiece.lt.le hGγ.fst
  obtain ⟨θ₂, hθ₂, he₂⟩ := exists_real_lift hpiece.lt.le hGγ.snd
  set θ : ℝ → ℂ := fun t => ⟨θ₁ t, θ₂ t⟩
  have hθ : ContinuousOn θ (Icc a b) := by
    have : θ = fun t => (θ₁ t : ℂ) + θ₂ t * Complex.I :=
      funext fun t => Complex.ext (by simp [θ]) (by simp [θ])
    rw [this]
    fun_prop
  have hθG : ∀ t ∈ Icc a b, G (γ t) = (Circle.exp (2 * π * (θ t).re),
      Circle.exp (2 * π * (θ t).im)) := fun t ht => Prod.ext (he₁ t ht) (he₂ t ht)
  set T : Set ℝ := {t | t ∈ Ioo a b ∧ (γ t : M) ∈ D}
  have hT : T.Finite := hγ.finite_times hlen
  -- a stretch between crossings
  have hstretch : ∀ u w, a ≤ u → u < w → w ≤ b → (∀ t ∈ Ioo u w, t ∉ T) →
      (u = a ∨ u ∈ T) → (w = b ∨ w ∈ T) →
      ∃ k c, F.IsPassage γ k u w c ∧ HasLevel (F.crossingEnds γ k) j ∧
        (u = a → c u ∉ spots) ∧ (u ∈ T → c u ∈ spots) ∧
        (w = b → c w ∉ spots) ∧ (w ∈ T → c w ∈ spots) ∧
        (θ w).re - (θ u).re = 2 * ((c w).re - (c u).re) ∧
        (θ w).im - (θ u).im =
          endHeight (c w) (Int.fract (θ w).im) - endHeight (c u) (Int.fract (θ u).im) := by
    intro u w hau huw hwb hno hu hw
    obtain ⟨k, c, hc, hk, hcu, hcw⟩ := hpiece.exists_passage_between hγ hp hi hau huw hwb
      (fun t ht hD => hno t ht ⟨⟨hau.trans_lt ht.1, ht.2.trans_le hwb⟩, hD⟩)
      (hu.imp_right And.right) (hw.imp_right And.right)
    have hj' : HasLevel (F.crossingEnds γ k) j := by
      rwa [F.crossingEnds_eq_of_stripPart (hk.trans hk₀.symm)]
    obtain ⟨hre, him⟩ := hc.lift_step (G := G) (hGchart k hk)
      (hθ.mono (Icc_subset_Icc hau hwb))
      (fun t ht => hθG t ⟨hau.trans ht.1, ht.2.trans hwb⟩) fun τ hτ hs => by
      have hτI : τ ∈ Icc a b := by
        rcases hτ with rfl | rfl
        exacts [⟨hau, huw.le.trans hwb⟩, ⟨hau.trans huw.le, hwb⟩]
      exact fract_ne_zero_of_disc hG1 hGD (hpiece.mapsTo hτI) (hc.mem_disc_of_spot hτ hs)
        (htriple τ (hc.mem_disc_of_spot hτ hs)) (hθG τ hτI)
    exact ⟨k, c, hc, hj', fun e hs => htriple u (hcu.1 hs) (e ▸ hpiece.start_mem),
      fun h => hcu.2 h.2, fun e hs => htriple w (hcw.1 hs) (e ▸ hpiece.end_mem),
      fun h => hcw.2 h.2, hre, him⟩
  set Ψ : ℝ → ℝ := fun t => (θ t).im - j * (θ t).re with hΨ
  -- at each crossing the fraction is left
  have hmid : ∀ t ∈ T, Ψ a - (Ψ t - Int.fract (θ t).im) ∈ ({0, 1} : Set ℝ) := by
    by_contra hbad
    push Not at hbad
    obtain ⟨t, ⟨htT, htb⟩, hmin⟩ := Set.exists_min_image
      {t | t ∈ T ∧ Ψ a - (Ψ t - Int.fract (θ t).im) ∉ ({0, 1} : Set ℝ)} id
      (hT.subset fun t ht => ht.1) hbad
    by_cases hne : ∃ s ∈ T, s < t
    · obtain ⟨s, ⟨hsT, hst⟩, hmax⟩ := Set.exists_max_image {s | s ∈ T ∧ s < t} id
        (hT.subset fun s hs => hs.1) hne
      have hgood : Ψ a - (Ψ s - Int.fract (θ s).im) ∈ ({0, 1} : Set ℝ) := by
        by_contra h
        exact (hmin s ⟨hsT, h⟩).not_gt hst
      obtain ⟨k, c, hc, hj', -, hus, -, hwt, hre, him⟩ := hstretch s t hsT.1.1.le hst htT.1.2.le
        (fun x hx hxT => (hmax x ⟨hxT, hx.2⟩).not_gt hx.1) (.inr hsT) (.inr htT)
      have := (hc.step_of_spot hγ hcross hj' (hnull _ _ _ _ hc) (.inl ⟨rfl, rfl⟩) (hus hsT)
        (Int.fract (θ s).im) (Int.fract (θ t).im)).1 (hwt htT)
      refine htb (?_ : Ψ a - (Ψ t - Int.fract (θ t).im) ∈ _)
      rw [show Ψ a - (Ψ t - Int.fract (θ t).im) = Ψ a - (Ψ s - Int.fract (θ s).im) by
        simp only [hΨ]
        linear_combination -him + (j : ℝ) * hre - this]
      exact hgood
    · push Not at hne
      obtain ⟨k, c, hc, hj', hua, -, -, hwt, hre, him⟩ := hstretch a t le_rfl htT.1.1 htT.1.2.le
        (fun x hx hxT => (hne x hxT).not_gt hx.2) (.inl rfl) (.inr htT)
      have := (hc.step_of_spot hγ hcross hj' (hnull _ _ _ _ hc) (.inr ⟨rfl, rfl⟩) (hwt htT)
        (Int.fract (θ t).im) (Int.fract (θ a).im)).2 (hua rfl)
      refine htb (?_ : Ψ a - (Ψ t - Int.fract (θ t).im) ∈ _)
      convert this using 1
      simp only [hΨ]
      linear_combination -him + (j : ℝ) * hre
  -- the whole piece
  obtain ⟨d, hd, hdΨ⟩ : ∃ d : ℤ, |d| ≤ 1 ∧ Ψ b - Ψ a = d := by
    by_cases hne : T.Nonempty
    · obtain ⟨s, hsT, hmax⟩ := Set.exists_max_image T id hT hne
      obtain ⟨k, c, hc, hj', -, hus, hwb, -, hre, him⟩ := hstretch s b hsT.1.1.le hsT.1.2 le_rfl
        (fun x hx hxT => (hmax x hxT).not_gt hx.1) (.inr hsT) (.inl rfl)
      have h2 := (hc.step_of_spot hγ hcross hj' (hnull _ _ _ _ hc) (.inl ⟨rfl, rfl⟩) (hus hsT)
        (Int.fract (θ s).im) (Int.fract (θ b).im)).2 (hwb rfl)
      have h1 := hmid s hsT
      have e : Ψ b - Ψ a = (endHeight (c b) (Int.fract (θ b).im) - j * (2 * (c b).re) -
          (endHeight (c s) (Int.fract (θ s).im) - j * (2 * (c s).re)) + Int.fract (θ s).im) -
          (Ψ a - (Ψ s - Int.fract (θ s).im)) := by
        simp only [hΨ]
        linear_combination him - (j : ℝ) * hre
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        simp only [mem_singleton_iff] at h1 h2 <;> rw [h1, h2] at e
      exacts [⟨0, by simp, by rw [e]; simp⟩, ⟨1, by simp, by rw [e]; simp⟩,
        ⟨-1, by simp, by rw [e]; simp⟩, ⟨0, by simp, by rw [e]; simp⟩]
    · obtain ⟨k, c, hc, hj', hua, -, hwb, -, hre, him⟩ := hstretch a b le_rfl hpiece.lt le_rfl
        (fun x _ hxT => hne ⟨x, hxT⟩) (.inl rfl) (.inl rfl)
      obtain ⟨x, d, hd, hx, hd'⟩ := hc.step_of_gaps hγ (F.isStripRel_crossingEnds hγ hcross) hj'
        (hua rfl) (hwb rfl)
      rw [endHeight_of_notMem _ (hua rfl), endHeight_of_notMem _ (hwb rfl)] at him
      refine ⟨d, hd, ?_⟩
      simp only [hΨ]
      linear_combination him + hd' - (j : ℝ) * hre - (j : ℝ) * hx
  obtain ⟨x, hx⟩ : ∃ x : ℤ, (θ b).re - (θ a).re = x := by
    have hend : ∀ t ∈ Icc a b, (γ t : M) ∈ D' → ∃ m : ℤ, (θ t).re = m := fun t ht hD' => by
      have := congrArg Prod.fst
        ((hθG t ht).symm.trans ((hG1 _ (hpiece.mapsTo ht)).2 hD'))
      obtain ⟨m, hm⟩ := exists_int_of_exp_eq (this.trans
        (show (1 : Circle) = Circle.exp (2 * π * 0) by simp))
      exact ⟨m, by linarith⟩
    obtain ⟨m, hm⟩ := hend a (left_mem_Icc.2 hpiece.lt.le) hpiece.start_mem
    obtain ⟨m', hm'⟩ := hend b (right_mem_Icc.2 hpiece.lt.le) hpiece.end_mem
    exact ⟨m' - m, by rw [hm, hm']; push_cast; ring⟩
  refine ⟨x, d, hd, ?_, hasWinding_of_torusLift hR hR0 hWG hpiece hθ hθG ?_, θ, hθ, hθG, hx⟩
  · rintro rfl rfl
    refine hess θ hθ hθG (Complex.ext ?_ ?_)
    · simp at hx
      linarith
    · simp [hΨ] at hdΨ hx
      have : (θ b).re = (θ a).re := by linarith
      rw [this] at hdΨ
      linarith
  · simp only [hΨ] at hdΨ
    push_cast
    linear_combination -(β i : ℝ) * hdΨ - (α i + β i * j : ℝ) * hx

omit [T2Space M] in
/-- **Winding zero**: then the level winds once and as many strips are crossed as the
multiplicity. -/
theorem natAbs_of_winding_eq_zero {b w x d : ℤ} (hb : 2 ≤ b) (hab : IsCoprime w b)
    (hd : |d| ≤ 1) (hxd : x = 0 → d ≠ 0) (h : w * x + b * d = 0) :
    w.natAbs = 1 ∧ x.natAbs = b.natAbs := by
  have hx : b ∣ x := hab.symm.dvd_of_dvd_mul_left ⟨-d, by linarith⟩
  obtain ⟨r, rfl⟩ := hx
  have h' : w * r + d = 0 := by
    have : b * (w * r + d) = 0 := by linarith
    rcases mul_eq_zero.1 this with g | g <;> omega
  have hd0 : d ≠ 0 := fun h0 => by
    subst h0
    simp at h'
    rcases h' with g | g
    · subst g
      simp [Int.isCoprime_iff_gcd_eq_one] at hab
      omega
    · exact hxd (by rw [g, mul_zero]) rfl
  have : (w * r).natAbs = 1 := by rw [abs_le] at hd; omega
  rw [Int.natAbs_mul, mul_eq_one] at this
  exact ⟨this.1, by rw [Int.natAbs_mul, this.2, mul_one]⟩

end Manifold3.SeifertIsotopy.LevelFrame
