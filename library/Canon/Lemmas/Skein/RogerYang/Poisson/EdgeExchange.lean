/-
The exchange of two consecutive ends of two edges of a triangulation.
-/
import Canon.Lemmas.Skein.RogerYang.Poisson.EdgeModel
import Canon.Lemmas.Skein.RogerYang.Poisson.EndLevels
import Canon.Lemmas.Skein.RogerYang.Poisson.Exchange
import Canon.Lemmas.Skein.RogerYang.Poisson.Turn

/-!
# The exchange of two ends of edges

Two different edges leave one puncture at the corners `p` and `q`.  The germ of the first is
turned until it is opposite to that of the second, and then the exchange identity applies: the
difference of the two levellings is a multiple of the difference of the two joined arcs.

## Main statement

* `Skein.RogerYang.Poisson.exists_exchange_edges`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FareySet Surface Skein.RogerYang.Straighten Skein.RogerYang.Merge

noncomputable section

namespace Skein.RogerYang.Poisson

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {U : TopologicalSpace.Opens Sbar} {E : Type*} {n : ℕ}
  {o : Manifold.Orientation (𝓡 2) Sbar} {T : Surface.IdealTriangulation U (Fin n) E}
  {χ : Fin n × Fin 3 → OpenPartialHomeomorph Sbar ℂ}
  {ξ : Fin n × Fin 3 → ℝ × ℝ → Surface.idealTriangle}

/-- The edge of an iterate leaves along the turned radius. -/
theorem IsEdgeModel.edgeCurve_iterate (h : IsEdgeModel o T χ ξ) {q : Fin n × Fin 3}
    (hper : 0 < Function.minimalPeriod (Teichmuller.cornerSucc T) q) (i : ℕ) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (1 / 4)) :
    edgeCurve T χ ((Teichmuller.cornerSucc T)^[i] q) t = (χ q).symm ((t : ℂ) *
      (4 * Complex.exp (((2 * Real.pi * i / Function.minimalPeriod (Teichmuller.cornerSucc T) q
        : ℝ) : ℂ) * Complex.I))) := by
  have hz : ((4 * t : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2]
  have hturn := h.discs.turn_iterate q hper i hz
  rw [h.edgeCurve_start _ ht, hturn]
  push_cast
  ring_nf

/-- The four levels of two bands: a band is at one of them near each of its ends. -/
theorem levelBand_near {a a' : ℝ} {t s : ℝ} (ht : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) :
    levelBand a a' (t, s) = (if t ≤ 1 / 4 then a else a') + s / 4 := by
  split_ifs with h
  · exact levelBand_start a a' h s
  · exact levelBand_end a a' (ht.resolve_left h) s

/-- Four levels at distance at least `1`, the first above the third and the others not between. -/
structure IsSwapLevels (lev : Fin 2 → Bool → ℝ) : Prop where
  le : lev 1 false + 1 ≤ lev 0 false
  outside : ∀ j, lev j true + 1 ≤ lev 1 false ∨ lev 0 false + 1 ≤ lev j true
  far : 1 ≤ |lev 0 true - lev 1 true|

/-- The levels with the two first ones exchanged. -/
def swapLevels (lev : Fin 2 → Bool → ℝ) (j : Fin 2) (b : Bool) : ℝ :=
  if b then lev j b else lev (1 - j) b

variable {lev : Fin 2 → Bool → ℝ}

theorem IsSwapLevels.one_le (hl : IsSwapLevels lev) {j j' : Fin 2} {b b' : Bool}
    (hne : (j, b) ≠ (j', b')) :
    1 ≤ |lev j b - lev j' b'| ∧ 1 ≤ |swapLevels lev j b - swapLevels lev j' b'| := by
  obtain ⟨h1, h2, h3⟩ := hl
  have h20 := h2 0
  have h21 := h2 1
  simp only [swapLevels, le_abs] at *
  refine ⟨?_, ?_⟩ <;> fin_cases j <;> fin_cases j' <;> cases b <;> cases b' <;>
    simp at hne ⊢ <;> grind

/-- Outside the exchanged pair the exchange keeps the order of the levels. -/
theorem IsSwapLevels.lt_iff (hl : IsSwapLevels lev) {j j' : Fin 2} {b b' : Bool}
    (h : (j, b) ≠ (j', b')) (hlt : lev j b < lev j' b') (hp : b = true ∨ b' = true) :
    swapLevels lev j b < swapLevels lev j' b' := by
  obtain ⟨h1, h2, h3⟩ := hl
  have h20 := h2 0
  have h21 := h2 1
  simp only [swapLevels] at *
  fin_cases j <;> fin_cases j' <;> cases b <;> cases b' <;>
    simp at h hlt hp ⊢ <;> grind

/-- An end of a band has the level given there. -/
theorem exists_level_of_end {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) :
    ∃ b : Bool, t = (if b then 1 else 0) ∧
      ∀ (f : Bool → ℝ) (s : ℝ), levelBand (f false) (f true) (t, s) = f b + s / 4 := by
  rcases ht with rfl | rfl
  · exact ⟨false, by simp, fun f s => levelBand_start _ _ (by norm_num) s⟩
  · exact ⟨true, by simp, fun f s => levelBand_end _ _ (by norm_num) s⟩

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- Levels at distance at least `1` are heights over arcs with disjoint interiors. -/
theorem isHeights_of_levels {m : ℕ} {V : Set Sbar} {k : Fin m → ℝ → Sbar} (hk : IsArcSystem V k)
    (hd : HasDisjointInteriors k) {lev : Fin m → Bool → ℝ}
    (hf : ∀ {j j' : Fin m} {b b' : Bool}, (j, b) ≠ (j', b') → 1 ≤ |lev j b - lev j' b'|) :
    IsHeights k fun j => levelBand (lev j false) (lev j true) :=
  isHeights_levelBand hk.mem_iff hd fun j j' t ht t' ht' _ hne => by
    obtain ⟨b, rfl, e⟩ := exists_level_of_end ht
    obtain ⟨b', rfl, e'⟩ := exists_level_of_end ht'
    rw [e (lev j), e' (lev j')]
    have := hf (fun h0 => hne (by
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h0
      rfl) : (j, b) ≠ (j', b'))
    simp only [zero_div, add_zero]
    linarith

variable [T2Space Sbar]

/-- **The exchange of two ends of edges.**  Two edges leave the puncture of the corner `q` at `q`
and `i` corners later.  Exchanging the levels of these two ends changes the link by the two
joined arcs, turned so as to be opposite at the puncture. -/
theorem exists_exchange_edges (h : IsEdgeModel o T χ ξ) (R : Type*) [CommRing R] (s : Rˣ)
    (u : ((range (Subtype.val : U → Sbar))ᶜ : Set Sbar) → Rˣ) {q : Fin n × Fin 3} {i : ℕ}
    (hi : 0 < i) (him : i < Function.minimalPeriod (Teichmuller.cornerSucc T) q)
    (hside : T.side ((Teichmuller.cornerSucc T)^[i] q).1 ((Teichmuller.cornerSucc T)^[i] q).2 ≠
      T.side q.1 q.2)
    (hl : IsSwapLevels lev) {L L' : Link (range (Subtype.val : U → Sbar))ᶜ}
    (hL : L.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun j => heightBand (edgeCurve T χ (![(Teichmuller.cornerSucc T)^[i] q, q] j))
        (levelBand (lev j false) (lev j true))))
    (hL' : L'.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun j => heightBand (edgeCurve T χ (![(Teichmuller.cornerSucc T)^[i] q, q] j))
        (levelBand (swapLevels lev j false) (swapLevels lev j true)))) :
    let ang : ℝ := 2 * Real.pi * i / Function.minimalPeriod (Teichmuller.cornerSucc T) q
    ∃ (δ c : ℝ) (Hl Hr : ℝ × ℝ → ℝ) (Ll Lr : Link (range (Subtype.val : U → Sbar))ᶜ),
      0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < c ∧ 6 * c ≤ δ ∧
      let k : Fin 2 → ℝ → Sbar :=
        ![turnGerm (χ q) (4 * Complex.exp ((ang : ℂ) * Complex.I)) δ (Real.pi - ang)
            (edgeCurve T χ ((Teichmuller.cornerSucc T)^[i] q)), edgeCurve T χ q]
      IsArcSystem (range (Subtype.val : U → Sbar))ᶜ
        (fun _ : Fin 1 => joinCurve (χ q) 4 c 1 k) ∧
      IsArcSystem (range (Subtype.val : U → Sbar))ᶜ
        (fun _ : Fin 1 => joinCurve (χ q) 4 c (-1) k) ∧
      IsHeights (fun _ : Fin 1 => joinCurve (χ q) 4 c 1 k) (fun _ => Hl) ∧
      IsHeights (fun _ : Fin 1 => joinCurve (χ q) 4 c (-1) k) (fun _ => Hr) ∧
      Ll.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
        (fun _ : Fin 1 => heightBand (joinCurve (χ q) 4 c 1 k) Hl) ∧
      Lr.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
        (fun _ : Fin 1 => heightBand (joinCurve (χ q) 4 c (-1) k) Hr) ∧
      ∃ hv : (χ q).symm 0 ∈ (range (Subtype.val : U → Sbar))ᶜ,
        (u ⟨_, hv⟩ : R) • SkeinModule.mk o R s u L = (s : R) • SkeinModule.mk o R s u Ll +
          ((s⁻¹ : Rˣ) : R) • SkeinModule.mk o R s u Lr ∧
        (u ⟨_, hv⟩ : R) • (SkeinModule.mk o R s u L - SkeinModule.mk o R s u L') =
          ((s : R) - ((s⁻¹ : Rˣ) : R)) •
            (SkeinModule.mk o R s u Ll - SkeinModule.mk o R s u Lr) := by
  intro ang
  set p := (Teichmuller.cornerSucc T)^[i] q with hp
  have hper : 0 < Function.minimalPeriod (Teichmuller.cornerSucc T) q := hi.trans him
  set d : ℂ := 4 * Complex.exp ((ang : ℂ) * Complex.I) with hd
  have hd4 : ‖d‖ = 4 := by
    rw [hd, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    simp
  have hd0 : d ≠ 0 := fun h0 => by simp [h0] at hd4
  have hang : ang ∈ Ioo 0 (2 * Real.pi) := by
    have hm : (0 : ℝ) < Function.minimalPeriod (Teichmuller.cornerSucc T) q := Nat.cast_pos.2 hper
    have hi' : (0 : ℝ) < i := Nat.cast_pos.2 hi
    have him' : (i : ℝ) < Function.minimalPeriod (Teichmuller.cornerSucc T) q := Nat.cast_lt.2 him
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ hm]
    exact mul_lt_mul_of_pos_left him' (by positivity)
  set pq : Fin 2 → Fin n × Fin 3 := ![p, q] with hpq
  set k₀ : Fin 2 → ℝ → Sbar := fun j => edgeCurve T χ (pq j) with hk₀
  have hk := h.isArcSystem_edgeCurve pq
  have hdis : HasDisjointInteriors k₀ :=
    IsEdgeModel.hasDisjointInteriors (by simpa [hpq] using hside)
  set G : Fin 2 → ℝ × ℝ → ℝ := fun j => levelBand (lev j false) (lev j true) with hGdef
  set G' : Fin 2 → ℝ × ℝ → ℝ :=
    fun j => levelBand (swapLevels lev j false) (swapLevels lev j true) with hG'def
  have hG : IsHeights k₀ G := isHeights_of_levels hk hdis fun hne => (hl.one_le hne).1
  have hG' : IsHeights k₀ G' := isHeights_of_levels hk hdis fun hne => (hl.one_le hne).2
  -- the radius of the turn
  obtain ⟨r, hr, hr1, hmid⟩ := h.exists_radius (a := 1 / 8) (by norm_num)
  set δ : ℝ := min (1 / 16) (r / 8) with hδdef
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ16 : δ ≤ 1 / 16 := min_le_left _ _
  have hδr : δ * 4 < r := by linarith [min_le_right (1 / 16 : ℝ) (r / 8)]
  have hball : ∀ z : ℂ, ‖z‖ ≤ δ * ‖d‖ → z ∈ (χ q).target := fun z hz => by
    rw [h.target_eq, mem_ball_zero_iff]
    rw [hd4] at hz
    linarith
  have hgerm : ∀ t ∈ Icc (0 : ℝ) δ, k₀ 0 t = (χ q).symm ((t : ℂ) * d) := fun t ht =>
    h.edgeCurve_iterate hper i ⟨ht.1, by linarith [ht.2]⟩
  have hgerm1 : ∀ t ∈ Ico (0 : ℝ) (1 / 4), k₀ 1 t = (χ q).symm ((t : ℂ) * 4) := fun t ht => by
    change edgeCurve T χ q t = _
    rw [h.edgeCurve_start _ ht, Complex.ofReal_mul]
    simp [mul_comm]
  -- a point of a small disc on one of the edges is near an end
  have hnear : ∀ (j : Fin 2) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ∀ z : ℂ, ‖z‖ ≤ δ * ‖d‖ →
      k₀ j t = (χ q).symm z → t < 1 / 8 ∨ 7 / 8 < t := fun j t ht z hz e => by
    by_contra! hcon
    exact hmid q (pq j) t ⟨hcon.1, by linarith [hcon.2]⟩ z (by rw [hd4] at hz; linarith) e
  have hsepf : ∀ (f : Fin 2 → Bool → ℝ), (∀ {j j' : Fin 2} {b b' : Bool}, (j, b) ≠ (j', b') →
      1 ≤ |f j b - f j' b'|) → ∀ j', ∀ t' ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ ≤ δ * ‖d‖ →
      k₀ j' t' = (χ q).symm z → (j', t') ≠ (0, ‖z‖ / ‖d‖) →
        levelBand (f 0 false) (f 0 true) (‖z‖ / ‖d‖, 1) <
            levelBand (f j' false) (f j' true) (t', -1) ∨
          levelBand (f j' false) (f j' true) (t', 1) <
            levelBand (f 0 false) (f 0 true) (‖z‖ / ‖d‖, -1) := by
    intro f hf j' t' ht' z hz e hne
    have hn := hnear j' t' ht' z hz e
    have h0 : ‖z‖ / ‖d‖ ≤ 1 / 4 := by
      rw [hd4] at hz ⊢
      linarith
    have hne' : ((0 : Fin 2), false) ≠ (j', decide (1 / 4 < t')) := fun h0' => by
      obtain ⟨rfl, ht''⟩ := Prod.ext_iff.1 h0'
      have ht4 : t' < 1 / 8 := hn.resolve_right fun h7 => by
        simp only [Bool.false_eq, decide_eq_false_iff_not, not_lt] at ht''
        linarith
      refine hne (Prod.ext rfl ?_)
      rw [show k₀ 0 t' = (χ q).symm ((t' : ℂ) * d) from
        h.edgeCurve_iterate hper i ⟨ht'.1, by linarith⟩] at e
      have hmem : (t' : ℂ) * d ∈ (χ q).target := by
        rw [h.target_eq, mem_ball_zero_iff, norm_mul, hd4, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ht'.1]
        linarith
      rw [← (χ q).symm.injOn hmem (hball z hz) e, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht'.1]
      exact (mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hd0)).symm
    rw [levelBand_start _ _ h0, levelBand_start _ _ h0]
    have hside' := le_abs.1 (hf hne')
    by_cases h4 : 1 / 4 < t'
    · rw [levelBand_end _ _ (by rcases hn with h | h <;> linarith),
        levelBand_end _ _ (by rcases hn with h | h <;> linarith)]
      rw [decide_eq_true h4] at hside'
      rcases hside' with h' | h' <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
    · rw [levelBand_start _ _ (not_lt.1 h4), levelBand_start _ _ (not_lt.1 h4)]
      rw [decide_eq_false h4] at hside'
      rcases hside' with h' | h' <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
  set k : Fin 2 → ℝ → Sbar := ![turnGerm (χ q) d δ (Real.pi - ang) (edgeCurve T χ p),
    edgeCurve T χ q] with hkdef
  have hupd : Function.update k₀ 0 (turnGerm (χ q) d δ (Real.pi - ang) (k₀ 0)) = k := by
    funext j
    fin_cases j <;> simp [hk₀, hkdef, hpq]
  obtain ⟨hka, hkG, hmk⟩ := exists_turned hk hG (h.isEndChart q) hd0 hδ (by linarith) hball hgerm
    (hsepf lev fun hne => (hl.one_le hne).1) (Real.pi - ang)
  obtain ⟨-, hkG', hmk'⟩ := exists_turned hk hG' (h.isEndChart q) hd0 hδ (by linarith) hball hgerm
    (hsepf (swapLevels lev) fun hne => (hl.one_le hne).2) (Real.pi - ang)
  rw [hupd] at hka hkG hmk hkG' hmk'
  have hgp : IsGermPair (χ q) 4 k (δ / 2) := by
    refine ⟨by norm_num, half_pos hδ, by linarith, fun z hz => ?_, fun j t ht => ?_⟩
    · rw [h.target_eq, mem_ball_zero_iff]
      norm_num at hz
      linarith
    fin_cases j
    · change turnGerm (χ q) d δ (Real.pi - ang) (edgeCurve T χ p) t = _
      rw [turnGerm_of_le_half hδ ht.2, hd, mul_left_comm (Complex.exp _) 4, ← Complex.exp_add,
        show ((Real.pi - ang : ℝ) : ℂ) * Complex.I + (ang : ℂ) * Complex.I =
          (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
      simp [germDir]
    · exact hgerm1 t ⟨ht.1, by linarith [ht.2]⟩
  have hold : ∀ (j : Fin 2) (t : ℝ), ¬(j = 0 ∧ t < δ) → k j t = k₀ j t := fun j t hc => by
    fin_cases j
    · exact turnGerm_of_ge (not_lt.1 fun hlt => hc ⟨rfl, hlt⟩)
    · rfl
  have hturn : ∀ t : ℝ, t ∈ Ico (0 : ℝ) (1 / 4) → ∃ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      k 0 t = (χ q).symm ((t : ℂ) * (4 * Complex.exp ((θ : ℂ) * Complex.I))) := fun t ht => by
    rcases lt_or_ge t δ with hlt | hge
    · refine ⟨turnAngle δ (Real.pi - ang) t + ang, ?_, ?_⟩
      · have h0 := Real.smoothTransition.nonneg ((2 * t - δ) / δ)
        have h1 := Real.smoothTransition.le_one ((2 * t - δ) / δ)
        obtain ⟨ha0, ha1⟩ := hang
        simp only [turnAngle]
        constructor <;> nlinarith [Real.pi_pos]
      · change turnGerm _ _ _ _ _ t = _
        rw [turnGerm, if_pos hlt, hd, mul_left_comm (Complex.exp _) 4, ← Complex.exp_add,
          Complex.ofReal_add, add_mul]
    · exact ⟨ang, hang, (hold 0 t fun hc => by linarith [hc.2]).trans
        (h.edgeCurve_iterate hper i ht)⟩
  -- every double point is at the ends
  have hdbl : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, k j t = k j' t' →
      (j, t) ≠ (j', t') → (t < 1 / 8 ∨ 7 / 8 < t) ∧ ¬(t = t' ∧ 0 < t ∧ t < 1 / 8 ∧ j ≠ j') := by
    intro j j' t ht t' ht' e hne
    constructor
    · by_contra! hcon
      rw [hold j t fun hc => by linarith [hc.2, hcon.1]] at e
      by_cases hc : j' = 0 ∧ t' < δ
      · obtain ⟨rfl, hc⟩ := hc
        obtain ⟨θ, -, eθ⟩ := hturn t' ⟨ht'.1, by linarith⟩
        rw [eθ] at e
        refine hmid q (pq j) t ⟨hcon.1, by linarith [hcon.2]⟩ _ ?_ e
        rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg ht'.1, Complex.norm_ofNat]
        linarith
      · rw [hold j' t' hc] at e
        by_cases hV : k₀ j' t' ∈ (range (Subtype.val : U → Sbar))ᶜ
        · rcases (hk.mem_iff j t ht).1
            (show k₀ j t ∈ _ by rw [e]; exact hV) with rfl | rfl <;> linarith
        · have hI : ∀ (j : Fin 2) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
              k₀ j t ∉ (range (Subtype.val : U → Sbar))ᶜ → t ∈ Ioo (0 : ℝ) 1 :=
            fun j t ht hV => ⟨ht.1.lt_of_ne fun h0 => hV ((hk.mem_iff j t ht).2 (Or.inl h0.symm)),
              ht.2.lt_of_ne fun h1 => hV ((hk.mem_iff j t ht).2 (Or.inr h1))⟩
          obtain ⟨rfl, rfl⟩ := hdis j j' t (hI j t ht (by rw [e]; exact hV)) t' (hI j' t' ht' hV) e
          exact hne rfl
    · rintro ⟨rfl, h0, h8, hjne⟩
      have key : k 0 t ≠ k 1 t := fun e' => by
        obtain ⟨θ, hθ, eθ⟩ := hturn t ⟨h0.le, by linarith⟩
        rw [eθ, show k 1 t = (χ q).symm ((t : ℂ) * 4) from hgerm1 t ⟨h0.le, by linarith⟩] at e'
        have hm : ∀ z : ℂ, ‖z‖ = 4 → (t : ℂ) * z ∈ (χ q).target := fun z hz => by
          rw [h.target_eq, mem_ball_zero_iff, norm_mul, hz, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos h0]
          linarith
        have e'' := (χ q).symm.injOn (hm _ (by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; simp)) (hm 4 (by simp)) e'
        simp [h0.ne'] at e''
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 e''
        have hn' : θ = n * (2 * Real.pi) := by simpa using congrArg Complex.im hn
        obtain ⟨hθ0, hθ1⟩ := hθ
        rw [hn'] at hθ0 hθ1
        rcases le_or_gt n 0 with hn0 | hn0
        · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
          nlinarith [Real.pi_pos]
        · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
          nlinarith [Real.pi_pos]
      have hj : j = 0 ∧ j' = 1 ∨ j = 1 ∧ j' = 0 := by omega
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [key e, key e.symm]
  have hex : IsExchange ((χ q).symm 0) k G G' := by
    refine ⟨?_, ?_, fun j j' t ht t' ht' e hne h00 hlt => ?_, fun j _ => ?_⟩
    · simp only [hGdef, levelBand_start _ _ (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
      linarith [hl.le]
    · simp only [hG'def, levelBand_start _ _ (show (0 : ℝ) ≤ 1 / 4 by norm_num), swapLevels]
      norm_num
      linarith [hl.le]
    · obtain ⟨hn, hno⟩ := hdbl j j' t ht t' ht' e hne
      have hn' := (hdbl j' j t' ht' t ht e.symm hne.symm).1
      have hval : ∀ (f : Fin 2 → Bool → ℝ) (j : Fin 2) (t s : ℝ), (t < 1 / 8 ∨ 7 / 8 < t) →
          levelBand (f j false) (f j true) (t, s) = f j (decide (1 / 4 < t)) + s / 4 := by
        intro f j t s ht
        rw [levelBand_near (ht.imp (fun h => by linarith) (fun h => by linarith))]
        by_cases h4 : 1 / 4 < t
        · rw [if_neg h4.not_ge, decide_eq_true h4]
        · rw [if_pos (not_lt.1 h4), decide_eq_false h4]
      simp only [hG'def, hval _ _ _ _ hn, hval _ _ _ _ hn']
      simp only [hGdef, hval _ _ _ _ hn, hval _ _ _ _ hn'] at hlt
      rcases eq_or_ne (j, decide (1 / 4 < t)) (j', decide (1 / 4 < t')) with heq | hneq
      · obtain ⟨rfl, e4⟩ := Prod.ext_iff.1 heq
        have e5 : lev j (decide (1 / 4 < t)) = lev j (decide (1 / 4 < t')) := congrArg (lev j) e4
        linarith
      by_cases hb : decide (1 / 4 < t) = true ∨ decide (1 / 4 < t') = true
      · have hlt' := hl.lt_iff hneq (by linarith) hb
        rcases le_abs.1 (hl.one_le hneq).2 with h' | h' <;> linarith
      · -- two germs at the puncture meet only there
        simp only [decide_eq_true_eq, not_or, not_lt] at hb
        have ht8 : t < 1 / 8 := hn.resolve_right fun h => by linarith [hb.1]
        have ht8' : t' < 1 / 8 := hn'.resolve_right fun h => by linarith [hb.2]
        have hjne : j ≠ j' := fun hj => hneq (Prod.ext hj
          (by rw [decide_eq_false hb.1.not_gt, decide_eq_false hb.2.not_gt]))
        have hrad : ∀ (j : Fin 2) (t : ℝ), t ∈ Ico (0 : ℝ) (1 / 8) →
            ∃ z : ℂ, ‖z‖ = 4 ∧ k j t = (χ q).symm ((t : ℂ) * z) := by
          intro j t ht
          fin_cases j
          · obtain ⟨θ, -, eθ⟩ := hturn t ⟨ht.1, by linarith [ht.2]⟩
            refine ⟨_, ?_, eθ⟩
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_ofNat]
          · exact ⟨4, by simp, hgerm1 t ⟨ht.1, by linarith [ht.2]⟩⟩
        obtain ⟨z, hz, ez⟩ := hrad j t ⟨ht.1, ht8⟩
        obtain ⟨z', hz', ez'⟩ := hrad j' t' ⟨ht'.1, ht8'⟩
        rw [ez, ez'] at e
        have hm : ∀ (t : ℝ) (z : ℂ), t ∈ Ico (0 : ℝ) (1 / 8) → ‖z‖ = 4 →
            (t : ℂ) * z ∈ (χ q).target := fun t z ht hz => by
          rw [h.target_eq, mem_ball_zero_iff, norm_mul, hz, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ht.1]
          linarith [ht.2]
        have e' := congrArg norm ((χ q).symm.injOn (hm t z ⟨ht.1, ht8⟩ hz)
          (hm t' z' ⟨ht'.1, ht8'⟩ hz') e)
        rw [norm_mul, norm_mul, hz, hz', Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg ht.1, abs_of_nonneg ht'.1] at e'
        rcases ht.1.eq_or_lt with h0 | h0
        · exact absurd ⟨h0.symm, by linarith⟩ h00
        · exact absurd ⟨by linarith, h0, ht8, hjne⟩ hno
    · simp only [hGdef, levelBand_start _ _ (show (0 : ℝ) ≤ 1 / 4 by norm_num),
        levelBand_end _ _ (show (3 / 4 : ℝ) ≤ 1 by norm_num)]
      rcases hl.outside j with h' | h' <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
  have hv : (χ q).symm 0 ∈ (range (Subtype.val : U → Sbar))ᶜ := (h.symm_mem_iff q (by simp)).2 rfl
  obtain ⟨δ', c, Hl, Hr, Ll, Lr, hδ', -, -, hc, hcδ, hal, har, hHl, hHr, hLl, hLr, h1, -, h2⟩ :=
    exists_exchange o R s u (h.isEndChart q) hv (h.positive q) hka hgp hkG hkG' hex one_pos
      (L := linkOf (hkG.isLinkParam hka)) (L' := linkOf (hkG'.isLinkParam hka)) rfl rfl
  refine ⟨δ, c, Hl, Hr, Ll, Lr, hδ, by linarith, hc, by linarith, hal, har, hHl, hHr, hLl, hLr,
    hv, ?_, ?_⟩
  · simp only [SkeinModule.mk, hmk L (linkOf (hkG.isLinkParam hka)) hL rfl] at h1 ⊢
    exact h1
  · simp only [SkeinModule.mk, hmk L (linkOf (hkG.isLinkParam hka)) hL rfl,
      hmk' L' (linkOf (hkG'.isLinkParam hka)) hL' rfl] at h2 ⊢
    exact h2

end Skein.RogerYang.Poisson
