/-
A return without inner returns is a straight wave.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Interleave
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightTimes
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.WaveEnds

/-!
# A return without inner returns is a straight wave

Let a return of a taut circle over a positive number of periods meet the lines finitely often and,
between two of its points on lines inside, never come back to one line. A stretch back to the
line of its spot at an end lies in the strip beside and lands in a gap next to the spot, as the
translates of such a stretch do not interleave. The rest passes the lines in turn.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsPassage.im_le_add_one`
* `Manifold3.SeifertIsotopy.LevelFrame.IsPassage.abs_sub_lt_one`
* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.exists_isPassage`
* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.exists_isStraightWave`
-/

open Set Function Filter Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)}

/-- **Translates of a turn do not interleave.** A passage back to its side rises at most one. -/
theorem IsPassage.im_le_add_one (hγ : IsCrossingCircle (D := D) γ) {k : ℤ} {u w : ℝ}
    {c : ℝ → ℂ} (h : F.IsPassage γ k u w c) {p p' : ℂ} (hends : p = c u ∧ p' = c w ∨
      p = c w ∧ p' = c u) (hre : p.re = p'.re) : p.im ≤ p'.im + 1 := by
  by_contra! hgt
  set c₁ : ℝ → ℂ := fun t => c t + (1 : ℤ) * Complex.I with hc₁
  have h₁ : F.IsPassage γ k u w c₁ := h.add_height 1
  -- coordinates with the side of the ends at zero
  obtain ⟨ε, x₀, hε, hx₀, hmem⟩ : ∃ ε x₀ : ℝ, ε ≠ 0 ∧ x₀ = p.re ∧
      ∀ z : ℂ, z.re ∈ Icc ((k : ℝ) / 2) ((k + 1) / 2) → ε * (z.re - x₀) ∈ Icc (0 : ℝ) 1 := by
    have hp : p ∈ stripSides k := by
      rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [h.left_mem, h.right_mem]
    rcases hp with g | g
    · exact ⟨2, _, two_ne_zero, rfl, fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
    · exact ⟨-2, _, by norm_num, rfl, fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩⟩
  set f : ℂ → ℂ := fun z => ⟨ε * (z.re - x₀), z.im⟩ with hf
  have hfc : Continuous f := by
    have : f = fun z : ℂ => ((ε * (z.re - x₀) : ℝ) : ℂ) + (z.im : ℝ) * Complex.I :=
      funext fun z => Complex.ext (by simp [f]) (by simp [f])
    rw [this]
    fun_prop
  have hfi : Injective f := fun z z' e => by
    simp only [hf, Complex.mk.injEq] at e
    exact Complex.ext (by linarith [mul_left_cancel₀ hε e.1]) e.2
  have hin : ∀ {d : ℝ → ℂ}, F.IsPassage γ k u w d → ∀ t ∈ Icc u w,
      (d t).re ∈ Icc ((k : ℝ) / 2) ((k + 1) / 2) := fun {d} hd t ht => by
    rcases ht.1.eq_or_lt with rfl | h0
    · rcases hd.left_mem with g | g <;> constructor <;> linarith
    rcases ht.2.eq_or_lt with rfl | h1
    · rcases hd.right_mem with g | g <;> constructor <;> linarith
    · exact Ioo_subset_Icc_self (hd.re_mem t ⟨h0, h1⟩)
  have hend : ∀ t ∈ Icc u w, ∀ {d : ℝ → ℂ}, F.IsPassage γ k u w d → d t ∈ stripSides k →
      t = u ∨ t = w := fun t ht {d} hd hs => by
    by_contra hne
    push Not at hne
    exact hd.notMem_sides ⟨lt_of_le_of_ne ht.1 hne.1.symm, lt_of_le_of_ne ht.2 hne.2⟩ hs
  have hdisj : Disjoint ((fun t => f (c t)) '' Icc u w) ((fun t => f (c₁ t)) '' Icc u w) := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have e : c₁ y = c x := hfi hxy
    by_cases hs : c x ∈ stripSides k
    · have eim := congrArg Complex.im e
      rcases hend x hx h hs with rfl | rfl <;> rcases hend y hy h₁ (e ▸ hs) with rfl | rfl <;>
        rcases hends with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rw [g, g'] at hgt <;>
          simp [hc₁] at eim <;> linarith
    have hio : ∀ z ∈ Icc u w, ∀ {d : ℝ → ℂ}, F.IsPassage γ k u w d → d z ∉ stripSides k →
        z ∈ Ioo u w := fun z hz {d} hd hz' =>
      ⟨lt_of_le_of_ne hz.1 fun g => hz' (g ▸ hd.left_mem),
        lt_of_le_of_ne hz.2 fun g => hz' (g ▸ hd.right_mem)⟩
    obtain ⟨j, hj, -, -, hall⟩ :=
      h.eq_of_meet hγ h₁ (hio x hx h hs) (hio y hy h₁ (e ▸ hs)) e.symm
    have hj0 : (j : ℝ) = 0 := by linarith
    have := congrArg Complex.im (hall u (left_mem_Icc.2 h.lt.le))
    simp [hc₁, hj0] at this
  have hmemI : ∀ {z : ℂ}, z = c u ∨ z = c w → f z ∈ (fun t => f (c t)) '' Icc u w ∧
      f (z + (1 : ℤ) * Complex.I) ∈ (fun t => f (c₁ t)) '' Icc u w := by
    rintro z (rfl | rfl)
    exacts [⟨⟨u, left_mem_Icc.2 h.lt.le, rfl⟩, u, left_mem_Icc.2 h.lt.le, rfl⟩,
      ⟨⟨w, right_mem_Icc.2 h.lt.le, rfl⟩, w, right_mem_Icc.2 h.lt.le, rfl⟩]
  have hp : p = c u ∨ p = c w := hends.imp And.left And.left
  have hp' : p' = c u ∨ p' = c w := (hends.imp And.right And.right).symm
  have hcont : ∀ {d : ℝ → ℂ}, F.IsPassage γ k u w d →
      ContinuousOn (fun t => f (d t)) (Icc u w) := fun hd => hfc.comp_continuousOn hd.continuousOn
  refine not_interleaved (p := f p) (p' := f p') (q := f (p' + (1 : ℤ) * Complex.I))
    (q' := f (p + (1 : ℤ) * Complex.I)) ((convex_Icc u w).isPathConnected
      ⟨u, left_mem_Icc.2 h.lt.le⟩ |>.image' (hcont h)) (isCompact_Icc.image_of_continuousOn (hcont h))
    (isPreconnected_Icc.image _ (hcont h₁)) (isCompact_Icc.image_of_continuousOn (hcont h₁))
    ?_ ?_ hdisj (hmemI hp).1 (hmemI hp').1 (hmemI hp').2 (hmemI hp).2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact hmem _ (hin h t ht)
  · rintro _ ⟨t, ht, rfl⟩
    exact hmem _ (hin h₁ t ht)
  all_goals simp [hf, hx₀, hre]
  all_goals linarith

/-- **The passage of a stretch between two lines.** -/
theorem IsReturn.exists_isPassage {a b : ℝ} {c : ℝ → ℂ}
    (h : F.IsReturn (fun t => (γ t : M)) a b c) {u w : ℝ} (hau : a ≤ u) (huw : u < w)
    (hwb : w ≤ b) {m n : ℤ} (hu : (c u).re = m / 2) (hw : (c w).re = n / 2)
    (hoff : ∀ t ∈ Ioo u w, ∀ i : ℤ, (c t).re ≠ i / 2) :
    ∃ j : ℤ, F.IsPassage γ j u w c ∧ (m = j ∨ m = j + 1) ∧ (n = j ∨ n = j + 1) := by
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 huw
  set j := ⌊2 * (c x).re⌋ with hj
  have hM0 : (j : ℝ) ≤ 2 * (c x).re := Int.floor_le _
  have hM1 : 2 * (c x).re < j + 1 := Int.lt_floor_add_one _
  have hcI : ContinuousOn (fun t => (c t).re) (Icc u w) :=
    Complex.continuous_re.comp_continuousOn (h.continuousOn.mono (Icc_subset_Icc hau hwb))
  have hconn : IsPreconnected ((fun t => (c t).re) '' Ioo u w) :=
    isPreconnected_Ioo.image _ (hcI.mono Ioo_subset_Icc_self)
  have hin : ∀ t ∈ Ioo u w, (c t).re ∈ Ioo ((j : ℝ) / 2) ((j + 1) / 2) := by
    intro t ht
    constructor
    · by_contra hle
      obtain ⟨s, hs, he⟩ := hconn.Icc_subset ⟨t, ht, rfl⟩ ⟨x, hx, rfl⟩
        (show (j : ℝ) / 2 ∈ Icc (c t).re (c x).re from ⟨not_lt.1 hle, by linarith⟩)
      exact hoff s hs j he
    · by_contra hle
      obtain ⟨s, hs, he⟩ := hconn.Icc_subset ⟨x, hx, rfl⟩ ⟨t, ht, rfl⟩
        (show ((j : ℝ) + 1) / 2 ∈ Icc (c x).re (c t).re from ⟨by linarith, not_lt.1 hle⟩)
      exact hoff s hs (j + 1) (by push_cast; exact he)
  have hends : ∀ (i : ℤ) (τ : ℝ), τ ∈ Icc u w → (c τ).re = i / 2 → i = j ∨ i = j + 1 := by
    intro i τ hτ hi
    have h1 : (c τ).re ∈ Icc ((j : ℝ) / 2) ((j + 1) / 2) := by
      have := ((hcI τ hτ).mono Ioo_subset_Icc_self).mem_closure_image
        (by rw [closure_Ioo huw.ne]; exact hτ)
      have hsub : (fun t => (c t).re) '' Ioo u w ⊆ Icc ((j : ℝ) / 2) ((j + 1) / 2) := by
        rintro _ ⟨t, ht, rfl⟩
        exact Ioo_subset_Icc_self (hin t ht)
      exact closure_minimal hsub isClosed_Icc this
    rw [hi] at h1
    have e1 : j ≤ i := by exact_mod_cast (show (j : ℝ) ≤ i by linarith [h1.1])
    have e2 : i ≤ j + 1 := by exact_mod_cast (show (i : ℝ) ≤ j + 1 by linarith [h1.2])
    omega
  have hm := hends m u (left_mem_Icc.2 huw.le) hu
  have hn := hends n w (right_mem_Icc.2 huw.le) hw
  refine ⟨j, ⟨huw, h.continuousOn.mono (Icc_subset_Icc hau hwb), hin,
    fun t ht => (h.lift t ⟨hau.trans_lt ht.1, ht.2.trans_le hwb⟩).2, ?_, ?_⟩, hm, hn⟩
  · rcases hm with rfl | rfl
    exacts [.inl hu, .inr (by rw [hu]; push_cast; ring)]
  · rcases hn with rfl | rfl
    exacts [.inl hw, .inr (by rw [hw]; push_cast; ring)]

/-- **A turn lands next to its spot.** A stretch back to the line of a spot ends less than one
from it, off the spots. -/
theorem IsPassage.abs_sub_lt_one (hγ : IsCrossingCircle (D := D) γ) {j : ℤ} {u w : ℝ}
    {c : ℝ → ℂ} (h : F.IsPassage γ j u w c) {p p' : ℂ}
    (hends : p = c u ∧ p' = c w ∨ p = c w ∧ p' = c u) (hre : p.re = p'.re) (hp : p ∈ spots)
    (hp' : p' ∉ spots) : |p'.im - p.im| < 1 := by
  obtain ⟨m, n, hm, hn⟩ := hp
  have h1 := h.im_le_add_one hγ hends hre
  have h2 := h.im_le_add_one hγ (p := p') (p' := p) (hends.symm.imp And.symm And.symm) hre.symm
  have hne : ∀ i : ℤ, p'.im ≠ i := fun i e => hp' ⟨m, i, hre ▸ hm, e⟩
  refine abs_lt.2 ⟨lt_of_le_of_ne (by linarith) fun e => hne (n - 1) ?_,
    lt_of_le_of_ne (by linarith) fun e => hne (n + 1) ?_⟩ <;> push_cast <;> linarith

variable [T2Space M]

/-- **A return without inner returns is a straight wave.** -/
theorem IsReturn.exists_isStraightWave {a b : ℝ} {c : ℝ → ℂ}
    (h : F.IsReturn (fun t => (γ t : M)) a b c) (hT : F.IsTautCircle γ) {k P α₀ : ℤ}
    (hP : 1 ≤ P) (hlen : b ≤ a + 1) (hk : (c a).re = (k : ℝ) / 2)
    (hrise : c b = c a + (P + α₀ * Complex.I))
    (hfin : {t ∈ Ioo a b | ∃ m : ℤ, (c t).re = (m : ℝ) / 2}.Finite)
    (hturn : ∀ u w, a < u → u < w → w < b → ∀ m : ℤ, (c u).re = (m : ℝ) / 2 →
      (∀ t ∈ Ioo u w, ∀ i : ℤ, (c t).re ≠ (i : ℝ) / 2) → (c w).re ≠ (m : ℝ) / 2) :
    ∃ a₁ b₁ s, F.IsStraightWave γ a a₁ b₁ b c k P α₀ s := by
  have hγ := hT.isCrossingCircle
  have hb : (c b).re = ((k + 2 * P : ℤ) : ℝ) / 2 := by
    simp only [hrise, Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, mul_zero, Complex.intCast_im, zero_mul, sub_zero, add_zero, hk]
    push_cast
    ring
  -- the circle changes sides at a line inside
  have hcross : ∀ t ∈ Ioo a b, ∀ m : ℤ, (c t).re = (m : ℝ) / 2 → ∃ κ > 0, ∀ u ∈ Ico (t - κ) t,
      ∀ w ∈ Ioc t (t + κ), ((c u).re - (m : ℝ) / 2) * ((c w).re - (m : ℝ) / 2) < 0 := by
    intro t ht m hm
    set S := {x ∈ Ioo a b | ∃ i : ℤ, (c x).re = (i : ℝ) / 2}
    obtain ⟨u₀, hu₀, hu₀max⟩ := exists_max_image ({x ∈ S | x < t} ∪ {a}) id
      ((hfin.subset fun x hx => hx.1).union (finite_singleton a)) ⟨a, .inr rfl⟩
    obtain ⟨w₀, hw₀, hw₀min⟩ := exists_min_image ({x ∈ S | t < x} ∪ {b}) id
      ((hfin.subset fun x hx => hx.1).union (finite_singleton b)) ⟨b, .inr rfl⟩
    simp only [id_eq] at hu₀max hw₀min
    obtain ⟨hau, hut, i, hi⟩ : a ≤ u₀ ∧ u₀ < t ∧ ∃ i : ℤ, (c u₀).re = (i : ℝ) / 2 := by
      rcases hu₀ with hS | rfl
      exacts [⟨hS.1.1.1.le, hS.2, hS.1.2⟩, ⟨le_rfl, ht.1, k, hk⟩]
    obtain ⟨hwb, htw, i', hi'⟩ : w₀ ≤ b ∧ t < w₀ ∧ ∃ i : ℤ, (c w₀).re = (i : ℝ) / 2 := by
      rcases hw₀ with hS | rfl
      exacts [⟨hS.1.1.2.le, hS.2, hS.1.2⟩, ⟨le_rfl, ht.2, _, hb⟩]
    obtain ⟨j, hj, -, hjm⟩ := h.exists_isPassage hau hut ht.2.le hi hm fun x hx l hl =>
      (hu₀max x (.inl ⟨⟨⟨hau.trans_lt hx.1, hx.2.trans ht.2⟩, l, hl⟩, hx.2⟩)).not_gt hx.1
    obtain ⟨j', hj', hjm', -⟩ := h.exists_isPassage ht.1.le htw hwb hm hi' fun x hx l hl =>
      (hw₀min x (.inl ⟨⟨⟨ht.1.trans hx.1, hx.2.trans_le hwb⟩, l, hl⟩, hx.1⟩)).not_gt hx.2
    have hne : j ≠ j' := by
      rintro rfl
      obtain ⟨l, hl, -, -⟩ := hj.eq_of_shared_end hγ hT.cross_dividing hj' (.inr rfl) (.inl rfl)
        rfl (h.lift t ht).1
      have hl1 : t - u₀ = (l : ℝ) := by linarith
      have h1 : (0 : ℤ) < l := by exact_mod_cast (show (0 : ℝ) < l by linarith)
      have h2 : l < (1 : ℤ) := by exact_mod_cast (show (l : ℝ) < 1 by linarith [ht.2, hlen])
      omega
    refine ⟨min (t - u₀) (w₀ - t) / 2, by simp [hut, htw], fun u hu w hw => ?_⟩
    have hu' := hj.re_mem u ⟨by linarith [hu.1, min_le_left (t - u₀) (w₀ - t)], hu.2⟩
    have hw' := hj'.re_mem w ⟨hw.1, by linarith [hw.2, min_le_right (t - u₀) (w₀ - t)]⟩
    rcases hjm with rfl | rfl <;> rcases hjm' with e | e <;>
      first
      | exact absurd (by omega) hne
      | (subst e; push_cast at hu' hw' ⊢; nlinarith [hu'.1, hu'.2, hw'.1, hw'.2])
  -- the first and the last time on a line past a turn
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, (a₁ = a ∧ ∀ w ∈ Ioo a b, (c w).re = (k : ℝ) / 2 →
        ∃ t ∈ Ioo a w, ∃ i : ℤ, (c t).re = (i : ℝ) / 2) ∨
      (a₁ ∈ Ioo a b ∧ (c a₁).re = (k : ℝ) / 2 ∧
        ∀ t ∈ Ioo a a₁, ∀ i : ℤ, (c t).re ≠ (i : ℝ) / 2) := by
    by_cases hex : ∃ w ∈ Ioo a b, (c w).re = (k : ℝ) / 2 ∧
        ∀ t ∈ Ioo a w, ∀ i : ℤ, (c t).re ≠ (i : ℝ) / 2
    · obtain ⟨w, hw⟩ := hex
      exact ⟨w, .inr hw⟩
    · push Not at hex
      exact ⟨a, .inl ⟨rfl, hex⟩⟩
  obtain ⟨b₁, hb₁⟩ : ∃ b₁, (b₁ = b ∧ ∀ w ∈ Ioo a b, (c w).re = ((k + 2 * P : ℤ) : ℝ) / 2 →
        ∃ t ∈ Ioo w b, ∃ i : ℤ, (c t).re = (i : ℝ) / 2) ∨
      (b₁ ∈ Ioo a b ∧ (c b₁).re = ((k + 2 * P : ℤ) : ℝ) / 2 ∧
        ∀ t ∈ Ioo b₁ b, ∀ i : ℤ, (c t).re ≠ (i : ℝ) / 2) := by
    by_cases hex : ∃ w ∈ Ioo a b, (c w).re = ((k + 2 * P : ℤ) : ℝ) / 2 ∧
        ∀ t ∈ Ioo w b, ∀ i : ℤ, (c t).re ≠ (i : ℝ) / 2
    · obtain ⟨w, hw⟩ := hex
      exact ⟨w, .inr hw⟩
    · push Not at hex
      exact ⟨b, .inl ⟨rfl, hex⟩⟩
  have ha₁re : (c a₁).re = (k : ℝ) / 2 := by
    rcases ha₁ with ⟨rfl, -⟩ | ⟨-, g, -⟩
    exacts [hk, g]
  have hb₁re : (c b₁).re = ((k + 2 * P : ℤ) : ℝ) / 2 := by
    rcases hb₁ with ⟨rfl, -⟩ | ⟨-, g, -⟩
    exacts [hb, g]
  have haa : a ≤ a₁ ∧ a₁ < b := by
    rcases ha₁ with ⟨rfl, -⟩ | ⟨g, -, -⟩
    exacts [⟨le_rfl, h.lt⟩, ⟨g.1.le, g.2⟩]
  have hbb : a < b₁ ∧ b₁ ≤ b := by
    rcases hb₁ with ⟨rfl, -⟩ | ⟨g, -, -⟩
    exacts [⟨h.lt, le_rfl⟩, ⟨g.1, g.2.le⟩]
  have hline : ∀ {i i' : ℤ} {z : ℝ}, (c z).re = (i : ℝ) / 2 → (c z).re = (i' : ℝ) / 2 → i = i' :=
    fun {i i' z} hi hi' => by exact_mod_cast (show (i : ℝ) = i' by linarith)
  have hab : a₁ < b₁ := by
    rcases lt_trichotomy a₁ b₁ with g | g | g
    · exact g
    · have := hline ha₁re (g ▸ hb₁re)
      omega
    · rcases ha₁ with ⟨rfl, -⟩ | ⟨-, -, hno⟩
      · linarith [hbb.1]
      · exact absurd hb₁re (hno b₁ ⟨hbb.1, g⟩ _)
  obtain ⟨s, hs⟩ := Manifold3.SeifertIsotopy.exists_isStraightReturn (c := c) (k := k) (p := P)
    (by omega) hab (h.continuousOn.mono (Icc_subset_Icc haa.1 hbb.2)) ha₁re
    (by rw [hb₁re]; push_cast; ring)
    (hfin.subset fun t ht => ⟨⟨haa.1.trans_lt ht.1.1, ht.1.2.trans_le hbb.2⟩, ht.2⟩)
    (fun t ht => hcross t ⟨haa.1.trans_lt ht.1, ht.2.trans_le hbb.2⟩)
    fun u w hu huw hw m hum hoff hwm => by
      rcases (haa.1.trans hu).eq_or_lt with hua | hua
      · subst hua
        obtain rfl := hline hum hk
        rcases (hw.trans hbb.2).eq_or_lt with hwb | hwb
        · have := hline hwm (hwb ▸ hb)
          omega
        rcases ha₁ with ⟨-, hno⟩ | ⟨hI, -, -⟩
        · obtain ⟨t, ht, i, hi⟩ := hno w ⟨huw, hwb⟩ hwm
          exact hoff t ht i hi
        · linarith [hI.1]
      · rcases (hw.trans hbb.2).eq_or_lt with hwb | hwb
        · obtain rfl := hline hwm (hwb ▸ hb)
          rcases hb₁ with ⟨-, hno⟩ | ⟨hI, -, -⟩
          · obtain ⟨t, ht, i, hi⟩ := hno u ⟨hua, huw.trans_eq hwb⟩ hum
            exact hoff t ⟨ht.1, hwb ▸ ht.2⟩ i hi
          · linarith [hI.2]
        · exact hturn u w hua huw hwb m hum hoff hwm
  refine ⟨a₁, b₁, s, h, hs, hP, haa.1, hbb.2, hlen, hk, hrise, ?_, ?_, ?_, ?_⟩
  · -- the first turn is in the strip before
    intro t ht
    obtain ⟨hI, -, hno⟩ := ha₁.resolve_left fun g => (g.1 ▸ ht.1.trans ht.2).false
    obtain ⟨j, hj, hj1, -⟩ := h.exists_isPassage le_rfl hI.1 hI.2.le hk ha₁re hno
    obtain rfl : j = k - 1 := by
      refine (show j = k - 1 ∨ j = k by omega).resolve_right fun e => ?_
      subst e
      obtain ⟨κ, hκ, hside⟩ := hcross a₁ hI j ha₁re
      have hs1 : s 0 < s 1 := hs.lt_succ 0 le_rfl (by omega)
      rw [hs.first] at hs1
      obtain ⟨u, hu⟩ := nonempty_Ioo.2 (max_lt (by linarith : a₁ - κ < a₁) hI.1)
      obtain ⟨w, hw⟩ := nonempty_Ioo.2 (lt_min (by linarith : a₁ < a₁ + κ) hs1)
      simp only [mem_Ioo, max_lt_iff, lt_min_iff] at hu hw
      have h1 := (hj.re_mem u ⟨hu.1.2, hu.2⟩).1
      have h2 := (hs.re_mem 0 le_rfl (by omega) w
        (by rw [hs.first]; exact ⟨hw.1, by simpa using hw.2.2⟩)).1
      simp only [add_zero] at h2
      nlinarith [hside u ⟨hu.1.1.le, hu.2⟩ w ⟨hw.1, hw.2.1.le⟩]
    simpa using hj.re_mem t ht
  · rcases ha₁ with ⟨rfl, -⟩ | ⟨hI, -, hno⟩
    · simp
    · obtain ⟨j, hj, -, -⟩ := h.exists_isPassage le_rfl hI.1 hI.2.le hk ha₁re hno
      exact hj.abs_sub_lt_one hγ (.inl ⟨rfl, rfl⟩) (hk.trans ha₁re.symm) h.mem_start
        (h.lift a₁ hI).1
  · -- and the last in the strip after
    intro t ht
    obtain ⟨hI, -, hno⟩ := hb₁.resolve_left fun g => (g.1 ▸ ht.1.trans ht.2).false
    obtain ⟨j, hj, hj1, -⟩ := h.exists_isPassage hI.1.le hI.2 le_rfl hb₁re hb hno
    obtain rfl : j = k + 2 * P := by
      refine (show j = k + 2 * P - 1 ∨ j = k + 2 * P by omega).resolve_left fun e => ?_
      subst e
      obtain ⟨κ, hκ, hside⟩ := hcross b₁ hI _ hb₁re
      have hs1 : s (2 * P - 1) < s (2 * P - 1 + 1) := hs.lt_succ _ (by omega) (by omega)
      rw [sub_add_cancel, hs.last] at hs1
      obtain ⟨u, hu⟩ := nonempty_Ioo.2 (max_lt (by linarith : b₁ - κ < b₁) hs1)
      obtain ⟨w, hw⟩ := nonempty_Ioo.2 (lt_min (by linarith : b₁ < b₁ + κ) hI.2)
      simp only [mem_Ioo, max_lt_iff, lt_min_iff] at hu hw
      have h1 := (hs.re_mem (2 * P - 1) (by omega) (by omega) u
        (by rw [sub_add_cancel, hs.last]; exact ⟨hu.1.2, hu.2⟩)).2
      have h2 := (hj.re_mem w ⟨hw.1, hw.2.2⟩).2
      push_cast at h1 h2 hside
      nlinarith [hside u ⟨hu.1.1.le, hu.2⟩ w ⟨hw.1, hw.2.1.le⟩]
    simpa using hj.re_mem t ht
  · rcases hb₁ with ⟨rfl, -⟩ | ⟨hI, -, hno⟩
    · simp
    · obtain ⟨j, hj, -, -⟩ := h.exists_isPassage hI.1.le hI.2 le_rfl hb₁re hb hno
      exact hj.abs_sub_lt_one hγ (.inr ⟨rfl, rfl⟩) (hb.trans hb₁re.symm)
        (mem_spots_of_class h.mem_start h.class_eq) (h.lift b₁ hI).1

end Manifold3.SeifertIsotopy.LevelFrame
