/-
The free levels beside a passage back in the other part.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.CutTurns
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.PassageBack
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.ThinStraight

/-!
# Free levels

Let a part of multiplicity two have a piece of winding zero and its two levels, and let a passage
of the other strip return to the side it left. A turn on that side is met inside a wave only next
to an end of the wave on the line of the side. So the wave whose ends are on the other class of
lines gives free passages of both levels, as it keeps neither level and passes the part across.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.not_isTurn`
* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.hasFreeLevel`
* `Manifold3.SeifertIsotopy.LevelFrame.IsCutTimes.exists_starting`
* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.exists_free_cutPair`
-/

open Set Function Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)}

/-- **No turn inside a return off the line of its ends**: a turn leads on to the bottom circle
along one line, and inside the return the circle is off it. -/
theorem IsReturn.not_isTurn [T2Space M] {a b : ℝ} {c : ℝ → ℂ}
    (h : F.IsReturn (fun t => (γ t : M)) a b c) (hγ : IsCrossingCircle (D := D) γ)
    (ha : (γ a : M) ∈ D) (hb : (γ b : M) ∈ D) {k : ℤ} {σ : Bool}
    (hclass : ∀ m : ℤ, (c a).re ≠ edgeX k σ + m) {τ : ℝ} (hτ : τ ∈ Ioo a b) {y : ℝ}
    (hy : F.chart ⟨edgeX k σ, y⟩ = γ τ) (N : ℤ) : ¬F.IsTurn γ k σ y N := by
  rintro ⟨hgap, u, w, c', hc', hends⟩
  have hns : (⟨edgeX k σ, y⟩ : ℂ) ∉ spots := notMem_spots_of_isGap hgap
  have hspot : (⟨edgeX k σ, N⟩ : ℂ) ∈ spots := ⟨_, N, edgeX_eq k σ, rfl⟩
  obtain ⟨m₀, n₀, hmn⟩ := (F.chart_eq_iff _ (h.lift τ hτ).1 _ hns).1
    ((h.lift τ hτ).2.trans hy.symm)
  have hre : (c τ).re = edgeX k σ + ((-m₀ : ℤ) : ℝ) := by
    have := congrArg Complex.re hmn
    simp at this ⊢
    linarith
  obtain ⟨p, q, hpq, hcp, hcq⟩ : ∃ p q, (p = u ∧ q = w ∨ p = w ∧ q = u) ∧
      c' p = ⟨edgeX k σ, y⟩ ∧ c' q = ⟨edgeX k σ, N⟩ := by
    rcases hends with ⟨g, g'⟩ | ⟨g, g'⟩
    exacts [⟨u, w, .inl ⟨rfl, rfl⟩, g, g'⟩, ⟨w, u, .inr ⟨rfl, rfl⟩, g', g⟩]
  have hp : p = u ∨ p = w := hpq.imp And.left And.left
  have hq : q = u ∨ q = w := by
    rcases hpq with ⟨-, g⟩ | ⟨-, g⟩
    exacts [.inr g, .inl g]
  obtain ⟨j, hj⟩ := hγ.exists_int_of_eq (s := τ) (t := p) (Subtype.ext (by
    rw [hc'.eq_chart_end hp (hcp ▸ hns), hcp, hy]))
  have hqD : (γ (q - j) : M) ∈ D := by
    have := hc'.mem_disc_of_spot hq (hcq ▸ hspot)
    rwa [← hγ.apply_add_int (q - j) j, sub_add_cancel]
  have hoff : ∀ t ∈ Ioo (u - j : ℝ) (w - j), (γ t : M) ∉ D := fun t ht hD => by
    refine hc'.notMem_disc (t := t + j) ⟨by linarith [ht.1], by linarith [ht.2]⟩ ?_
    rwa [hγ.apply_add_int]
  have hwave : ∀ t ∈ Ioo a b, (γ t : M) ∉ D := fun t ht hD => by
    have := F.chart_mem (h.lift t ht).1
    rw [(h.lift t ht).2] at this
    exact this.2 hD
  -- the turn ends where the return does
  have key : ∀ {s e : ℝ}, s < e → Icc s e ⊆ Icc a b →
      MapsTo (fun t => t + (j : ℝ)) (Icc s e) (Icc u w) →
      MapsTo (fun t => t + (j : ℝ)) (Ioo s e) (Ioo u w) → Ioo s e ⊆ Ioo a b →
      (c' (e + j)).re - (c e).re = (c' (s + j)).re - (c s).re := by
    intro s e hse hI hI' hI'' hO
    have hcont : ContinuousOn (fun t => (c' (t + j)).re - (c t).re) (Icc s e) :=
      ((Complex.continuous_re.comp_continuousOn hc'.continuousOn).comp
        (continuous_id.add continuous_const).continuousOn hI').sub
          (Complex.continuous_re.comp_continuousOn (h.continuousOn.mono hI))
    obtain ⟨z, hz⟩ := nonempty_Ioo.2 hse
    have hconst : ∀ t ∈ Icc s e,
        (c' (t + j)).re - (c t).re = (c' (z + j)).re - (c z).re := by
      refine EqOn.of_subset_closure (fun t ht => eq_of_intValued isPreconnected_Ioo
        (hcont.mono Ioo_subset_Icc_self) (fun r hr => ?_) ht hz) hcont continuousOn_const
        Ioo_subset_Icc_self (by rw [closure_Ioo hse.ne])
      obtain ⟨m, n, hmn'⟩ := (F.chart_eq_iff _ (h.lift r (hO hr)).1 _
        (hc'.notMem_spots (hI'' hr))).1 (by
          rw [(h.lift r (hO hr)).2, hc'.lift _ (hI'' hr), hγ.apply_add_int])
      exact ⟨m, by simp [hmn']⟩
    rw [hconst e (right_mem_Icc.2 hse.le), hconst s (left_mem_Icc.2 hse.le)]
  obtain ⟨m, n, hmn'⟩ := latticeClass_eq_iff.1 h.class_eq
  have hbre : (c b).re = (c a).re + m := by rw [hmn']; simp
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hwb : q - j = b := by
      rcases lt_trichotomy (q - j) b with g | g | g
      · exact absurd hqD (hwave _ ⟨by linarith [hc'.lt, hτ.1], g⟩)
      · exact g
      · exact absurd hb (hoff b ⟨by linarith [hτ.2], g⟩)
    have e := key (s := τ) (e := b) hτ.2 (Icc_subset_Icc hτ.1.le le_rfl)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (Ioo_subset_Ioo hτ.1.le le_rfl)
    rw [show b + (j : ℝ) = q by linarith, ← hj, hcq, hcp] at e
    simp only at e
    exact hclass (-m₀ - m) (by push_cast at hre ⊢; linarith)
  · have hua : q - j = a := by
      rcases lt_trichotomy (q - j) a with g | g | g
      · exact absurd ha (hoff a ⟨g, by linarith [hτ.1]⟩)
      · exact g
      · exact absurd hqD (hwave _ ⟨g, by linarith [hc'.lt, hτ.2]⟩)
    have e := key (s := a) (e := τ) hτ.1 (Icc_subset_Icc le_rfl hτ.2.le)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (Ioo_subset_Ioo le_rfl hτ.2.le)
    rw [show a + (j : ℝ) = q by linarith, ← hj, hcq, hcp] at e
    simp only at e
    exact hclass (-m₀) (by push_cast at hre ⊢; linarith)

/-- **A free passage of a level.** Beside the levels `d - 1` and `d` of a part where no passage
comes back between two gaps, a return off the line of the side that keeps no level `l'` has a
free passage of the other level. -/
theorem IsReturn.hasFreeLevel [T2Space M] {a b : ℝ} {c : ℝ → ℂ}
    (h : F.IsReturn (fun t => (γ t : M)) a b c) (hT : F.IsTautCircle γ)
    (ha : (γ a : M) ∈ D) (hb : (γ b : M) ∈ D) {k d : ℤ}
    (hd : HasLevel (F.crossingEnds γ k) d) (hd' : HasLevel (F.crossingEnds γ k) (d - 1))
    (hback : ∀ u w e, F.IsPassage γ k u w e → e u ∉ spots → e w ∉ spots → (e u).re ≠ (e w).re)
    {σ : Bool} (hclass : ∀ m : ℤ, (c a).re ≠ edgeX (k - 1) σ + m) {high : Bool}
    (hlev : ¬IsLevelThrough (if high then d - 1 else d) (stripPart k) c a b) :
    F.HasFreeLevel γ k σ (if high then d else d - 1) := by
  simp only [IsLevelThrough, not_forall] at hlev
  obtain ⟨k', s, t, hk', has, hst, htb, hs, ht, hin, hne⟩ := hlev
  obtain ⟨m, rfl⟩ := exists_eq_add_two_mul hk'
  have hI : ∀ x, x = s ∨ x = t → x ∈ Ioo a b := by
    rintro x (rfl | rfl)
    exacts [⟨has, hst.trans htb⟩, ⟨has.trans hst, htb⟩]
  have hp : F.IsPassage γ (k + 2 * m) s t c := ⟨hst, h.continuousOn.mono
    (Icc_subset_Icc has.le htb.le), hin, fun x hx => (h.lift x ⟨has.trans hx.1,
      hx.2.trans htb⟩).2, hs, ht⟩
  have hp' := hp.add_lattice (-m) 0
  rw [show k + 2 * m + 2 * -m = k by ring] at hp'
  set c₁ : ℝ → ℂ := fun x => c x + (((-m : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I) with hc₁
  have hc₁re : ∀ x, (c₁ x).re = (c x).re - m := fun x => by simp [hc₁]; ring
  have hc₁im : ∀ x, (c₁ x).im = (c x).im := fun x => by simp [hc₁]
  have hns : ∀ x, x = s ∨ x = t → c₁ x ∉ spots := fun x hx hS => by
    refine (h.lift x (hI x hx)).1 ?_
    obtain ⟨i, l, hi, hl⟩ := hS
    rw [hc₁re] at hi
    rw [hc₁im] at hl
    exact ⟨i + 2 * m, l, by push_cast; linarith, hl⟩
  have hchart : ∀ x, x = s ∨ x = t → F.chart (c₁ x) = γ x := fun x hx =>
    (hp'.eq_chart_end hx (hns x hx)).symm
  obtain ⟨r, hr⟩ := exists_edgeX_of_mem hp'.left_mem
  obtain ⟨r', hr'⟩ := exists_edgeX_of_mem hp'.right_mem
  change (c₁ s).re = _ at hr
  change (c₁ t).re = _ at hr'
  have hr_ne : r ≠ r' := fun g => hback s t c₁ hp' (hns s (.inl rfl)) (hns t (.inr rfl))
    (by rw [hr, hr', g])
  -- the ends on the left and on the right
  obtain ⟨τ, τ', hττ, hl, hr₂⟩ : ∃ τ τ', (τ = s ∧ τ' = t ∨ τ = t ∧ τ' = s) ∧
      (c₁ τ).re = edgeX k false ∧ (c₁ τ').re = edgeX k true := by
    cases r <;> cases r'
    exacts [absurd rfl hr_ne, ⟨s, t, .inl ⟨rfl, rfl⟩, hr, hr'⟩,
      ⟨t, s, .inr ⟨rfl, rfl⟩, hr', hr⟩, absurd rfl hr_ne]
  have hτ : τ = s ∨ τ = t := hττ.imp And.left And.left
  have hτ' : τ' = s ∨ τ' = t := by
    rcases hττ with ⟨-, g⟩ | ⟨-, g⟩
    exacts [.inr g, .inl g]
  have hgy : IsGap (c₁ τ).im := isGap_of_notMem_spots (hl.trans (edgeX_eq k false)) (hns τ hτ)
  have hgz : IsGap (c₁ τ').im := isGap_of_notMem_spots (hr₂.trans (edgeX_eq k true)) (hns τ' hτ')
  have hy : c₁ τ = ⟨edgeX k false, (c₁ τ).im⟩ := Complex.ext hl rfl
  have hz : c₁ τ' = ⟨edgeX k true, (c₁ τ').im⟩ := Complex.ext hr₂ rfl
  have hmem : ((c₁ τ).im, (c₁ τ').im) ∈ F.crossingEnds γ k := by
    rcases hττ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨τ, τ', c₁, hp', .inl ⟨hy, hz⟩⟩, ⟨τ', τ, c₁, hp', .inr ⟨hz, hy⟩⟩]
  -- the level is the other one
  have hL : HasLevel (F.crossingEnds γ k) (⌊(c₁ τ').im⌋ - ⌊(c₁ τ).im⌋) :=
    ⟨_, hmem, hgy, hgz, by ring⟩
  have h1 := (hT.isStripRel k).level_sub_le_one hL hd'
  have h2 := (hT.isStripRel k).level_sub_le_one hd hL
  have h3 : ∀ l : ℤ, sideLevel l (k + 2 * m) (c s) ≠ sideLevel l (k + 2 * m) (c t) →
      ⌊(c₁ τ').im⌋ - ⌊(c₁ τ).im⌋ ≠ l := by
    intro l hl' g
    have eτ : (c τ).re = (((k + 2 * m : ℤ) : ℝ) + ((0 : ℤ) : ℝ)) / 2 := by
      have := hc₁re τ
      rw [hl, edgeX_eq] at this
      simp at this ⊢
      linarith
    have eτ' : (c τ').re = (((k + 2 * m : ℤ) : ℝ) + ((1 : ℤ) : ℝ)) / 2 := by
      have := hc₁re τ'
      rw [hr₂, edgeX_eq] at this
      simp at this ⊢
      linarith
    rw [hc₁im, hc₁im] at g
    refine hl' ?_
    rcases hττ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rw [sideLevel_of_re eτ, sideLevel_of_re eτ'] <;> congr 1 <;> omega
  have hlevel : ⌊(c₁ τ').im⌋ = ⌊(c₁ τ).im⌋ + if high then d else d - 1 := by
    have := h3 _ hne
    cases high <;> simp at this ⊢ <;> omega
  refine ⟨_, _, hmem, hgy, hgz, hlevel, fun N => ?_⟩
  cases σ
  · exact h.not_isTurn hT.isCrossingCircle ha hb hclass (hI τ' hτ')
      (by rw [cond_false, chart_before false hgz, Bool.not_false, ← hz]; exact hchart τ' hτ') N
  · exact h.not_isTurn hT.isCrossingCircle ha hb hclass (hI τ hτ)
      (by rw [cond_true, chart_before true hgy, Bool.not_true, ← hy]; exact hchart τ hτ) N

/-- **Cut times from a given piece.** -/
theorem IsCutTimes.exists_starting [T2Space M] (hγ : IsCrossingCircle (D := D) γ)
    (hfin : (range γ ∩ Subtype.val ⁻¹' D').Finite) {i : Fin 3} {a b : ℝ}
    (hpiece : F.IsPiece (fun t => (γ t : M)) i a b) :
    ∃ n ν, F.IsCutTimes γ n ν ∧ ν 0 = a ∧ ν 1 = b := by
  set e : ℝ → L := fun t => γ (t + a) with he
  have hper : Periodic e 1 := fun t => by
    simp only [he]
    rw [show t + 1 + a = t + a + 1 by ring]
    exact hγ.periodic _
  set S : Set L := Subtype.val ⁻¹' D' with hS
  have hfin' : {t ∈ Ico (0 : ℝ) 1 | e t ∈ S}.Finite := by
    refine Set.Finite.of_finite_image (f := e) (hfin.subset ?_) fun x hx y hy g => ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨mem_range_self _, ht.2⟩
    · have := hγ.eq_of_abs_lt g
        (abs_lt.2 ⟨by linarith [hx.1.2, hy.1.1], by linarith [hx.1.1, hy.1.2]⟩)
      linarith
  have h0 : e 0 ∈ S := by
    show (γ (0 + a) : M) ∈ D'
    rw [zero_add]
    exact hpiece.start_mem
  obtain ⟨n, ν, hn, hmono, hνn, hν0, hνI, -, hνS, hoff⟩ := exists_cut_times hper hfin' ⟨0, h0⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hzero : ν 0 = 0 := by
    refine hν0.1.eq_or_lt.elim Eq.symm fun hlt => absurd ?_
      (hoff n 1 ⟨(hνI n (by omega)).2, by
        have := hνn 0
        rw [zero_add] at this
        linarith⟩)
    rw [show (1 : ℝ) = 0 + 1 by ring, hper]
    exact h0
  refine ⟨n + 1, fun p => ν p + a, ⟨hn, fun p q hpq => ?_, fun p => ?_, fun p => hνS p,
    fun p t ht => ?_⟩, ?_, ?_⟩
  · show ν p + a < ν q + a
    linarith [hmono hpq]
  · show ν (p + (n + 1)) + a = ν p + a + 1
    rw [hνn]
    ring
  · simpa [he, hS] using hoff p (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · simp [hzero]
  · have h1 : (γ (ν 1 + a) : M) ∈ D' := hνS 1
    have h01 := hmono (show (0 : ℕ) < 1 by norm_num)
    rcases lt_trichotomy (ν 1 + a) b with g | g | g
    · exact absurd h1 (hpiece.notMem _ ⟨by linarith, g⟩)
    · exact g
    · refine absurd ?_ (hoff 0 (b - a) ⟨by rw [hzero]; linarith [hpiece.lt], by linarith⟩)
      show (γ (b - a + a) : M) ∈ D'
      rw [sub_add_cancel]
      exact hpiece.end_mem

/-- **The data of the short word.** A piece of winding zero beside two levels, a passage back
between two gaps in the other part and two returns of the two classes of spots, neither keeping
one of the levels, give a cut pair at cut times, a side return and free levels of both kinds. -/
theorem IsTautCircle.exists_free_cutPair [T2Space M] (hT : F.IsTautCircle γ)
    (hfin : (range γ ∩ Subtype.val ⁻¹' D').Finite) {q : Fin 3} {W : M → Circle}
    {G : M → Circle × Circle} {R : M → ℝ} (hM : F.IsPartMap q W G R) (hβ : β q = 2)
    (hcop : IsCoprime (α q) (β q)) {k d : ℤ} (hk : stripPart k = q)
    (hd : HasLevel (F.crossingEnds γ k) d) (hd' : HasLevel (F.crossingEnds γ k) (d - 1))
    {a₀ b₀ : ℝ} (hpiece : F.IsPiece (fun t => (γ t : M)) q a₀ b₀) (hlen : b₀ ≤ a₀ + 1)
    (hW : HasWinding W (fun t => (γ t : M)) a₀ b₀ 0)
    {j : ℤ} {u w : ℝ} {c₀ : ℝ → ℂ} (hj : stripPart j ≠ q) (hc₀ : F.IsPassage γ j u w c₀)
    (hu : c₀ u ∉ spots) (hw : c₀ w ∉ spots) (hre : (c₀ u).re = (c₀ w).re)
    {a b a' b' : ℝ} {c c' : ℝ → ℂ} (h : F.IsReturn (fun t => (γ t : M)) a b c)
    (h' : F.IsReturn (fun t => (γ t : M)) a' b' c') (ha : (γ a : M) ∈ D) (hb : (γ b : M) ∈ D)
    (ha' : (γ a' : M) ∈ D) (hb' : (γ b' : M) ∈ D) (hcl : latticeClass (c a) = latticeClass 0)
    (hcl' : latticeClass (c' a') = latticeClass (1 / 2 : ℝ))
    (hlev : ∀ l, l = d ∨ l = d - 1 → ¬IsLevelThrough l q c a b ∧ ¬IsLevelThrough l q c' a' b') :
    ∃ (σ : Bool) (h₀ h₁ hs t : ℝ) (n : ℕ) (ν : ℕ → ℝ),
      F.IsCutPair γ k d h₀ h₁ hs (ν 0) t (ν 1) ∧ F.IsCutTimes γ n ν ∧
        F.IsPiece (fun t => (γ t : M)) (stripPart k) (ν 0) (ν 1) ∧
        F.HasSideReturn γ (k - 1) σ ∧
        ∀ high : Bool, F.HasFreeLevel γ k σ (if high then d else d - 1) := by
  subst hk
  obtain ⟨n, ν, hν, rfl, rfl⟩ := IsCutTimes.exists_starting hT.isCrossingCircle hfin hpiece
  obtain ⟨h₀, h₁, hs, t, hP⟩ := hT.exists_cutPair rfl hM hβ hcop hd hd' hpiece hlen hW
  have hback : ∀ x y e, F.IsPassage γ k x y e → e x ∉ spots → e y ∉ spots →
      (e x).re ≠ (e y).re := fun x y e he hex hey g =>
    hT.winding_ne_zero_of_passage_back hM hβ hcop rfl hd hd' he hex hey g hpiece hlen hW rfl
  -- the return moved beside the strip
  obtain ⟨m, rfl⟩ := exists_eq_add_two_mul (k := j) (k₀ := k - 1) (by
    have key : ∀ x : ℤ, stripPart x = 1 ∧ stripPart (x - 1) = 2 ∨
        stripPart x = 2 ∧ stripPart (x - 1) = 1 := fun x => by
      unfold stripPart
      rcases Int.even_or_odd x with g | g <;> simp [g, parity_simps]
    rcases key k with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rw [g] at hj <;> rw [g'] <;>
      (unfold stripPart at hj ⊢; split_ifs at hj ⊢ <;> simp at hj ⊢))
  have hr := hc₀.add_lattice (-m) 0
  rw [show k - 1 + 2 * m + 2 * -m = k - 1 by ring] at hr
  set c₂ : ℝ → ℂ := fun x => c₀ x + (((-m : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I) with hc₂
  obtain ⟨σ, hσ⟩ := exists_edgeX_of_mem hr.left_mem
  change (c₂ u).re = _ at hσ
  have hσ' : (c₂ w).re = edgeX (k - 1) σ := by
    rw [← hσ]
    simp [hc₂, hre]
  have hgap : ∀ x, c₀ x ∉ spots → (c₂ x).re = edgeX (k - 1) σ → IsGap (c₂ x).im := fun x hx g =>
    isGap_of_notMem_spots (g.trans (edgeX_eq (k - 1) σ)) fun ⟨i, l, hi, hl⟩ => by
      simp [hc₂] at hi hl
      exact hx ⟨i + 2 * m, l, by push_cast; linarith, hl⟩
  have hret : F.HasSideReturn γ (k - 1) σ := by
    rcases lt_trichotomy (c₂ u).im (c₂ w).im with g | g | g
    · exact ⟨u, w, c₂, _, _, hr, hgap u hu hσ, hgap w hw hσ', g,
        .inl ⟨Complex.ext hσ rfl, Complex.ext hσ' rfl⟩⟩
    · exact absurd (Complex.ext (hσ.trans hσ'.symm) g) (hT.notNull _ _ _ _ hr)
    · exact ⟨u, w, c₂, _, _, hr, hgap w hw hσ', hgap u hu hσ, g,
        .inr ⟨Complex.ext hσ rfl, Complex.ext hσ' rfl⟩⟩
  refine ⟨σ, h₀, h₁, hs, t, n, ν, hP, hν, hpiece, hret, fun high => ?_⟩
  -- the return off the line of that side
  have hint : ∀ {z : ℂ} {x : ℝ}, latticeClass z = latticeClass x → ∃ i : ℤ, z.re = x + i :=
    fun {z x} g => by
      obtain ⟨i, l, e⟩ := latticeClass_eq_iff.1 g.symm
      exact ⟨i, by simp [e]⟩
  obtain ⟨p, hp⟩ := hint (x := 0) (by simpa using hcl)
  obtain ⟨p', hp'⟩ := hint hcl'
  set x : ℤ := k - 1 + if σ then 1 else 0
  have hx : edgeX (k - 1) σ = (x : ℝ) / 2 := edgeX_eq (k - 1) σ
  have hpar : ∀ {v : ℤ}, ((v : ℝ) : ℝ) / 2 = (x : ℝ) / 2 → v = x := fun {v} g => by
    exact_mod_cast (show (v : ℝ) = x by linarith)
  rcases Int.even_or_odd x with ⟨y, hy⟩ | ⟨y, hy⟩
  · refine h'.hasFreeLevel hT ha' hb' hd hd' hback (fun i g => ?_)
      (hlev _ (by cases high <;> simp)).2
    have := hpar (v := 1 + 2 * p' - 2 * i) (by push_cast; linarith)
    omega
  · refine h.hasFreeLevel hT ha hb hd hd' hback (fun i g => ?_)
      (hlev _ (by cases high <;> simp)).1
    have := hpar (v := 2 * p - 2 * i) (by push_cast; linarith)
    omega

end Manifold3.SeifertIsotopy.LevelFrame

end
