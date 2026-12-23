/-
Windows of complete leaves with few marked points are shadowed by bounded images of crossings.
-/
import Canon.Lemmas.StandardForms.CurveGraph.Levels
import Canon.Lemmas.StandardForms.CurveGraph.Shadows

/-!
# Covering

A window of a complete horizontal leaf with at most three marked points has at most one in a
bounded backward image, as two become four.  Without marked points that image is part of a
crossing.  With one, the two crossings at it continue upwards to a level whose backward image is
part of one crossing.  Either way the window shadows the image of every crossing under every power
of the stretch map beyond one which depends only on the numbers of prongs.

* `StandardForms.CurveGraph.exists_next_crossing`, `exists_wide_crossing`, `exists_pair`.
* `StandardForms.CurveGraph.windowPower`, `shadows_window`.
-/

open Complex Filter Topology Set
open Surface Surface.FlatCover

namespace StandardForms.CurveGraph

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}
  {l g : ℝ → X} {a A B : ℝ} {Φ : X ≃ₜ X} {θ : G ≃* G} {c : ℝ}

/-- The power of a stretch map which carries every crossing over every window, for `K`
horizontal and `K'` vertical prongs up to deck transformations. -/
def windowPower (K K' : ℕ) : ℕ := 3 * 2 ^ (K + 4 * K') + (K + 3 * K')

/-- More prongs need no smaller window power. -/
theorem windowPower_mono {K K' L L' : ℕ} (h : K ≤ L) (h' : K' ≤ L') :
    windowPower K K' ≤ windowPower L L' := by
  unfold windowPower
  gcongr
  norm_num

/-- A stretch carries complete horizontal leaves to complete horizontal leaves. -/
theorem isHSeg_stretched_univ (hc : 0 < c) (hΦ : D.IsStretch Φ θ c) (hl : D.IsHSeg l univ) :
    D.IsHSeg (stretched Φ c l) univ := by
  have := hl.stretch hΦ
  rwa [show (c * ·) '' (univ : Set ℝ) = univ from
    image_univ.trans (range_eq_univ.2 fun t => ⟨t / c, mul_div_cancel₀ t hc.ne'⟩)] at this

omit [MulAction G X] in
/-- Stretching undoes stretching backwards. -/
theorem stretched_stretched_symm (hc : 0 < c) (l : ℝ → X) :
    stretched Φ c (stretched Φ.symm c⁻¹ l) = l := by
  funext x
  simp [stretched, hc.ne']

variable [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [Nonempty D.Special]
  {κ κ' : Type*} [Finite κ] [Finite κ'] {rp : κ → ℝ → X} {w : κ' → ℝ → X}

/-- The crossing after a marked point of a complete leaf. -/
theorem exists_next_crossing (P : D.IsIrreducible) (hr : IsProngBasis D rp)
    (hw : IsProngBasis D.rotate w) (hl : D.IsHSeg l univ) {x₀ : ℝ} (hx₀ : l x₀ ∈ marked D) :
    ∃ q > x₀, l q ∈ marked D ∧ (∀ x ∈ Ioo x₀ q, l x ∉ marked D) ∧
      Linked D (fun x => l (x + x₀)) (fun x => l (x + x₀)) (q - x₀) := by
  obtain ⟨H, hH, hlong⟩ := exists_long_hit P hr
  obtain ⟨s, hs, hsm, -⟩ :=
    hlong (fun x => l (x + (x₀ + 1))) (hl.comp_add_const _ (mapsTo_univ _ _))
  have hsI : s + (x₀ + 1) ∈ Icc x₀ (x₀ + 1 + H) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨q, ⟨⟨hqI, hqm⟩, hq⟩, hqmin⟩ := exists_min_image
    ({x ∈ Icc x₀ (x₀ + 1 + H) | l x ∈ marked D} ∩ Ioi x₀) id
    ((finite_marked_inter P hw (hl.mono (subset_univ _))).subset inter_subset_left)
    ⟨_, ⟨hsI, hsm⟩, show x₀ < s + (x₀ + 1) by linarith [hs.1]⟩
  have hno : ∀ x ∈ Ioo x₀ q, l x ∉ marked D := fun x hx hm =>
    (hqmin x ⟨⟨⟨hx.1.le, hx.2.le.trans hqI.2⟩, hm⟩, hx.1⟩).not_gt hx.2
  refine ⟨q, hq, hqm, hno, linked_of_segment P hr hw (sub_pos.2 hq)
    (hl.comp_add_const x₀ (mapsTo_univ _ _)) (by simpa using hx₀) (by simpa using hqm)
    (notMem_shortSet_of_leaf hl _) (notMem_shortSet_of_leaf hl _) fun x hx => ?_⟩
  exact hno _ ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The crossing around an interval of a complete leaf without marked points. -/
theorem exists_wide_crossing (P : D.IsIrreducible) (hr : IsProngBasis D rp)
    (hw : IsProngBasis D.rotate w) (hl : D.IsHSeg l univ) (hAB : A < B)
    (hno : ∀ x ∈ Ioo A B, l x ∉ marked D) :
    ∃ p b, p ≤ A ∧ B ≤ p + b ∧ Linked D (fun x => l (x + p)) (fun x => l (x + p)) b := by
  obtain ⟨H, hH, hlong⟩ := exists_long_hit P hr
  obtain ⟨s₁, hs₁, h₁, -⟩ :=
    hlong (fun x => l (x + (A - H))) (hl.comp_add_const _ (mapsTo_univ _ _))
  obtain ⟨s₂, hs₂, h₂, -⟩ := hlong (fun x => l (x + B)) (hl.comp_add_const _ (mapsTo_univ _ _))
  obtain ⟨p, q, -, hp, hq, -, hpq⟩ := exists_sub_crossing P hr hw
    (hl.mono (subset_univ (Icc (s₁ + (A - H)) (s₂ + B)))) h₁ h₂
    (fun y _ => notMem_shortSet_of_leaf hl y) (x := A) (x' := B) (by linarith [hs₁.2]) hAB
    (by linarith [hs₂.1]) hno
  exact ⟨p, q - p, hp, by linarith, hpq⟩

/-- **The crossings at a marked point continue upwards** to a level of a complete leaf whose
bounded backward image is unmarked near the middle. -/
theorem exists_pair (P : D.IsIrreducible) (hr : IsProngBasis D rp) (hw : IsProngBasis D.rotate w)
    (hc : 1 < c) (hΦ : D.IsStretch Φ θ c) (hΦ' : D.IsStretch Φ.symm θ.symm c⁻¹)
    (hl : D.IsHSeg l univ) (h0 : l 0 ∈ marked D) :
    ∃ p q, 0 < p ∧ 0 < q ∧ l (-p) ∈ marked D ∧ l q ∈ marked D ∧ ∃ F J, IsOpen J ∧
      IsPreconnected J ∧ IsNatural D.charts F (Icc (-p) q ×ℂ J) ∧
      (∃ y ∈ J, ∀ x ∈ Icc (-p) q, F ⟨x, y⟩ = l x) ∧ ∃ y ∈ J, ∃ L, D.IsHSeg L univ ∧
        (∀ x ∈ Icc (-p) q, F ⟨x, y⟩ = L x) ∧ ∀ x ∈ Ioo (-p) q,
          (Φ ^ (Nat.card κ + 3 * Nat.card κ')).symm (L x) ∉ marked D := by
  set Q := Nat.card κ + 3 * Nat.card κ'
  obtain ⟨v, hv, r, hr0, hvr, hfirst⟩ := id h0
  obtain ⟨q₀, hq, hqm, hqno, hqcr⟩ := exists_next_crossing P hr hw hl h0
  have hlrev : D.IsHSeg (fun x => l (0 - x)) univ := hl.comp_const_sub 0 (mapsTo_univ _ _)
  obtain ⟨p₀, hp, hpm, hpno, hpcr⟩ :=
    exists_next_crossing P hr hw hlrev (x₀ := 0) (by simpa using h0)
  simp only [add_zero, sub_zero, zero_sub] at hqcr hpcr hpm hpno
  obtain ⟨σ, f, J, hf, hfl⟩ := exists_startsAt_of_linked hqcr hv hr0 hvr.symm
  obtain ⟨σ', f', J', hf', hfl'⟩ := exists_startsAt_of_linked hpcr hv hr0 (by simpa using hvr.symm)
  obtain rfl : σ' = -σ := by
    rcases eq_or_ne σ' σ with rfl | hne
    · exfalso
      obtain ⟨rfl, he⟩ := startsAt_unique hf hf'
      have h1 := he q₀ ⟨hq.le, le_rfl⟩
      rw [hfl _ ⟨hq.le, le_rfl⟩, hfl' _ ⟨hq.le, le_rfl⟩] at h1
      have := (P.noInvariantLeaf l hl).1 h1
      linarith
    · rcases Int.units_eq_one_or σ with rfl | rfl <;>
        rcases Int.units_eq_one_or σ' with rfl | rfl <;>
        simp_all
  have hboth : ∀ τ, Starts D v τ r := fun τ => by
    rcases eq_or_ne τ σ with rfl | hne
    · exact ⟨f, q₀, J, hf⟩
    · refine ⟨f', p₀, J', ?_⟩
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
        rcases Int.units_eq_one_or τ with rfl | rfl <;>
        simp_all
  obtain ⟨r', hr', hbelow, ⟨m, hm, hm0⟩, hQ⟩ := exists_level P hr hw hc hΦ hΦ' hv hr0 (hvr ▸ h0)
    (hvr ▸ notMem_shortSet_of_leaf hl 0) hboth
  obtain ⟨F₁, b₁, K₁, hF₁, hb₁⟩ := exists_band_between hr'.le fun t ht => hbelow t ht σ
  obtain ⟨F₂, b₂, K₂, hF₂, hb₂⟩ := exists_band_between hr'.le fun t ht => hbelow t ht (-σ)
  obtain ⟨rfl, hl₁⟩ := startsAt_unique hF₁ hf
  obtain ⟨rfl, hl₂⟩ := startsAt_unique hF₂ hf'
  set b := ((σ : ℤ) : ℝ) * (r' - r)
  set K := K₁ ∩ (fun y => -y) ⁻¹' K₂
  have hbK : b ∈ K := ⟨hb₁, by
    show -b ∈ K₂
    rwa [show -b = (((-σ : ℤˣ) : ℤ) : ℝ) * (r' - r) by simp [b]]⟩
  have h0K : (0 : ℝ) ∈ K := ⟨hF₁.2.1, by simpa using hF₂.2.1⟩
  have hKo : IsOpen K := hF₁.1.2.1.inter (hF₂.1.2.1.preimage continuous_neg)
  have hKc : IsPreconnected K := by
    refine Set.OrdConnected.isPreconnected (hF₁.1.2.2.1.ordConnected.inter
      ⟨fun x hx y hy z hz => hF₂.1.2.2.1.ordConnected.out hy hx ⟨?_, ?_⟩⟩) <;>
      linarith [hz.1, hz.2]
  set F : ℂ → X := fun z => if 0 ≤ z.re then F₁ z else F₂ (-z)
  have hneg : ∀ x y : ℝ, -(⟨x, y⟩ : ℂ) = ⟨-x, -y⟩ := fun x y => Complex.ext (by simp) (by simp)
  have hseam : ∀ y ∈ K, F₁ ⟨0, y⟩ = F₂ ⟨0, -y⟩ := fun y hy => by
    rw [(hF₁.2.2 y hy.1).2, (hF₂.2.2 (-y) hy.2).2]
    congr 1
    push_cast [Units.val_neg]
    ring
  have hFR : EqOn F F₁ (Icc 0 b₁ ×ℂ K) := fun z hz => if_pos hz.1.1
  have hFL : ∀ z ∈ Icc (-b₂) 0 ×ℂ K, F z = F₂ (-z) := fun z hz => by
    rcases hz.1.2.lt_or_eq with h | h
    · exact if_neg h.not_ge
    · show (if 0 ≤ z.re then F₁ z else F₂ (-z)) = F₂ (-z)
      rw [if_pos h.ge, show z = ⟨0, z.im⟩ from Complex.ext h rfl, hneg, neg_zero]
      exact hseam _ hz.2
  have hnat : IsNatural D.charts F (Icc (-b₂) b₁ ×ℂ K) := by
    have hU : IsNatural D.charts F (Icc 0 b₁ ×ℂ K) :=
      (hF₁.1.2.2.2.1.mono fun z hz => ⟨hz.1, hz.2.1⟩).congr hFR.symm
    have hV : IsNatural D.charts F (Icc (-b₂) 0 ×ℂ K) := by
      refine ((hF₂.1.2.2.2.1.comp_affine (-1) 0 (U := Icc (-b₂) 0 ×ℂ K) fun z hz => ?_)).congr
        fun z hz => by simp [hFL z hz]
      exact ⟨⟨by simpa using hz.1.2, by simpa using neg_le.1 hz.1.1⟩, by simpa using hz.2.2⟩
    refine (D.isNatural_union hU hV (fun z hz hcl => hz.2 ⟨⟨?_, hz.1.1.2.trans hF₁.1.1.le⟩, hz.1.2⟩)
      (fun z hz hcl => hz.2 ⟨⟨(neg_nonpos.2 hF₂.1.1.le).trans hz.1.1.1, ?_⟩, hz.1.2⟩)
      fun z hz => ?_).mono fun z hz => ?_
    · exact closure_minimal (fun u (hu : u ∈ Icc 0 b₁ ×ℂ K) => hu.1.1)
        (isClosed_le continuous_const continuous_re) hcl
    · exact closure_minimal (fun u (hu : u ∈ Icc (-b₂) 0 ×ℂ K) => hu.1.2)
        (isClosed_le continuous_re continuous_const) hcl
    · obtain ⟨hzU, hzV⟩ := hz
      have h0 : z.re = 0 := le_antisymm hzV.1.2 hzU.1.1
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hKo z.im hzU.2
      rw [← mem_closure_iff_nhdsWithin_neBot]
      refine mem_closure_of_tendsto (f := fun t : ℝ => z + (t : ℂ) * I) (b := 𝓝[>] 0) ?_ ?_
      · exact (Continuous.tendsto' (by fun_prop) 0 z (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
        have hmem : z.im + t ∈ K := hball (by
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos ht.1]; exact ht.2)
        refine ⟨⟨⟨by simpa using hzU.1, by simpa using hmem⟩, by simpa using hzV.1,
          by simpa using hmem⟩, fun e => ht.1.ne' ?_⟩
        simpa using congrArg im e
    · rcases le_total 0 z.re with h | h
      · exact Or.inl ⟨⟨h, hz.1.2⟩, hz.2⟩
      · exact Or.inr ⟨⟨hz.1.1, h⟩, hz.2⟩
  have hFval : ∀ x ∈ Icc (-b₂) b₁, ∀ y ∈ K,
      (0 ≤ x → F ⟨x, y⟩ = F₁ ⟨x, y⟩) ∧ (x ≤ 0 → F ⟨x, y⟩ = F₂ ⟨-x, -y⟩) := fun x hx y hy =>
    ⟨fun h => hFR ⟨⟨h, hx.2⟩, hy⟩, fun h => (hFL _ ⟨⟨hx.1, h⟩, hy⟩).trans (by rw [hneg])⟩
  have hline : D.IsHSeg (fun x => F ⟨x, b⟩) (Icc (-b₂) b₁) := by
    refine (isHSeg_line hnat ⟨0, b⟩ fun x hx => ⟨by simpa using hx, by simpa using hbK⟩).congr
      fun x _ => ?_
    show F _ = F _
    congr 1
    exact Complex.ext (by simp) (by simp)
  have hI0 : (0 : ℝ) ∈ Icc (-b₂) b₁ := ⟨neg_nonpos.2 hF₂.1.1.le, hF₁.1.1.le⟩
  have hF0 : F ⟨0, b⟩ = m 0 := by
    rw [(hFval 0 hI0 b hbK).1 le_rfl, (hF₁.2.2 b hb₁).2, hm0]
    congr 1
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [b]
  obtain ⟨τ, hτ⟩ := hm.exists_reparam hline isPreconnected_Icc hI0 hF0
  refine ⟨b₂, b₁, hF₂.1.1, hF₁.1.1, hpm, hqm, F, K, hKo, hKc, hnat, ⟨0, h0K, fun x hx => ?_⟩, b,
    hbK, fun x => m (((τ : ℤ) : ℝ) * x), ?_, fun x hx => ?_, fun x hx hmk => ?_⟩
  · rcases le_total 0 x with h | h
    · rw [(hFval x hx 0 h0K).1 h, hl₁ x ⟨h, hx.2⟩, hfl x ⟨h, hx.2⟩]
    · have hx' : -x ∈ Icc 0 b₂ := ⟨neg_nonneg.2 h, neg_le.1 hx.1⟩
      rw [(hFval x hx 0 h0K).2 h, neg_zero, hl₂ _ hx', hfl' _ hx', neg_neg]
  · simpa using hm.comp_affine τ 0 (s' := univ) (mapsTo_univ _ _)
  · simpa using hτ hx
  · rcases eq_or_ne x 0 with rfl | hx0
    · simp only [mul_zero, hm0] at hmk
      exact hQ hmk
    have hxI := Ioo_subset_Icc_self hx
    have hFx : F ⟨x, b⟩ ∈ marked D := by
      have := stretch_mem_marked (one_le_pow₀ hc.le) (hΦ.pow Q) (isStretch_pow_symm hΦ' Q) hmk
      rw [Homeomorph.apply_symm_apply] at this
      have e := hτ hxI
      simp only [sub_zero, add_zero] at e
      rw [e]
      exact this
    rcases lt_or_gt_of_ne hx0 with h | h
    · rw [(hFval x hxI b hbK).2 h.le] at hFx
      exact (hF₂.1.2.2.2.2 (-b) hbK.2).2.2 (-x) ⟨neg_pos.2 h, neg_lt.1 hx.1⟩ hFx
    · rw [(hFval x hxI b hbK).1 h.le] at hFx
      exact (hF₁.1.2.2.2.2 b hb₁).2.2 x ⟨h, hx.2⟩ hFx

/-- **The window.** A window of a complete leaf with at most three marked points shadows the
image of every crossing under the window power and beyond. -/
theorem shadows_window (P : D.IsIrreducible) (hr : IsProngBasis D rp)
    (hw : IsProngBasis D.rotate w) (hc : 1 < c) (hΦ : D.IsStretch Φ θ c)
    (hΦ' : D.IsStretch Φ.symm θ.symm c⁻¹) (hl : D.IsHSeg l univ) (hAB : A < B)
    (hcount : {x ∈ Icc A B | l x ∈ marked D}.ncard ≤ 3) (hg : Linked D g g a) {N : ℕ}
    (hN : windowPower (Nat.card κ) (Nat.card κ') ≤ N) :
    Shadows D l A B (stretched (Φ ^ N) (c ^ N) g) (c ^ N * a) := by
  classical
  set T := 2 ^ (Nat.card κ + 4 * Nat.card κ')
  set Q := Nat.card κ + 3 * Nat.card κ'
  obtain ⟨T', hT, hN'⟩ : ∃ T', T ≤ T' ∧ N = 2 * T + (Q + T') :=
    ⟨N - (2 * T + Q), by simp only [windowPower] at hN; omega,
      by simp only [windowPower] at hN; omega⟩
  have hc0 : 0 < c := one_pos.trans hc
  have hck : ∀ k : ℕ, 0 < c ^ k := fun k => pow_pos hc0 k
  set C := c ^ (2 * T)
  have hCne : C ≠ 0 := (hck (2 * T)).ne'
  set l' := stretched (Φ ^ (2 * T)).symm C⁻¹ l
  have hl' : D.IsHSeg l' univ :=
    isHSeg_stretched_univ (inv_pos.2 (hck _)) (isStretch_pow_symm hΦ' _) hl
  have hback : stretched (Φ ^ (2 * T)) C l' = l := stretched_stretched_symm (hck _) l
  have hup : ∀ x, l' x ∈ marked D → l (C * x) ∈ marked D := fun x hx => by
    rw [← hback]
    simp only [stretched, mul_div_cancel_left₀ x hCne]
    exact stretch_mem_marked (one_le_pow₀ hc.le) (hΦ.pow _) (isStretch_pow_symm hΦ' _) hx
  set A' := A / C
  set B' := B / C
  have hAB' : A' < B' := div_lt_div_of_pos_right hAB (hck _)
  have hCA : C * A' = A := mul_div_cancel₀ A (hck (2 * T)).ne'
  have hCB : C * B' = B := mul_div_cancel₀ B (hck (2 * T)).ne'
  have hone : ∀ x ∈ Icc A' B', ∀ y ∈ Icc A' B', l' x ∈ marked D → l' y ∈ marked D → ¬ x < y := by
    intro x hx y hy hxm hym hxy
    obtain ⟨q, hq, hqm, hqno, hqcr⟩ := exists_next_crossing P hr hw hl' hxm
    have hqy : q ≤ y := le_of_not_gt fun h => hqno y ⟨hxy, h⟩ hym
    obtain ⟨u, u', hu, huu, hu', hum, hum'⟩ := exists_four_marks P hr hw hc hΦ hΦ' hqcr
    have hval : ∀ z, stretched (Φ ^ (2 * T)) C (fun t => l' (t + x)) z = l (z + C * x) :=
      fun z => by
      rw [← hback]
      simp only [stretched, add_div, mul_div_cancel_left₀ x hCne]
    rw [hval] at hum hum'
    have hz : ∀ z ∈ Icc (C * x) (C * q), z ∈ Icc A B := fun z hz =>
      ⟨hCA ▸ (mul_le_mul_of_nonneg_left hx.1 (hck _).le).trans hz.1,
        hCB ▸ hz.2.trans (mul_le_mul_of_nonneg_left (hqy.trans hy.2) (hck _).le)⟩
    have hCq : C * x + C * (q - x) = C * q := by ring
    have hsub : (({C * x, u + C * x, u' + C * x, C * q} : Finset ℝ) : Set ℝ) ⊆
        {z ∈ Icc A B | l z ∈ marked D} := by
      intro z hz'
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hz'
      rcases hz' with rfl | rfl | rfl | rfl
      · exact ⟨hz _ ⟨le_rfl, by linarith [mul_pos (hck (2 * T)) (sub_pos.2 hq)]⟩, hup x hxm⟩
      · exact ⟨hz _ ⟨by linarith, by linarith⟩, hum⟩
      · exact ⟨hz _ ⟨by linarith, by linarith⟩, hum'⟩
      · exact ⟨hz _ ⟨by linarith [mul_pos (hck (2 * T)) (sub_pos.2 hq)], le_rfl⟩, hup q hqm⟩
    have h4 : ({C * x, u + C * x, u' + C * x, C * q} : Finset ℝ).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] <;>
        (try refine ⟨?_, ?_⟩) <;> (try refine ⟨?_, ?_⟩) <;> intro h <;> linarith
    have := Set.ncard_le_ncard hsub (finite_marked_inter P hw (hl.mono (subset_univ _)))
    rw [Set.ncard_coe_finset, h4] at this
    omega
  have hfinish : Shadows D l' A' B' (stretched (Φ ^ (Q + T')) (c ^ (Q + T')) g) (c ^ (Q + T') * a) →
      Shadows D l A B (stretched (Φ ^ N) (c ^ N) g) (c ^ N * a) := fun h => by
    have := shadows_stretched (hck _) (hΦ.pow (2 * T)) h
    rwa [hback, stretched_pow_add, ← hN', hCA, hCB, ← mul_assoc, ← pow_add, ← hN'] at this
  refine hfinish ?_
  by_cases hex : ∃ x ∈ Icc A' B', l' x ∈ marked D
  · obtain ⟨x₀, hx₀, hx₀m⟩ := hex
    obtain ⟨p, q, hp, hq, hpm, hqm, F, J, hJ, hJc, hF, ⟨y₁, hy₁, hy₁l⟩, y₂, hy₂, L, hL, hy₂L,
        hLno⟩ :=
      exists_pair P hr hw hc hΦ hΦ' (hl'.comp_add_const x₀ (mapsTo_univ _ _))
        (by simpa using hx₀m)
    set M := stretched (Φ ^ Q).symm (c ^ Q)⁻¹ L
    have hM : D.IsHSeg M univ :=
      isHSeg_stretched_univ (inv_pos.2 (hck _)) (isStretch_pow_symm hΦ' _) hL
    have hMno : ∀ x ∈ Ioo (-p / c ^ Q) (q / c ^ Q), M x ∉ marked D := fun x hx => by
      simp only [M, stretched, div_inv_eq_mul]
      exact hLno _ ⟨(div_lt_iff₀ (hck Q)).1 hx.1, (lt_div_iff₀ (hck Q)).1 hx.2⟩
    obtain ⟨p', b, hp', hb, hcr⟩ := exists_wide_crossing P hr hw hM
      (div_lt_div_of_pos_right (by linarith) (hck Q)) hMno
    have h1 : Shadows D M (-p / c ^ Q) (q / c ^ Q) (stretched (Φ ^ T') (c ^ T') g)
        (c ^ T' * a) :=
      shadows_of_occurs (occurs_of_le P hr hw hc hΦ hΦ' hg hcr hT) hp' hb fun x _ => by
        simp
    have h2 := shadows_stretched (hck Q) (hΦ.pow Q) h1
    rw [stretched_stretched_symm (hck Q), stretched_pow_add, mul_div_cancel₀ _ (hck Q).ne',
      mul_div_cancel₀ _ (hck Q).ne', ← mul_assoc, ← pow_add] at h2
    have h3 := shadows_shift (shadows_trans (by linarith) hJ hJc hF hy₁ hy₂ hy₁l hy₂L h2)
    have hlo : -p + x₀ < A' := lt_of_not_ge fun h =>
      hone _ ⟨h, by linarith [hx₀.2]⟩ x₀ hx₀ hpm hx₀m (by linarith)
    have hhi : B' < q + x₀ := lt_of_not_ge fun h =>
      hone x₀ hx₀ _ ⟨by linarith [hx₀.1], h⟩ hx₀m hqm (by linarith)
    exact shadows_mono h3 hlo.le hhi.le
  · push Not at hex
    obtain ⟨p, b, hp, hb, hcr⟩ := exists_wide_crossing P hr hw hl' hAB'
      fun x hx => hex x (Ioo_subset_Icc_self hx)
    exact shadows_of_occurs (occurs_of_le P hr hw hc hΦ hΦ' hg hcr
      (hT.trans (Nat.le_add_left T' Q))) hp hb
      fun x _ => by simp

end StandardForms.CurveGraph
