import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonCycles
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonShare

/-!
# The points of a ribbon cycle

The point of a ribbon cycle at distance `l` from the core has weight `l` off it and lies at a point
where the share of the lower vertices can be compared. On a piece the scaling field, the share
field and the velocity are independent; where two pieces meet the first two span the common
triangle.

## Main definitions

* `Canon.SmoothTriangulation.RibbonCycle.lower`,
  `Canon.SmoothTriangulation.RibbonCycle.velocity`.

## Main results

* `Canon.SmoothTriangulation.RibbonCycle.isRibbonPoint`;
* `Canon.SmoothTriangulation.RibbonCycle.eq_zero_of_combination`;
* `Canon.SmoothTriangulation.RibbonCycle.exists_triangle`.
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon.SmoothTriangulation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] [Nonempty M] {T T' : SmoothTriangulation n M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)}
  {C : Finset (Fin T.numVertices)} {δ : ℝ}

namespace RibbonCycle

variable (R : RibbonCycle F C δ)

/-- The middle vertices below the side. -/
def lower : Finset (Fin T'.numVertices) := middleVertices F C \ R.side

set_option quotPrecheck false in
omit [Nonempty M] in
theorem lower_subset : R.lower ⊆ (Finset.univ.filter fun v => ¬F v ⊆ C) := fun v hv => by
  have := (Finset.mem_sdiff.1 hv).1
  simp [middleVertices] at this ⊢
  exact this.1

omit [Nonempty M] in
theorem side_subset_off : R.side ⊆ (Finset.univ.filter fun v => ¬F v ⊆ C) := fun v hv => by
  have := R.side_subset hv
  simp [middleVertices] at this ⊢
  exact this.1

omit [Nonempty M] in
theorem disjoint_lower_side : Disjoint R.lower R.side := Finset.sdiff_disjoint

omit [Nonempty M] in
theorem curve_mem_closedSimplex {s : Finset (Fin T'.numVertices)} {t : ℝ}
    (hk : R.coreWeight t ∈ closedSimplex s) (ho : R.outerWeight t ∈ closedSimplex s) {l : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) : R.curve l t ∈ closedSimplex s :=
  ⟨convex_stdSimplex ℝ _ hk.1 ho.1 (sub_nonneg.2 hl.2) hl.1 (sub_add_cancel 1 l),
    fun v hv => by simp [curve, hk.2 v hv, ho.2 v hv]⟩

theorem homeo_symm_loop {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    (T'.homeo.symm (R.loop l t)).1 = R.curve l t := by
  rw [loop, T'.toTriangulation.extend_apply ⟨R.curve l t, R.curve_mem hl t⟩,
    Homeomorph.symm_apply_apply]

omit [Nonempty M] in
theorem sum_off_outerWeight (t : ℝ) : ∑ v ∈ (Finset.univ.filter fun v => ¬F v ⊆ C), R.outerWeight t
    v = 1 := by
  obtain ⟨s, -, -, ho⟩ := R.exists_face t
  rw [← ho.1.2]
  exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv =>
    R.outerWeight_core t v (by simpa using hv)

omit [Nonempty M] in
theorem sum_off_coreWeight (t : ℝ) : ∑ v ∈ (Finset.univ.filter fun v => ¬F v ⊆ C), R.coreWeight t v
    = 0 :=
  Finset.sum_eq_zero fun v hv => R.coreWeight_off t v (by simpa using hv)

omit [Nonempty M] in
theorem sum_off_curve (l t : ℝ) : ∑ v ∈ (Finset.univ.filter fun v => ¬F v ⊆ C), R.curve l t v = l :=
    by
  simp only [curve, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_off_coreWeight, sum_off_outerWeight]
  ring

theorem offWeight_loop {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) (R.loop l t) = l := by
  rw [offWeight, R.homeo_symm_loop hl, R.sum_off_curve]

omit [Nonempty M] in
theorem scaleOff_curve (l t : ℝ) :
    scaleOff (Finset.univ.filter fun v => ¬F v ⊆ C) (R.curve l t) = (l * (1 - l)) •
        (R.outerWeight t - R.coreWeight t) := by
  funext v
  simp only [scaleOff, R.sum_off_curve, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  split_ifs with hv
  · simp [curve, R.coreWeight_off t v (by simpa using hv)]
    ring
  · simp [curve, R.outerWeight_core t v (by simpa using hv)]
    ring

omit [Nonempty M] in
/-- The weights off the core of a cycle are on middle vertices. -/
theorem mem_middle (h : T.IsFlagSubdivision T' F) {t : ℝ} {v : Fin T'.numVertices}
    (hv : R.outerWeight t v ≠ 0) : v ∈ middleVertices F C := by
  obtain ⟨s, hs, hk, ho⟩ := R.exists_face t
  have hnot : ¬F v ⊆ C := fun hc => hv (R.outerWeight_core t v hc)
  obtain ⟨w, hw⟩ : ∃ w, R.coreWeight t w ≠ 0 := by
    by_contra hall
    push Not at hall
    simpa [hall] using hk.1.2
  have hwC : F w ⊆ C := by_contra fun hc => hw (R.coreWeight_off t w hc)
  have hsv : v ∈ s := by_contra fun hc => hv (ho.2 v hc)
  have hsw : w ∈ s := by_contra fun hc => hw (hk.2 w hc)
  simp only [middleVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hnot, ?_⟩
  rcases h.chain s hs v hsv w hsw with e | e
  · exact absurd (e.trans hwC) hnot
  · obtain ⟨x, hx⟩ := h.nonempty w
    exact ⟨x, Finset.mem_inter.2 ⟨e hx, hwC hx⟩⟩

omit [Nonempty M] in
theorem sum_side_outerWeight (h : T.IsFlagSubdivision T' F) (t : ℝ) :
    ∑ v ∈ R.side, R.outerWeight t v = 1 - δ := by
  have hmid : ∑ v ∈ middleVertices F C, R.outerWeight t v = 1 := by
    obtain ⟨s, -, -, ho⟩ := R.exists_face t
    rw [← ho.1.2]
    exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by_contra fun hne =>
      hv (R.mem_middle h hne)
  rw [← Finset.sum_sdiff R.side_subset, R.sum_outerWeight t] at hmid
  linarith

omit [Nonempty M] in
theorem sum_lower_curve (l t : ℝ) : ∑ v ∈ R.lower, R.curve l t v = l * δ := by
  simp only [curve, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, lower, R.sum_outerWeight]
  rw [Finset.sum_eq_zero fun v hv => R.coreWeight_off t v (by simpa using R.lower_subset hv)]
  ring

omit [Nonempty M] in
theorem sum_side_curve (h : T.IsFlagSubdivision T' F) (l t : ℝ) :
    ∑ v ∈ R.side, R.curve l t v = l * (1 - δ) := by
  simp only [curve, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, R.sum_side_outerWeight h]
  rw [Finset.sum_eq_zero fun v hv => R.coreWeight_off t v (by simpa using R.side_subset_off hv)]
  ring

omit [Nonempty M] in
/-- Off the core the points of a cycle compare the share. -/
theorem isRibbonPoint (h : T.IsFlagSubdivision T' F) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 3)) {l : ℝ}
    (hl : l ∈ Ioc (0 : ℝ) 1) (t : ℝ) : IsRibbonPoint F R.lower R.side (R.curve l t) := by
  obtain ⟨s, hs, hk, ho⟩ := R.exists_face t
  have hy := R.curve_mem_closedSimplex hk ho ⟨hl.1.le, hl.2⟩
  refine ⟨hy.1.1, (Finset.card_le_card fun w hw => ?_).trans (R.card_side_inter_le s hs),
    fun v hv w hw hv0 hw0 => ?_, fun v _ => h.nonempty v, ?_, ?_⟩
  · rw [Finset.mem_filter] at hw
    exact Finset.mem_inter.2 ⟨hw.1, by_contra fun hc => hw.2 (hy.2 w hc)⟩
  · obtain ⟨hvm, hvs⟩ := Finset.mem_sdiff.1 hv
    have hnot : ¬F w ⊆ F v := fun e => hvs (R.mem_side_of_subset w hw v hvm e)
    refine ⟨(h.chain s hs v (by_contra fun hc => hv0 (hy.2 v hc)) w
      (by_contra fun hc => hw0 (hy.2 w hc))).resolve_right hnot, hnot⟩
  · rw [R.sum_lower_curve]; exact mul_pos hl.1 hδ.1
  · rw [R.sum_lower_curve, R.sum_side_curve h]
    nlinarith [hl.1, hδ.2]

/-- The velocity of a piece at a given distance. -/
def velocity (l : ℝ) (k : Fin R.numPieces) : Fin T'.numVertices → ℝ :=
  (R.breaks k.succ - R.breaks k.castSucc)⁻¹ •
    (R.curve l (R.breaks k.succ) - R.curve l (R.breaks k.castSucc))

omit [Nonempty M] in
theorem breaks_lt (k : Fin R.numPieces) : R.breaks k.castSucc < R.breaks k.succ :=
  R.strictMono_breaks Fin.castSucc_lt_succ

omit [Nonempty M] in
theorem curve_eq_add_velocity (l : ℝ) (k : Fin R.numPieces) {t : ℝ}
    (ht : t ∈ Icc (R.breaks k.castSucc) (R.breaks k.succ)) :
    R.curve l t = R.curve l (R.breaks k.castSucc) +
      (t - R.breaks k.castSucc) • R.velocity l k := by
  have hlt := sub_pos.2 (R.breaks_lt k)
  set θ := (t - R.breaks k.castSucc) / (R.breaks k.succ - R.breaks k.castSucc)
  have hθ : θ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 ht.1) hlt.le, (div_le_one hlt).2 (by linarith [ht.2])⟩
  obtain ⟨e₁, e₂⟩ := R.affine_piece k θ hθ
  have et : (1 - θ) * R.breaks k.castSucc + θ * R.breaks k.succ = t := by
    simp only [θ]
    field_simp
    ring
  rw [et] at e₁ e₂
  simp only [velocity, smul_smul, ← div_eq_mul_inv]
  rw [show (t - R.breaks k.castSucc) / (R.breaks k.succ - R.breaks k.castSucc) = θ from rfl]
  simp only [curve, e₁, e₂]
  module

omit [Nonempty M] in
theorem curve_mem_piece (k : Fin R.numPieces) {t : ℝ}
    (ht : t ∈ Icc (R.breaks k.castSucc) (R.breaks k.succ)) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    R.curve l t ∈ closedSimplex (R.piece k) :=
  R.curve_mem_closedSimplex (R.mapsTo_piece k t ht).1 (R.mapsTo_piece k t ht).2 hl

omit [Nonempty M] in
theorem velocity_parallel {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (k : Fin R.numPieces) :
    ∑ v, R.velocity l k v = 0 ∧ ∀ v ∉ R.piece k, R.velocity l k v = 0 := by
  have h₀ := R.curve_mem_piece k (left_mem_Icc.2 (R.breaks_lt k).le) hl
  have h₁ := R.curve_mem_piece k (right_mem_Icc.2 (R.breaks_lt k).le) hl
  exact ⟨by simp [velocity, ← Finset.mul_sum, Finset.sum_sub_distrib, h₀.1.2, h₁.1.2],
    fun v hv => by simp [velocity, h₀.2 v hv, h₁.2 v hv]⟩

omit [Nonempty M] in
theorem velocity_ne_zero {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) (k : Fin R.numPieces) :
    R.velocity l k ≠ 0 := by
  intro h0
  have e : R.curve l (R.breaks k.succ) = R.curve l (R.breaks k.castSucc) := sub_eq_zero.1
    ((smul_eq_zero.1 h0).resolve_left (inv_ne_zero (sub_pos.2 (R.breaks_lt k)).ne'))
  refine R.ne_piece k (Prod.ext (funext fun v => ?_) (funext fun v => ?_))
  all_goals
    have := congrFun e v
    by_cases hv : F v ⊆ C
    · simp [curve, R.outerWeight_core _ v hv] at this ⊢
      try linarith [this.resolve_right (sub_ne_zero.2 hl.2.ne')]
    · simp [curve, R.coreWeight_off _ v hv] at this ⊢
      try linarith [this.resolve_right hl.1.ne']

omit [Nonempty M] in
/-- On a piece the scaling field, the share field and the velocity are independent. -/
theorem eq_zero_of_combination (h : T.IsFlagSubdivision T' F) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 3))
    {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) (k : Fin R.numPieces) (t : ℝ) {a b c : ℝ}
    (he : a • scaleOff (Finset.univ.filter fun v => ¬F v ⊆ C) (R.curve l t) + b • shareField R.lower
        R.side (R.curve l t) +
      c • R.velocity l k = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  classical
  have hv : ∀ S : Finset (Fin T'.numVertices), (∀ u, ∑ v ∈ S, R.curve l u v = ∑ v ∈ S,
      R.curve l 0 v) → ∑ v ∈ S, R.velocity l k v = 0 := fun S hS => by
    simp [velocity, ← Finset.mul_sum, Finset.sum_sub_distrib, hS (R.breaks k.succ),
      hS (R.breaks k.castSucc)]
  have hlow := R.sum_lower_curve l t
  have hside := R.sum_side_curve h l t
  have hPs : ∑ v ∈ R.lower, shareField R.lower R.side (R.curve l t) v = l * δ * (l * (1 - δ)) := by
    rw [Finset.sum_congr rfl fun v hv' => show shareField R.lower R.side (R.curve l t) v =
      R.curve l t v * ∑ w ∈ R.side, R.curve l t w from if_pos hv', ← Finset.sum_mul, hlow, hside]
  have hGs : ∑ v ∈ R.side, shareField R.lower R.side (R.curve l t) v =
      -(l * (1 - δ) * (l * δ)) := by
    rw [Finset.sum_congr rfl fun v hv' => show shareField R.lower R.side (R.curve l t) v =
      -(R.curve l t v * ∑ w ∈ R.lower, R.curve l t w) from
        (if_neg (Finset.disjoint_right.1 R.disjoint_lower_side hv')).trans (if_pos hv'),
      Finset.sum_neg_distrib, ← Finset.sum_mul, hlow, hside]
  have hDs : ∑ v ∈ (Finset.univ.filter fun v => ¬F v ⊆ C), shareField R.lower R.side (R.curve l t) v
      = 0 := by
    rw [← Finset.sum_subset (Finset.union_subset R.lower_subset R.side_subset_off) fun v _ hv' =>
      by simp only [Finset.mem_union, not_or] at hv'; simp [shareField, hv'.1, hv'.2],
      Finset.sum_union R.disjoint_lower_side, hPs, hGs]
    ring
  have hsum := fun S : Finset (Fin T'.numVertices) => congrArg (fun W => ∑ v ∈ S, W v) he
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const_zero] at hsum
  have hD := hsum (Finset.univ.filter fun v => ¬F v ⊆ C)
  rw [sum_scaleOff, R.sum_off_curve, hDs, hv (Finset.univ.filter fun v => ¬F v ⊆ C) fun u => by simp
      [R.sum_off_curve]] at hD
  have ha : a = 0 := by
    have : a * (l * (1 - l)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (mul_pos hl.1 (sub_pos.2 hl.2)).ne'
  have hP := hsum R.lower
  rw [ha, hPs, hv R.lower fun u => by simp [R.sum_lower_curve]] at hP
  have hb : b = 0 := by
    have : b * (l * δ * (l * (1 - δ))) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right
      (mul_pos (mul_pos hl.1 hδ.1) (mul_pos hl.1 (by linarith [hδ.2]))).ne'
  rw [ha, hb, zero_smul, zero_smul, zero_add, zero_add] at he
  exact ⟨ha, hb, (smul_eq_zero.1 he).resolve_right (R.velocity_ne_zero hl k)⟩

omit [Nonempty M] in
/-- Where two pieces meet the point is inside their common triangle, whose parallel vectors are
combinations of the scaling field and the share field. -/
theorem exists_triangle (h : T.IsFlagSubdivision T' F) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 3))
    {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) {k k' : Fin R.numPieces} (hk : k ≠ k') {t : ℝ}
    (hkt : R.coreWeight t ∈ closedSimplex (R.piece k) ∧
      R.outerWeight t ∈ closedSimplex (R.piece k))
    (hkt' : R.coreWeight t ∈ closedSimplex (R.piece k') ∧
      R.outerWeight t ∈ closedSimplex (R.piece k')) :
    ∃ τ ∈ T'.complex.faces, τ.card = 3 ∧ R.curve l t ∈ openSimplex τ ∧ ∃ a b, a ∉ τ ∧ b ∉ τ ∧
      a ≠ b ∧ R.piece k = insert a τ ∧ R.piece k' = insert b τ ∧
      ∀ w : Fin T'.numVertices → ℝ, ∑ v, w v = 0 → (∀ v ∉ τ, w v = 0) →
        ∃ x y : ℝ, w = x • scaleOff (Finset.univ.filter fun v => ¬F v ⊆ C) (R.curve l t) +
          y • shareField R.lower R.side (R.curve l t) := by
  classical
  set τ := R.piece k ∩ R.piece k'
  have hmem : ∀ {f : Fin T'.numVertices → ℝ}, f ∈ closedSimplex (R.piece k) →
      f ∈ closedSimplex (R.piece k') → ∀ v, f v ≠ 0 → v ∈ τ := fun hf hf' v hv =>
    Finset.mem_inter.2 ⟨by_contra fun hc => hv (hf.2 v hc), by_contra fun hc => hv (hf'.2 v hc)⟩
  obtain ⟨c, hc⟩ : ∃ c, R.coreWeight t c ≠ 0 := by
    by_contra hall
    push Not at hall
    simpa [hall] using hkt.1.1.2
  obtain ⟨p, hp, hp0⟩ : ∃ p ∈ R.lower, R.outerWeight t p ≠ 0 := by
    by_contra hall
    push Not at hall
    have e : ∑ v ∈ R.lower, R.outerWeight t v = δ := R.sum_outerWeight t
    rw [Finset.sum_eq_zero hall] at e
    exact hδ.1.ne e
  obtain ⟨g, hg, hg0⟩ : ∃ g ∈ R.side, R.outerWeight t g ≠ 0 := by
    by_contra hall
    push Not at hall
    have := R.sum_side_outerWeight h t
    rw [Finset.sum_eq_zero hall] at this
    linarith [hδ.2]
  have hcC : F c ⊆ C := by_contra fun e => hc (R.coreWeight_off t c e)
  have hpC : ¬F p ⊆ C := by simpa using R.lower_subset hp
  have hgC : ¬F g ⊆ C := by simpa using R.side_subset_off hg
  have hcp : c ≠ p := fun e => hpC (e ▸ hcC)
  have hcg : c ≠ g := fun e => hgC (e ▸ hcC)
  have hpg : p ≠ g := Finset.disjoint_left.1 R.disjoint_lower_side hp |> fun h e => h (e ▸ hg)
  have hsub : ({c, p, g} : Finset _) ⊆ τ := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hmem hkt.1 hkt'.1 c hc, hmem hkt.2 hkt'.2 p hp0, hmem hkt.2 hkt'.2 g hg0⟩
  have hcard : ({c, p, g} : Finset (Fin T'.numVertices)).card = 3 := by
    simp [hcp, hcg, hpg]
  have hle : τ.card ≤ 3 := by
    by_contra hgt
    have h₁ : τ = R.piece k :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [(R.piece_mem k).2]; omega)
    have h₂ : τ = R.piece k' :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [(R.piece_mem k').2]; omega)
    exact hk (R.injective_piece (h₁.symm.trans h₂))
  have hτ : τ = {c, p, g} := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hτ3 : τ.card = 3 := by rw [hτ, hcard]
  have hτf : τ ∈ T'.complex.faces := (T'.complex.isRelLowerSet_faces (R.piece_mem k).1).2
    Finset.inter_subset_left (Finset.card_pos.1 (by omega))
  -- the only point of the triangle with these shares
  have hyc : R.curve l t c = 1 - l := by
    have e : R.coreWeight t c = 1 := by
      rw [← hkt.1.1.2]
      refine (Finset.sum_eq_single c (fun v _ hv => by_contra fun hne => ?_) (by simp)).symm
      have hvC : F v ⊆ C := by_contra fun e => hne (R.coreWeight_off t v e)
      have := hmem hkt.1 hkt'.1 v hne
      simp only [hτ, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      exacts [hv rfl, hpC hvC, hgC hvC]
    simp [curve, e, R.outerWeight_core t c hcC]
  have hout : ∀ v, R.outerWeight t v ≠ 0 → v = p ∨ v = g := fun v hv => by
    have := hmem hkt.2 hkt'.2 v hv
    simp only [hτ, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    exacts [absurd (R.outerWeight_core t v hcC) hv, .inl rfl, .inr rfl]
  have hyp : R.curve l t p = l * δ := by
    rw [← R.sum_lower_curve l t]
    refine (Finset.sum_eq_single p (fun v hv hne => ?_) fun e => absurd hp e).symm
    have h0 : R.outerWeight t v = 0 := by_contra fun e => (hout v e).elim hne fun e' =>
      Finset.disjoint_left.1 R.disjoint_lower_side hv (e' ▸ hg)
    simp [curve, h0, R.coreWeight_off t v (by simpa using R.lower_subset hv)]
  have hyg : R.curve l t g = l * (1 - δ) := by
    rw [← R.sum_side_curve h l t]
    refine (Finset.sum_eq_single g (fun v hv hne => ?_) fun e => absurd hg e).symm
    have h0 : R.outerWeight t v = 0 := by_contra fun e => (hout v e).elim (fun e' =>
      Finset.disjoint_left.1 R.disjoint_lower_side (e' ▸ hp : v ∈ R.lower) hv) hne
    simp [curve, h0, R.coreWeight_off t v (by simpa using R.side_subset_off hv)]
  have hyτ : R.curve l t ∈ closedSimplex τ := by
    refine R.curve_mem_closedSimplex ⟨hkt.1.1, fun v hv => by_contra fun e => hv
      (hmem hkt.1 hkt'.1 v e)⟩ ⟨hkt.2.1, fun v hv => by_contra fun e => hv
        (hmem hkt.2 hkt'.2 v e)⟩ ⟨hl.1.le, hl.2.le⟩
  refine ⟨τ, hτf, hτ3, ⟨hyτ, fun v hv => ?_⟩, ?_⟩
  · simp only [hτ, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · rw [hyc]; linarith [hl.2]
    · rw [hyp]; exact mul_pos hl.1 hδ.1
    · rw [hyg]; exact mul_pos hl.1 (by linarith [hδ.2])
  have hex : ∀ j, τ ⊆ R.piece j → ∃ a, a ∉ τ ∧ R.piece j = insert a τ := fun j hj => by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show (R.piece j \ τ).card = 1 by
      rw [Finset.card_sdiff_of_subset hj, (R.piece_mem j).2, hτ3])
    exact ⟨a, (Finset.mem_sdiff.1 (ha ▸ Finset.mem_singleton_self a)).2, by
      rw [← Finset.union_sdiff_of_subset hj, ha, Finset.union_comm, ← Finset.insert_eq]⟩
  obtain ⟨a, ha, hka⟩ := hex k Finset.inter_subset_left
  obtain ⟨b, hb, hkb⟩ := hex k' Finset.inter_subset_right
  refine ⟨a, b, ha, hb, fun e => hk (R.injective_piece (by rw [hka, hkb, e])), hka, hkb,
    fun w hw hws => ?_⟩
  have hw3 : w c + w p + w g = 0 := by
    rw [← hw, ← Finset.sum_subset (Finset.subset_univ τ) fun v _ hv => hws v hv, hτ,
      Finset.sum_insert (by simp [hcp, hcg]), Finset.sum_pair hpg, add_assoc]
  have hpg' : 0 < l * δ * (l * (1 - δ)) :=
    mul_pos (mul_pos hl.1 hδ.1) (mul_pos hl.1 (by linarith [hδ.2]))
  refine ⟨-(w c) / (l * (1 - l)), (w p + w c * δ) / (l * δ * (l * (1 - δ))),
    funext fun v => ?_⟩
  by_cases hv : v ∈ τ
  · simp only [hτ, Finset.mem_insert, Finset.mem_singleton] at hv
    have hlne : l * (1 - l) ≠ 0 := (mul_pos hl.1 (sub_pos.2 hl.2)).ne'
    rcases hv with rfl | rfl | rfl
    · have h1 : v ∉ R.lower := fun e => (by simpa using R.lower_subset e : ¬F v ⊆ C) hcC
      have h2 : v ∉ R.side := fun e => (by simpa using R.side_subset_off e : ¬F v ⊆ C) hcC
      simp [scaleOff, shareField, hcC, h1, h2, hyc, R.sum_off_curve]
      field_simp [hl.1.ne', (sub_pos.2 hl.2).ne']
    · simp [scaleOff, shareField, hpC, hp, hyp, R.sum_side_curve h, R.sum_off_curve]
      field_simp [hl.1.ne', (sub_pos.2 hl.2).ne', hδ.1.ne', (by linarith [hδ.2] : (1 - δ) ≠ 0)]
      ring
    · simp [scaleOff, shareField, hgC, hg,
        Finset.disjoint_right.1 R.disjoint_lower_side hg, hyg, R.sum_lower_curve, R.sum_off_curve]
      field_simp [hl.1.ne', (sub_pos.2 hl.2).ne', hδ.1.ne', (by linarith [hδ.2] : (1 - δ) ≠ 0)]
      linear_combination hw3
  · rw [hws v hv]
    simp [scaleOff, shareField, hyτ.2 v hv]

end RibbonCycle

end Canon.SmoothTriangulation

end
