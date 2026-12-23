import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.CutComponents

/-!
# A disc on the sheet lifted to the cut

A disc in the piece that meets the sheet in its rim only, from the negative side, becomes for a
small width a disc off the cut: the middle kept, the band lines followed from there to the copy of
the sheet, and the copy to the lift of the rim.

## Main results

* `Canon.Sutured.CutCollar.exists_annulus`
* `Canon.Sutured.CutCollar.Bounds.IsFine.exists_lifted_disc`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {C : CutCollar P φ}

/-- Near its rim a disc with rim in the open sheet lies in the band, and inside on one side. -/
theorem exists_annulus [T2Space N] (hφ : P.IsSheet φ) {f : ℂ → N}
    (hf : ContinuousOn f (closedBall 0 1)) (hm : MapsTo f (closedBall 0 1) {x | 0 < P.height x})
    (hball : MapsTo f (ball 0 1) (P.sheet φ)ᶜ) (hb : MapsTo f (sphere 0 1) (P.sheet φ)) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ 1 → f z ∈ range C.sheetBand ∧
        (‖z‖ < 1 → 0 < e * (φ (f z)).im) := by
  obtain ⟨r, hr0, hr1, hband⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ 1 → f z ∈ range C.sheetBand := by
    set K := closedBall (0 : ℂ) 1 ∩ f ⁻¹' (range C.sheetBand)ᶜ
    have hK : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed isClosed_closedBall
        C.isOpenEmbedding_sheetBand.isOpen_range.isClosed_compl) inter_subset_left
    have hK1 : ∀ z ∈ K, ‖z‖ < 1 := fun z hz => (mem_closedBall_zero_iff.1 hz.1).lt_of_ne fun h => by
      have hz' : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 h
      refine hz.2 (C.mem_range_sheetBand _ (hm (sphere_subset_closedBall hz')) ?_ ?_) <;>
        rw [(hb hz').2]
      · simpa using C.width_pos
      · simp
    rcases K.eq_empty_or_nonempty with h0 | hne
    · exact ⟨1 / 2, by norm_num, by norm_num, fun z _ h => not_not.1 fun hn =>
        h0.subset ⟨mem_closedBall_zero_iff.2 h, hn⟩⟩
    obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    refine ⟨(1 + ‖w‖) / 2, by linarith [norm_nonneg w], by linarith [hK1 w hw],
      fun z h1 h2 => not_not.1 fun hn => ?_⟩
    linarith [show ‖z‖ ≤ ‖w‖ from hmax ⟨mem_closedBall_zero_iff.2 h2, hn⟩, hK1 w hw]
  set A : Set ℂ := {z | r ≤ ‖z‖ ∧ ‖z‖ < 1}
  have hA : IsPreconnected A := by
    have : A = (fun p : ℝ × ℂ => p.1 • p.2) '' (Ico r 1 ×ˢ sphere 0 1) := by
      ext z
      constructor
      · intro hz
        have hz0 : ‖z‖ ≠ 0 := (hr0.trans_le hz.1).ne'
        refine ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨⟨hz.1, hz.2⟩, ?_⟩, smul_inv_smul₀ hz0 z⟩
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz0]
      · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
        show r ≤ ‖t • u‖ ∧ ‖t • u‖ < 1
        rw [norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one,
          Real.norm_of_nonneg (hr0.le.trans ht.1)]
        exact ht
    rw [this]
    exact (isPreconnected_Ico.prod (isConnected_sphere
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0 zero_le_one).isPreconnected).image _
      continuous_smul.continuousOn
  have hne : ∀ z ∈ A, (φ (f z)).im ≠ 0 := by
    intro z hz h0
    obtain ⟨⟨l, s⟩, hls⟩ := hband z hz.1 hz.2.le
    have h := C.im_sheetBand l s
    rw [hls, h0, eq_comm, mul_eq_zero, or_iff_right C.width_pos.ne'] at h
    refine hball (mem_ball_zero_iff.2 hz.2) ?_
    rw [← hls, show s = ⟨0, by norm_num⟩ from Subtype.ext h, C.sheetBand_zero]
    exact l.2.1
  have hcont : ContinuousOn (fun z => (φ (f z)).im) A :=
    (Complex.continuous_im.comp hφ.contMDiff.continuous).comp_continuousOn
      (hf.mono fun z hz => mem_closedBall_zero_iff.2 hz.2.le)
  by_cases hpos : ∃ z ∈ A, 0 < (φ (f z)).im
  · obtain ⟨z₀, hz₀, h0⟩ := hpos
    refine ⟨r, ⟨hr0, hr1⟩, 1, .inl rfl, fun z h1 h2 => ⟨hband z h1 h2, fun h3 => ?_⟩⟩
    rw [one_mul]
    by_contra hle
    obtain ⟨v, hv, hv0⟩ := hA.intermediate_value (show z ∈ A from ⟨h1, h3⟩) hz₀ hcont
      (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hle, h0.le⟩)
    exact hne v hv hv0
  · push Not at hpos
    refine ⟨r, ⟨hr0, hr1⟩, -1, .inr rfl, fun z h1 h2 => ⟨hband z h1 h2, fun h3 => ?_⟩⟩
    linarith [(hpos z ⟨h1, h3⟩).lt_of_ne (hne z ⟨h1, h3⟩)]

variable {B : C.Bounds} {c ε : ℝ}

/-- The disc squeezed radially: the middle third out to the radius `r`, then a stretch of time
from `0` to `1` there, then out to the rim. -/
private theorem exists_squeeze {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ (q : ℂ → ℂ) (T : ℂ → ℝ), ContinuousOn q {w | 1 / 3 ≤ ‖w‖ ∧ ‖w‖ ≤ 1} ∧ Continuous T ∧
      (∀ w, T w ∈ Icc (0 : ℝ) 1) ∧
      (∀ w, 1 / 3 ≤ ‖w‖ → ‖w‖ ≤ 1 → (r ≤ ‖q w‖ ∧ ‖q w‖ ≤ 1) ∧ (‖w‖ ≤ 2 / 3 → ‖q w‖ = r) ∧
        (‖w‖ = 1 → q w = w) ∧ (‖w‖ = 1 / 3 → q w = (3 * r) • w)) ∧
      ∀ w, (‖w‖ = 1 / 3 → T w = 0) ∧ (2 / 3 ≤ ‖w‖ → T w = 1) := by
  refine ⟨fun w => (max r (r + (3 * ‖w‖ - 2) * (1 - r)) * ‖w‖⁻¹) • w,
    fun w => max 0 (min 1 (3 * ‖w‖ - 1)), ?_, by fun_prop,
    fun w => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, fun w h1 h2 => ?_,
    fun w => ⟨fun h => by simp [h], fun h => ?_⟩⟩
  · have h : Continuous fun w : ℂ => max r (r + (3 * ‖w‖ - 2) * (1 - r)) := by fun_prop
    exact (h.continuousOn.mul (continuous_norm.continuousOn.inv₀
      fun w hw => by linarith [hw.1])).smul continuousOn_id
  · have hw0 : ‖w‖ ≠ 0 := by linarith
    have hn : ‖(max r (r + (3 * ‖w‖ - 2) * (1 - r)) * ‖w‖⁻¹) • w‖ =
        max r (r + (3 * ‖w‖ - 2) * (1 - r)) := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (le_max_of_le_left hr.1.le)
        (inv_nonneg.2 (norm_nonneg w))), mul_assoc, inv_mul_cancel₀ hw0, mul_one]
    have hmr : ‖w‖ ≤ 2 / 3 → max r (r + (3 * ‖w‖ - 2) * (1 - r)) = r := fun h =>
      max_eq_left (by nlinarith [hr.2])
    refine ⟨⟨hn.symm ▸ le_max_left _ _, ?_⟩, fun h => hn.trans (hmr h), fun h => ?_, fun h => ?_⟩
    · rw [hn]
      exact max_le hr.2.le (by nlinarith [hr.2])
    · show (max r (r + (3 * ‖w‖ - 2) * (1 - r)) * ‖w‖⁻¹) • w = w
      rw [h, show r + (3 * 1 - 2) * (1 - r) = 1 by ring, max_eq_right hr.2.le, inv_one, mul_one,
        one_smul]
    · show (max r (r + (3 * ‖w‖ - 2) * (1 - r)) * ‖w‖⁻¹) • w = _
      rw [hmr (by linarith), h]
      norm_num [mul_comm]
  · show max 0 (min 1 (3 * ‖w‖ - 1)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- From a point of the band off the cut to the point of the cut on its line one stays off the
cut. -/
private theorem Bounds.IsFine.cutHeight_line_nonneg [T2Space N] (hB : B.IsFine c ε)
    (hφ : P.IsSheet φ) {l : {l // l ∈ P.sheet φ ∧ 0 < P.height l}} (hl : c / 2 ≤ P.height l.1)
    {s σ : Ioo (-1 : ℝ) 1} (hs : s.1 < 0) (h0 : 0 < P.cutHeight φ ε (C.sheetBand (l, s)))
    (hσ : σ.1 < 0) (hσ0 : P.cutHeight φ ε (C.sheetBand (l, σ)) = 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : (1 - t) * s.1 + t * σ.1 ∈ Ioo (-1 : ℝ) 1) :
    0 ≤ P.cutHeight φ ε (C.sheetBand (l, ⟨_, h⟩)) := by
  by_contra hneg
  have hq : ∀ u ∈ Icc (0 : ℝ) t, (1 - u) * s.1 + u * σ.1 ∈ Ioo (-1 : ℝ) 0 := fun u hu =>
    (convex_Ioo (-1 : ℝ) 0) ⟨s.2.1, hs⟩ ⟨σ.2.1, hσ⟩ (sub_nonneg.2 (hu.2.trans ht.2)) hu.1
      (sub_add_cancel 1 u)
  let q : Icc (0 : ℝ) t → Ioo (-1 : ℝ) 1 := fun u =>
    ⟨(1 - u.1) * s.1 + u.1 * σ.1, (hq u.1 u.2).1, (hq u.1 u.2).2.trans one_pos⟩
  let G : Icc (0 : ℝ) t → ℝ := fun u => P.cutHeight φ ε (C.sheetBand (l, q u))
  have hGc : Continuous G := (P.continuous_cutHeight hφ.contMDiff.continuous ε).comp
    (C.isOpenEmbedding_sheetBand.continuous.comp
      (continuous_const.prodMk (Continuous.subtype_mk (by fun_prop) _)))
  have : PreconnectedSpace (Icc (0 : ℝ) t) := Subtype.preconnectedSpace isPreconnected_Icc
  have hG0 : 0 < G ⟨0, le_rfl, ht.1⟩ := by
    have hq0 : q ⟨0, le_rfl, ht.1⟩ = s := Subtype.ext (by
      show (1 - 0) * s.1 + 0 * σ.1 = s.1
      ring)
    show 0 < P.cutHeight φ ε (C.sheetBand (l, q ⟨0, le_rfl, ht.1⟩))
    rw [hq0]
    exact h0
  have hGt : G ⟨t, ht.1, le_rfl⟩ ≤ 0 := by
    have hqt : q ⟨t, ht.1, le_rfl⟩ = ⟨_, h⟩ := Subtype.ext rfl
    show P.cutHeight φ ε (C.sheetBand (l, q ⟨t, ht.1, le_rfl⟩)) ≤ 0
    rw [hqt]
    exact (not_le.1 hneg).le
  have hIcc : (0 : ℝ) ∈ Icc (G ⟨t, ht.1, le_rfl⟩) (G ⟨0, le_rfl, ht.1⟩) := ⟨hGt, hG0.le⟩
  obtain ⟨v, hv⟩ := intermediate_value_univ _ _ hGc hIcc
  have hvt : v.1 ≠ t := fun e => hneg (by
    have h' : G ⟨t, ht.1, le_rfl⟩ = 0 :=
      (congrArg G (Subtype.ext e.symm)).trans hv
    exact h'.ge)
  have heq : q v = σ := hB.sheetBand_unique hφ false hl
    ⟨by simpa using (hq v.1 v.2).2, hv⟩ ⟨by simpa using hσ, hσ0⟩
  have hlin : (1 - v.1) * (s.1 - σ.1) = 0 := by
    have := congrArg Subtype.val heq
    simp only [q] at this
    linarith
  have hsσ : s.1 = σ.1 := by
    rcases mul_eq_zero.1 hlin with h1 | h1
    · exact absurd (lt_of_le_of_ne v.2.2 hvt) (by linarith [ht.2])
    · linarith
  refine hneg ?_
  rw [show (⟨(1 - t) * s.1 + t * σ.1, h⟩ : Ioo (-1 : ℝ) 1) = σ from
    Subtype.ext (by show (1 - t) * s.1 + t * σ.1 = σ.1; rw [hsσ]; ring), hσ0]

/-- Continuous band coordinates lift continuously to the positive copy. -/
private theorem Bounds.IsFine.exists_lift [T2Space N] (hB : B.IsFine c ε) (hφ : P.IsSheet φ)
    {A : Type*} [TopologicalSpace A] {p : A → {l // l ∈ P.sheet φ ∧ 0 < P.height l}}
    (hp : Continuous p) (hH : ∀ a, c < P.height (p a).1) :
    ∃ σ : A → Ioo (-1 : ℝ) 1, Continuous σ ∧ ∀ a, (σ a).1 < 0 ∧
      C.sheetBand (p a, σ a) ∈ P.cutAbove φ c ε ∧ 0 < P.cutSign φ (C.sheetBand (p a, σ a)) ∧
      c < P.height (C.sheetBand (p a, σ a)) := by
  obtain ⟨E, hE, hEt⟩ := hB.exists_copy_sign hφ (a := 1) one_ne_zero
  have hmem : ∀ a, (p a).1 ∈ P.sheetAbove φ c := fun a => ⟨(p a).2.1, (hH a).le⟩
  have hgc : Continuous fun a => (E.symm ⟨_, hmem a⟩).1 := continuous_subtype_val.comp
    (E.symm.continuous.comp ((continuous_subtype_val.comp hp).subtype_mk hmem))
  have hex : ∀ a, ∃ s : Ioo (-1 : ℝ) 1, C.sheetBand (p a, s) = (E.symm ⟨_, hmem a⟩).1 := fun a => by
    have h := hE (E.symm ⟨_, hmem a⟩)
    rw [E.apply_symm_apply] at h
    obtain ⟨l, s, hls, hz⟩ := h
    obtain rfl : l = p a := Subtype.ext hls
    exact ⟨s, hz⟩
  choose σ hσ using hex
  have hσc : Continuous fun a => (p a, σ a) :=
    C.isOpenEmbedding_sheetBand.isEmbedding.continuous_iff.2 (hgc.congr fun a => (hσ a).symm)
  refine ⟨σ, hσc.snd, fun a => ?_⟩
  have hA := (E.symm ⟨_, hmem a⟩).2
  rw [← hσ a] at hA
  have him : (φ (C.sheetBand (p a, σ a))).im < 0 := neg_of_mul_neg_right
    (hB.cutSign_mul_im_neg hφ hA.1.1 (by linarith [hA.1.2, hB.height_pos]))
    (by simpa using hA.2.le)
  rw [C.im_sheetBand] at him
  refine ⟨neg_of_mul_neg_right him C.width_pos.le, hA.1, by simpa using hA.2,
    lt_of_le_of_ne hA.1.2 fun he => (hH a).ne' ?_⟩
  have h' := (hEt (E.symm ⟨_, hmem a⟩)).2 (by rw [← hσ a]; exact he.symm)
  rwa [E.apply_symm_apply] at h'

/-- A disc with rim in the sheet, near it in the band on the negative side and further in off the
cut, gives a disc off the cut with rim the lift of the rim. -/
theorem Bounds.IsFine.exists_lifted_disc [T2Space N] (hB : B.IsFine c ε) (hφ : P.IsSheet φ)
    {f : ℂ → N} (hf : IsDiscMap f) (hH : ∀ z ∈ closedBall (0 : ℂ) 1, c < P.height (f z))
    (hb : MapsTo f (sphere 0 1) (P.sheet φ)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hband : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ 1 → f z ∈ range C.sheetBand ∧
      (‖z‖ < 1 → (φ (f z)).im < 0))
    (hε : ∀ z ∈ closedBall (0 : ℂ) r, ε < Piece.cutGauge φ (f z) * P.height (f z)) :
    ∃ F : ℂ → N, ContinuousOn F (closedBall 0 1) ∧ InjOn F (sphere 0 1) ∧
      MapsTo F (closedBall 0 1) {x | 0 ≤ P.cutHeight φ ε x} ∧
      ∀ z ∈ sphere (0 : ℂ) 1, F z ∈ P.cutAbove φ c ε ∧ 0 < P.cutSign φ (F z) ∧
        C.IsOver (f z) (F z) ∧ c < P.height (F z) := by
  have hc := hB.height_pos
  have hw := C.width_pos
  have h2c : 2 * c ≤ C.depth := hB.height_lt_depth
  set A : Set ℂ := {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hAB : A ⊆ closedBall 0 1 := fun z hz => mem_closedBall_zero_iff.2 hz.2
  choose p hp using fun z : A => (hband z.1 z.2.1 z.2.2).1
  have hpc : Continuous p := C.isOpenEmbedding_sheetBand.isEmbedding.continuous_iff.2
    ((continuousOn_iff_continuous_domRestrict.1 (hf.continuousOn.mono hAB)).congr fun z =>
      (hp z).symm)
  have hl : ∀ z, (p z).1.1 ∈ P.sheetAbove φ c ∧ c < P.height (p z).1.1 := fun z => by
    have h : c < P.height (p z).1.1 :=
      ((IsThin.le_height_sheetBand_iff h2c (p z).1 (p z).2).2
        (by linarith [hB.four_mul_height_le])).1 (by
          rw [show ((p z).1, (p z).2) = p z from rfl, hp]; exact hH _ (hAB z.2))
    exact ⟨⟨(p z).1.2.1, h.le⟩, h⟩
  obtain ⟨σ, hσc, hσ⟩ := hB.exists_lift hφ hpc.fst fun z => (hl z).2
  let g : A → N := fun z => C.sheetBand ((p z).1, σ z)
  have hgA : ∀ z, g z ∈ P.cutAbove φ c ε ∧ 0 < P.cutSign φ (g z) := fun z =>
    ⟨(hσ z).2.1, (hσ z).2.2.1⟩
  have hg : ∀ z, C.IsOver (p z).1.1 (g z) ∧ c < P.height (g z) := fun z =>
    ⟨⟨_, _, rfl, rfl⟩, (hσ z).2.2.2⟩
  have hσg : ∀ z, C.sheetBand ((p z).1, σ z) = g z := fun _ => rfl
  let line : A → ℝ → ℝ := fun z t => (1 - t) * (p z).2.1 + t * (σ z).1
  have hline : ∀ z : A, ‖z.1‖ = r → ∀ t ∈ Icc (0 : ℝ) 1, ∀ h : line z t ∈ Ioo (-1 : ℝ) 1,
      0 ≤ P.cutHeight φ ε (C.sheetBand ((p z).1, ⟨line z t, h⟩)) := by
    intro z hz t ht h
    refine hB.cutHeight_line_nonneg hφ (by linarith [(hl z).2]) ?_ ?_ (hσ z).1 (hσ z).2.1.1 ht h
    · have h' := (hband z.1 z.2.1 z.2.2).2 (hz.trans_lt hr.2)
      rw [← hp z, show p z = ((p z).1, (p z).2) from rfl, C.im_sheetBand] at h'
      exact neg_of_mul_neg_right h' hw.le
    · rw [show ((p z).1, (p z).2) = p z from rfl, hp]
      exact sub_pos.2 (hε _ (mem_closedBall_zero_iff.2 hz.le))
  -- the three parts
  obtain ⟨q', T, hq'c, hTc, hT, hqA, hfar⟩ := exists_squeeze hr
  let Ann : Set ℂ := {w | 1 / 3 ≤ ‖w‖ ∧ ‖w‖ ≤ 1}
  let qA : Ann → A := fun w => ⟨q' w.1, (hqA w.1 w.2.1 w.2.2).1⟩
  have hqAc : Continuous qA := (continuousOn_iff_continuous_domRestrict.1 hq'c).subtype_mk _
  have hlineI : ∀ z : A, ∀ t ∈ Icc (0 : ℝ) 1, line z t ∈ Ioo (-1 : ℝ) 1 := fun z t ht =>
    (convex_Ioo (-1 : ℝ) 1) (p z).2.2 (σ z).2 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  let Φ : Ann → N := fun w =>
    C.sheetBand ((p (qA w)).1, ⟨line (qA w) (T w.1), hlineI _ _ (hT w.1)⟩)
  have hΦc : Continuous Φ := by
    refine C.isOpenEmbedding_sheetBand.continuous.comp
      ((hpc.comp hqAc).fst.prodMk (Continuous.subtype_mk ?_ _))
    have h1 : Continuous fun w : Ann => T w.1 := hTc.comp continuous_subtype_val
    exact ((continuous_const.sub h1).mul (continuous_subtype_val.comp (hpc.comp hqAc).snd)).add
      (h1.mul (continuous_subtype_val.comp (hσc.comp hqAc)))
  have hend : ∀ w : Ann, 2 / 3 ≤ ‖w.1‖ → Φ w = g (qA w) := by
    intro w h2
    refine congrArg C.sheetBand (Prod.ext rfl (Subtype.ext ?_))
    show (1 - T w.1) * _ + T w.1 * _ = (σ (qA w)).1
    rw [(hfar w.1).2 h2]
    ring
  have hscale : ∀ {w : ℂ}, ‖w‖ ≤ 1 / 3 → (3 * r) • w ∈ closedBall (0 : ℂ) r := fun {w} h => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [hr.1])]
    nlinarith [hr.1, norm_nonneg w]
  classical
  let F : ℂ → N := fun w => if h : w ∈ Ann then Φ ⟨w, h⟩ else f ((3 * r) • w)
  have hFin : ∀ {w : ℂ} (h : w ∈ Ann), F w = Φ ⟨w, h⟩ := fun h => dif_pos h
  have hFlow : ∀ {w : ℂ}, ‖w‖ ≤ 1 / 3 → F w = f ((3 * r) • w) := by
    intro w hw3
    by_cases h : w ∈ Ann
    · have hw13 : ‖w‖ = 1 / 3 := le_antisymm hw3 h.1
      rw [hFin h]
      have hq3 : (qA ⟨w, h⟩).1 = (3 * r) • w := ((hqA w h.1 h.2).2.2.2 hw13)
      rw [← hq3, ← hp (qA ⟨w, h⟩)]
      refine congrArg C.sheetBand (Prod.ext rfl (Subtype.ext ?_))
      show (1 - T w) * _ + T w * _ = (p (qA ⟨w, h⟩)).2.1
      rw [(hfar w).1 hw13]
      ring
    · exact dif_neg h
  have hsph : ∀ {u : ℂ}, u ∈ sphere (0 : ℂ) 1 → ∃ z : A, z.1 = u ∧ F u = g z ∧ (p z).1.1 = f u := by
    intro u hu
    have hu1 := mem_sphere_zero_iff_norm.1 hu
    have hu' : u ∈ Ann := ⟨by rw [hu1]; norm_num, hu1.le⟩
    have hz : (qA ⟨u, hu'⟩).1 = u := (hqA u hu'.1 hu'.2).2.2.1 hu1
    refine ⟨qA ⟨u, hu'⟩, hz, (hFin hu').trans (hend ⟨u, hu'⟩ (by rw [hu1]; norm_num)), ?_⟩
    have h0 := C.isOpenEmbedding_sheetBand.injective ((hp (qA ⟨u, hu'⟩)).trans
      (C.sheetBand_zero ⟨f (qA ⟨u, hu'⟩).1, hz.symm ▸ hb hu,
        hc.trans (hH _ (hAB (qA ⟨u, hu'⟩).2))⟩).symm)
    rw [h0]
    exact congrArg f hz
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · rw [show closedBall (0 : ℂ) 1 = closedBall 0 (1 / 3) ∪ Ann from Set.ext fun w =>
      ⟨fun h => (le_total ‖w‖ (1 / 3)).imp mem_closedBall_zero_iff.2
          fun h' => ⟨h', mem_closedBall_zero_iff.1 h⟩,
        fun h => h.elim (closedBall_subset_closedBall (by norm_num) ·)
          fun h' => mem_closedBall_zero_iff.2 h'.2⟩]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closedBall
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
    · exact (hf.continuousOn.comp (continuous_const_smul (3 * r)).continuousOn fun w hw =>
        closedBall_subset_closedBall hr.2.le (hscale (mem_closedBall_zero_iff.1 hw))).congr
          fun w hw => hFlow (mem_closedBall_zero_iff.1 hw)
    · exact continuousOn_iff_continuous_domRestrict.2 (hΦc.congr fun w => (hFin w.2).symm)
  · intro u hu v hv huv
    obtain ⟨z, -, hFz, hz⟩ := hsph hu
    obtain ⟨z', -, hFz', hz'⟩ := hsph hv
    refine hf.injOn (sphere_subset_closedBall hu) (sphere_subset_closedBall hv) ?_
    rw [← hz, ← hz']
    exact (hg z).1.eq (hFz.symm.trans (huv.trans hFz') ▸ (hg z').1)
  · intro w hw
    rcases le_or_gt ‖w‖ (1 / 3) with h | h
    · rw [mem_ofPred_eq, hFlow h]
      exact (sub_pos.2 (hε _ (hscale h))).le
    have hw' : w ∈ Ann := ⟨h.le, mem_closedBall_zero_iff.1 hw⟩
    rw [mem_ofPred_eq, hFin hw']
    rcases le_total ‖w‖ (2 / 3) with h2 | h2
    · exact hline _ ((hqA w hw'.1 hw'.2).2.1 h2) _ (hT w) _
    · rw [hend ⟨w, hw'⟩ h2]
      exact (hgA _).1.1.ge
  · intro u hu
    obtain ⟨z, -, hFz, hz⟩ := hsph hu
    rw [hFz]
    exact ⟨(hgA z).1, (hgA z).2, hz ▸ (hg z).1, (hg z).2⟩

end Canon.Sutured.CutCollar

end
