/-
A flat surface that contains a half plane, straightened without moving that half plane.
-/
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.SkeinStructure.Sector.Transverse

/-!
# Straightening a flat surface that continues a half plane

Let a subset of `ℂ × ℝ` be a coordinate plane in a chart at the origin and agree with the plane
`re = 0` below the plane `im = 0`. By the Schoenflies theorem the half below can be flattened in
the chart keeping the axis, so the half above is a sheet above the plane and can be moved to the
half plane `re = 0 ≤ im` by a chart that is the identity below the plane.

## Main results

* `SkeinStructure.exists_straighten_upper`
-/

noncomputable section

open Set Filter Topology Metric

namespace SkeinStructure

/-- A homeomorphism of the plane that agrees with an injective map of the closed unit square on
its boundary carries the open square onto the image of the open square. -/
private theorem image_interior_unitSquare {f : ℂ → ℂ} (hf : ContinuousOn f Jordan.unitSquare)
    (hinj : InjOn f Jordan.unitSquare) {g : ℂ ≃ₜ ℂ}
    (hg : EqOn g f (frontier Jordan.unitSquare)) :
    g '' interior Jordan.unitSquare = f '' interior Jordan.unitSquare := by
  set Q := Jordan.unitSquare
  have hQc : IsClosed Q := Jordan.isClosed_unitSquare
  have hQk : IsCompact Q := isCompact_of_isClosed_isBounded hQc Jordan.isBounded_unitSquare
  have hfr : frontier Q ⊆ Q := hQc.frontier_subset
  obtain ⟨γ, hγ, hγi, hγr⟩ := Jordan.isJordanCurve_frontier_unitSquare
  have hJ : Jordan.IsJordanCurve (g '' frontier Q) :=
    ⟨g ∘ γ, g.continuous.comp hγ, g.injective.comp hγi, by rw [range_comp, hγr]⟩
  have hic : IsConnected (interior Q) :=
    ⟨Jordan.interior_unitSquare_nonempty, Jordan.convex_unitSquare.interior.isPreconnected⟩
  have h1 : Jordan.inside (g '' frontier Q) = g '' interior Q := by
    refine hJ.inside_eq_of_frontier_subset (g.isOpenMap _ isOpen_interior)
      (hic.image g g.continuous.continuousOn)
      (((hQk.image g.continuous).isBounded).subset (image_mono interior_subset)) ?_
      (disjoint_image_of_injective g.injective disjoint_interior_frontier)
    rw [← g.image_frontier]
    exact image_mono frontier_interior_subset
  have hU : IsOpen (f '' interior Q) := Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl
    isOpen_interior (hf.mono interior_subset) (hinj.mono interior_subset)
  rw [← h1, hg.image_eq]
  rw [hg.image_eq] at hJ
  refine hJ.inside_eq_of_frontier_subset hU (hic.image f (hf.mono interior_subset))
    ((hQk.image_of_continuousOn hf).isBounded.subset (image_mono interior_subset)) ?_ ?_
  · rw [hU.frontier_eq]
    rintro z ⟨hz, hzU⟩
    obtain ⟨w, hw, rfl⟩ := closure_minimal (image_mono interior_subset)
      (hQk.image_of_continuousOn hf).isClosed hz
    exact mem_image_of_mem f ⟨subset_closure hw, fun h => hzU (mem_image_of_mem f h)⟩
  · rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, he⟩
    exact hv.2 (hinj (hfr hv) (interior_subset hw) he ▸ hw)

/-- **A flat surface continuing a half plane is straightened above it.** If, in a chart at the
origin, the set `S` is the plane of vanishing last coordinate, and below the plane `im = 0` it is
the half plane `re = 0`, then a chart at the origin that is the identity below the plane carries
the half plane `re = 0 ≤ im` onto the part of `S` above. -/
theorem exists_straighten_upper (Φ : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ))
    (h0 : (0 : ℂ × ℝ) ∈ Φ.source) {S : Set (ℂ × ℝ)}
    (hS : ∀ q ∈ Φ.source, q ∈ S ↔ (Φ q).2 = 0)
    (hlow : ∀ q ∈ Φ.source, q.1.im ≤ 0 → (q ∈ S ↔ q.1.re = 0)) :
    ∃ Ψ : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ), (0 : ℂ × ℝ) ∈ Ψ.target ∧ Ψ.target ⊆ Φ.source ∧
      ∀ q ∈ Ψ.source, (0 ≤ (Ψ q).1.im ↔ 0 ≤ q.1.im) ∧ (0 ≤ q.1.im → (Ψ q ∈ S ↔ q.1.re = 0)) := by
  obtain ⟨r, hr, hrΦ⟩ := nhds_basis_ball.mem_iff.1 (Φ.open_source.mem_nhds h0)
  set c := r / 2 with hc_def
  have hc : 0 < c := by positivity
  -- the half square below, in the chart
  let α : ℂ → ℂ × ℝ := fun w =>
    (((c * (w.re - 1) : ℝ) : ℂ) * Complex.I, c * (2 * w.im - 1))
  have hα : ∀ w ∈ Jordan.unitSquare, α w ∈ Φ.source ∧ (α w).1.im ≤ 0 ∧ (α w).1.re = 0 := by
    rintro w ⟨h1, h2, h3, h4⟩
    refine ⟨hrΦ ?_, ?_, by simp [α]⟩
    · rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      simp only [α, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_of_pos hc]
      have e1 : |w.re - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have e2 : |2 * w.im - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      constructor <;> nlinarith
    · simp [α]
      nlinarith
  have hα2 : ∀ w ∈ Jordan.unitSquare, (Φ (α w)).2 = 0 := fun w hw =>
    (hS _ (hα w hw).1).1 ((hlow _ (hα w hw).1 (hα w hw).2.1).2 (hα w hw).2.2)
  let f : ℂ → ℂ := fun w => (Φ (α w)).1
  have hfc : ContinuousOn f Jordan.unitSquare := continuous_fst.comp_continuousOn
    (Φ.continuousOn.comp (by fun_prop : Continuous α).continuousOn fun w hw => (hα w hw).1)
  have hαi : Function.Injective α := fun v w h => by
    simp only [α, Prod.mk.injEq] at h
    have h1 := congrArg Complex.im h.1
    simp at h1
    refine Complex.ext ?_ ?_
    · rcases h1 with h1 | h1
      · linarith
      · linarith
    · have := mul_left_cancel₀ hc.ne' h.2
      linarith
  have hfi : InjOn f Jordan.unitSquare := fun v hv w hw h =>
    hαi (Φ.injOn (hα v hv).1 (hα w hw).1 (Prod.ext h ((hα2 v hv).trans (hα2 w hw).symm)))
  have hfr : frontier Jordan.unitSquare ⊆ Jordan.unitSquare :=
    Jordan.isClosed_unitSquare.frontier_subset
  obtain ⟨γ, hγ, hγi, hγr⟩ := Jordan.isJordanCurve_frontier_unitSquare
  have hγm : ∀ t, γ t ∈ Jordan.unitSquare := fun t => hfr (hγr ▸ mem_range_self t)
  obtain ⟨g, hg⟩ := Jordan.exists_homeomorph_plane Jordan.isJordanCurve_frontier_unitSquare
    ⟨f ∘ γ, hfc.comp_continuous hγ hγm, fun s t h => hγi (hfi (hγm s) (hγm t) h),
      by rw [range_comp, hγr]⟩
    (hfc.mono hfr) (hfi.mono hfr) rfl
  have hgint := image_interior_unitSquare hfc hfi hg
  -- the flattened chart
  let L : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
    { toFun := fun p => (((c * ((g.symm p.1).re - 1) : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I,
        c * (2 * (g.symm p.1).im - 1))
      invFun := fun p => (g (((p.1.re / c + 1 : ℝ) : ℂ) +
        (((p.2 / c + 1) / 2 : ℝ) : ℂ) * Complex.I), p.1.im)
      left_inv := fun p => by
        refine Prod.ext ?_ (by simp)
        show g _ = p.1
        rw [← g.apply_symm_apply p.1]
        refine congrArg g (Complex.ext ?_ ?_) <;> simp <;> field_simp <;> ring
      right_inv := fun p => by
        refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [hc.ne', mul_div_cancel₀]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hL : ∀ p, L p = (((c * ((g.symm p.1).re - 1) : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I,
      c * (2 * (g.symm p.1).im - 1)) := fun p => rfl
  have hfront : ∀ y : ℝ, |y| ≤ c →
      ∃ w ∈ frontier Jordan.unitSquare, α w = ((0 : ℂ), y) ∧ w.re = 1 := by
    intro y hy
    have h1 := (abs_le.1 hy).1
    have h2 := (abs_le.1 hy).2
    have h3 : y / c ≤ 1 := (div_le_one hc).2 h2
    have h4 : -1 ≤ y / c := by rw [le_div_iff₀ hc]; linarith
    refine ⟨⟨1, (y / c + 1) / 2⟩, ?_, ?_, rfl⟩
    · rw [Jordan.frontier_unitSquare]
      exact ⟨⟨zero_le_one, le_rfl, by linarith, by linarith⟩, Or.inr (Or.inr (Or.inl rfl))⟩
    · simp only [α, sub_self, mul_zero, Complex.ofReal_zero, zero_mul, Prod.mk.injEq, true_and]
      field_simp
      ring
  have haxis : ∀ y : ℝ, |y| ≤ c → L (Φ ((0 : ℂ), y)) = ((0 : ℂ), y) := by
    intro y hy
    obtain ⟨w, hw, hαw, hwr⟩ := hfront y hy
    have he : Φ ((0 : ℂ), y) = (g w, 0) :=
      Prod.ext (by rw [hg hw]; exact congrArg (fun q => (Φ q).1) hαw.symm)
        (by rw [← hαw]; exact hα2 w (hfr hw))
    have hy' : c * (2 * w.im - 1) = y := congrArg Prod.snd hαw
    rw [he, hL]
    simp [hwr, hy']
  let Φ' := Φ.trans L.toOpenPartialHomeomorph
  let V : Set (ℂ × ℝ) := Φ'.source ∩ Φ' ⁻¹' {p | |p.1.re| < c ∧ |p.2| < c}
  have hwin : ∀ u : ℂ × ℝ → ℝ, Continuous u →
      IsOpen {p : ℂ × ℝ | |u p| < c ∧ |p.2| < c} := fun u hu =>
    (isOpen_lt hu.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const : IsOpen {p : ℂ × ℝ | |p.2| < c})
  have hVo : IsOpen V := Φ'.isOpen_inter_preimage (hwin _ (by fun_prop))
  let W : Set (ℂ × ℝ) := V ∩ {q | |q.1.im| < c ∧ |q.2| < c}
  have hWo : IsOpen W := hVo.inter (hwin _ (by fun_prop))
  let G := Φ'.restrOpen W hWo
  have hGs : ∀ q, q ∈ G.source → q ∈ Φ.source ∧ |(G q).1.re| < c ∧ |(G q).2| < c ∧
      |q.1.im| < c ∧ |q.2| < c := fun q hq => by
    obtain ⟨hq', ⟨-, h1, h2⟩, h3, h4⟩ := hq
    exact ⟨hq'.1, h1, h2, h3, h4⟩
  have hGq : ∀ q, G q = L (Φ q) := fun q => rfl
  have hG0 : (0 : ℂ × ℝ) ∈ G.source := by
    have h := haxis 0 (by simpa using hc.le)
    simp only [Prod.mk_zero_zero] at h
    have hs : (0 : ℂ × ℝ) ∈ Φ'.source := ⟨h0, mem_univ _⟩
    refine ⟨hs, ⟨hs, ?_⟩, by simpa using hc, by simpa using hc⟩
    show |(L (Φ 0)).1.re| < c ∧ |(L (Φ 0)).2| < c
    rw [h]
    simpa using hc
  -- the sheet
  have hsheet : ∀ q ∈ G.source, ((G q).1.im = 0 ∧ 0 ≤ (G q).1.re ↔ q ∈ S ∧ 0 ≤ q.1.im) := by
    intro q hq
    obtain ⟨hqΦ, hre, hy, hqi, hq2⟩ := hGs q hq
    have him : (G q).1.im = (Φ q).2 := by simp [hGq, hL]
    have hre' : (G q).1.re = c * ((g.symm (Φ q).1).re - 1) := by simp [hGq, hL]
    have hy' : (G q).2 = c * (2 * (g.symm (Φ q).1).im - 1) := by simp [hGq, hL]
    rw [him, ← hS q hqΦ]
    refine and_congr_right fun hqS => ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hn
      rw [not_le] at hn
      have hq0 := (hlow q hqΦ hn.le).1 hqS
      rw [abs_lt] at hqi hq2
      let w : ℂ := ⟨q.1.im / c + 1, (q.2 / c + 1) / 2⟩
      have hw : w ∈ interior Jordan.unitSquare := by
        rw [Jordan.interior_unitSquare]
        have e1 : -1 < q.1.im / c := by rw [lt_div_iff₀ hc]; linarith
        have e2 : q.1.im / c < 0 := div_neg_of_neg_of_pos hn hc
        have e3 : -1 < q.2 / c := by rw [lt_div_iff₀ hc]; linarith
        have e4 : q.2 / c < 1 := (div_lt_one hc).2 hq2.2
        exact ⟨show 0 < q.1.im / c + 1 by linarith, show q.1.im / c + 1 < 1 by linarith,
          show 0 < (q.2 / c + 1) / 2 by linarith, show (q.2 / c + 1) / 2 < 1 by linarith⟩
      have hαw : α w = q := by
        refine Prod.ext (Complex.ext (by simp [α, hq0]) ?_) ?_ <;>
          simp [α, w, hc.ne', mul_div_cancel₀]
      obtain ⟨v, hv, he⟩ := hgint.superset ⟨w, hw, congrArg (fun p => (Φ p).1) hαw⟩
      rw [← he, g.symm_apply_apply] at hre'
      rw [Jordan.interior_unitSquare] at hv
      nlinarith [hv.2.1]
    · by_contra hn
      rw [not_le, hre'] at hn
      rw [abs_lt, hre'] at hre
      rw [abs_lt, hy'] at hy
      have hint : g.symm (Φ q).1 ∈ interior Jordan.unitSquare := by
        rw [Jordan.interior_unitSquare]
        exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
      obtain ⟨w, hw, he⟩ := hgint.subset ⟨_, hint, g.apply_symm_apply _⟩
      have hwQ := interior_subset hw
      have hq' : α w = q := Φ.injOn (hα w hwQ).1 hqΦ
        (Prod.ext he ((hα2 w hwQ).trans ((hS q hqΦ).1 hqS).symm))
      rw [← hq'] at h
      rw [Jordan.interior_unitSquare] at hw
      simp [α] at h
      nlinarith [hw.2.1]
  obtain ⟨Ψ, hΨ0, hΨt, hΨ⟩ := exists_transverse G hG0
    (fun y hy => (hGq _).trans (haxis y (hGs _ hy).2.2.2.2.le))
    (by
      filter_upwards [G.open_source.mem_nhds hG0] with p hp h1 h2 h3
      obtain ⟨hS', hi⟩ := (hsheet p hp).1 ⟨h2, h3⟩
      exact Complex.ext ((hlow p (hGs p hp).1 h1).1 hS') (le_antisymm h1 hi))
  refine ⟨Ψ, (hΨ 0 hΨ0).1 le_rfl ▸ Ψ.map_source hΨ0, fun q hq => (hGs q (hΨt hq)).1,
    fun q hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hΨ q hq
  have him : 0 ≤ (Ψ q).1.im ↔ 0 ≤ q.1.im := by
    rcases le_or_gt q.1.im 0 with h | h
    · rw [h1 h]
    · exact iff_of_true (h2 h).le h.le
  refine ⟨him, fun h => ?_⟩
  rw [hsheet _ (hΨt (Ψ.map_source hq))] at h3
  exact ⟨fun hm => (h3.1 ⟨hm, him.2 h⟩).1, fun hr => (h3.2 ⟨hr, h⟩).1⟩

end SkeinStructure
