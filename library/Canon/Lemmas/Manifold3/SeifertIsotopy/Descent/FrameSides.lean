/-
The two circles of a framed level and the sides of the parts.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Banks
import Canon.Lemmas.MarkedSurface.StateSum.DiskTangle
import Canon.Lemmas.MarkedSurface.ResolutionCharts

/-!
# The circles of a frame

In the chart across a bank the dividing circle is the imaginary axis, so it crosses the bottom
circle there. The dividing circle is the common frontier of the two open parts of the level.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.crossesAt_bottom_dividing`
* `Manifold3.SeifertIsotopy.LevelFrame.part_sides`
-/

open Set Function Filter Topology MarkedSurface
open scoped ComplexConjugate

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The circle and the vertical line through it cross. -/
private theorem exists_crossChart {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ c : OpenPartialHomeomorph ℂ ℂ, (s : ℂ) * Complex.I ∈ c.source ∧
      c ((s : ℂ) * Complex.I) = 0 ∧
      ∀ w ∈ c.source, ((c w).im = 0 ↔ w.re = 0) ∧ ((c w).re = 0 ↔ ‖w‖ = 1) := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have key : ∀ w : ℂ, ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]
  let c : OpenPartialHomeomorph ℂ ℂ :=
    { toFun := fun w => ((‖w‖ - 1 : ℝ) : ℂ) + (w.re : ℂ) * Complex.I
      invFun := fun z =>
        (z.im : ℂ) + ((s * Real.sqrt ((1 + z.re) ^ 2 - z.im ^ 2) : ℝ) : ℂ) * Complex.I
      source := {w | 0 < s * w.im}
      target := {z | |z.im| < 1 + z.re}
      map_source' := fun w hw => by
        have h1 : w.im ≠ 0 := fun h => by
          simp only [mem_ofPred_eq, h, mul_zero, lt_irrefl] at hw
        simpa using Complex.abs_re_lt_norm.2 h1
      map_target' := fun z hz => by
        have h0 : 0 < (1 + z.re) ^ 2 - z.im ^ 2 := by
          have := abs_lt.1 (show |z.im| < 1 + z.re from hz)
          nlinarith [this.1, this.2]
        simpa [← mul_assoc, hs2] using Real.sqrt_pos.2 h0
      left_inv' := fun w hw => by
        have h2 : Real.sqrt ((1 + (‖w‖ - 1)) ^ 2 - w.re ^ 2) = s * w.im := by
          rw [Real.sqrt_eq_iff_mul_self_eq_of_pos hw]
          have := key w
          linear_combination (w.im * w.im) * hs2 - this
        refine Complex.ext (by simp) ?_
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.add_im,
          Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
          mul_one, sub_zero, add_zero, zero_add]
        rw [h2, ← mul_assoc, hs2, one_mul]
      right_inv' := fun z hz => by
        have hlt := abs_lt.1 (show |z.im| < 1 + z.re from hz)
        have h0 : 0 ≤ (1 + z.re) ^ 2 - z.im ^ 2 := by nlinarith [hlt.1, hlt.2]
        have hn : ‖(z.im : ℂ) +
            ((s * Real.sqrt ((1 + z.re) ^ 2 - z.im ^ 2) : ℝ) : ℂ) * Complex.I‖ = 1 + z.re := by
          rw [Complex.norm_add_mul_I, mul_pow, Real.sq_sqrt h0, show s ^ 2 = 1 by nlinarith,
            one_mul, add_sub_cancel, Real.sqrt_sq (by linarith [abs_nonneg z.im,
              show |z.im| < 1 + z.re from hz])]
        rw [hn]
        apply Complex.ext <;> simp
      open_source := isOpen_lt continuous_const (by fun_prop)
      open_target := isOpen_lt (by fun_prop) (by fun_prop)
      continuousOn_toFun := by fun_prop
      continuousOn_invFun := by fun_prop }
  refine ⟨c, ?_, ?_, fun w _ => ?_⟩
  · show 0 < s * _
    rcases hs with rfl | rfl <;> simp
  · show ((‖(s : ℂ) * Complex.I‖ - 1 : ℝ) : ℂ) + _ = 0
    rcases hs with rfl | rfl <;> simp
  · show ((((‖w‖ - 1 : ℝ) : ℂ) + (w.re : ℂ) * Complex.I).im = 0 ↔ _) ∧
      ((((‖w‖ - 1 : ℝ) : ℂ) + (w.re : ℂ) * Complex.I).re = 0 ↔ _)
    simp [sub_eq_zero]

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  (F : LevelFrame L A A' D D' α β)

private theorem zero_mem_spots : (0 : ℂ) ∈ spots := ⟨0, 0, by simp, by simp⟩

/-- Near a bank the dividing circle is the imaginary axis. -/
theorem bankMap_mem_dividing {w : ℂ} (hw : w ∈ bankBand) :
    F.bankMap 0 w ∈ D' ↔ w.re = 0 := by
  have hw0 : (‖w‖ : ℝ) ≠ 0 := by linarith [hw.1]
  have hdir : (w / (‖w‖ : ℂ)).re = w.re / ‖w‖ := Complex.div_ofReal_re w ‖w‖
  have habs : |(w / (‖w‖ : ℂ)).re| ≤ 1 := by
    rw [hdir, abs_div, abs_norm]
    exact div_le_one_of_le₀ (Complex.abs_re_le_norm w) (norm_nonneg w)
  rcases lt_trichotomy ‖w‖ 1 with h | h | h
  · rw [F.bankMap_inside h, F.chart_mem_dividing _ (notMem_inside zero_mem_spots hw h)]
    have ht : ‖w‖⁻¹ - 1 ∈ Ioo (0 : ℝ) (1 / 4) := by
      have h0 : (0 : ℝ) < ‖w‖ := by linarith [hw.1]
      refine ⟨by linarith [one_lt_inv_iff₀.2 ⟨h0, h⟩], ?_⟩
      have := inv_strictAnti₀ (by norm_num) hw.1
      norm_num at this ⊢
      linarith
    simp only [zero_add, Complex.re_ofReal_mul]
    constructor
    · rintro ⟨k, hk⟩
      have hb : |((k : ℝ) / 2)| < 1 / 2 := by
        rw [← hk, abs_mul, abs_of_pos ht.1]
        nlinarith [ht.1, ht.2, abs_nonneg (w / (‖w‖ : ℂ)).re]
      have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by
        rw [abs_div, abs_two, div_lt_div_iff_of_pos_right two_pos] at hb
        exact_mod_cast hb)
      rw [hk0, Int.cast_zero, zero_div, mul_eq_zero, hdir, div_eq_zero_iff] at hk
      exact (hk.resolve_left ht.1.ne').resolve_right hw0
    · intro h0
      exact ⟨0, by simp [hdir, h0]⟩
  · rw [show F.bankMap 0 w = F.bank 0 ⟨w, mem_sphere_zero_iff_norm.2 h⟩ from
        F.bankMap_circle 0 ⟨w, mem_sphere_zero_iff_norm.2 h⟩]
    exact F.bank_mem_dividing 0 zero_mem_spots _
  · rw [F.bankMap_outside h, F.chart_mem_dividing _ (notMem_outside zero_mem_spots hw h)]
    have ht : ‖w‖ - 1 ∈ Ioo (0 : ℝ) (1 / 4) := ⟨by linarith, by linarith [hw.2]⟩
    simp only [zero_add, Complex.add_re, Complex.re_ofReal_mul, Complex.neg_re, Complex.conj_re,
      Complex.ofReal_re]
    constructor
    · rintro ⟨k, hk⟩
      have hb : |((k : ℝ) - 1) / 2| < 1 / 2 := by
        rw [sub_div, ← hk, add_sub_cancel_left, abs_mul, abs_neg, abs_of_pos ht.1]
        nlinarith [ht.1, ht.2, abs_nonneg (w / (‖w‖ : ℂ)).re]
      have hk1 : k - 1 = 0 := Int.abs_lt_one_iff.1 (by
        rw [abs_div, abs_two, div_lt_div_iff_of_pos_right two_pos] at hb
        exact_mod_cast hb)
      rw [show k = 1 by omega, Int.cast_one, add_eq_left, mul_eq_zero, neg_eq_zero, hdir,
        div_eq_zero_iff] at hk
      exact (hk.resolve_left ht.1.ne').resolve_right hw0
    · intro h0
      exact ⟨1, by simp [hdir, h0]⟩

include F in
/-- **The two circles cross** where they meet. -/
theorem crossesAt_bottom_dividing (hS : Port.HasPlaneCharts L) {x : L} (hxD : (x : M) ∈ D)
    (hxD' : (x : M) ∈ D') :
    CrossesAt (Subtype.val ⁻¹' D' : Set L) (Subtype.val ⁻¹' D) x := by
  obtain ⟨e, het, hev, heD⟩ := F.exists_bankChart hS zero_mem_spots
  obtain ⟨u, hu⟩ := (F.range_bank 0 zero_mem_spots).ge ⟨hxD, x.2⟩
  have hub : (u : ℂ) ∈ bankBand := by simp [bankBand, Circle.norm_coe]; norm_num
  have hxe : e.symm u = x := Subtype.ext (by rw [hev _ hub, F.bankMap_circle, hu])
  have hre : (u : ℂ).re = 0 := (F.bank_mem_dividing 0 zero_mem_spots u).1 (hu ▸ hxD')
  have him : (u : ℂ).im = 1 ∨ (u : ℂ).im = -1 := by
    have := Circle.norm_coe u
    rw [← Complex.abs_im_eq_norm.2 hre] at this
    exact (abs_eq zero_le_one).1 this
  obtain ⟨c, hcu, hc0, hc⟩ := exists_crossChart him
  have hu' : (((u : ℂ).im : ℝ) : ℂ) * Complex.I = u := Complex.ext (by simp [hre]) (by simp)
  rw [hu'] at hcu hc0
  have hxs : x ∈ e.source := hxe ▸ e.map_target (het ▸ hub)
  have heu : e x = u := hxe ▸ e.right_inv (het ▸ hub)
  refine ⟨e.trans c, ⟨hxs, show e x ∈ c.source from heu ▸ hcu⟩,
    by rw [OpenPartialHomeomorph.coe_trans, comp_apply, heu, hc0], ?_, ?_⟩
  · rw [image_inter_source_eq_iff]
    intro y hy
    have hye : y ∈ e.source := hy.1
    have hyc : e y ∈ c.source := hy.2
    have hwb : e y ∈ bankBand := het ▸ e.map_source hye
    show (y : M) ∈ D' ↔ (c (e y)).im = 0
    rw [(hc _ hyc).1, ← F.bankMap_mem_dividing hwb, ← hev _ hwb, e.left_inv hye]
  · rw [image_inter_source_eq_iff]
    intro y hy
    have hye : y ∈ e.source := hy.1
    have hyc : e y ∈ c.source := hy.2
    show (y : M) ∈ D ↔ (c (e y)).re = 0
    rw [(hc _ hyc).2, ← heD y hye]

/-- Next to an edge point off the banks lie both parts. -/
private theorem exists_near_edge {z : ℂ} (hz : z ∉ spots) {m : ℤ} (hm : z.re = m / 2) {i : Fin 3}
    (hi : i ≠ 0) {U : Set M} (hU : IsOpen U) (hzU : F.chart z ∈ U) :
    ∃ w, F.chart w ∈ U ∧ F.chart w ∈ L ∧ F.chart w ∈ F.part i \ D' := by
  -- the strip of the part next to the edge
  obtain ⟨k, hk, hkm⟩ : ∃ k : ℤ, stripPart k = i ∧ (k = m ∨ k = m - 1) := by
    by_cases he : Even m
    · fin_cases i
      · exact absurd rfl hi
      · exact ⟨m, if_pos he, Or.inl rfl⟩
      · exact ⟨m - 1, if_neg (by simp [parity_simps, he, Int.not_odd_iff_even]), Or.inr rfl⟩
    · fin_cases i
      · exact absurd rfl hi
      · exact ⟨m - 1, if_pos (by simp [parity_simps, Int.not_even_iff_odd.1 he]), Or.inr rfl⟩
      · exact ⟨m, if_neg he, Or.inl rfl⟩
  set σ : ℝ := if k = m then 1 else -1
  have hcont : Tendsto (fun t : ℝ => z + ((σ * t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 z) := by
    refine (Continuous.tendsto' ?_ 0 z (by simp)).mono_left nhdsWithin_le_nhds
    fun_prop
  obtain ⟨t, hUt, ht⟩ := ((((F.continuousAt_chart hz).tendsto.comp hcont).eventually
    (hU.mem_nhds hzU)).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  set w := z + ((σ * t : ℝ) : ℂ)
  have hwre : w.re = m / 2 + σ * t := by simp [w, hm]
  have hin : w.re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2) := by
    rcases hkm with h | h
    · rw [hwre, show σ = 1 from if_pos h, h]
      constructor <;> linarith [ht.1, ht.2]
    · rw [hwre, show σ = -1 from if_neg (by omega), h]
      push_cast
      constructor <;> linarith [ht.1, ht.2]
  have hno : ∀ j : ℤ, w.re ≠ j / 2 := fun j hj => by
    rw [hj] at hin
    have e1 : k < j := by exact_mod_cast (show (k : ℝ) < j by linarith [hin.1])
    have e2 : j < k + 1 := by exact_mod_cast (show (j : ℝ) < k + 1 by linarith [hin.2])
    omega
  have hws : w ∉ spots := fun ⟨j, _, hj, _⟩ => hno j hj
  exact ⟨w, hUt, (F.chart_mem hws).1, hk ▸ F.image_strip k ⟨w, ⟨Ioo_subset_Icc_self hin, hws⟩, rfl⟩,
    fun h => (((F.chart_mem_dividing w hws).1 h).elim hno)⟩

/-- **The open parts.** Each is open with the dividing circle as frontier and the other part
beyond it. -/
theorem part_sides [T2Space M] (hS : Port.HasPlaneCharts L) (hD' : IsClosed D') {i : Fin 3}
    (hi : i ≠ 0) :
    IsOpen (Subtype.val ⁻¹' (F.part i \ D') : Set L) ∧
      closure (Subtype.val ⁻¹' (F.part i \ D') : Set L) = Subtype.val ⁻¹' F.part i ∧
      frontier (Subtype.val ⁻¹' (F.part i \ D') : Set L) = Subtype.val ⁻¹' D' ∧
      (Subtype.val ⁻¹' D' : Set L) ⊆
        closure (closure (Subtype.val ⁻¹' (F.part i \ D') : Set L))ᶜ := by
  obtain ⟨j, hj, hji⟩ : ∃ j : Fin 3, j ≠ 0 ∧ j ≠ i := by
    fin_cases i
    · exact absurd rfl hi
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  have hmem : ∀ {x : M}, x ∈ L → x ∈ F.part i ∨ x ∈ F.part j := fun hx => by
    have := F.union_part.ge (F.level_subset hx).2
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hi
      | exact absurd rfl hj
      | exact absurd rfl hji
      | exact this
      | exact this.symm
  have hboth : ∀ {x : M}, x ∈ F.part i → x ∈ F.part j → x ∈ D' := fun {x} h1 h2 => by
    refine (F.inter_part.le ?_).2
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hi
      | exact absurd rfl hj
      | exact absurd rfl hji
      | exact ⟨h1, h2⟩
      | exact ⟨h2, h1⟩
  set U : Set L := Subtype.val ⁻¹' (F.part i \ D')
  have hU : IsOpen U := by
    have : U = (Subtype.val ⁻¹' (F.part j ∪ D'))ᶜ := by
      ext x
      simp only [U, mem_preimage, Set.mem_sdiff, mem_compl_iff, mem_union, not_or]
      exact ⟨fun h => ⟨fun h' => h.2 (hboth h.1 h'), h.2⟩,
        fun h => ⟨(hmem x.2).resolve_right h.1, h.2⟩⟩
    rw [this]
    exact (((F.isClosed_part j hj).union hD').preimage continuous_subtype_val).isOpen_compl
  -- the circle is adherent to both open parts
  have hadh : ∀ {l : Fin 3}, l ≠ 0 →
      (Subtype.val ⁻¹' D' : Set L) ⊆ closure (Subtype.val ⁻¹' (F.part l \ D')) := by
    intro l hl
    have hoff : ∀ y : L, (y : M) ∈ D' → (y : M) ∉ D →
        y ∈ closure (Subtype.val ⁻¹' (F.part l \ D')) := by
      intro y hy hyD
      obtain ⟨z, hz, hzy⟩ := F.image_chart.ge ⟨y.2, hyD⟩
      obtain ⟨m, hm⟩ := (F.chart_mem_dividing z hz).1 (hzy ▸ hy)
      refine mem_closure_iff.2 fun O hO hyO => ?_
      obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hO
      obtain ⟨w, hwV, hwL, hwl⟩ := F.exists_near_edge hz hm hl hV (hzy ▸ hyO)
      exact ⟨⟨_, hwL⟩, hwV, hwl⟩
    intro x hx
    by_cases hxD : (x : M) ∈ D
    swap
    · exact hoff x hx hxD
    -- along the imaginary axis of the chart of the bank
    obtain ⟨e, het, hev, -⟩ := F.exists_bankChart hS zero_mem_spots
    obtain ⟨u, hu⟩ := (F.range_bank 0 zero_mem_spots).ge ⟨hxD, x.2⟩
    have hub : (u : ℂ) ∈ bankBand := by simp [bankBand, Circle.norm_coe]; norm_num
    have hxe : e.symm u = x := Subtype.ext (by rw [hev _ hub, F.bankMap_circle, hu])
    have hre : (u : ℂ).re = 0 := (F.bank_mem_dividing 0 zero_mem_spots u).1 (hu ▸ hx)
    refine isClosed_closure.closure_subset (mem_closure_iff.2 fun O hO hxO => ?_)
    obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm hO) u
      ⟨het ▸ hub, by rwa [mem_preimage, hxe]⟩
    set r := min (δ / 2) (1 / 10)
    have hr : 0 < r := lt_min (half_pos hδ) (by norm_num)
    set w : ℂ := ((1 + r : ℝ) : ℂ) * u
    have hwn : ‖w‖ = 1 + r := by
      simp only [w, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_pos (by linarith)
    have hwb : w ∈ bankBand := by
      simp only [bankBand, mem_ofPred_eq, hwn, mem_Ioo]
      constructor <;> linarith [min_le_right (δ / 2) (1 / 10)]
    have hwu : w ∈ Metric.ball (u : ℂ) δ := by
      rw [Metric.mem_ball, Complex.dist_eq, show w - u = (r : ℂ) * u by simp [w]; ring, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one]
      linarith [min_le_left (δ / 2) (1 / 10)]
    obtain ⟨-, hwO⟩ := hδO hwu
    refine ⟨e.symm w, hwO, hoff _ ?_ ?_⟩ <;> rw [hev _ hwb]
    · exact (F.bankMap_mem_dividing hwb).2 (by simp [w, hre])
    · rw [(F.bankMap_mem zero_mem_spots hwb).2, hwn]
      linarith
  have hsub : (Subtype.val ⁻¹' D' : Set L) ⊆ Subtype.val ⁻¹' F.part i := fun x hx =>
    ((F.isClosed_part i hi).preimage continuous_subtype_val).closure_subset_iff.2
      (fun y hy => hy.1) (hadh hi hx)
  have hcl : closure U = Subtype.val ⁻¹' F.part i := by
    refine Subset.antisymm (((F.isClosed_part i hi).preimage continuous_subtype_val
      ).closure_subset_iff.2 fun y hy => hy.1) fun x hx => ?_
    by_cases h : (x : M) ∈ D'
    exacts [hadh hi h, subset_closure ⟨hx, h⟩]
  refine ⟨hU, hcl, ?_, (hadh hj).trans (closure_mono fun y hy h => hy.2 ?_)⟩
  · rw [hU.frontier_eq, hcl]
    ext x
    exact ⟨fun h => by_contra fun h' => h.2 ⟨h.1, h'⟩, fun h => ⟨hsub h, fun h' => h'.2 h⟩⟩
  · exact hboth (hcl.le h) hy.1

end LevelFrame

end Manifold3.SeifertIsotopy

end
