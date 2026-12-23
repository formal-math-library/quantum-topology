/-
A path in a sheet along an arc which leaves and rejoins the two ends of the sheet.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.ReturnCurve

/-!
# Paths along an arc from one end line to the other

In coordinates `(y, τ)` of a sheet with `τ` the parameter along the knot at both ends `y = ±1`, a
regular embedded path runs along the first end to just after `A`, crosses on the line `τ = 0` of
the arc and runs along the second end from just before `B`.  It is off the arc only near the ends,
above it near the first and below it near the second.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_sheetPath`
-/

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- A path which is along the ends outside `[A, B]` and on the arc except near its ends. -/
structure IsSheetPath (A B η ε : ℝ) (c : ℝ → ℝ × ℝ) (u₁ u₂ : ℝ) : Prop where
  left : A < u₁
  lt : u₁ < u₂
  right : u₂ < B
  smooth : ContDiff ℝ ∞ c
  velocity : ∀ u, deriv c u ≠ 0
  injective : Injective c
  apply_of_le : ∀ u, u ≤ u₁ → c u = (-1, u - A)
  apply_of_ge : ∀ u, u₂ ≤ u → c u = (1, u - B)
  abs_fst_le : ∀ u, |(c u).1| ≤ 1
  inside : ∀ u ∈ Ioo u₁ u₂, |(c u).1| < 1
  near_ends : ∀ u, (c u).2 ≠ 0 → 1 - η ≤ |(c u).1|
  small : ∀ u ∈ Icc A B, |(c u).2| ≤ ε
  sign : ∀ u ∈ Icc A B, ((c u).1 ≤ 0 → 0 ≤ (c u).2) ∧ (0 ≤ (c u).1 → (c u).2 ≤ 0)

/-- **Paths along an arc exist**, as near to it as wished. -/
theorem exists_sheetPath {A B η ε : ℝ} (hAB : A < B) (hη : η ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    ∃ c u₁ u₂, IsSheetPath A B η ε c u₁ u₂ := by
  set e := min ε ((B - A) / 4)
  have he : 0 < e := lt_min hε (by linarith)
  have heε : e ≤ ε := min_le_left _ _
  have heAB : 4 * e ≤ B - A := by linarith [min_le_right ε ((B - A) / 4)]
  set u₁ := A + e / 2 with hu₁
  set u₂ := B - e / 2 with hu₂
  have h12 : u₁ < u₂ := by linarith
  set y := edgeStep u₁ u₂
  have hy : ContDiff ℝ ∞ y := contDiff_edgeStep u₁ u₂
  have hy₁ : y u₁ = -1 := edgeStep_of_le h12 le_rfl
  have hy₂ : y u₂ = 1 := edgeStep_of_ge h12 le_rfl
  obtain ⟨p, hp, hp1, hp2⟩ := ((hy.continuous.continuousAt.eventually
    (gt_mem_nhds (show y u₁ < -1 + η by linarith [hη.1]))).filter_mono nhdsWithin_le_nhds |>.and
      (Ioo_mem_nhdsGT (show u₁ < u₁ + e / 2 by linarith))).exists
  obtain ⟨q, hq, hq1, hq2⟩ := ((hy.continuous.continuousAt.eventually
    (lt_mem_nhds (show 1 - η < y u₂ by linarith [hη.1]))).filter_mono nhdsWithin_le_nhds |>.and
      (Ioo_mem_nhdsLT (show u₂ - e / 2 < u₂ by linarith))).exists
  have hmono : MonotoneOn y (Icc u₁ u₂) := (strictMonoOn_edgeStep u₁ u₂).monotoneOn
  set χ₁ : ℝ → ℝ := fun u => Real.smoothTransition ((p - u) / (p - u₁))
  set χ₂ : ℝ → ℝ := fun u => Real.smoothTransition ((u - q) / (u₂ - q))
  have hz₁ : ∀ u, p ≤ u → χ₁ u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hz₂ : ∀ u, u ≤ q → χ₂ u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  set τ : ℝ → ℝ := fun u => χ₁ u * (u - A) + χ₂ u * (u - B)
  set c : ℝ → ℝ × ℝ := fun u => (y u, τ u)
  have hc : ContDiff ℝ ∞ c := hy.prodMk (((Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const _)).mul (contDiff_id.sub contDiff_const)).add
      ((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
        (contDiff_id.sub contDiff_const)))
  have hpq : p < q := by linarith
  have hle : ∀ u, u ≤ u₁ → c u = (-1, u - A) := fun u hu => by
    simp only [c, τ, y, edgeStep_of_le h12 hu, hz₂ u (by linarith), show χ₁ u = 1 from
      Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))]
    simp
  have hge : ∀ u, u₂ ≤ u → c u = (1, u - B) := fun u hu => by
    simp only [c, τ, y, edgeStep_of_ge h12 hu, hz₁ u (by linarith), show χ₂ u = 1 from
      Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))]
    simp
  have hmid : ∀ u, p ≤ u → u ≤ q → τ u = 0 := fun u h1 h2 => by
    simp [τ, hz₁ u h1, hz₂ u h2]
  have hleft : ∀ u, u ≤ p → y u ≤ -1 + η := fun u hu => by
    rcases le_or_gt u u₁ with h | h
    · simp only [y, edgeStep_of_le h12 h]
      linarith [hη.1]
    · exact (hmono ⟨h.le, by linarith⟩ ⟨hp1.le, by linarith⟩ hu).trans hp.le
  have hright : ∀ u, q ≤ u → 1 - η ≤ y u := fun u hu => by
    rcases le_or_gt u₂ u with h | h
    · simp only [y, edgeStep_of_ge h12 h]
      linarith [hη.1]
    · exact hq.le.trans (hmono ⟨by linarith, hq2.le⟩ ⟨by linarith, h.le⟩ hu)
  have hτle : ∀ u ∈ Icc A B, (u ≤ p → 0 ≤ τ u ∧ τ u ≤ e) ∧
      (q ≤ u → τ u ≤ 0 ∧ -e ≤ τ u) := fun u hu => by
    have h1 : χ₁ u ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have h2 : χ₂ u ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    constructor <;> intro h
    · simp only [τ, hz₂ u (by linarith), zero_mul, add_zero]
      exact ⟨mul_nonneg h1.1 (by linarith [hu.1]),
        (mul_le_of_le_one_left (by linarith [hu.1]) h1.2).trans (by linarith)⟩
    · simp only [τ, hz₁ u (by linarith), zero_mul, zero_add]
      refine ⟨mul_nonpos_of_nonneg_of_nonpos h2.1 (by linarith [hu.2]), ?_⟩
      nlinarith [hu.2, h2.1, h2.2]
  refine ⟨c, u₁, u₂, by linarith, h12, by linarith, hc, fun u hd => ?_, fun u v he' => ?_, hle,
    hge, fun u => abs_le.2 (edgeStep_mem u₁ u₂ u), fun u hu => ?_, fun u hu => ?_, fun u hu => ?_,
    fun u hu => ?_⟩
  · by_cases hu : u ∈ Ioo u₁ u₂
    · have := (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt u
        (hc.differentiable (by simp) u).hasDerivAt
      rw [hd, map_zero] at this
      exact (deriv_edgeStep_pos hu).ne' this.deriv
    · have hcl : IsClosed {r | deriv c r = (0, 1)} :=
        isClosed_eq (hc.continuous_deriv (by simp)) continuous_const
      have hline : ∀ d k : ℝ, ∀ r, (c =ᶠ[𝓝 r] fun x => (d, x - k)) → deriv c r = (0, 1) :=
        fun d k r hr => by
          rw [hr.deriv_eq]
          exact ((hasDerivAt_const r d).prodMk ((hasDerivAt_id r).sub_const k)).deriv
      have h01 : deriv c u = (0, 1) := by
        rcases le_or_gt u u₁ with h | h
        · exact hcl.closure_subset_iff.2 (show Iio u₁ ⊆ _ from fun r hr => hline _ _ r
            (eventually_of_mem (Iio_mem_nhds hr) fun x hx => hle x (le_of_lt hx)))
              (by rw [closure_Iio]; exact h)
        · exact hcl.closure_subset_iff.2 (show Ioi u₂ ⊆ _ from fun r hr => hline _ _ r
            (eventually_of_mem (Ioi_mem_nhds hr) fun x hx => hge x (le_of_lt hx)))
              (by rw [closure_Ioi]; exact not_lt.1 fun h' => hu ⟨h, h'⟩)
      rw [h01] at hd
      simp at hd
  · have hy' : y u = y v := congrArg Prod.fst he'
    have hlt : ∀ r ∈ Ioo u₁ u₂, -1 < y r ∧ y r < 1 := fun r hr =>
      ⟨hy₁ ▸ strictMonoOn_edgeStep u₁ u₂ (left_mem_Icc.2 h12.le) (Ioo_subset_Icc_self hr) hr.1,
        hy₂ ▸ strictMonoOn_edgeStep u₁ u₂ (Ioo_subset_Icc_self hr) (right_mem_Icc.2 h12.le) hr.2⟩
    rcases le_or_gt u u₁ with h | h <;> rcases le_or_gt v u₁ with h' | h'
    · rw [hle u h, hle v h'] at he'
      simpa using he'
    · exfalso
      rcases lt_or_ge v u₂ with hv | hv
      · linarith [(hlt v ⟨h', hv⟩).1, hy'.symm.trans (congrArg Prod.fst (hle u h))]
      · have := congrArg Prod.fst (hge v hv ▸ hle u h ▸ he')
        norm_num at this
    · exfalso
      rcases lt_or_ge u u₂ with hu' | hu'
      · linarith [(hlt u ⟨h, hu'⟩).1, hy'.trans (congrArg Prod.fst (hle v h'))]
      · have := congrArg Prod.fst (hge u hu' ▸ hle v h' ▸ he')
        norm_num at this
    · rcases lt_or_ge u u₂ with hu' | hu' <;> rcases lt_or_ge v u₂ with hv | hv
      · exact (strictMonoOn_edgeStep u₁ u₂).injOn ⟨h.le, hu'.le⟩ ⟨h'.le, hv.le⟩ hy'
      · linarith [(hlt u ⟨h, hu'⟩).2, hy'.trans (congrArg Prod.fst (hge v hv))]
      · linarith [(hlt v ⟨h', hv⟩).2, hy'.symm.trans (congrArg Prod.fst (hge u hu'))]
      · rw [hge u hu', hge v hv] at he'
        simpa using he'
  · exact abs_lt.2 ⟨hy₁ ▸ strictMonoOn_edgeStep u₁ u₂ (left_mem_Icc.2 h12.le)
      (Ioo_subset_Icc_self hu) hu.1, hy₂ ▸ strictMonoOn_edgeStep u₁ u₂ (Ioo_subset_Icc_self hu)
        (right_mem_Icc.2 h12.le) hu.2⟩
  · rcases le_or_gt u p with h | h
    · exact (le_abs.2 (Or.inr (by linarith [hleft u h])))
    rcases le_or_gt q u with h' | h'
    · exact le_abs.2 (Or.inl (hright u h'))
    · exact absurd (hmid u h.le h'.le) hu
  · rw [abs_le]
    rcases le_or_gt u p with h | h
    · obtain ⟨h1, h2⟩ := (hτle u hu).1 h
      constructor <;> linarith
    rcases le_or_gt q u with h' | h'
    · obtain ⟨h1, h2⟩ := (hτle u hu).2 h'
      constructor <;> linarith
    · show -ε ≤ τ u ∧ τ u ≤ ε
      rw [hmid u h.le h'.le]
      constructor <;> linarith
  · rcases le_or_gt u p with h | h
    · exact ⟨fun _ => ((hτle u hu).1 h).1,
        fun h0 : 0 ≤ y u => absurd h0 (not_le.2 (by linarith [hleft u h, hη.2]))⟩
    rcases le_or_gt q u with h' | h'
    · exact ⟨fun h0 : y u ≤ 0 => absurd h0 (not_le.2 (by linarith [hright u h', hη.2])),
        fun _ => ((hτle u hu).2 h').1⟩
    · exact ⟨fun _ => (hmid u h.le h'.le).ge, fun _ => (hmid u h.le h'.le).le⟩

end Manifold3.SeifertIsotopy.Thin
