/-
Discs are cells.
-/
import Canon.Lemmas.Supplements.TuraevViro.Circles
import Canon.Lemmas.Supplements.TuraevViro.TubeSpaces
import Mathlib.Analysis.Complex.Circle

/-!
# The discs of a space with discs

A disc that is glued to a circle is a cell: polar coordinates map the square onto it, and the
boundary of the square onto the circle.
-/

open Set Function Topology Metric

namespace Supplements.Tubes

/-- Polar coordinates on the square. -/
theorem exists_polar : ∃ P : Circle × unitInterval → Fin 2 → ℝ, Continuous P ∧
    SurjOn P univ (closedBall 0 1) ∧ (∀ q, ‖P q‖ = q.2) ∧
      ∀ q q', P q = P q' → q.2 = 0 ∨ q = q' := by
  let v : Circle → Fin 2 → ℝ := fun z => ![(z : ℂ).re, (z : ℂ).im]
  have hv : ∀ z, 0 < ‖v z‖ := fun z => norm_pos_iff.2 fun h =>
    z.coe_ne_zero (Complex.ext (congrFun h 0) (congrFun h 1))
  have hvc : Continuous v := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
  have hn : ∀ q : Circle × unitInterval, ‖((q.2 : ℝ) / ‖v q.1‖) • v q.1‖ = q.2 := fun q => by
    rw [norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ (hv q.1).ne',
      Real.norm_of_nonneg q.2.2.1]
  have hz : ∀ {a b : ℝ} {z w : Circle}, 0 < a → 0 < b → a • v z = b • v w → z = w := by
    intro a b z w ha hb h
    have h1 : (a : ℂ) * z = b * w := by
      refine Complex.ext ?_ ?_
      · simpa [v] using congrFun h 0
      · simpa [v] using congrFun h 1
    have h2 := congrArg norm h1
    simp only [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le] at h2
    rw [h2] at h1
    exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hb.ne') h1)
  refine ⟨fun q => ((q.2 : ℝ) / ‖v q.1‖) • v q.1, ?_, fun x hx => ?_, hn, fun q q' h => ?_⟩
  · exact ((continuous_subtype_val.comp continuous_snd).div (hvc.comp continuous_fst).norm
      fun q => (hv q.1).ne').smul (hvc.comp continuous_fst)
  · rcases eq_or_ne x 0 with rfl | h0
    · exact ⟨(1, 0), mem_univ _, by simp⟩
    · let w : ℂ := ⟨x 0, x 1⟩
      have hw : 0 < ‖w‖ := norm_pos_iff.2 fun h => h0 (by
        ext i
        fin_cases i
        · exact congrArg Complex.re h
        · exact congrArg Complex.im h)
      let z : Circle := ⟨w / ‖w‖, mem_sphere_zero_iff_norm.2 (by simp [hw.ne'])⟩
      have hvz : v z = ‖w‖⁻¹ • x := by
        ext i
        fin_cases i
        · exact (Complex.div_ofReal_re w ‖w‖).trans (div_eq_inv_mul _ _)
        · exact (Complex.div_ofReal_im w ‖w‖).trans (div_eq_inv_mul _ _)
      refine ⟨(z, ⟨‖x‖, norm_nonneg x, mem_closedBall_zero_iff.1 hx⟩), mem_univ _, ?_⟩
      have hx0 := norm_ne_zero_iff.2 h0
      have h1 : ‖x‖ / (‖w‖⁻¹ * ‖x‖) * ‖w‖⁻¹ = 1 := by field_simp
      simp only [hvz, norm_smul, norm_inv, norm_norm, smul_smul, h1, one_smul]
  · have h2 : (q.2 : ℝ) = q'.2 := (hn q).symm.trans ((congrArg norm h).trans (hn q'))
    refine or_iff_not_imp_left.2 fun h0 => ?_
    have h0 := unitInterval.coe_pos.2 (unitInterval.pos_iff_ne_zero.2 h0)
    exact Prod.ext (hz (div_pos h0 (hv _)) (div_pos (h2 ▸ h0) (hv _)) h) (Subtype.ext h2)

/-- A disc is a cell with its boundary in the circles. -/
theorem exists_disc_map {X N ι : Type} [TopologicalSpace X] [TopologicalSpace N]
    [TopologicalSpace ι] [DiscreteTopology ι] {c : N → X} (hi : Injective c)
    (e : ι × Circle ≃ₜ N) (y : N) :
    ∃ φ : (Fin 2 → ℝ) → WithDiscs c, ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (ball 0 1) ∧
      φ '' ball 0 1 = Quot.mk _ '' (openDisc y) ∧
        ∀ x ∈ sphere (0 : Fin 2 → ℝ) 1, ∃ y', φ x = Quot.mk _ (.inl (c y')) := by
  obtain ⟨P, hP, hPs, hPn, hPi⟩ := exists_polar
  let ψ : Circle × unitInterval → WithDiscs c :=
    fun q => Quot.mk _ (.inr (e ((e.symm y).1, q.1), q.2))
  have hψ : Continuous ψ := continuous_quot_mk.comp (continuous_inr.comp
    ((e.continuous.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd))
  have hψi : ∀ q q', ψ q = ψ q' ↔ P q = P q' := by
    refine fun q q' => (mk_inr_eq_inr hi).trans ⟨?_, fun h => ?_⟩
    · rintro ⟨h, h' | ⟨h0, -⟩⟩
      · exact congrArg P (Prod.ext (congrArg Prod.snd (e.injective h')) h)
      · rw [norm_eq_zero.1 ((hPn q).trans (congrArg Subtype.val h0)),
          norm_eq_zero.1 ((hPn q').trans (congrArg Subtype.val (h.symm.trans h0)))]
    · refine ⟨Subtype.ext ((hPn q).symm.trans ((congrArg norm h).trans (hPn q'))), ?_⟩
      rcases hPi q q' h with h0 | rfl
      · exact .inr ⟨h0, (component_eq_iff e).2 (by simp)⟩
      · exact .inl rfl
  let φ : (Fin 2 → ℝ) → WithDiscs c := fun x => ψ (invFun P x)
  have hφ : ∀ q, φ (P q) = ψ q := fun q => (hψi _ _).2 (invFun_eq ⟨q, rfl⟩)
  refine ⟨φ, continuousOn_iff_continuous_domRestrict.2 ?_, fun x hx x' hx' h => ?_, ?_,
    fun x hx => ?_⟩
  · let P' : Circle × unitInterval → closedBall (0 : Fin 2 → ℝ) 1 :=
      fun q => ⟨P q, mem_closedBall_zero_iff.2 ((hPn q).trans_le q.2.2.2)⟩
    have hP' : Continuous P' := hP.subtype_mk _
    have hq : IsQuotientMap P' := hP'.isClosedMap.isQuotientMap hP' fun x =>
      (hPs x.2).imp fun q hq => Subtype.ext hq.2
    exact hq.continuous_iff.2 (hψ.congr fun q => (hφ q).symm)
  · obtain ⟨q, -, rfl⟩ := hPs (ball_subset_closedBall hx)
    obtain ⟨q', -, rfl⟩ := hPs (ball_subset_closedBall hx')
    rw [hφ, hφ] at h
    exact (hψi q q').1 h
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨q, -, rfl⟩ := hPs (ball_subset_closedBall hx)
      refine ⟨_, ⟨_, ⟨?_, ?_⟩, rfl⟩, (hφ q).symm⟩
      · exact ConnectedComponents.coe_eq_coe'.1 ((component_eq_iff e).2 (by simp))
      · exact unitInterval.coe_lt_one.1 ((hPn q).symm.trans_lt (mem_ball_zero_iff.1 hx))
    · rintro _ ⟨_, ⟨⟨y', t⟩, ⟨hy, ht⟩, rfl⟩, rfl⟩
      refine ⟨P ((e.symm y').2, t), ?_, (hφ _).trans ?_⟩
      · exact mem_ball_zero_iff.2 ((hPn _).trans_lt (unitInterval.coe_lt_one.2 ht))
      · have h := (component_eq_iff e).1 (ConnectedComponents.coe_eq_coe'.2 hy)
        simp only [ψ, ← h, Prod.mk.eta, e.apply_symm_apply]
  · obtain ⟨q, -, rfl⟩ := hPs (sphere_subset_closedBall hx)
    refine ⟨e ((e.symm y).1, q.1), (hφ q).trans (Eq.symm (mk_inl_eq_inr.2 ⟨?_, rfl⟩))⟩
    exact Subtype.ext ((hPn q).symm.trans (mem_sphere_zero_iff_norm.1 hx))

end Supplements.Tubes
