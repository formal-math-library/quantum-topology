import Canon.Lemmas.SurfaceSubgroups.GoodPants.Correlation
import Canon.Lemmas.SurfaceSubgroups.GoodPants.Equidistribution
import Canon.Lemmas.SurfaceSubgroups.GoodPants.Slots

/-!
# Glued pants through every position of every good axis

For large `R` the weighted feet of the good pairs are equidistributed, so they glue to good pants,
with a foot within `ε / R` of any given position on the axis of any good cuff.

## Main results

* `Hyperbolic.GoodPants.exists_gluedPants_on_axis`: glued pants through a position on a good axis.
-/

open Complex Matrix MatrixGroups MeasureTheory Set Filter
open SurfaceSubgroups (GluedPants)

noncomputable section

namespace Hyperbolic.GoodPants

variable {Γ : Subgroup SL(2, ℂ)} [DiscreteTopology Γ] [CompactSpace (SL(2, ℂ) ⧸ Γ)] {R ρ : ℝ}

/-- The weighted feet of the good pairs are unfolded. -/
theorem isUnfolded_weightedFeet (H : IsPantsSetting Γ R ρ) (hρ : 0 < ρ) :
    IsUnfolded (weightedFeet H (plateau_nonneg ρ)) R (plateau ρ)
      (fun x => scaledTrace R (cuffRep x)) (axisBase H)
      (fun x => plateau ρ (scaledTrace R (cuffRep x))) :=
  fun x _ _ hr hφ => sum_weight_mul_tsum H (plateau_nonneg ρ)
    (fun _ => norm_sub_one_le_of_plateau_ne_zero hρ) hr hφ x

/-- **Glued pants through a position on a good axis.** For large `R` and every cuff `a` of trace
near `-e^R` with axis frame `g`, some good glued pants have a foot frame which, modulo `Γ`, is `g`
moved along the axis to within `ε / R` of any given position. -/
theorem exists_gluedPants_on_axis (hneg : -1 ∈ Γ)
    (htf : ∀ γ ∈ Γ, IsOfFinOrder γ → γ = 1 ∨ γ = -1) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀, ∀ R ≥ R₀, ∀ a g : SL(2, ℂ), a ∈ Γ →
      ‖scaledTrace R a - 1‖ ≤ min (ε / 8) (1 / 16) →
      (g⁻¹ * a * g).1 = !![-eigen (negTrace a), 0; 0, -(eigen (negTrace a))⁻¹] →
      ∀ z : ℂ, ∃ S : GluedPants Γ, S.IsGood R ε ∧
        ∃ (x : S.Slot) (w : ℂ), ‖w - z‖ ≤ ε / R ∧ S.frame x * (g * axisShift w)⁻¹ ∈ Γ := by
  let _ : MeasurableSpace SL(2, ℂ) := borel _
  have : BorelSpace SL(2, ℂ) := ⟨rfl⟩
  have := FrameFlow.locallyCompactSpace_G
  set ρ := min (ε / 4) (1 / 8) with hρdef
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ' : ρ ≤ 1 / 8 := min_le_right _ _
  obtain ⟨c, hc, hcle⟩ := exists_forall_le_abs_re (Γ := Γ)
  obtain ⟨R₁, hR₁⟩ := exists_isEquidistributed (μ := Measure.haar) (Γ := Γ)
    (hasCorrelationDecay _ Γ) hρ hρ' hc hε
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const (half_pos hε))
  refine ⟨max (max R₁ R₂) 10, fun R hR a g ha hva hg z => ?_⟩
  simp only [max_le_iff, ge_iff_le] at hR
  obtain ⟨⟨hR₁', hR₂'⟩, hR10⟩ := hR
  have H : IsPantsSetting Γ R ρ := ⟨hneg, htf, hR10, hρ'⟩
  set F := weightedFeet H (plateau_nonneg ρ) with hF
  obtain ⟨n, m, _, _, η, hη, hη', hdist, hsmall, hmass⟩ :=
    hR₁ R hR₁' F _ _ _ (fun x => ⟨le_axisPeriod_re H hcle x, norm_axisPeriod_le H x⟩)
      (fun x => plateau_nonneg ρ _)
      (fun x h => (norm_sub_one_le_of_plateau_ne_zero hρ h).trans (by linarith))
      (isUnfolded_weightedFeet H hρ)
  have hhalf : ‖scaledTrace R a - 1‖ ≤ ρ / 2 :=
    hva.trans (le_of_eq (by
      rw [hρdef, ← min_div_div_right (zero_le_two : (0 : ℝ) ≤ 2), div_div]; norm_num))
  let c₀ : GoodCuff Γ R ρ := ⟨a, ha, hhalf.trans (by linarith)⟩
  let x : CuffClass Γ R ρ := ⟦c₀⟧
  obtain ⟨γ, hγ, hγe⟩ : x.out ≈ c₀ := Quotient.mk_out c₀
  have hγe' : γ * cuffRep x * γ⁻¹ = a := hγe
  have hpos : 0 < F.mass x := hmass x (by
    have : scaledTrace R (cuffRep x) = scaledTrace R a := by rw [← hγe', scaledTrace_conj]
    show 0 < plateau ρ (scaledTrace R (cuffRep x))
    rw [this, plateau_eq_one hρ hhalf]
    exact one_pos)
  have hne := H.negTrace_ne c₀
  obtain ⟨z₀, hz₀⟩ := exists_eq_mul_axisShift hne.1 hne.2 hg (h := γ * axisBase H x) (by
    show ((γ * axisBase H x)⁻¹ * a * (γ * axisBase H x)).1 =
      !![-eigen (negTrace a), 0; 0, -(eigen (negTrace a))⁻¹]
    rw [← hγe', negTrace_conj, show (γ * axisBase H x)⁻¹ * (γ * cuffRep x * γ⁻¹) *
      (γ * axisBase H x) = (axisBase H x)⁻¹ * cuffRep x * axisBase H x by group]
    exact axisBase_spec H x)
  obtain ⟨s, hs, hws, j, k, hjk⟩ := exists_slot_near F (by linarith) hdist hpos (z - z₀)
  obtain ⟨S, hS, y, hy, -⟩ := F.exists_gluedPants hneg (R := R) (ε := ε)
    (fun s => (norm_weightedFeet_halfLength_sub_le H _ s).trans (by
      linarith [hR₂ R hR₂', min_le_left (ε / 4) (1 / 8)]))
    hη hη' hdist hsmall hws
  set τ := F.period x
  refine ⟨S, hS, y, z₀ + (F.position s + j * τ + k * (2 * Real.pi * I)), ?_, ?_⟩
  · rw [show z₀ + (F.position s + j * τ + k * (2 * Real.pi * I)) - z =
      F.position s + j * τ + k * (2 * Real.pi * I) - (z - z₀) by ring]
    refine hjk.trans ((add_le_add ?_ ?_).trans (hsmall x))
    all_goals
      rw [div_eq_mul_inv, div_eq_mul_inv]
      gcongr
      linarith [inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) n),
        inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) m)]
  · rw [hy, ← axisShift_mul_axisShift, ← mul_assoc g, ← hz₀]
    show axisBase H (slotAxis s) * axisShift (slotPosition H s) * _ ∈ Γ
    have hs' : slotAxis s = x := hs
    set b := axisBase H x
    have hlat : b * axisShift (-(j * τ + k * (2 * Real.pi * I))) * b⁻¹ ∈ Γ :=
      ((axisPeriod_spec H x).2.2.2 _).2 ⟨-j, -k, by rw [show axisPeriod H x = τ from rfl]; push_cast; ring⟩
    rw [hs', show b * axisShift (slotPosition H s) *
        (γ * b * axisShift (F.position s + j * τ + k * (2 * Real.pi * I)))⁻¹ =
      b * axisShift (-(j * τ + k * (2 * Real.pi * I))) * b⁻¹ * γ⁻¹ by
        rw [show F.position s + j * τ + k * (2 * Real.pi * I) =
            j * τ + k * (2 * Real.pi * I) + slotPosition H s by
              rw [add_comm _ (slotPosition H s), add_assoc]; rfl,
          ← axisShift_mul_axisShift, ← axisShift_inv]
        group]
    exact Γ.mul_mem hlat (Γ.inv_mem hγ)

end Hyperbolic.GoodPants
