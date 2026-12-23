/-
The bad times of a sequence of energy densities of bounded total energy.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ConcentrationPoints

/-!
# Bad times

Energy densities on the line whose energy on each interval is eventually at most `E` have a
subsequence with finitely many bad times: near every other time the energy is eventually small,
and at each bad time an energy `ε` concentrates along the whole subsequence, in every interval
around it.

## Main results

* `FarTopology.InstantonClosed.exists_eventually_concentrated`: along a subsequence every
  concentration point keeps its mass.
* `FarTopology.InstantonClosed.exists_badTimes`: the bad times.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

namespace FarTopology.InstantonClosed

/-- **Concentration along a whole subsequence.**  If there are finitely many concentration
points, then along a subsequence each of those which are left keeps its mass in every
neighbourhood. -/
theorem exists_eventually_concentrated {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : ℕ → Measure X) (ε : ℝ≥0∞) (hfin : (concentrationSet μ ε).Finite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (concentrationSet (fun n => μ (φ n)) ε).Finite ∧
      ∀ x ∈ concentrationSet (fun n => μ (φ n)) ε, ∀ U ∈ 𝓝 x,
        ∀ᶠ n in atTop, ε ≤ μ (φ n) U := by
  induction h : hfin.toFinset.card using Nat.strong_induction_on generalizing μ with
  | _ N ih =>
    by_cases hall : ∀ x ∈ concentrationSet μ ε, ∀ U ∈ 𝓝 x, ∀ᶠ n in atTop, ε ≤ μ n U
    · exact ⟨id, strictMono_id, hfin, hall⟩
    push Not at hall
    obtain ⟨x, hx, U, hU, hbad⟩ := hall
    obtain ⟨φ, hφ, hsmall⟩ := extraction_of_frequently_atTop hbad
    have hsub : concentrationSet (fun n => μ (φ n)) ε ⊆ concentrationSet μ ε :=
      concentrationSet_comp_subset hφ
    have hfin' := hfin.subset hsub
    have hxn : x ∉ concentrationSet (fun n => μ (φ n)) ε :=
      notMem_concentrationSet.2 ⟨U, hU, .of_forall hsmall⟩
    have hlt : hfin'.toFinset.card < N := h ▸ Finset.card_lt_card
      (Finite.toFinset_ssubset_toFinset.2 (hsub.ssubset_of_ne fun he => hxn (he ▸ hx)))
    obtain ⟨ψ, hψ, hψfin, hψall⟩ := ih _ hlt (fun n => μ (φ n)) hfin' rfl
    exact ⟨φ ∘ ψ, hφ.comp hψ, hψfin, hψall⟩

/-- **The bad times.**  Energy densities of eventual energy at most `E` on every interval have a
subsequence with finitely many bad times: off them the energy of short intervals is eventually at
most `ε`, and at each of them at least `ε` is in every interval around it. -/
theorem exists_badTimes {h : ℕ → ℝ → ℝ} (hc : ∀ n, Continuous (h n)) (h0 : ∀ n t, 0 ≤ h n t)
    {E ε : ℝ} (hε : 0 < ε) (hE : ∀ a b, a ≤ b → ∀ᶠ n in atTop, ∫ t in Icc a b, h n t ≤ E) :
    ∃ (φ : ℕ → ℕ) (T : Finset ℝ), StrictMono φ ∧
      (∀ a b, Disjoint (Icc a b) ↑T → ∃ r > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc a b,
        ∫ s in (t - r)..(t + r), h (φ n) s ≤ ε) ∧
      ∀ t ∈ T, ∀ δ > 0, ∀ᶠ n in atTop, ε ≤ ∫ s in Icc (t - δ) (t + δ), h (φ n) s := by
  set μ : ℕ → Measure ℝ := fun n => volume.withDensity fun t => ENNReal.ofReal (h n t)
  have hμ : ∀ n a b, μ n (Icc a b) = ENNReal.ofReal (∫ t in Icc a b, h n t) := fun n a b => by
    rw [withDensity_apply _ measurableSet_Icc, ofReal_integral_eq_lintegral_ofReal
      ((hc n).integrableOn_Icc) (ae_of_all _ (h0 n))]
  have hmass : ∀ k : ℕ, ∀ᶠ n in atTop, μ n (Ioo (-(k : ℝ)) k) ≤ ENNReal.ofReal E := fun k =>
    (hE _ _ (neg_le_self (Nat.cast_nonneg k))).mono fun n hn =>
      (measure_mono Ioo_subset_Icc_self).trans ((hμ n _ _).trans_le (ENNReal.ofReal_le_ofReal hn))
  obtain ⟨φ₁, hφ₁, hfin⟩ := exists_finite_concentrationSet μ (ENNReal.ofReal_pos.2 hε).ne'
  set C := concentrationSet (fun n => μ (φ₁ n)) (ENNReal.ofReal ε)
  have hfin : C.Finite := by
    by_contra hinf
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt (ENNReal.ofReal_pos.2 hε).ne'
      (ENNReal.ofReal_ne_top (r := E))
    obtain ⟨F, hF, rfl⟩ := Set.Infinite.exists_subset_card_eq hinf k
    obtain ⟨K, hK⟩ := exists_nat_gt (∑ x ∈ F, |x|)
    obtain ⟨hfin', hcard⟩ := hfin (Ioo (-(K : ℝ)) K) _ isOpen_Ioo ENNReal.ofReal_ne_top (hmass K)
    refine hk.not_ge (le_trans ?_ hcard)
    gcongr
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun x hx => ⟨hF hx, abs_lt.1 ?_⟩) hfin'
    exact (Finset.single_le_sum (f := fun y : ℝ => |y|) (fun _ _ => abs_nonneg _)
      hx).trans_lt hK
  obtain ⟨φ₂, hφ₂, hfin₂, hconc⟩ := exists_eventually_concentrated _ _ hfin
  refine ⟨φ₁ ∘ φ₂, hfin₂.toFinset, hφ₁.comp hφ₂, fun a b hd => ?_, fun t ht δ hδ => ?_⟩
  · rw [Finite.coe_toFinset] at hd
    obtain ⟨r, hr, hev⟩ := exists_radius_of_disjoint_concentrationSet isCompact_Icc hd
    refine ⟨r / 2, half_pos hr, hev.mono fun n hn t ht => ?_⟩
    have hle := (measure_mono (show Icc (t - r / 2) (t + r / 2) ⊆ Metric.ball t r from fun s hs =>
      Metric.mem_ball.2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]))
      ).trans (hn t ht).le
    rw [hμ, ENNReal.ofReal_le_ofReal_iff hε.le] at hle
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    exact hle
  · refine (hconc t (hfin₂.mem_toFinset.1 ht) _
      (Icc_mem_nhds (sub_lt_self t hδ) (lt_add_of_pos_right t hδ))).mono fun n hn => ?_
    rw [hμ] at hn
    exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_Icc
      fun s _ => h0 _ s)).1 hn

end FarTopology.InstantonClosed
