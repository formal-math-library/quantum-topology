/-
Moving spaces of functions on a holomorphic family of pointed curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.HolomorphicExtension
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Vacua

/-!
# Functions on holomorphic families along the real line

On a holomorphic family of pointed curves the expansions of a family of functions holomorphic in
the parameter have coefficients holomorphic in the parameter, so they are analytic families of
series along the real line.  With the normalised families this gives, on an interval round each
real parameter, function families of class `C^ω` through every expansion and up to finitely many
polar parts through every monomial.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsFunctionFamily.exists_analyticFamily`.
* `FarTopology.ConformalBlocks.PointedCurve.IsHolomorphicFamily.exists_hasFunctionFamilies`.
-/

noncomputable section

open Set Filter Metric HahnSeries BordismB CFT StableMappingClass.Moduli
open scoped Topology Manifold ContDiff

attribute [local instance 1100] HahnSeries.instAlgebra

namespace FarTopology.ConformalBlocks

/-- The series of a sum of negative powers. -/
def polarSeries {n : ℕ} : (Fin n → ℂ) →ₗ[ℂ] LaurentSeries ℂ :=
  Fintype.linearCombination ℂ fun k : Fin n => single (-(k.1 + 1 : ℤ)) (1 : ℂ)

namespace PointedCurve

variable {S : MarkedSurface} {m : ℕ}

/-- The series of a sum of negative powers expands it. -/
theorem isExpansionAtZero_polarSeries {n : ℕ} (a : Fin n → ℂ) :
    (polarSeries a).IsExpansionAtZero (polarValue a) := by
  refine (LaurentSeries.isExpansionAtZero_sum_smul Finset.univ a
    (fun k : Fin n => single (-(k.1 + 1 : ℤ)) (1 : ℂ)) (fun k s => (s ^ (k.1 + 1))⁻¹) fun k _ => ?_)
  refine (LaurentSeries.isExpansionAtZero_monomial _ (1 : ℂ)).of_eventuallyEq (.of_forall fun s => ?_)
  show 1 * s ^ (-(k.1 + 1 : ℤ)) = (s ^ (k.1 + 1))⁻¹
  rw [one_mul, ← zpow_natCast, ← zpow_neg]
  push_cast
  rfl

variable {C₀ : ComplexStructure S.surface} {c : ℂ → PointedCurve S m} {U : Set ℂ}
  {N : PointIndex S m → ℕ} {f : ℂ → S.surface.carrier → ℂ}

/-- **The expansions of a family of functions holomorphic in the parameter** are analytic families
of series along the real line. -/
theorem IsFunctionFamily.exists_analyticFamily (hc : IsHolomorphicFamily c C₀ U)
    (hf : IsFunctionFamily c U N f) (hh : IsHolomorphicInParameter c U f) {J : Set ℝ}
    (hJ : ∀ t ∈ J, (t : ℂ) ∈ U) :
    ∃ φ ∈ functionFamilies ω J (fun t : ℝ => (c t).insertion.expansions),
      ∀ t ∈ J, ∀ i, (φ t i).IsExpansionAtZero fun s => f t ((c t).coordInv i s) := by
  obtain ⟨φ, hφ, hφe, hφm⟩ := hf.exists_seriesFamily hc.isOpen
  refine ⟨fun t : ℝ => φ t, ⟨fun i => ⟨fun k => ?_, ?_⟩, fun t ht => hφm _ (hJ t ht)⟩,
    fun t ht => hφe _ (hJ t ht)⟩
  · refine (contDiffOn_ofReal_of_wirtingerBar hc.isOpen
      (((hφ i).1 k).differentiableOn (by simp)) fun p hp => ?_).mono hJ
    obtain ⟨ψ, -, hψe, hψk⟩ := hf.paramDbar_mem_expansions hc hφe hp
    have h0 : ψ i = 0 := by
      refine LaurentSeries.IsExpansionAtZero.eq_zero_series ((hψe i).of_eventuallyEq ?_)
      obtain ⟨V, -, hpV, r, hr, hdisc⟩ := hc.isSmoothFamily.exists_punctured_discs p
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)]
        with s (hs0 : s ≠ 0) hs
      exact (wirtinger_of_differentiableAt (hh p hp _ ((hdisc p hpV i s hs).2.2 hs0))).2
    rw [← hψk i k, h0, coeff_zero]
  · obtain ⟨b, hb⟩ := (hφ i).2
    exact ⟨b, fun t => hb t⟩

/-- **Moving spaces of functions**: on an interval round each real parameter of a holomorphic
family the expansions of the functions regular off the points move in analytic families. -/
theorem IsHolomorphicFamily.exists_hasFunctionFamilies [DecidableEq (PointIndex S m)]
    (hc : IsHolomorphicFamily c C₀ U) {t₀ : ℝ} (ht : (t₀ : ℂ) ∈ U) :
    ∃ δ > 0, HasFunctionFamilies ω (ball t₀ δ) fun t : ℝ => (c t).insertion.expansions := by
  obtain ⟨d, r, e, V, hV, htV, hVU, h⟩ := hc.exists_normalisedFamilies ht
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hV.preimage Complex.continuous_ofReal) t₀ htV
  have hcV := hc.mono hV hVU
  refine ⟨δ, hδ, fun t htJ f hf => ?_, ?_⟩
  · obtain ⟨g, hg, hge⟩ := hf
    set N : PointIndex S m → ℕ := fun i => max d (-(f i).order).toNat
    have hG : ∀ i, ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
        ∀ᶠ s in 𝓝[≠] (0 : ℂ), g ((c t).coordInv i s) = G s / s ^ N i := fun i => by
      obtain ⟨G, hG, hgG, -⟩ := (hge i).exists_eq_zpow_mul (N := -(N i : ℤ)) fun n hn =>
        HahnSeries.coeff_eq_zero_of_lt_order (by simp only [N] at hn; omega)
      refine ⟨G, hG, hgG.mono fun s hs => ?_⟩
      rw [div_eq_inv_mul, ← zpow_natCast, ← zpow_neg]
      exact hs
    choose G hGa hGe using hG
    choose a A hA hAe using fun i => exists_eq_sum_add (hGa i) (N i)
    obtain ⟨F, β, hF, hFh, -, -, hFp⟩ := h N (fun i => le_max_left _ _) a g
    obtain ⟨φ, hφ, hφe⟩ := hF.exists_analyticFamily hcV hFh hball
    refine ⟨φ, hφ, funext fun i => (hφe t htJ i).eq_series ((hge i).of_eventuallyEq ?_)⟩
    obtain ⟨W, -, htW, ρ, hρ, hdisc⟩ := hc.isSmoothFamily.exists_punctured_discs (t : ℂ)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hρ)]
      with s (hs0 : s ≠ 0) hs
    refine (hFp t (hball htJ) (fun y hy => hg y hy) (fun j => ⟨A j, hA j, ?_⟩)
      ((hdisc t htW i s hs).2.2 hs0)).symm
    filter_upwards [hGe j, hAe j] with u h1 h2
    rw [h1, h2, polarValue_apply]
  · let L : PointIndex S m → (Fin r → ℂ) →ₗ[ℂ] LaurentSeries ℂ := fun i =>
      polarSeries ∘ₗ LinearMap.proj i ∘ₗ e
    refine ⟨r, fun l i => L i (Pi.single l 1), fun l => ?_, fun p => ?_⟩
    · show (fun i => L i (Pi.single l 1)) ∈ _
      rw [show (fun i => L i (Pi.single l 1)) = ∑ i, Pi.single i (L i (Pi.single l 1)) from
        (Finset.univ_sum_single _).symm]
      refine sum_mem fun i _ => ?_
      rw [show L i (Pi.single l 1) = ∑ k, e (Pi.single l 1) i k • single (-(k.1 + 1 : ℤ)) (1 : ℂ)
        from rfl, ← LinearMap.single_apply ℂ, map_sum]
      refine sum_mem fun k _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, k.1), rfl⟩)
    · obtain ⟨i₀, k⟩ := p
      set N : PointIndex S m → ℕ := fun _ => max d (k + 1)
      let k' : Fin (max d (k + 1)) := ⟨k, lt_max_of_lt_right k.lt_succ_self⟩
      let a : ∀ i, Fin (N i) → ℂ := Pi.single i₀ (Pi.single k' 1)
      obtain ⟨F, β, hF, hFh, hβ, hpol, -⟩ := h N (fun i => le_max_left _ _) a 0
      obtain ⟨φ, hφ, hφe⟩ := hF.exists_analyticFamily hcV hFh hball
      refine ⟨φ, hφ, fun t => β t, ((hβ.contDiffOn hV).restrict_scalars ℝ).comp
        Complex.ofRealCLM.contDiff.contDiffOn hball, fun t htJ i n hn => ?_⟩
      obtain ⟨A, hA, hAe⟩ := hpol t (hball htJ) i
      obtain ⟨cA, hcA, hcA0⟩ := LaurentSeries.exists_isExpansionAtZero_of_analyticAt hA
      have hφ' : φ t i = polarSeries (a i) + polarSeries (e (β t) i) + cA :=
        (hφe t htJ i).eq_series ((((isExpansionAtZero_polarSeries _).add_series
          (isExpansionAtZero_polarSeries _)).add_series hcA).of_eventuallyEq
            (hAe.mono fun s hs => hs.symm))
      have hmono : polarSeries (a i) = InsertionData.polarMonomial (i₀, k) i := by
        by_cases hi : i = i₀
        · subst hi
          simp [a, polarSeries, InsertionData.polarMonomial, k']
        · simp [a, InsertionData.polarMonomial, Pi.single_eq_of_ne hi]
      have hlin : ∑ l, β t l • L i (Pi.single l 1) = polarSeries (e (β t) i) := by
        conv_rhs => rw [show polarSeries (e (β t) i) = L i (β t) from rfl,
          pi_eq_sum_univ' (β t), map_sum]
        simp only [map_smul]
      rw [Pi.sub_apply, Pi.sub_apply, Finset.sum_apply]
      simp only [Pi.smul_apply]
      rw [hφ', hmono, hlin]
      simpa [add_sub_assoc, sub_add] using hcA0 n hn

end PointedCurve

end FarTopology.ConformalBlocks

end
