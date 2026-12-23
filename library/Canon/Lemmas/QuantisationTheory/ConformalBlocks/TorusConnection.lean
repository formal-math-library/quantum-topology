/-
The twisted connection on tori and the Lagrangian subgroup on which it is normalised.
-/
import Canon.TopologicalTheories.ConformalBlocks.FlatSections
import Canon.Lemmas.Bordism.SphereTorus.Glueing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.VacuaFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.SectionImage
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.Exists
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.Family
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.Curves
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.PeriodRatio
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Evaluation
import Canon.Lemmas.FurtherNotions.Ghost.Horizontal

/-!
# The Lagrangian subgroup in the twisted connection of tori

The exponent comparing the two circles of the torus with coordinate `ℓ t + 2 π i (s + k β t)` has
the real part `log (|P + 2 π i k| / 2 π)`, which depends on `k`.  By Rauch's formula a smooth path
from the torus of `k = 0` to that of `k = 1` has a time at which the projective connections
normalised on the two circles have different residues against a motion.  There the twisted
connection differs, at a level `K ≥ 1`, by a non-zero scalar, so covariant constancy for the one
subgroup excludes it for the other.

## Main results

* `QuantisationTheory.TorusConnection.exists_isFrameExponent_re`: the real part of the exponent.
* `QuantisationTheory.TorusConnection.exists_motion_residue_ne`: the connections differ.
* `QuantisationTheory.TorusConnection.exists_path_flatSections_eq_zero`: only the zero section is
  covariantly constant for both subgroups.
* `QuantisationTheory.TorusConnection.flatSections_torus_ne_bot`: the torus has non-zero flat
  sections.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface BordismB.ModularFunctor BordismB.SphereTorus
  FarTopology.ConformalBlocks FarTopology.PlumbedTorus Manifold.FlatTorus
open _root_.ModularFunctor (LabelSet)
open scoped Manifold ContDiff Real Topology
open Complex (I)

noncomputable section

namespace QuantisationTheory.TorusConnection

/-- **The exponent from the circle `B` to the circle `A`** of the torus with twist `k` has the
real part `log (|P + 2 π i k| / 2 π)`. -/
theorem exists_isFrameExponent_re (k : ℤ) :
    letI := surfaceChartedSpace k
    ∃ Λ, IsFrameExponent BordismB.flatTorus (Submodule.span ℤ {windingClassOne ℤ})
        (Submodule.span ℤ {windingClassTwo ℤ}) Λ ∧
      Λ.re = Real.log (‖cylinder k (pt 1 0) - cylinder k 0‖ / (2 * π)) := by
  let := surfaceChartedSpace k
  have hs : ∀ p, ContDiff ℝ ∞ (FarTopology.PlumbedTorus.segment p) := fun p =>
    contDiff_id.smul contDiff_const
  have hone : pathIntegral (differential k)
      (Manifold.FlatTorus.proj ∘ FarTopology.PlumbedTorus.segment (pt 1 0)) =
        cylinder k (pt 1 0) - cylinder k 0 := by
    rw [pathIntegral_differential (hs _)]
    simp [FarTopology.PlumbedTorus.segment]
  have htwo : pathIntegral (differential k)
      (Manifold.FlatTorus.proj ∘ FarTopology.PlumbedTorus.segment (pt 0 1)) = 2 * π * I := by
    rw [pathIntegral_differential (hs _)]
    simp [FarTopology.PlumbedTorus.segment, cylinder_apply, pt]
    ring
  have hsmul : ∀ γ : ℝ → BordismB.flatTorus.carrier,
      pathIntegral ((2 * π * I : ℂ)⁻¹ • differential k) γ =
        (2 * π * I : ℂ)⁻¹ * pathIntegral (differential k) γ := fun _ =>
    intervalIntegral.integral_const_mul _ _
  refine ⟨frameExponent (Matrix.of fun _ _ : Fin 1 =>
    (2 * π * I : ℂ)⁻¹ * (cylinder k (pt 1 0) - cylinder k 0)),
    IsPeriodRatio.isFrameExponent (torusStructure k)
      isIntegralLagrangian_flatTorus_span_windingClassOne
      isIntegralLagrangian_flatTorus_span_windingClassTwo
      ⟨fun _ => -windingClassOne ℤ, fun _ => windingClassTwo ℤ,
        fun _ => Manifold.FlatTorus.proj ∘ FarTopology.PlumbedTorus.segment (pt 0 1),
        fun _ => Manifold.FlatTorus.proj ∘ FarTopology.PlumbedTorus.segment (pt 1 0),
        fun _ => ((2 * π * I : ℂ)⁻¹) • differential k,
        linearIndependent_of_periodForm_ne_zero (y := windingClassTwo ℤ) ?_, span_range_neg _,
        linearIndependent_of_periodForm_ne_zero (y := windingClassOne ℤ) ?_,
        congrArg _ Set.range_const, fun _ => ⟨isDualLoop_segmentTwo, isDualLoop_segmentOne⟩,
        fun _ => Submodule.smul_mem _ _ (differential_mem_holomorphicForms k),
        fun i j => ⟨?_, ?_⟩⟩, ?_⟩
  · simp [periodForm_windingClassOne_windingClassTwo]
  · rw [periodForm_windingClassTwo_windingClassOne]
    norm_num
  · rw [Subsingleton.elim i j, if_pos rfl]
    exact (hsmul _).trans ((congrArg (_ * ·) htwo).trans
      (inv_mul_cancel₀ Complex.two_pi_I_ne_zero))
  · exact ((hsmul _).trans (congrArg (_ * ·) hone)).symm
  · rw [frameExponent, Matrix.det_fin_one, Matrix.of_apply, norm_mul, norm_inv,
      show ‖(2 * π * I : ℂ)‖ = 2 * π by simp [Real.pi_pos.le], Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, ← div_eq_inv_mul]
    ring

/-- The twist changes the size of the period over the first circle. -/
theorem norm_period_zero_lt :
    ‖cylinder 0 (pt 1 0) - cylinder 0 0‖ < ‖cylinder 1 (pt 1 0) - cylinder 1 0‖ := by
  have ht := twist_add_intCast 0 1
  have hp := potential_add_intCast 0 1
  norm_num at ht hp
  have h0 : cylinder 0 (pt 1 0) - cylinder 0 0 = (period : ℂ) := by
    simp [cylinder_apply, pt, hp]
  have h1 : cylinder 1 (pt 1 0) - cylinder 1 0 = (period : ℂ) + 2 * π * I := by
    simp [cylinder_apply, pt, hp, ht]
    ring
  rw [h0, h1, Complex.norm_real, Real.norm_of_nonneg period_pos.le]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  nlinarith [mul_pos Real.two_pi_pos Real.two_pi_pos]

variable (r' : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)))

/-- **The normalised projective connection depends on the Lagrangian subgroup**: on some smooth
path of tori, at some time, the connections normalised on the two circles have different residues
against the series of a motion. -/
theorem exists_motion_residue_ne :
    ∃ (c : ℝ → PointedCurve (markedTorusWith ∅ r') 1) (t : ℝ)
      (V : ∀ y : (markedTorusWith ∅ r').surface.carrier, TangentSpace (𝓡 2) y)
      (ℓ σ σ' : PointIndex (markedTorusWith ∅ r') 1 → LaurentSeries ℂ),
      PointedCurve.IsSmoothPath c ∧ PointedCurve.IsMotion c t V ℓ ∧
      IsNormalisedConnectionAt (c t) σ ∧
      (∀ i,
        letI := (c t).complexStructure.chartedSpace
        IsProjectiveConnectionSeries (markedTorusWith ∅ r').surface
          (Submodule.span ℤ {windingClassTwo ℤ}) ((c t).point i) ((c t).insertion.coord i) (σ' i)) ∧
      ∑ i, ((σ' i - σ i) * ℓ i).coeff (-1) ≠ 0 := by
  have hA := isIntegralLagrangian_flatTorus_span_windingClassTwo
  have hB := isIntegralLagrangian_flatTorus_span_windingClassOne
  set a := torusCurve r' 0
  obtain ⟨F, ha⟩ := PointedCurve.exists_isBasedAt a
  obtain ⟨b, hb', hb⟩ := PointedCurve.exists_based (S := markedTorusWith ∅ r') F (torusStructure 1)
  obtain ⟨c, hc, -, h0, h1⟩ := PointedCurve.exists_based_path F ha hb
  have hex : ∀ τ,
      letI := (c τ).complexStructure.chartedSpace
      ∃ Λ, IsFrameExponent (markedTorusWith ∅ r').surface (Submodule.span ℤ {windingClassOne ℤ})
        (Submodule.span ℤ {windingClassTwo ℤ}) Λ := fun τ => by
    obtain ⟨n, R, hR⟩ := exists_isPeriodRatio (c τ).complexStructure hB hA
    exact ⟨frameExponent R, IsPeriodRatio.isFrameExponent (c τ).complexStructure hB hA hR⟩
  choose Λ hΛ using hex
  by_contra hcon
  push Not at hcon
  have hd : ∀ t, HasDerivAt Λ 0 t := fun t => by
    obtain ⟨V, ℓ, hV⟩ := PointedCurve.exists_isMotion hc t
    obtain ⟨σ, hσ⟩ := exists_isNormalisedConnectionAt (c t)
    choose σ' hσ' using fun i => exists_isProjectiveConnectionSeries (c t).complexStructure hA
      ((c t).insertion.2 i).1 ((c t).insertion.2 i).2.1 ((c t).insertion.2 i).2.2
    have h := hasDerivAt_of_isFrameExponent hc hV hB hA hΛ
      (exists_isSmoothFormFamilyAt_unit_periods hc t hB) hσ hσ'
    rwa [hcon c t V ℓ σ σ' hc hV hσ hσ', mul_zero] at h
  have hconst := is_const_of_deriv_eq_zero (fun τ => (hd τ).differentiableAt)
    (fun τ => (hd τ).deriv) 1 0
  obtain ⟨Λ₀, hΛ₀, e₀⟩ := exists_isFrameExponent_re 0
  obtain ⟨Λ₁, hΛ₁, e₁⟩ := exists_isFrameExponent_re 1
  have u₀ : Λ 0 = Λ₀ := IsFrameExponent.unique (hΛ 0)
    ((h0 0 (by norm_num)).isFrameExponent hΛ₀)
  have u₁ : Λ 1 = Λ₁ := IsFrameExponent.unique (hΛ 1)
    ((h1 1 (by norm_num)).isFrameExponent (by rw [hb']; exact hΛ₁))
  have h := congrArg Complex.re (u₁.symm.trans (hconst.trans u₀))
  rw [e₀, e₁] at h
  have hpos : 0 < ‖cylinder 0 (pt 1 0) - cylinder 0 0‖ :=
    (norm_nonneg _).lt_of_ne fun e => by
      have hp := potential_add_intCast 0 1
      norm_num at hp
      rw [eq_comm, norm_eq_zero] at e
      simp [cylinder_apply, pt, hp, period_pos.ne'] at e
  exact (Real.log_lt_log (div_pos hpos Real.two_pi_pos)
    ((div_lt_div_iff_of_pos_right Real.two_pi_pos).2 norm_period_zero_lt)).ne h.symm

/-- The central charge of `sl(N)` at a positive level is not zero. -/
theorem centralCharge_ne_zero {N K : ℕ} (hN : 2 ≤ N) (hK : 0 < K) : centralCharge N K ≠ 0 := by
  have h1 : (K : ℂ) + N ≠ 0 := by exact_mod_cast (by omega : K + N ≠ 0)
  have h2 : (N : ℂ) ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (by
    exact_mod_cast (one_lt_pow₀ (by omega : 1 < N) two_ne_zero).ne')
  exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hK.ne') h2) h1

/-- **Flat sections know the Lagrangian subgroup**: at a positive level there is a smooth path of
tori on which the only covariantly constant section that also satisfies the law of the connection
normalised on the other circle is zero. -/
theorem exists_path_flatSections_eq_zero {N : ℕ} (hN : 2 ≤ N) {K : ℕ} (hK : 0 < K)
    (l : (markedTorusWith ∅ r').points → Weight N K) :
    ∃ (c : ℝ → PointedCurve (markedTorusWith ∅ r') 1) (t : ℝ)
      (V : ∀ y : (markedTorusWith ∅ r').surface.carrier, TangentSpace (𝓡 2) y)
      (ℓ σ' : PointIndex (markedTorusWith ∅ r') 1 → LaurentSeries ℂ),
      PointedCurve.IsSmoothPath c ∧ PointedCurve.IsMotion c t V ℓ ∧
      (∀ i,
        letI := (c t).complexStructure.chartedSpace
        IsProjectiveConnectionSeries (markedTorusWith ∅ r').surface
          (Submodule.span ℤ {windingClassTwo ℤ}) ((c t).point i) ((c t).insertion.coord i) (σ' i)) ∧
      ∀ Φ ∈ flatSections hN l,
        (∀ u, HasDerivAt (fun τ => Φ 1 (c τ) u)
          (Φ 1 (c t) (connectionOperator hN l ℓ σ' u)) t) → Φ = 0 := by
  obtain ⟨c, t, V, ℓ, σ, σ', hc, hV, hσ, hσ', hne⟩ := exists_motion_residue_ne r'
  refine ⟨c, t, V, ℓ, σ', hc, hV, hσ', fun Φ hΦ h => ?_⟩
  have hzero : Φ 1 (c t) = 0 := LinearMap.ext fun u => by
    have e := (h u).unique (hasDerivAt_of_mem_flatSections
      (markedTorusWith ∅ r').isIntegralLagrangian hΦ hc hV hσ u)
    simp only [connectionOperator, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_add, map_smul, smul_eq_mul] at e
    have hs : (centralCharge N K / 12 * ∑ i, ((σ' i - σ i) * ℓ i).coeff (-1)) * Φ 1 (c t) u = 0 := by
      simp only [sub_mul, HahnSeries.coeff_sub, Finset.sum_sub_distrib]
      linear_combination e
    exact (mul_eq_zero.1 hs).resolve_left
      (mul_ne_zero (div_ne_zero (centralCharge_ne_zero hN hK) (by norm_num)) hne)
  exact congrArg Subtype.val ((bijective_vacuumValue hN l (c t)).1
    (a₁ := ⟨Φ, hΦ⟩) (a₂ := 0) (Subtype.ext (hzero.trans rfl)))

/-- **The torus has flat sections other than zero**: it is glued from the sphere with two
marked points, whose vacua with dual labels form lines. -/
theorem flatSections_torus_ne_bot {N : ℕ} (hN : 2 ≤ N) {K : ℕ}
    (l : (markedTorusWith ∅ r').points → LevelLabel hN K) :
    flatSections hN (fun p => (l p).weight) ≠ ⊥ := by
  obtain ⟨V, e, -⟩ := exists_isVacuaIdentification_level hN K
  let r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)) := fun _ => planeRay 0
  let G := torusGlueing 0 ∅ r ∅ r' rfl (fun y => by simp) (fun y hy => absurd hy (by simp))
  have hne : northPoint 0 ∅ r ≠ southPoint 0 ∅ r := fun h =>
    north_ne_south (congrArg Subtype.val h)
  have hall : ∀ z : (markedPoleSphere 0 ∅ r).points,
      z = northPoint 0 ∅ r ∨ z = southPoint 0 ∅ r := fun z => by
    rcases (mem_points_markedPoleSphere 0 ∅ r).1 z.2 with hz | hz
    · rcases mem_poles.1 hz with hz | hz
      · exact Or.inl (Subtype.ext hz)
      · exact Or.inr (Subtype.ext hz)
    · exact absurd hz (Finset.notMem_empty _)
  let μ : LevelLabel hN K := LabelSet.one
  have h1 : Module.finrank ℂ
      (V.obj (MarkedSurface.Labeled.mk (markedPoleSphere 0 ∅ r) (G.label l μ))) = 1 :=
    (V.finrank_sphere_two _ _ (G.label l μ) _ _ hne hall).1
      (by rw [G.label_left, G.label_right, LabelSet.dual_dual])
  intro hbot
  have hs : Subsingleton (sectionSpace (MarkedSurface.Labeled.mk (markedTorusWith ∅ r') l)) :=
    Submodule.subsingleton_iff_eq_bot.2 hbot
  have hg : Subsingleton (V.obj (MarkedSurface.Labeled.mk (markedTorusWith ∅ r') l)) :=
    (e _).toEquiv.subsingleton
  obtain ⟨x, hx⟩ : ∃ x : V.obj (MarkedSurface.Labeled.mk (markedPoleSphere 0 ∅ r) (G.label l μ)),
      x ≠ 0 := by
    have := Module.nontrivial_of_finrank_eq_succ (n := 0) h1
    exact exists_ne 0
  classical
  have h0 := congrArg (V.glueIso G l) (Subsingleton.elim
    ((V.glueIso G l).symm (DirectSum.of _ μ x)) 0)
  rw [LinearEquiv.apply_symm_apply, map_zero] at h0
  exact hx (DirectSum.of_injective μ (h0.trans (map_zero _).symm))

end QuantisationTheory.TorusConnection

end
