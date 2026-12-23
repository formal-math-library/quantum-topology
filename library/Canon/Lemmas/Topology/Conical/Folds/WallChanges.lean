import Canon.Lemmas.Topology.Conical.ExtendedStructures
import Canon.Lemmas.Topology.Conical.Folds.WallBasics
import Canon.Lemmas.Topology.Conical.RadialLimits

/-!
# The basics at a wall are compatible

The parametrisation of an open mapping cylinder by the basic at a wall is a conically smooth chart
off its cone-locus.  Along the cone-locus the changes between two such parametrisations are smooth,
because they have radial derivatives.

## Main results

* `Topology.Fold.isChartNear_wallBasic`: off the cone-locus.
* `Topology.Fold.conicallyContDiffAlong_change`: along the cone-locus.
-/

open Set Filter Topology
open scoped NNReal ContDiff

noncomputable section

namespace Topology.Fold

section Charts

variable {n : ℕ} {M : Type} {T Λ : ConicallySmoothStratifiedSpace} {ι : T.carrier → M} {η : ℝ}
  {κ : (EuclideanSpace ℝ (Fin n) × ℝ) × Λ.carrier → T.carrier} {γ : EuclideanSpace ℝ (Fin n) → M}

/-- **The basic at a wall is a chart off the cone-locus**, if the product `E × ℝ × Λ` has the charts
of `Λ`. -/
theorem isChartNear_wallBasic (hκ : ∀ χ ∈ Λ.charts, ∀ (N : ℕ) (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) × ℝ) × EuclideanSpace ℝ (Fin χ.dim)),
    (⟨N, χ.link, χ.str, fun z => κ ((e z.1).1, χ.map ((e z.1).2, z.2))⟩ :
      BasicChart ConicallySmoothStructure T.toStratifiedSpace) ∈ T.charts)
    {z : EuclideanSpace ℝ (Fin n) × OpenCone Λ.carrier} (hz : z ∈ basicPart n Λ.carrier η)
    (hz' : z.2 ≠ OpenCone.apex) : IsChartNear ι Λ.str (wallBasic η γ (ι ∘ κ)) z := by
  obtain ⟨u, a⟩ := z
  obtain ⟨c, x, hc, rfl⟩ := (OpenCone.eq_apex_or_eq_mk a).resolve_left hz'
  obtain ⟨χ, hχ, ⟨v, l⟩, rfl⟩ := Λ.str.exists_mem_range_map x
  have := Λ.str.compactSpace_link hχ
  have hη : 0 < η := (norm_nonneg u).trans_lt hz.1
  let e : EuclideanSpace ℝ (Fin (n + 1 + χ.dim)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) × ℝ) × EuclideanSpace ℝ (Fin χ.dim) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 hc
  have hσ : χ.coneChart (EuclideanSpace ℝ (Fin n)) ((u, Real.log c, v), l) =
      (u, OpenCone.mk c (χ.map (v, l))) := by
    simp [BasicChart.coneChart, Real.exp_log hc']
  rw [← hσ, ← isChartNear_comp_iff (Λ.str.isSmoothOpenEmbedding_coneChart hχ)]
  let B : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin χ.dim)) :=
    {q | ‖q.1‖ < η ∧ Real.exp q.2.1 < η}
  have hB : IsOpen B := (isOpen_lt (by fun_prop) continuous_const).and
    (isOpen_lt (by fun_prop) continuous_const)
  have hs {q} (hq : q ∈ B) :
      stretch η (unstretch η (q.1, Real.exp q.2.1)) = (q.1, Real.exp q.2.1) :=
    stretch_unstretch (x := (q.1, Real.exp q.2.1)) hq.1 (Real.exp_pos _) hq.2
  refine ⟨_, hκ χ hχ _ e, Prod.fst ⁻¹' B,
    fun y => (e.symm (unstretch η (y.1.1, Real.exp y.1.2.1), y.1.2.2), y.2),
    fun y => (((stretch η (e y.1).1).1, Real.log (stretch η (e y.1).1).2, (e y.1).2), y.2),
    hB.preimage continuous_fst, ⟨hz.1, ?_⟩, ?_, ?_, fun y hy => ⟨?_, ?_⟩⟩
  · simpa [Real.exp_log hc'] using hz.2
  · have h₁ : ContDiffOn ℝ ∞ (fun q => unstretch η (q.1, Real.exp q.2.1)) B :=
      contDiffOn_unstretch.comp (by fun_prop) fun q hq => ⟨hq.1, Real.exp_pos _, hq.2⟩
    have h₂ : ContDiffOn ℝ ∞ (fun q => (unstretch η (q.1, Real.exp q.2.1), q.2.2)) B :=
      h₁.prodMk (by fun_prop)
    exact Conical.smoothOn_base χ.str hB (e.symm.contDiff.comp_contDiffOn h₂) fun y hy => hy
  · have h₁ : ContDiff ℝ ∞ fun q => stretch η (e q).1 :=
      (contDiff_stretch η).comp e.contDiff.fst
    refine Conical.smoothOn_base χ.str isOpen_univ (u := fun q => ((stretch η (e q).1).1,
      Real.log (stretch η (e q).1).2, (e q).2)) (ContDiff.contDiffOn ?_) (mapsTo_univ _ _)
    exact h₁.fst.prodMk ((h₁.snd.log fun q => (stretch_mem hη _).2.1.ne').prodMk e.contDiff.snd)
  · have h₁ : 0 < (Real.exp y.1.2.1).toNNReal := Real.toNNReal_pos.2 (Real.exp_pos _)
    simp only [Function.comp_apply, BasicChart.coneChart, wallBasic_mk _ h₁,
      Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact congrArg (fun q => ι (κ (q.1, χ.map (q.2, y.2)))) (e.apply_symm_apply _)
  · simp only [e.apply_symm_apply, hs hy, Real.log_exp]

end Charts

variable {n : ℕ} {M N V' Λ Λ' : Type} [TopologicalSpace M] [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [TopologicalSpace Λ] [TopologicalSpace Λ']
  {η η' : ℝ}

/-- The changes between two basics at a wall are smooth along the cone-locus. -/
theorem conicallyContDiffAlong_change [CompactSpace Λ] [LocallyConnectedSpace Λ] [CompactSpace Λ']
    [T2Space Λ'] {ψ : EuclideanSpace ℝ (Fin n) × OpenCone Λ → M}
    {ψ' : EuclideanSpace ℝ (Fin n) × OpenCone Λ' → M}
    (hψ : IsOpenEmbedding ((basicPart n Λ η).domRestrict ψ))
    (hψ' : IsOpenEmbedding ((basicPart n Λ' η').domRestrict ψ')) {Φ : M → N}
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × OpenCone Λ → N}
    {D' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × OpenCone Λ' → N}
    (hD : HasRadialDeriv (basicPart n Λ η) (Φ ∘ ψ) D)
    (hD' : HasRadialDeriv (basicPart n Λ' η') (Φ ∘ ψ') D')
    (hfin : ∀ u, ‖u‖ < η' → ∀ m, {w | D' u w = m}.Finite)
    {c c' : EuclideanSpace ℝ (Fin n) → V'} {v' : V' → EuclideanSpace ℝ (Fin n)}
    (hc : ContDiffOn ℝ ∞ c (Metric.ball 0 η)) (hv' : ContDiffOn ℝ ∞ v' (c' '' Metric.ball 0 η'))
    (hcv' : ∀ u, ‖u‖ < η' → v' (c' u) = u)
    (hcc : ∀ u, ‖u‖ < η → ∀ z ∈ basicPart n Λ' η', ψ' z = ψ (u, OpenCone.apex) →
      z.2 = OpenCone.apex ∧ c' z.1 = c u)
    {g : EuclideanSpace ℝ (Fin n) × OpenCone Λ → EuclideanSpace ℝ (Fin n) × OpenCone Λ'}
    (hg : ∀ z ∈ basicPart n Λ η, ψ z ∈ ψ' '' basicPart n Λ' η' →
      g z ∈ basicPart n Λ' η' ∧ ψ' (g z) = ψ z) (k : ℕ) :
    ConicallyContDiffAlong k (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      {z ∈ basicPart n Λ η | ψ z ∈ ψ' '' basicPart n Λ' η'} g := by
  let U := {z ∈ basicPart n Λ η | ψ z ∈ ψ' '' basicPart n Λ' η'}
  have hr : range ((basicPart n Λ' η').domRestrict ψ') = ψ' '' basicPart n Λ' η' :=
    range_domRestrict _ _
  have hU : IsOpen U := by
    have h := isOpen_basicPart.isOpenMap_subtype_val _ (hψ'.isOpen_range.preimage hψ.continuous)
    rw [hr] at h
    convert h using 1
    exact Set.ext fun z => ⟨fun h => ⟨⟨z, h.1⟩, h.2, rfl⟩, fun ⟨w, h, e⟩ => e ▸ ⟨w.2, h⟩⟩
  have hl (u) (hu : (u, OpenCone.apex) ∈ U) : c u ∈ c' '' Metric.ball 0 η' ∧
      g (u, OpenCone.apex) = (v' (c u), OpenCone.apex) := by
    obtain ⟨h₁, h₂⟩ := hg _ hu.1 hu.2
    obtain ⟨h₃, h₄⟩ := hcc u hu.1.1 _ h₁ h₂
    refine ⟨⟨_, by simpa using h₁.1, h₄⟩, Prod.ext ?_ h₃⟩
    rw [← h₄, hcv' _ h₁.1]
  refine ConicallyContDiffAlong.of_hasRadialDeriv hU isOpen_basicPart (ψ := Φ ∘ ψ)
    (ψ' := Φ ∘ ψ') (A := D) (A' := D') (fun x hx => ?_) hD' (fun p hp => hfin p hp.1) ?_
    (fun z hz => (hg z hz.1 hz.2).1) (fun z hz => congrArg Φ (hg z hz.1 hz.2).2)
    (f := fun u => v' (c u)) ?_ (fun u hu => (hl u hu).2) k
  · exact (hD x hx.1).mono_left (nhdsWithin_mono _ fun q hq => ⟨hq.1, hq.2.1.1, hq.2.2.1⟩)
  · have h₁ : Continuous (U.domRestrict ψ) :=
      hψ.continuous.comp (continuous_inclusion (show U ⊆ _ from sep_subset _ _))
    have h₂ : Continuous fun z : U => (⟨g z, (hg z z.2.1 z.2.2).1⟩ : basicPart n Λ' η') :=
      hψ'.toIsEmbedding.continuous_iff.2 (h₁.congr fun z => (hg z z.2.1 z.2.2).2.symm)
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp h₂)
  · exact hv'.comp (hc.mono fun u hu => by simpa using hu.1.1) fun u hu => (hl u hu).1

end Topology.Fold

end
