/-
The quotient map to the moduli space.
-/
import Canon.Lemmas.SeibergWitten.Four.Gauge.Invariance
import Canon.Lemmas.SeibergWitten.Four.SmoothTopology
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The topology of the moduli space

Gauge transformations act continuously, so the maps from the solutions to the moduli space and
from the irreducible solutions to its irreducible part are open quotient maps.  On a closed
manifold the configurations are second countable, hence so are both spaces.

## Main results

* `Manifold.SpincStructureFour.Configuration.continuous_gaugeTransform`.
* `Manifold.SpincStructureFour.isOpenQuotientMap_moduliMk`.
* `Manifold.SpincStructureFour.isOpenQuotientMap_irreducibleMk`.
* `Manifold.SpincStructureFour.Configuration.secondCountableTopology`.
* `Manifold.SpincStructureFour.secondCountableTopology_irreducibleModuliSpace`.
-/

open Set Filter Metric Topology Bundle Matrix
open scoped Manifold ContDiff Matrix ComplexConjugate

noncomputable section

namespace Manifold.SpincStructureFour

open SmoothConvergence (TendstoNear tendstoNear_const)

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

namespace Configuration

/-- The one-forms on the model space are a finite dimensional space. -/
theorem finiteDimensional_oneForms : FiniteDimensional ℝ (E4 [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E4) (F := ℝ)
    (0 : Fin 1)).toLinearEquiv.finiteDimensional

/-- The readings of a convergent family converge near every point of their domains. -/
theorem tendstoNear_of_tendsto {α : Type*} {l : Filter α} {F : α → Configuration S}
    {c : Configuration S} (h : Tendsto F l (𝓝 c)) (i : S.Index) (x₀ : M) {p : E4}
    (hp : p ∈ S.chartDomain i x₀) :
    TendstoNear l (fun n => (F n).formRead i x₀) (c.formRead i x₀) p ∧
      TendstoNear l (fun n => (F n).spinorRead i x₀) (c.spinorRead i x₀) p := by
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.1 ((S.isOpen_chartDomain i x₀).mem_nhds hp)
  have hj := fun j =>
    tendsto_nhds_iff_readings.1 h i x₀ j (closedBall p r) (isCompact_closedBall p r) hb
  exact ⟨tendstoNear_of_tendstoUniformlyOn (S.isOpen_chartDomain i x₀) isOpen_ball
      (ball_subset_closedBall.trans hb) (fun n => (F n).contDiffOn_formRead i x₀)
      (c.contDiffOn_formRead i x₀) (fun j => (hj j).1.mono ball_subset_closedBall)
      (mem_ball_self hr),
    tendstoNear_of_tendstoUniformlyOn (S.isOpen_chartDomain i x₀) isOpen_ball
      (ball_subset_closedBall.trans hb) (fun n => (F n).contDiffOn_spinorRead i x₀)
      (c.contDiffOn_spinorRead i x₀) (fun j => (hj j).2.mono ball_subset_closedBall)
      (mem_ball_self hr)⟩

/-- A gauge transformation acts continuously. -/
theorem continuous_gaugeTransform (u : M → ℂ) (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ u)
    (h1 : ∀ x, ‖u x‖ = 1) :
    Continuous fun c : Configuration S => c.gaugeTransform u hu h1 := by
  refine continuous_iff_continuousAt.2 fun c => tendsto_nhds_of_local fun x => ?_
  have := finiteDimensional_oneForms
  have hxi : extChartAt (𝓡 4) x x ∈ S.chartDomain (S.indexAt x) x :=
    extChartAt_mem_chartDomain (mem_extChartAt_source x) (S.mem_baseSet_at x)
  obtain ⟨hf, hs⟩ := tendstoNear_of_tendsto (F := id) (l := 𝓝 c) tendsto_id (S.indexAt x) x hxi
  have hdom := S.isOpen_chartDomain (S.indexAt x) x
  refine ⟨S.indexAt x, x, S.mem_baseSet_at x, mem_extChartAt_source x, ?_, ?_⟩
  · have ha : ContDiffOn ℝ ∞ (formInChartB (𝓡 4) x ((4 * Real.pi) • angularForm (𝓡 4) u))
        (S.chartDomain (S.indexAt x) x) :=
      (((CircleLattice.smooth_closed_angularForm hu h1).1.const_smul (4 * Real.pi)) x).mono
        inter_subset_left
    have hadd : ContDiffOn ℝ ∞
        (fun q : (E4 [⋀^Fin 1]→L[ℝ] ℝ) × (E4 [⋀^Fin 1]→L[ℝ] ℝ) => q.1 + q.2) univ :=
      (contDiff_fst.add contDiff_snd).contDiffOn
    refine ((hf.prodMk (tendstoNear_const hdom hxi ha)).comp isOpen_univ hadd
      (mem_univ _)).congr univ_mem (Eventually.of_forall fun e y _ => ?_) fun y _ => ?_
    · exact congrFun (formInChart_add x (e.connection.form (S.indexAt x))
        ((4 * Real.pi) • angularForm (𝓡 4) u)) y
    · exact congrFun (formInChart_add x (c.connection.form (S.indexAt x))
        ((4 * Real.pi) • angularForm (𝓡 4) u)) y
  · have hh : ContDiffOn ℝ ∞ (fun y : E4 => conj (u ((extChartAt (𝓡 4) x).symm y)))
        (S.chartDomain (S.indexAt x) x) :=
      contMDiffOn_iff_contDiffOn.1 ((contMDiff_conj_comp hu).comp_contMDiffOn
        ((contMDiffOn_extChartAt_symm x).mono inter_subset_left))
    have hmul : ContDiffOn ℝ ∞ (fun q : ℂ × (Fin 2 → ℂ) => q.1 • q.2) univ :=
      (contDiff_fst.smul contDiff_snd).contDiffOn
    refine (((tendstoNear_const hdom hxi hh).prodMk hs).comp isOpen_univ hmul
      (mem_univ _)).congr univ_mem (Eventually.of_forall fun e y _ => ?_) fun y _ => ?_
    all_goals simp [spinorRead, plusCoord, gaugeTransform_spinor_apply, mulVec_smul]

/-- Configurations that agree cannot be separated. -/
theorem Agree.inseparable {c c' : Configuration S} (h : Agree c c') : Inseparable c c' := by
  have key : ∀ {a b : Configuration S}, Agree a b → a ⤳ b := fun {a b} hab => by
    refine specializes_iff_pure.2 (tendsto_id'.1 (tendsto_nhds_of_local fun x => ?_))
    have hxi : extChartAt (𝓡 4) x x ∈ S.chartDomain (S.indexAt x) x :=
      extChartAt_mem_chartDomain (mem_extChartAt_source x) (S.mem_baseSet_at x)
    have hdom := S.isOpen_chartDomain (S.indexAt x) x
    refine ⟨S.indexAt x, x, S.mem_baseSet_at x, mem_extChartAt_source x,
      (tendstoNear_const hdom hxi (b.contDiffOn_formRead _ _)).congr (hdom.mem_nhds hxi) ?_
        (eqOn_refl _ _),
      (tendstoNear_const hdom hxi (b.contDiffOn_spinorRead _ _)).congr (hdom.mem_nhds hxi) ?_
        (eqOn_refl _ _)⟩
    · refine eventually_pure.2 fun y hy => ?_
      simp only [id_eq, formRead, formInChartB, hab.2 _ _ hy.2]
    · refine eventually_pure.2 fun y _ => ?_
      simp only [id_eq, spinorRead, hab.1]
  exact (key h).antisymm (key ⟨h.1.symm, fun i x hx => (h.2 i x hx).symm⟩)

end Configuration

variable (S) (η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ)

/-- The irreducible solutions are the inverse image of the irreducible part. -/
theorem preimage_moduliMk_irreducible :
    S.moduliMk η ⁻¹' S.irreducibleModuliSpace η = {c | c.1.IsIrreducible} := by
  ext c
  refine ⟨fun ⟨a, ha, h⟩ => ?_, fun hc => ⟨c, hc, rfl⟩⟩
  exact (Configuration.quot_mk_eq_iff.1 h).isIrreducible_iff.1 ha

/-- The map from the solutions to the moduli space is an open quotient map. -/
theorem isOpenQuotientMap_moduliMk : IsOpenQuotientMap (S.moduliMk η) := by
  have hq : IsQuotientMap (S.moduliMk η) := isQuotientMap_quot_mk
  refine ⟨hq.surjective, hq.continuous, fun U hU => hq.isOpen_preimage.1 ?_⟩
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
  refine isOpen_iff_forall_mem_open.2 fun b ⟨a, ha, hab⟩ => ?_
  obtain ⟨u, hu, h1, hagree⟩ := (Configuration.quot_mk_eq_iff.1 hab).symm.exists_gaugeTransform
  refine ⟨{b' | b'.1.gaugeTransform u hu h1 ∈ O}, fun b' hb' => ?_,
    (hO.preimage (Configuration.continuous_gaugeTransform u hu h1)).preimage continuous_subtype_val,
    (hagree.inseparable.mem_open_iff hO).2 ha⟩
  have h := Configuration.gaugeEquivalent_gaugeTransform b'.1 u hu h1
  exact ⟨⟨_, h.isMonopole b'.2⟩, hb', Configuration.quot_mk_eq_iff.2 h.symm⟩

/-- The class of an irreducible solution in the irreducible part. -/
def irreducibleMk (c : {c : {c : Configuration S // c.IsMonopole η} // c.1.IsIrreducible}) :
    S.irreducibleModuliSpace η :=
  ⟨S.moduliMk η c.1, c.1, c.2, rfl⟩

/-- The map from the irreducible solutions to the irreducible part is an open quotient map. -/
theorem isOpenQuotientMap_irreducibleMk : IsOpenQuotientMap (S.irreducibleMk η) := by
  refine ⟨?_,
    ((S.isOpenQuotientMap_moduliMk η).continuous.comp continuous_subtype_val).subtype_mk _, ?_⟩
  · rintro ⟨_, a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  · intro U hU
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
    refine isOpen_induced_iff.2 ⟨_, (S.isOpenQuotientMap_moduliMk η).isOpenMap O hO, ?_⟩
    ext q
    refine ⟨fun ⟨a, ha, hq⟩ => ?_, fun ⟨a, ha, hq⟩ => ⟨a.1, ha, hq ▸ rfl⟩⟩
    have hirr : a ∈ S.moduliMk η ⁻¹' S.irreducibleModuliSpace η := by
      rw [mem_preimage, hq]
      exact q.2
    rw [preimage_moduliMk_irreducible] at hirr
    exact ⟨⟨a, hirr⟩, ha, Subtype.ext hq⟩

variable {S}

/-- On a closed manifold the configurations are second countable. -/
theorem Configuration.secondCountableTopology [CompactSpace M] :
    SecondCountableTopology (Configuration S) := by
  have hr : ∀ x : M, ∃ r > 0,
      closedBall (extChartAt (𝓡 4) x x) r ⊆ S.chartDomain (S.indexAt x) x := fun x =>
    nhds_basis_closedBall.mem_iff.1 ((S.isOpen_chartDomain (S.indexAt x) x).mem_nhds
      (extChartAt_mem_chartDomain (mem_extChartAt_source x) (S.mem_baseSet_at x)))
  choose r hr0 hrs using hr
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (extChartAt (𝓡 4) x).source ∩
      extChartAt (𝓡 4) x ⁻¹' ball (extChartAt (𝓡 4) x x) (r x))
    (fun x => (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      isOpen_ball)
    fun x _ => mem_iUnion.2 ⟨x, mem_extChartAt_source x, mem_ball_self (hr0 x)⟩
  let K : {x // x ∈ t} → Set E4 := fun x => closedBall (extChartAt (𝓡 4) x.1 x.1) (r x.1)
  have := finiteDimensional_oneForms
  have hG : ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] (j : ℕ),
      SecondCountableTopology (ContinuousMultilinearMap ℝ (fun _ : Fin j => E4) G) := by
    intro G _ _ _ j
    have := FloerAnalysis.SmoothAscoli.finiteDimensional_cmm (E := E4) (F := G) j
    have := FiniteDimensional.proper ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin j => E4) G)
    infer_instance
  have := hG (E4 [⋀^Fin 1]→L[ℝ] ℝ)
  have := hG (Fin 2 → ℂ)
  have hres : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (x : {x // x ∈ t}) (f : E4 → G),
      ContDiffOn ℝ ∞ f (S.chartDomain (S.indexAt x.1) x.1) → ∀ j : ℕ,
        Continuous ((K x).domRestrict
          (iteratedFDerivWithin ℝ j f (S.chartDomain (S.indexAt x.1) x.1))) := fun x f hf j =>
    ((hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
      (S.isOpen_chartDomain _ _).uniqueDiffOn).mono (hrs x.1)).domRestrict
  have : ∀ q : {x // x ∈ t} × ℕ, CompactSpace (K q.1) := fun q =>
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let Ψ : Configuration S → (q : {x // x ∈ t} × ℕ) →
      C(K q.1, ContinuousMultilinearMap ℝ (fun _ : Fin q.2 => E4) (E4 [⋀^Fin 1]→L[ℝ] ℝ)) ×
      C(K q.1, ContinuousMultilinearMap ℝ (fun _ : Fin q.2 => E4) (Fin 2 → ℂ)) := fun c q =>
    (⟨_, hres q.1 _ (c.contDiffOn_formRead (S.indexAt q.1.1) q.1.1) q.2⟩,
      ⟨_, hres q.1 _ (c.contDiffOn_spinorRead (S.indexAt q.1.1) q.1.1) q.2⟩)
  have hiff : ∀ {l : Filter (Configuration S)} {c : Configuration S},
      Tendsto Ψ l (𝓝 (Ψ c)) ↔ ∀ (x : {x // x ∈ t}) (j : ℕ),
        TendstoUniformlyOn (fun e => iteratedFDerivWithin ℝ j (e.formRead (S.indexAt x.1) x.1)
            (S.chartDomain (S.indexAt x.1) x.1))
          (iteratedFDerivWithin ℝ j (c.formRead (S.indexAt x.1) x.1)
            (S.chartDomain (S.indexAt x.1) x.1)) l (K x) ∧
        TendstoUniformlyOn (fun e => iteratedFDerivWithin ℝ j (e.spinorRead (S.indexAt x.1) x.1)
            (S.chartDomain (S.indexAt x.1) x.1))
          (iteratedFDerivWithin ℝ j (c.spinorRead (S.indexAt x.1) x.1)
            (S.chartDomain (S.indexAt x.1) x.1)) l (K x) := by
    intro l c
    simp only [tendsto_pi_nhds, Prod.forall]
    refine forall₂_congr fun x j => ?_
    rw [Prod.tendsto_iff, tendstoUniformlyOn_iff_tendstoUniformly_comp_coe,
      tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have : CompactSpace (K x) := this (x, j)
    exact and_congr
      (ContinuousMap.tendsto_iff_tendstoUniformly (α := K x)
        (β := ContinuousMultilinearMap ℝ (fun _ : Fin j => E4) (E4 [⋀^Fin 1]→L[ℝ] ℝ)))
      (ContinuousMap.tendsto_iff_tendstoUniformly (α := K x)
        (β := ContinuousMultilinearMap ℝ (fun _ : Fin j => E4) (Fin 2 → ℂ)))
  have hind : IsInducing Ψ := isInducing_iff_nhds.2 fun c => le_antisymm
    (tendsto_iff_comap.1 (hiff.2 fun x j =>
      tendsto_nhds_iff_readings.1 (tendsto_id (x := 𝓝 c)) _ _ j _ (isCompact_closedBall _ _)
        (hrs x.1)))
    (tendsto_id'.1 (tendsto_nhds_of_local fun x => by
      obtain ⟨x₀, hx₀, hx₁⟩ := mem_iUnion₂.1 (ht (mem_univ x))
      have hi : x ∈ S.baseSet (S.indexAt x₀) := by
        have h := (hrs x₀ (ball_subset_closedBall hx₁.2)).2
        rwa [mem_preimage, (extChartAt (𝓡 4) x₀).left_inv hx₁.1] at h
      have hj := fun j => hiff.1 (tendsto_comap (f := Ψ) (x := 𝓝 (Ψ c))) ⟨x₀, hx₀⟩ j
      refine ⟨S.indexAt x₀, x₀, hi, hx₁.1, ?_, ?_⟩
      · exact tendstoNear_of_tendstoUniformlyOn (S.isOpen_chartDomain _ _) isOpen_ball
          (ball_subset_closedBall.trans (hrs x₀)) (fun e => e.contDiffOn_formRead _ _)
          (c.contDiffOn_formRead _ _) (fun j => (hj j).1.mono ball_subset_closedBall) hx₁.2
      · exact tendstoNear_of_tendstoUniformlyOn (S.isOpen_chartDomain _ _) isOpen_ball
          (ball_subset_closedBall.trans (hrs x₀)) (fun e => e.contDiffOn_spinorRead _ _)
          (c.contDiffOn_spinorRead _ _) (fun j => (hj j).2.mono ball_subset_closedBall) hx₁.2))
  exact hind.secondCountableTopology

/-- On a closed manifold the irreducible part of the moduli space is second countable. -/
theorem secondCountableTopology_irreducibleModuliSpace [CompactSpace M] :
    SecondCountableTopology (S.irreducibleModuliSpace η) := by
  have := Configuration.secondCountableTopology (S := S)
  have : SecondCountableTopology {c : Configuration S // c.IsMonopole η} :=
    IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology
      {c : {c : Configuration S // c.IsMonopole η} // c.1.IsIrreducible} :=
    IsInducing.subtypeVal.secondCountableTopology
  exact (S.isOpenQuotientMap_irreducibleMk η).isQuotientMap.secondCountableTopology
    (S.isOpenQuotientMap_irreducibleMk η).isOpenMap

end Manifold.SpincStructureFour
