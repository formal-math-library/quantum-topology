/-
A continuous normalised family for every cover with enough poles.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Holomorphy
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.Family

/-!
# Existence of normalised families

For a cover with enough poles on every component the displacements of the poles in their charts
and of the values at test points parametrise a normalised family on the model curves; it is
continuous in parameter and point, as a limit of its members is determined by its values at the
test points, so it is a family of covers by the model curves.

## Main results

* `CoverDiscs.IsFamilyDomain.isNormalisedFamily`, `CoverDiscs.IsFamilyDomain.isJointlyContinuous`.
* `CoverDiscs.Normalises.exists_isCoverFamily`.
-/

open Set Filter Topology Metric Function Module
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {f : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ} {M : ℕ} {y : Fin M → C.carrier} {O : Set (FamilyParam F P M)}

/-- The poles as points of the core. -/
theorem IsFamilyDomain.polePoint_eq (N : IsFamilyDomain F f P r y O) {q : FamilyParam F P M}
    (hq : q ∈ O) (hw : ‖q.1‖ < 1 / 8) (hp : ∀ p, movedPole P p q.2 ∈ F.core) :
    F.polePoint P q hw = fun p => F.ofCore q.1 hw ⟨movedPole P p q.2, hp p⟩ :=
  funext fun p => F.corePoint_eq hw (F.testSet_subset_core one_le_two (N.pole_mem q hq p))

/-- **Continuity.**  The family is continuous in parameter and point on the core off the
poles. -/
theorem IsFamilyDomain.isJointlyContinuous (N : IsFamilyDomain F f P r y O) :
    IsJointlyContinuous F (movedPole P) (F.normalisedFamily f P y) O := by
  intro q₀ hq₀ x₀ hx₀ hne
  have hmem : ∀ (q : O) p, movedPole P p q.1.2 ∈ F.core := fun q p =>
    F.testSet_subset_core one_le_two (N.pole_mem q.1 q.2 p)
  have hyc : ∀ i, y i ∈ F.core := fun i =>
    F.testSet_subset_core (by norm_num) (N.testPoint_mem i)
  set v : O → Param F.crit C.nodes n := fun q => q.1.1
  have hv : ∀ q : O, ‖v q‖ < 1 / 8 := fun q => N.norm_lt q.1 q.2
  have hpole : ∀ p, ContinuousAt (fun q : O => movedPole P p q.1.2) ⟨q₀, hq₀⟩ := fun p => by
    refine ContinuousAt.comp (g := (chartAt ℂ (p : C.carrier)).symm)
      (f := fun q : O => chartAt ℂ (p : C.carrier) p + q.1.2.1 p)
      ((chartAt ℂ (p : C.carrier)).continuousAt_symm (N.pole_target q₀ hq₀ p)) ?_
    fun_prop
  have hfam : IsBoundedFamily (𝓝 (⟨q₀, hq₀⟩ : O)) (v ⟨q₀, hq₀⟩) hv
      (fun q p => (⟨_, hmem q p⟩ : F.core)) (fun p => ⟨_, hmem ⟨q₀, hq₀⟩ p⟩)
      (fun q => F.normalisedFamily f P y q.1 (hv q)) := by
    refine ⟨(continuous_fst.comp continuous_subtype_val).tendsto _,
      fun p => tendsto_subtype_rng.2 (hpole p),
      fun p p' he => N.pole_injective q₀ hq₀ (congrArg Subtype.val he),
      fun p s => N.pole_mem q₀ hq₀ p (.inl s), Eventually.of_forall fun q => ?_,
      fun K hK hKp => ?_⟩
    · have h := (N.mem_polar q.1 q.2 (hv q)).1
      rwa [N.polePoint_eq q.2 (hv q) (hmem q)] at h
    · obtain ⟨B, hB⟩ := N.bounded q₀ hq₀ (Subtype.val '' K) (hK.image continuous_subtype_val)
        (by rintro _ ⟨x, -, rfl⟩; exact x.2) fun p ⟨x, hx, he⟩ =>
          hKp p (by rwa [show (⟨_, hmem ⟨q₀, hq₀⟩ p⟩ : F.core) = x from Subtype.ext he.symm])
      refine ⟨B, ((continuous_subtype_val.tendsto (⟨q₀, hq₀⟩ : O)).eventually hB).mono
        fun q hq x hx => ?_⟩
      have h := hq (hv q) x ⟨x, hx, rfl⟩
      rwa [F.corePoint_eq (hv q) x.2] at h
  have hval : ∀ (q : O) i, F.normalisedFamily f P y q.1 (hv q)
      (F.ofCore (v q) (hv q) ⟨y i, hyc i⟩) = f (y i) + q.1.2.2 i := fun q i => by
    rw [← F.corePoint_eq (hv q) (hyc i)]
    exact (N.mem_polar q.1 q.2 (hv q)).2 i
  have h := continuousAt_of_unique hfam (y := fun _ i => (⟨y i, hyc i⟩ : F.core))
    (c := fun q i => f (y i) + q.1.2.2 i) (fun _ => continuousAt_const)
    (fun i p he => N.pole_ne q₀ hq₀ p i (congrArg Subtype.val he))
    (fun i => by fun_prop) (Eventually.of_forall hval)
    (fun G hG hGv => N.eq_of_member q₀ hq₀ _ G
      ⟨by rwa [N.polePoint_eq hq₀ (hv ⟨q₀, hq₀⟩) (hmem ⟨q₀, hq₀⟩)],
        fun i => by rw [F.corePoint_eq _ (hyc i)]; exact hGv i⟩)
    (x₀ := ⟨x₀, hx₀⟩) fun p he => hne p (congrArg Subtype.val he)
  -- read in the chart
  set e := chartAt ℂ x₀
  have hex : e.symm (e x₀) = x₀ := e.left_inv (mem_chart_source ℂ _)
  set S : Set (FamilyParam F P M × ℂ) := O ×ˢ (e.target ∩ e.symm ⁻¹' F.core)
  have hS : S ∈ 𝓝 (q₀, e x₀) := by
    refine prod_mem_nhds (N.isOpen.mem_nhds hq₀) (inter_mem
      (e.open_target.mem_nhds (mem_chart_target ℂ _))
      ((e.continuousAt_symm (mem_chart_target ℂ _)).preimage_mem_nhds
        (F.core.2.mem_nhds (by rw [hex]; exact hx₀))))
  refine (continuousWithinAt_iff_continuousAt hS).1
    (continuousWithinAt_iff_continuousAt_domRestrict _ (mem_of_mem_nhds hS) |>.2 ?_)
  have hT : ContinuousAt (fun a : S => ((⟨a.1.1, a.2.1⟩, ⟨e.symm a.1.2, a.2.2.2⟩) : O × F.core))
      ⟨(q₀, e x₀), mem_of_mem_nhds hS⟩ := by
    refine ContinuousAt.prodMk ?_ ?_
    · exact ((continuous_fst.comp continuous_subtype_val).subtype_mk _).continuousAt
    · exact tendsto_subtype_rng.2 (ContinuousAt.comp
        (g := e.symm) (f := fun a : S => a.1.2) (e.continuousAt_symm (mem_chart_target ℂ _))
        (continuous_snd.comp continuous_subtype_val).continuousAt)
  refine (ContinuousAt.comp_of_eq h hT (Prod.ext rfl (Subtype.ext hex))).congr
    (Eventually.of_forall fun a => ?_)
  simp only [comp_apply, domRestrict_apply]
  rw [coreValue, dif_pos ⟨N.norm_lt _ a.2.1, a.2.2.2⟩]

/-- The test points are in the core. -/
theorem IsFamilyDomain.testPoint_mem_core (N : IsFamilyDomain F f P r y O) (i : Fin M) :
    y i ∈ F.core :=
  F.testSet_subset_core (by norm_num) (N.testPoint_mem i)

/-- The displacements of the poles and of the values at the test points parametrise a normalised
family. -/
theorem IsFamilyDomain.isNormalisedFamily (N : IsFamilyDomain F f P r y O) :
    F.IsNormalisedFamily f P r (movedPole P) (fun i => (⟨y i, N.testPoint_mem_core i⟩ : F.core))
      (fun v i => f (y i) + v.2 i) (F.normalisedFamily f P y) O := by
  have hyc := N.testPoint_mem_core
  refine ⟨N.isOpen, N.zero_mem, N.norm_lt,
    fun p => movedPole_zero P p, N.pole_injective, N.pole_mem, fun q hq p => ?_, N.pole_ne,
    fun q hq i => by fun_prop, fun q hq hw hp => ?_, fun q hq hw i => ?_, fun q hq hw hp => ?_,
    N.apply_zero, fun v hvp hvc => ?_⟩
  · refine MDifferentiableAt.comp (g := (chartAt ℂ (p : C.carrier)).symm)
      (f := fun v : (P → ℂ) × (Fin M → ℂ) => chartAt ℂ (p : C.carrier) p + v.1 p) q.2 ?_
      (mdifferentiableAt_iff_differentiableAt.2 (by fun_prop))
    exact ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
      ).mdifferentiableOn (n := ω) (by simp) _ (N.pole_target q hq p)).mdifferentiableAt
        ((chartAt ℂ (p : C.carrier)).open_target.mem_nhds (N.pole_target q hq p))
  · have h := (N.mem_polar q hq hw).1
    rwa [N.polePoint_eq hq hw hp] at h
  · rw [← F.corePoint_eq hw (hyc i)]
    exact (N.mem_polar q hq hw).2 i
  · have h := N.existsUnique q hq hw
    rw [N.polePoint_eq hq hw hp] at h
    refine bijective_iff_existsUnique _ |>.2 fun c => ?_
    simpa only [F.corePoint_eq hw (hyc _), funext_iff] using h c
  · have h1 : ∀ p : P, v.1 p = 0 := fun p => by
      have he : (fun v : (P → ℂ) × (Fin M → ℂ) =>
          chartAt ℂ (p : C.carrier) (movedPole P p v)) =ᶠ[𝓝 0]
          fun v => chartAt ℂ (p : C.carrier) p + v.1 p := by
        have hc : Continuous fun v : (P → ℂ) × (Fin M → ℂ) =>
            chartAt ℂ (p : C.carrier) p + v.1 p := by fun_prop
        filter_upwards [(hc.tendsto' 0 _ (by simp)).eventually
          ((chartAt ℂ (p : C.carrier)).open_target.mem_nhds (mem_chart_target ℂ (p : C.carrier)))]
          with v hv
        exact (chartAt ℂ (p : C.carrier)).right_inv hv
      have hd : HasFDerivAt (fun v : (P → ℂ) × (Fin M → ℂ) => chartAt ℂ (p : C.carrier) p + v.1 p)
          ((ContinuousLinearMap.proj p).comp (ContinuousLinearMap.fst ℂ _ _)) 0 :=
        (((ContinuousLinearMap.proj p).comp
          (ContinuousLinearMap.fst ℂ (P → ℂ) (Fin M → ℂ))).hasFDerivAt).const_add _
      have h := hvp p
      rw [(hd.congr_of_eventuallyEq he).fderiv] at h
      exact h
    have h2 : ∀ i, v.2 i = 0 := fun i => by
      have hd : HasFDerivAt (fun v : (P → ℂ) × (Fin M → ℂ) => f (y i) + v.2 i)
          ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ _ _)) 0 :=
        (((ContinuousLinearMap.proj i).comp
          (ContinuousLinearMap.snd ℂ (P → ℂ) (Fin M → ℂ))).hasFDerivAt).const_add _
      have h := hvc i
      rw [hd.fderiv] at h
      exact h
    exact Prod.ext (funext h1) (funext h2)

/-- The family is one of covers by the model curves. -/
theorem IsFamilyDomain.isCoverFamily (N : IsFamilyDomain F f P r y O)
    (hF : F.Normalises f P r) :
    F.IsCoverFamily f P r (movedPole P) (F.normalisedFamily f P y) O :=
  N.isNormalisedFamily.isCoverFamily N.isJointlyContinuous hF.order_pole

/-- **The cover family.**  A cover with enough poles on every component has a family of covers by
the model curves, by the displacements of the poles and of the values at as many test points as
there are functions on the curve with simple poles at the poles. -/
theorem Normalises.exists_isCoverFamily (hF : F.Normalises f P r) (hf0 : ∀ p ∈ P, f p = 0)
    (hmany : ∀ x, 2 * finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) + 1 +
      2 * C.nodes ≤ ((P : Set C.carrier) ∩ connectedComponent x).ncard) :
    ∃ (M : ℕ) (y : Fin M → C.carrier) (O : Set (FamilyParam F P M)),
      M = finrank ℂ (polarFunctions C.node fun p : P => (p : C.carrier)) ∧
      IsFamilyDomain F f P r y O ∧
      F.IsCoverFamily f P r (movedPole P) (F.normalisedFamily f P y) O := by
  obtain ⟨M, y, O, hM, N⟩ := hF.exists_familyDomain hf0 hmany
  exact ⟨M, y, O, hM, N, N.isCoverFamily hF⟩

end StableMappingClass.Moduli.CoverDiscs
