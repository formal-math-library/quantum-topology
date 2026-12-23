/-
Points at which the values determine a function with simple poles.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarFunctions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Test points

A function with simple poles which vanishes off a finite set is zero, so the evaluations at the
points off a finite set span the dual of a finite-dimensional space of such functions: as many of
these points as the dimension give coordinates on the space.

## Main results

* `StableMappingClass.Moduli.exists_testPoints_of_separating`,
  `StableMappingClass.Moduli.exists_testPoints`.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T1Space X] {ι κ : Type*} [Finite ι]
  {node : κ → X × X} {p : ι → X}

omit [Finite ι] [T1Space X] in
/-- The complement of a finite set is dense in a surface. -/
theorem dense_compl_of_finite {S : Set X} (hS : S.Finite) : Dense Sᶜ := by
  refine fun y => mem_closure_iff_nhds.2 fun U hU => ?_
  obtain ⟨V, hVU, hVo, hyV⟩ := mem_nhds_iff.1 hU
  set φ := chartAt ℂ y
  have hinf : (φ '' (φ.source ∩ V)).Infinite := infinite_of_mem_nhds (φ y)
    ((φ.isOpen_image_of_subset_source (φ.open_source.inter hVo) inter_subset_left).mem_nhds
      (mem_image_of_mem _ ⟨mem_chart_source ℂ y, hyV⟩))
  obtain ⟨z, hz, hzS⟩ := ((hinf.of_image _).sdiff hS).nonempty
  exact ⟨z, hVU hz.2, hzS⟩

/-- A function with simple poles which vanishes off a finite set and the poles is zero. -/
theorem eq_zero_of_forall_notMem {F : X → ℂ} (hF : F ∈ polarFunctions node p) {S : Set X}
    (hS : S.Finite) (h : ∀ x, x ∉ S ∪ range p → F x = 0) : F = 0 := by
  refine funext fun y => ?_
  by_cases hy : y ∈ range p
  · obtain ⟨j, rfl⟩ := hy
    exact hF.2.1 j
  have hc : ContinuousAt F y :=
    hF.1.continuousOn.continuousAt ((finite_range p).isClosed.isOpen_compl.mem_nhds hy)
  have : (𝓝[(S ∪ range p)ᶜ] y).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (dense_compl_of_finite (hS.union (finite_range p)) y)
  exact tendsto_nhds_unique (l := 𝓝[(S ∪ range p)ᶜ] y) (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun x hx => (h x hx).symm))

variable (node p) in
/-- The evaluation at a point. -/
def evaluation (x : X) : Dual ℂ (polarFunctions node p) :=
  (LinearMap.proj x).comp (polarFunctions node p).subtype

omit [T1Space X] [Finite ι] in
/-- **Test points.**  In a set on which no function of a finite-dimensional space of functions
with simple poles other than zero vanishes, there are points at which the values are coordinates
on the space. -/
theorem exists_testPoints_of_separating [FiniteDimensional ℂ (polarFunctions node p)] {T : Set X}
    (hT : ∀ F ∈ polarFunctions node p, (∀ x ∈ T, F x = 0) → F = 0) :
    ∃ y : Fin (finrank ℂ (polarFunctions node p)) → X, Function.Injective y ∧ (∀ i, y i ∈ T) ∧
      Function.Bijective fun (f : polarFunctions node p) i => (f : X → ℂ) (y i) := by
  set V := polarFunctions node p
  set A := evaluation node p '' T
  have htop : Submodule.span ℂ A = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ A),
      show (Submodule.span ℂ A).dualCoannihilator = ⊥ from ?_, Submodule.dualAnnihilator_bot]
    refine (Submodule.eq_bot_iff _).2 fun f hf => Subtype.ext ?_
    exact hT f f.2 fun x hx =>
      (Submodule.mem_dualCoannihilator f).1 hf _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  obtain ⟨b, hbA, hspan, hli⟩ := exists_linearIndependent ℂ A
  have : Fintype b := @Fintype.ofFinite _ hli.finite
  have hcard : Fintype.card b = finrank ℂ V := by
    rw [← Subspace.dual_finrank_eq, ← finrank_span_set_eq_card hli |>.trans (Set.toFinset_card _),
      hspan, htop, finrank_top]
  choose y hy hyb using hbA
  let ι' := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => y (ι' i).2, fun i j hij => ι'.injective (Subtype.ext ?_),
    fun i => hy (ι' i).2, ?_⟩
  · rw [← hyb (ι' i).2, ← hyb (ι' j).2]
    exact congrArg (evaluation node p) hij
  have hinj : Function.Injective fun (f : V) i => (f : X → ℂ) (y (ι' i).2) := fun f g hfg => by
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ (f - g)).1 fun φ => ?_)
    have hφ : φ ∈ Submodule.span ℂ b := by rw [hspan, htop]; trivial
    refine Submodule.span_induction (p := fun φ _ => φ (f - g) = 0) (fun ψ hψ => ?_)
      (LinearMap.zero_apply _) (fun u v _ _ hu hv => by rw [LinearMap.add_apply, hu, hv, add_zero])
      (fun c u _ hu => by rw [LinearMap.smul_apply, hu, smul_zero]) hφ
    have h := congrFun hfg (ι'.symm ⟨ψ, hψ⟩)
    simp only [Equiv.apply_symm_apply] at h
    rw [map_sub, ← hyb hψ]
    exact sub_eq_zero.2 h
  exact ⟨hinj, ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := LinearMap.pi fun i => evaluation node p (y (ι' i).2))
    (by rw [Module.finrank_pi, Fintype.card_fin])).1 hinj)⟩

/-- Off any finite set and the poles there are test points. -/
theorem exists_testPoints [FiniteDimensional ℂ (polarFunctions node p)] {S : Set X}
    (hS : S.Finite) :
    ∃ y : Fin (finrank ℂ (polarFunctions node p)) → X, Function.Injective y ∧
      (∀ i, y i ∉ S ∪ range p) ∧
      Function.Bijective fun (f : polarFunctions node p) i => (f : X → ℂ) (y i) :=
  exists_testPoints_of_separating (T := (S ∪ range p)ᶜ) fun _ hF h =>
    eq_zero_of_forall_notMem hF hS h

end StableMappingClass.Moduli
