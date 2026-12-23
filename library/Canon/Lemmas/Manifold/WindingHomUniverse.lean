/-
Classes of circle-valued maps on manifolds of any universe.
-/
import Canon.AlgebraicTopology.BettiNumber
import Canon.Lemmas.Manifold.CircleLattice.FirstBetti
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold3.SurgeryTransfer
import Canon.Lemmas.SingularHomology.UniverseCongr

/-!
# Classes of circle-valued maps on manifolds of any universe

The existence and the realisation of classes of maps to the circle are proved for spaces of the
lowest universe.  A compact manifold of any universe is homeomorphic to such a space, and classes
of maps to the circle are carried along homeomorphisms.

## Main results

* `AlgebraicTopology.IsWindingHom.comp_homeomorph`: classes along homeomorphisms.
* `Manifold.exists_isWindingHom_of_compact`: every map to the circle of a compact manifold has a
  class.
* `Manifold.exists_contMDiff_isWindingHom_of_compact`: every class is the class of a smooth map.
* `Manifold.exists_isWindingHom_apply_ne_zero`: the classes of smooth maps separate the elements
  of infinite order.
-/

universe u u'

open CategoryTheory Set Simplicial Opposite
open scoped Manifold ContDiff

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {Y : Type u'} [TopologicalSpace Y]

/-- The chain of a one-simplex with equal ends is a cycle, in any universe. -/
theorem isCycle_ofSimplex_loop {σ : C(stdSimplex ℝ (Fin 2), X)}
    (hσ : σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1)) :
    IsCycle ℤ (singularChainComplexB ℤ X) 1 (singularChainComplexB.ofSimplex ℤ 1 σ) := by
  rw [isCycle_succ_iff, singularChainComplexB.d_ofSimplex, Fin.sum_univ_two]
  have h0 : σ.comp (stdFace 0) = σ.comp (stdFace 1) := by
    ext x
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, stdFace_zero_apply,
      stdFace_zero_apply]
    exact hσ.symm
  rw [h0]
  simp

/-- The isomorphism of homology of a homeomorphism on the class of a loop. -/
theorem singularHomologyCongr_cycleClass_ofSimplex (e : X ≃ₜ Y)
    {σ : C(stdSimplex ℝ (Fin 2), X)} (hσ : σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1)) :
    singularHomologyCongr ℤ e 1
        (cycleClass ℤ (singularChainComplexB ℤ X) 1 (singularChainComplexB.ofSimplex ℤ 1 σ)) =
      cycleClass ℤ (singularChainComplexB ℤ Y) 1
        (singularChainComplexB.ofSimplex ℤ 1 ((e : C(X, Y)).comp σ)) := by
  have hc := isCycle_ofSimplex_loop hσ
  have hc' := isCycle_ofSimplex_loop (σ := (e : C(X, Y)).comp σ) (congrArg e hσ)
  rw [cycleClass_of_isCycle ℤ 1 _ hc, cycleClass_of_isCycle ℤ 1 _ hc']
  refine singularHomologyCongr_homologyπ e 1 _ _ ?_
  refine (iCycles_moduleCatCyclesIso_inv ℤ 1 _ hc').trans ?_
  refine Eq.trans ?_ (congrArg (singularChainCongr ℤ e 1)
    (iCycles_moduleCatCyclesIso_inv ℤ 1 _ hc)).symm
  exact (singularChainCongr_simplexChain e σ).symm

/-- **Classes of maps to the circle along a homeomorphism.** -/
theorem IsWindingHom.comp_homeomorph {F : Y → ℂ}
    {α : (((singularHomologyFunctor (ModuleCat.{u'} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u'} ℤ))).obj (TopCat.of Y)) →+ ℤ}
    (h : IsWindingHom F α) (e : X ≃ₜ Y) :
    IsWindingHom (F ∘ e) (α.comp (singularHomologyCongr ℤ e 1).toAddEquiv.toAddMonoidHom) := by
  refine ⟨h.1.comp e.continuous, fun x => h.2.1 _, fun σ θ hσ hθ => ?_⟩
  show ((α (singularHomologyCongr ℤ e 1
    (cycleClass ℤ (singularChainComplexB ℤ X) 1
      (singularChainComplexB.ofSimplex ℤ 1 σ))) : ℤ) : ℝ) = _
  rw [singularHomologyCongr_cycleClass_ofSimplex e hσ]
  exact h.2.2 _ θ (congrArg e hσ) hθ

end AlgebraicTopology

namespace Manifold

open AlgebraicTopology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

include I in
omit [IsManifold I ∞ M] in
/-- A compact manifold is small. -/
theorem small_of_compactSpace : Small.{0} M := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨B, hB, -, hBb⟩ := TopologicalSpace.exists_countable_basis M
  have : Countable B := hB.to_subtype
  refine small_of_injective (f := fun x (U : B) => x ∈ (U : Set M)) fun x y hxy => ?_
  exact inseparable_iff_eq.1
    (hBb.inseparable_iff.2 fun U hU => iff_of_eq (congrFun hxy ⟨U, hU⟩))

omit [IsManifold I ∞ M] in
/-- **Every map to the circle has a class.** -/
theorem exists_isWindingHom_of_compact [IsManifold I ∞ M] {F : M → ℂ} (hF : Continuous F)
    (h1 : ∀ x, ‖F x‖ = 1) : ∃ α, IsWindingHom F α := by
  have := small_of_compactSpace I (M := M)
  let φ : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  obtain ⟨α, hα⟩ := exists_isWindingHom (hF.comp φ.continuous) fun x => h1 (φ x)
  refine ⟨α.comp (singularHomologyCongr ℤ φ.symm 1).toAddEquiv.toAddMonoidHom, ?_⟩
  simpa [Function.comp_def] using hα.comp_homeomorph φ.symm

/-- **Every class is the class of a smooth map to the circle.** -/
theorem exists_contMDiff_isWindingHom_of_compact
    (α : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ) :
    ∃ F : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ F ∧ IsWindingHom F α := by
  have := small_of_compactSpace I (M := M)
  let φ : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let _ := φ.chartedSpacePullback (H := H)
  have := φ.isManifold_pullback I (∞ : WithTop ℕ∞)
  have : T2Space (Shrink.{0} M) := φ.symm.t2Space
  have : CompactSpace (Shrink.{0} M) := φ.symm.compactSpace
  have : LocallyPathConnectedSpace (Shrink.{0} M) :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I _
  obtain ⟨F₀, hF₀, hw₀⟩ := exists_contMDiff_isWindingHom I (M := Shrink.{0} M)
    (α.comp (singularHomologyCongr ℤ φ.symm 1).symm.toAddEquiv.toAddMonoidHom)
  refine ⟨F₀ ∘ φ.symm, hF₀.comp (φ.contMDiff_pullback_symm I ∞), ?_⟩
  convert hw₀.comp_homeomorph φ.symm using 1
  ext z
  exact congrArg α ((singularHomologyCongr ℤ φ.symm 1).symm_apply_apply z).symm

include I in
omit [IsManifold I ∞ M] in
/-- The first homology of a compact manifold is finitely generated. -/
theorem finite_homology_one_of_compact [IsManifold I ∞ M] :
    Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) := by
  have := small_of_compactSpace I (M := M)
  let φ : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let _ := φ.chartedSpacePullback (H := H)
  have : T2Space (Shrink.{0} M) := φ.symm.t2Space
  have : CompactSpace (Shrink.{0} M) := φ.symm.compactSpace
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace I (Shrink.{0} M)
  exact (Module.Finite.equiv_iff (singularHomologyCongr ℤ φ 1)).1 (hN.1 1)

include I in
omit [IsManifold I ∞ M] in
/-- A constant map to the circle has class zero only. -/
theorem eq_zero_of_isWindingHom_const [IsManifold I ∞ M] {F : M → ℂ}
    {α : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ}
    (h : IsWindingHom F α) (hF : ∀ x y, F x = F y) : α = 0 := by
  have := small_of_compactSpace I (M := M)
  let φ : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  have h0 := (h.comp_homeomorph φ).eq_zero_of_forall_eq fun x y => hF _ _
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨w, rfl⟩ := (singularHomologyCongr ℤ φ 1).surjective z
  exact DFunLike.congr_fun h0 w

/-- **Smooth maps to the circle separate the classes of infinite order.** -/
theorem exists_isWindingHom_apply_ne_zero
    {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} (ht : ¬ IsOfFinAddOrder t) :
    ∃ (F : M → ℂ) (α : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ),
      ContMDiff I 𝓘(ℝ, ℂ) ∞ F ∧ IsWindingHom F α ∧ α t ≠ 0 := by
  have hfin : @Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) _ _ (AddCommGroup.toIntModule _) := by
    convert finite_homology_one_of_compact I (M := M)
    exact Subsingleton.elim _ _
  obtain ⟨α, hα⟩ : ∃ α : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ, α t ≠ 0 := by
    by_contra! hall
    exact ht ((AddCommGroup.mem_torsion t).1 (AddCommGroup.mem_torsion_of_forall_eq_zero hall))
  obtain ⟨F, hF, hw⟩ := exists_contMDiff_isWindingHom_of_compact I α
  exact ⟨F, α, hF, hw, hα⟩

end Manifold
