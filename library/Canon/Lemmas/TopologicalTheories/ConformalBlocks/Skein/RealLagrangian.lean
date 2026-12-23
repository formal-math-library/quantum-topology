/-
The real span of the Lagrangian subgroup of a marked surface.
-/
import Canon.Bordism.Extended
import Canon.Bordism.MarkedMorphismComp
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.Bordism.MarkedMorphismLaws
import Canon.Lemmas.RelativeCohomology.EvalChain
import Canon.Lemmas.SingularCohomology.IntegralClasses
import Canon.Lemmas.Manifold.CompactHomologyFinite

/-!
# The real span of the Lagrangian subgroup of a marked surface

The real classes of a Lagrangian subgroup of the integral first cohomology of a surface span a
Lagrangian subspace of the real first cohomology, the one that a topological field theory uses.

## Main results

* `FarTopology.ConformalBlocks.isLagrangianB_span_intClassMap`: the span is Lagrangian.
-/

open AlgebraicTopology BordismB
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace FarTopology.ConformalBlocks

/-- A closed oriented surface has a real cup product pairing. -/
theorem exists_isCupPairing_real_one (S : ClosedOrientedManifold (1 + 1)) :
    ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1),
      S.IsCupPairing ℝ β := by
  obtain ⟨z, hz⟩ := S.exists_isFundamentalCycle
  have hz0 := Manifold.IsFundamentalCycle.boundary_eq_zero hz
  have hzero : ∀ θ ∈ singularCoboundariesB ℝ S.carrier ℝ (1 + 1),
      Finsupp.linearCombination ℤ θ z = 0 := by
    intro θ hθ
    obtain ⟨χ, rfl⟩ := mem_singularCoboundaries_succ.mp hθ
    rw [linearCombination_singularCoboundary_eq, hz0, map_zero]
  let P : singularCocyclesB ℝ S.carrier ℝ 1 →ₗ[ℝ] singularCocyclesB ℝ S.carrier ℝ 1 →ₗ[ℝ] ℝ :=
    ((cochainCup (S := TopCat.toSSet.obj (TopCat.of S.carrier)) (LinearMap.mul ℝ ℝ) 1 1).compr₂
      (cochainEval ℝ ℝ z)).domRestrict₁₂ _ _
  refine ⟨P.liftQ₂ _ _ (fun φ hφ => LinearMap.mem_ker.2 (LinearMap.ext fun ψ =>
      hzero _ (cochainCup_mem_singularCoboundaries_left (LinearMap.mul ℝ ℝ) hφ ψ.2)))
    (fun φ hφ => LinearMap.mem_ker.2 (LinearMap.ext fun ψ =>
      hzero _ (cochainCup_mem_singularCoboundaries_right (LinearMap.mul ℝ ℝ) ψ.2 hφ))),
    z, hz, fun φ ψ => rfl⟩

/-- The real pairing of the real classes of two integral classes is the integral pairing. -/
theorem cupPairing_apply_intClassMap (S : MarkedSurface)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
    (hβ : S.surface.IsCupPairing (p := 1) (q := 1) ℝ β)
    (a c : singularCohomologyB ℤ S.surface.carrier ℤ 1) :
    β (intClassMap S.surface.carrier 1 a) (intClassMap S.surface.carrier 1 c) =
      (S.cupForm a c : ℝ) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  obtain ⟨z, hz, hγ⟩ := S.isCupPairing_cupForm
  rw [intClassMap_mk, intClassMap_mk,
    ClosedOrientedManifold.IsCupPairing.apply_mk_mk (k := 1) hβ hz, hγ,
    ← linearCombination_intCochain]
  exact congrArg (fun θ => Finsupp.linearCombination ℤ θ z) (cochainCup_intCochain φ.1 ψ.1)

/-- Multiplication of a real number and the real class of an integral class. -/
def realClassTensor (S : MarkedSurface) :
    ℝ ⊗[ℤ] singularCohomologyB ℤ S.surface.carrier ℤ 1 →ₗ[ℝ]
      singularCohomologyB ℝ S.surface.carrier ℝ 1 :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton ℝ _
      ((intClassMap S.surface.carrier 1).toAddMonoidHom.toIntLinearMap))

/-- Its value on a simple tensor. -/
theorem realClassTensor_tmul (S : MarkedSurface) (r : ℝ)
    (a : singularCohomologyB ℤ S.surface.carrier ℤ 1) :
    realClassTensor S (r ⊗ₜ a) = r • intClassMap S.surface.carrier 1 a :=
  rfl

/-- It carries the real intersection form to any real cup product pairing. -/
theorem cupPairing_apply_realClassTensor (S : MarkedSurface)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
    (hβ : S.surface.IsCupPairing (p := 1) (q := 1) ℝ β)
    (x y : ℝ ⊗[ℤ] singularCohomologyB ℤ S.surface.carrier ℤ 1) :
    β (realClassTensor S x) (realClassTensor S y) = S.realForm x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | tmul r a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp [hy, hy']
    | tmul t c =>
      rw [realClassTensor_tmul, realClassTensor_tmul, MarkedSurface.realForm,
        LinearMap.BilinForm.baseChange_tmul]
      simp only [map_smul, LinearMap.smul_apply, cupPairing_apply_intClassMap S hβ, smul_eq_mul,
        zsmul_eq_mul]
      ring

/-- It is onto, as integral classes span. -/
theorem realClassTensor_surjective (S : MarkedSurface) :
    Function.Surjective (realClassTensor S) := by
  obtain ⟨n, hn⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 2) S.surface.carrier
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_range_intClassMap (m := 0) (hn.1 1),
    Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  exact ⟨1 ⊗ₜ a, by rw [realClassTensor_tmul, one_smul]⟩

/-- The image of the real span of a subgroup is the span of the real classes of its elements. -/
theorem map_baseChange_realClassTensor (S : MarkedSurface)
    (L : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)) :
    (L.baseChange ℝ).map (realClassTensor S) =
      Submodule.span ℝ (intClassMap S.surface.carrier 1 '' L) := by
  rw [Submodule.baseChange_eq_span, Submodule.map_span]
  congr 1
  ext y
  simp only [Set.mem_image, Submodule.map_coe, TensorProduct.mk_apply, SetLike.mem_coe]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, by rw [realClassTensor_tmul, one_smul]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, by rw [realClassTensor_tmul, one_smul]⟩

/-- **The real span of the Lagrangian subgroup of a marked surface is Lagrangian.** -/
theorem isLagrangianB_span_intClassMap (S : MarkedSurface) :
    S.surface.IsLagrangianB
      (Submodule.span ℝ (intClassMap S.surface.carrier 1 '' S.lagrangian)) := by
  obtain ⟨β, hβ⟩ := exists_isCupPairing_real_one S.surface
  obtain ⟨hiso, hmax⟩ := S.isLagrangianB_realForm_baseChange (A := S.lagrangian)
    S.cupForm_apply_eq_zero S.mem_lagrangian_of_forall_cupForm_eq_zero
  refine ⟨β, hβ, ?_⟩
  rw [← map_baseChange_realClassTensor]
  refine ⟨?_, fun L' hle hL' => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [cupPairing_apply_realClassTensor S hβ]
    exact hiso x hx y hy
  · intro v hv
    obtain ⟨x, rfl⟩ := realClassTensor_surjective S v
    refine Submodule.mem_map_of_mem (hmax (L'.comap (realClassTensor S))
      (fun y hy => hle (Submodule.mem_map_of_mem hy)) (fun a ha b hb => ?_) hv)
    rw [← cupPairing_apply_realClassTensor S hβ]
    exact hL' _ ha _ hb

end FarTopology.ConformalBlocks

end
