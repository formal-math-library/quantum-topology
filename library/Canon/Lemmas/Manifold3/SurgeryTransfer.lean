/-
Surgered spaces, surface classes and the Thurston norm along homeomorphisms of any universes.
-/
import Canon.Lemmas.TwistedAlexander.CoveringChains
import Canon.Lemmas.SingularHomology.SumChain
import Canon.Lemmas.SingularHomology.DetectionSupport
import Canon.Lemmas.SingularHomology.CyclicCoveringCircle
import Canon.Lemmas.SingularHomology.CircleCupCycles
import Canon.Lemmas.SingularHomology.ChainTower
import Canon.Lemmas.SingularHomology.ZerothHomologyMap
import Canon.Lemmas.RelativeCohomology.EulerClassModTwo
import Canon.Lemmas.RelativeCohomology.CofibreSequence
import Canon.Lemmas.Duality.PairingCohomology
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.CircleReduction
import Canon.Lemmas.AlgebraicTopology.CapClass
import Canon.Lemmas.AlgebraicTopology.AffineSimplexOn
import Canon.Lemmas.AlgebraicTopology.RelChainClass
import Canon.AlgebraicTopology.KroneckerPairing.Sanity
import Canon.AlgebraicTopology.EuclideanGenerator.Sanity
import Canon.AlgebraicTopology.SingularCohomology.Kronecker.Sanity
import Canon.AlgebraicTopology.SingularCohomology.Sanity
import Canon.Lemmas.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.SurgeryTransfer.Basic
import Canon.Lemmas.SingularHomology.SurfaceClass
import Canon.Lemmas.SingularHomology.UniverseCongr
import Canon.Lemmas.Surface.ChiMinus
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Manifold3.CappedSurface
import Canon.Manifold3.ThurstonNorm

/-!
# Transfer along homeomorphisms between spaces of two universes

The result of a surgery may live in any universe, while chain-level comparisons need one of the
lowest.  Surface classes, the complexity `χ₋`, the Thurston norm and capped-off Seifert surfaces
are carried along a homeomorphism between spaces of any two universes.

## Main results

* `AlgebraicTopology.IsSurfaceClass.of_homeomorph`, `AlgebraicTopology.isSurfaceClass_image_iff`.
* `Manifold3.thurstonNorm_singularHomologyCongr`.
* `Manifold3.IsCappedOff.image_of_homeomorph`.
-/

universe u u'

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

section Homology

variable {X : Type u} [TopologicalSpace X] {Y : Type u'} [TopologicalSpace Y]

/-- A cycle has an image cycle under a homeomorphism. -/
theorem exists_cycle_singularChainCongr (e : X ≃ₜ Y) (n : ℕ)
    (z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles n) :
    ∃ z' : (((singularChainComplexFunctor (ModuleCat.{u'} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u'} ℤ))).obj (TopCat.of Y)).cycles n,
      ((((singularChainComplexFunctor (ModuleCat.{u'} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u'} ℤ))).obj (TopCat.of Y)).iCycles n).hom z' =
      singularChainCongr ℤ e n (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles n).hom z) := by
  refine (?_ : ∀ (KX : ChainComplex (ModuleCat.{u} ℤ) ℕ) (KY : ChainComplex (ModuleCat.{u'} ℤ) ℕ)
      (f : ∀ i, KX.X i ≃ₗ[ℤ] KY.X i)
      (_ : ∀ i j x, f j ((KX.d i j).hom x) = (KY.d i j).hom (f i x)) (z : KX.cycles n),
      ∃ z' : KY.cycles n, (KY.iCycles n).hom z' = f n ((KX.iCycles n).hom z))
    _ _ (singularChainCongr ℤ e) (singularChainCongr_d ℤ e) z
  intro KX KY f hf z
  have h0 : (KX.d n ((ComplexShape.down ℕ).next n)).hom ((KX.iCycles n).hom z) = 0 :=
    congrArg (fun g => g.hom z) (KX.iCycles_d n ((ComplexShape.down ℕ).next n))
  have hz : (KY.sc n).g.hom (f n ((KX.iCycles n).hom z)) = 0 :=
    ((hf _ _ _).symm.trans (congrArg (f _) h0)).trans (map_zero _)
  exact ⟨(KY.sc n).moduleCatCyclesIso.inv.hom ⟨_, hz⟩,
    ShortComplex.moduleCatCyclesIso_inv_iCycles_apply (KY.sc n) _⟩

/-- A homeomorphism carries a surface with its class to the image surface with the image class,
the two spaces in any universes. -/
theorem IsSurfaceClass.of_homeomorph {S : Set X} {α : singularHomology ℤ 2 X}
    (h : IsSurfaceClass S α) (e : X ≃ₜ Y) :
    IsSurfaceClass (e '' S) (singularHomologyCongr ℤ e 2 α) := by
  obtain ⟨hT2, hc, k, σ, ε, hemb, hS, hint, hedge, z, hz, rfl⟩ := h
  obtain ⟨z', hz'⟩ := exists_cycle_singularChainCongr e 2 z
  refine ⟨(e.image S).t2Space, exists_planeChart_of_homeomorph (e.image S) hc, k,
    fun i => (e : C(X, Y)).comp (σ i), ε, fun i => e.isEmbedding.comp (hemb i), ?_, ?_, ?_,
    z', ?_, (singularHomologyCongr_homologyπ e 2 z z' hz').symm⟩
  · rw [← hS, Set.image_iUnion]
    refine Set.iUnion_congr fun i => ?_
    simp [Set.range_comp]
  · intro i j hij
    simp only [ContinuousMap.coe_comp, Set.image_comp, Set.range_comp]
    exact (Set.disjoint_image_iff e.injective).2 (hint i j hij)
  · intro i j a b
    rcases hedge i j a b with h | h
    · left
      rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, h]
    · right
      rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc]
      simp only [ContinuousMap.coe_comp, Set.image_comp, Set.range_comp] at h ⊢
      exact (Set.disjoint_image_iff e.injective).2 h
  · rw [hz', hz, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, singularChainCongr_simplexChain]

/-- The isomorphism of a homeomorphism undoes that of its inverse. -/
theorem singularHomologyCongr_symm_apply (e : X ≃ₜ Y) (n : ℕ) (α : singularHomology ℤ n X) :
    singularHomologyCongr ℤ e.symm n (singularHomologyCongr ℤ e n α) = α := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ n)) α
  obtain ⟨z', hz'⟩ := exists_cycle_singularChainCongr e n z
  rw [singularHomologyCongr_homologyπ e n z z' hz']
  refine singularHomologyCongr_homologyπ e.symm n z' z ?_
  rw [hz']
  generalize ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles n).hom z = c
  have key : (singularChainCongr ℤ e.symm n).toLinearMap.comp
      (singularChainCongr ℤ e n).toLinearMap = LinearMap.id := by
    refine singularChain_linearMap_ext ℤ fun σ => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      singularChainCongr_singularSimplexChain, LinearMap.id_apply]
    congr 1
    simp only [singularSimplexCongr, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.coe_fn_mk]
    rw [Equiv.symm_apply_eq]
    ext x
    simp
  exact (DFunLike.congr_fun key c).symm

/-- A subset carries a class exactly when its image under a homeomorphism carries the image
class. -/
theorem isSurfaceClass_image_iff {S : Set X} {α : singularHomology ℤ 2 X} (e : X ≃ₜ Y) :
    IsSurfaceClass (e '' S) (singularHomologyCongr ℤ e 2 α) ↔ IsSurfaceClass S α := by
  refine ⟨fun h => ?_, fun h => h.of_homeomorph e⟩
  simpa [Set.image_image, singularHomologyCongr_symm_apply] using h.of_homeomorph e.symm

end Homology

end AlgebraicTopology

namespace Manifold3

open AlgebraicTopology

/-- The Thurston norm of the image of a class under a homeomorphism is at most the norm of the
class. -/
theorem thurstonNorm_singularHomologyCongr_le {W : Type u} [TopologicalSpace W] {W' : Type u'}
    [TopologicalSpace W'] (e : W ≃ₜ W') (α : singularHomology ℤ 2 W) :
    thurstonNorm (singularHomologyCongr ℤ e 2 α) ≤ thurstonNorm α := by
  refine le_iInf₂ fun S c => le_iInf fun h₁ => le_iInf fun h₂ => le_iInf fun h₃ => ?_
  exact iInf₂_le_of_le (e '' S) c <| iInf_le_of_le (h₁.image_homeomorph e) <|
    iInf_le_of_le (h₂.of_homeomorph e) <| iInf_le_of_le (h₃.of_homeomorph (e.image S)) le_rfl

/-- The Thurston norm is carried along homeomorphisms, whatever the universes. -/
theorem thurstonNorm_singularHomologyCongr {W : Type u} [TopologicalSpace W] {W' : Type u'}
    [TopologicalSpace W'] (e : W ≃ₜ W') (α : singularHomology ℤ 2 W) :
    thurstonNorm (singularHomologyCongr ℤ e 2 α) = thurstonNorm α := by
  refine le_antisymm (thurstonNorm_singularHomologyCongr_le e α) ?_
  have h := thurstonNorm_singularHomologyCongr_le e.symm (singularHomologyCongr ℤ e 2 α)
  rwa [singularHomologyCongr_symm_apply] at h

section Surgery

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A capped-off Seifert surface is carried along a homeomorphism of the surgered space. -/
theorem IsCappedOff.image_of_homeomorph
    {K : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) M 1} {T : Knot.Tube K}
    {F : Set M} {W W' : Type*} [TopologicalSpace W] [TopologicalSpace W'] {S : Set W}
    (h : IsCappedOff T F S) (e : W ≃ₜ W') : IsCappedOff T F (e '' S) := by
  obtain ⟨hF, hA, j, g, ⟨c, hc, hgl⟩, rfl⟩ := h
  refine ⟨hF, hA, e ∘ j, e ∘ g, ⟨c, hc, hgl.of_homeomorph_right e⟩, ?_⟩
  rw [Set.image_union, Set.image_image, Set.image_image]
  rfl

end Surgery

end Manifold3
