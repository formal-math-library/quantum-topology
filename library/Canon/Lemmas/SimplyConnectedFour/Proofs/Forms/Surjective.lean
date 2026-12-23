import Canon.Bridge.Proofs.AlgebraicTopology.MapChain
import Canon.Bridge.Proofs.Manifold.FundamentalCycleHalfSpace
import Canon.Bridge.Proofs.Manifold.FundamentalCycleRelUnique
import Canon.Bridge.Proofs.Manifold.HomologySphereDegrees
import Canon.Bridge.Proofs.Manifold3.RelativeCapDuality
import Canon.Lemmas.AlgebraicTopology.RelativeCapReversal
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Duality
import Canon.Manifold3.HomologySphere

/-!
# Duality in the middle degree with a homology sphere as boundary

Let `X` be a compact oriented four-manifold whose boundary is the image of an embedding of a
space with trivial first and second homology.  Every class of second homology of `X` is the cap
product of a fundamental cycle with a relative cocycle, so `X` has exactly one intersection form.

## Main results

* `SimplyConnectedFour.Forms.exists_isCapClass`: surjectivity of duality.
* `SimplyConnectedFour.Forms.existsUnique_form`: the intersection form.
-/

open CategoryTheory Simplicial Opposite Finsupp AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour.Forms

/-- The second integral homology of a space. -/
abbrev H₂ (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of X)

/-- A cycle of a space without homology in its degree bounds. -/
theorem exists_boundary_eq_of_subsingleton {M : Type} [TopologicalSpace M]
    (h : Subsingleton (H₂ M)) {z : singularChain M 2} (hz : singularChainBoundary M 2 z = 0) :
    ∃ a, singularChainBoundary M 3 a = z := by
  obtain ⟨a, ha⟩ := (cycleClass_symm_eq_iff z 0 hz (map_zero _)).1 (h.elim _ _)
  exact ⟨a, ha.trans (sub_zero z)⟩

/-- A two-cocycle of a space without homology in degrees one and two is a coboundary. -/
theorem exists_coboundary_eq_of_subsingleton {M : Type} [TopologicalSpace M] [PathConnectedSpace M]
    (h1 : Subsingleton ((singularChainsOver ℤ M).homology 1)) (h2 : Subsingleton (H₂ M))
    {φ : singularCochain M ℤ 2} (hφ : singularCoboundary ℤ M ℤ 2 φ = 0) :
    ∃ ψ, singularCoboundary ℤ M ℤ 1 ψ = φ := by
  let φ' : singularCocyclesB ℤ M ℤ 2 := ⟨φ, mem_singularCocycles.2 hφ⟩
  have h0 : singularCohomologyB.kronecker ℤ M ℤ 2 (Submodule.Quotient.mk φ') = 0 :=
    LinearMap.ext fun y => by rw [show y = 0 from h2.elim _ _, map_zero, map_zero]
  rw [← map_zero (singularCohomologyB.kronecker ℤ M ℤ 2)] at h0
  exact mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1
    ((singularCohomologyB.kronecker_two_bijective ℤ M ℤ h1).1 h0))

/-- The boundary of a cap product by front faces. -/
theorem boundary_frontCapChain {X : Type} [TopologicalSpace X] (k m : ℕ)
    (β : singularCochain X ℤ k) (μ : singularChain X (k + m + 1)) :
    singularChainBoundary X (m + 1) (frontCapChain k (m + 1) (k + m + 1) β μ) =
      (-1 : ℤ) ^ k • (frontCapChain k m (k + m) β (singularChainBoundary X (k + m + 1) μ) -
        frontCapChain (k + 1) m (k + m + 1) (singularCoboundary ℤ X ℤ k β) μ) := by
  refine (mapChain m).injective ?_
  rw [mapChain_boundary, mapChain_frontCapChain (show k + (m + 1) = k + m + 1 by omega),
    (Canon.EdgeTwist.trivial X ℤ).boundary_cap (k := k) (m := m), Canon.EdgeTwist.trivial_inv,
    map_zsmul, map_sub, mapChain_frontCapChain rfl,
    mapChain_frontCapChain (show k + 1 + m = k + m + 1 by omega), coboundary_comp_ofMap,
    mapChain_boundary]

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X]
  {o : Manifold.Orientation (𝓡∂ 4) X}
  {M : Type} [TopologicalSpace M] [PathConnectedSpace M] {i : C(M, X)}

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ 4) 1 X] in
/-- Absolute cocycles may be moved to relative ones when the boundary has no homology in degrees
one and two. -/
theorem exists_relativeCocycle_sub_eq_coboundary (hi : Topology.IsEmbedding i)
    (hr : Set.range i = (𝓡∂ 4).boundary X)
    (h1 : Subsingleton ((singularChainsOver ℤ M).homology 1)) (h2 : Subsingleton (H₂ M))
    {φ : singularCochain X ℤ 2} (hφ : singularCoboundary ℤ X ℤ 2 φ = 0) :
    ∃ g, φ - singularCoboundary ℤ X ℤ 1 g ∈
      relativeCocycles ℤ X ℤ ((𝓡∂ 4).boundary X) 2 := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_coboundary_eq_of_subsingleton h1 h2
    (φ := singularCochainMap ℤ ℤ 2 i φ)
    (by rw [← singularCochainMap_singularCoboundary, hφ, map_zero])
  let push : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌ → (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ :=
    fun s => SingularSimplex.ofMap (i.comp (SingularSimplex.toMap s))
  have hinj : Function.Injective push := fun s t h => by
    refine SingularSimplex.ext_toMap fun z => hi.injective ?_
    have := congrArg SingularSimplex.toMap h
    simp only [push, SingularSimplex.toMap_ofMap] at this
    exact DFunLike.congr_fun this z
  refine ⟨Function.extend push ψ 0, mem_relativeCochains_iff_forall.2 fun s hs => ?_,
    mem_singularCocycles.2 ?_⟩
  · obtain ⟨t, rfl⟩ : ∃ t, (TopCat.toSSet.map (TopCat.ofHom i)).app (op ⦋2⦌) t = s := by
      rw [← hr] at hs
      let e := hi.toHomeomorph
      refine ⟨SingularSimplex.ofMap ⟨fun z => e.symm ⟨_, hs z⟩,
        e.symm.continuous.comp ((SingularSimplex.toMap s).continuous.subtype_mk _)⟩,
        SingularSimplex.ext_toMap fun z => ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨_, hs z⟩)
    have hmap : singularCochainMap ℤ ℤ 1 i (Function.extend push ψ 0) = ψ := funext fun u => by
      exact hinj.extend_apply ψ 0 u
    have h := singularCochainMap_singularCoboundary (R := ℤ) (A := ℤ) 1 i (Function.extend push ψ 0)
    rw [hmap, hψ] at h
    exact sub_eq_zero.2 (congrFun h t).symm
  · rw [map_sub, hφ, singularCoboundary_singularCoboundary, sub_zero]

variable {μ : singularChain X (2 + 2)}

/-- **Surjectivity of duality**: on a compact oriented four-manifold bounded by a space without
homology in degrees one and two, every class of second homology is the cap product of a
fundamental cycle with a relative cocycle. -/
theorem exists_isCapClass (hi : Topology.IsEmbedding i)
    (hr : Set.range i = (𝓡∂ 4).boundary X)
    (h1 : Subsingleton ((singularChainsOver ℤ M).homology 1)) (h2 : Subsingleton (H₂ M))
    (hμ : Manifold.IsFundamentalCycle o μ) (x : H₂ X) :
    ∃ α : relativeCocycles ℤ X ℤ ((𝓡∂ 4).boundary X) 2,
      Manifold.IsHomologyIntersectionForm.IsCapClass μ α.1 x := by
  have := Manifold.secondCountableTopology_of_halfSpace (M := X) 4
  have hX : Canon.IsTopologicalManifoldWithBoundary 4 X :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  have hB : Canon.manifoldBoundary 4 X = (𝓡∂ 4).boundary X := Canon.manifoldBoundary_eq_boundary
  have hin : ∀ {p} (c : singularChain X p),
      mapChain p c ∈ Canon.twistedWithin ℤ (Canon.manifoldBoundary 4 X) p ↔
        c ∈ singularChainsIn X ((𝓡∂ 4).boundary X) p := fun {p} c => by
    rw [hB, mapChain_eq_scalarChain, Canon.scalarChain_mem_within_iff]
    exact otherChainEquiv_mem_chainsWithin_iff c
  have hbd : (Canon.EdgeTwist.trivial X ℤ).boundary 3 (mapChain (2 + 2) μ) ∈
      Canon.twistedWithin ℤ (Canon.manifoldBoundary 4 X) 3 := by
    rw [← mapChain_boundary, hin]
    exact hμ.2.1
  have hac := Canon.EdgeTwist.capTheory_isAcyclicOn_univ_of_isLocalGenerator
    (Canon.EdgeTwist.trivial (Set.univ : Set X) ℤ) (m := 2) hX isOpen_univ hbd
    fun x _ => (mapChain_eq_scalarChain μ).symm ▸
      hμ.isLocalGenerator_otherChainEquiv (m := 2) ℤ x
  obtain ⟨d, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi ((singularChainComplexB ℤ X).homologyπ 2)) x
  set z := singularChainLinearEquivFinsupp ℤ X 2 (((singularChainComplexB ℤ X).iCycles 2).hom d)
  have hz : singularChainBoundary X 2 z = 0 := by
    refine (LinearMap.congr_fun
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) 1) _).trans ?_
    refine (congrArg (singularChainLinearEquivFinsupp ℤ X 1) ?_).trans (map_zero _)
    exact congrArg (fun f => f.hom d) ((singularChainComplexB ℤ X).iCycles_d 2 1)
  -- a cocycle whose front cap product is homologous to the cycle relative to the boundary
  obtain ⟨φ, hφ, u, hu⟩ := Canon.EdgeTwist.exists_relCap_sub_eq_boundary (k := 2) (j := 1)
    hbd hac rfl (z := mapChain 2 z) (by
      rw [← mapChain_boundary, hz, map_zero]; exact Submodule.zero_mem _)
  set φ₀ : singularCochain X ℤ 2 := fun s => φ (SingularSimplex.toMap s)
  have hφe : (fun σ => φ₀ (SingularSimplex.ofMap σ)) = φ :=
    funext fun σ => congrArg φ (SingularSimplex.toMap_ofMap σ)
  have hφ₀ : singularCoboundary ℤ X ℤ 2 φ₀ = 0 := funext fun s => by
    have h := congrFun (coboundary_comp_ofMap (R := ℤ) φ₀) (SingularSimplex.toMap s)
    rw [hφe, hφ, SingularSimplex.ofMap_toMap] at h
    exact h.symm
  obtain ⟨g, hg⟩ := exists_relativeCocycle_sub_eq_coboundary hi hr h1 h2 hφ₀
  set φ₁ := φ₀ - singularCoboundary ℤ X ℤ 1 g with hφ₁
  -- its front cap product with the relative cycle is a cycle homologous to the given one
  obtain ⟨u', rfl⟩ := (mapChain (X := X) 3).surjective u
  rw [← hφe, ← mapChain_frontCapChain (show 2 + 2 = 2 + 2 from rfl), ← mapChain_boundary,
    ← map_sub, ← map_sub, hin] at hu
  obtain ⟨w, hw⟩ : ∃ w, singularChainBoundary X 3 w -
      (frontCapChain 2 2 (2 + 2) φ₁ μ - z) ∈
        singularChainsIn X ((𝓡∂ 4).boundary X) 2 := by
    refine ⟨u' - frontCapChain 1 3 (2 + 2) g μ, ?_⟩
    have hg0 : frontCapChain 1 2 3 g (singularChainBoundary X (2 + 2) μ) ∈
        singularChainsIn X ((𝓡∂ 4).boundary X) 2 := by
      rw [← hin, mapChain_frontCapChain (show 1 + 2 = 3 from rfl)]
      exact Canon.EdgeTwist.cap_mem_within _ _ _ ((hin _).2 hμ.2.1)
    have hlin : frontCapChain 2 2 (2 + 2) φ₁ μ = frontCapChain 2 2 (2 + 2) φ₀ μ -
        frontCapChain 2 2 (2 + 2) (singularCoboundary ℤ X ℤ 1 g) μ := by
      refine (mapChain 2).injective ?_
      rw [map_sub]
      simp only [mapChain_frontCapChain (show 2 + 2 = 2 + 2 from rfl), hφ₁]
      rw [show (fun σ => (φ₀ - singularCoboundary ℤ X ℤ 1 g) (SingularSimplex.ofMap σ)) =
        (fun σ => φ₀ (SingularSimplex.ofMap σ)) -
          (fun σ => singularCoboundary ℤ X ℤ 1 g (SingularSimplex.ofMap σ)) from rfl,
        map_sub, LinearMap.sub_apply]
    convert Submodule.sub_mem _ hg0 hu using 1
    rw [map_sub, show singularChainBoundary X 3 (frontCapChain 1 3 (2 + 2) g μ) = _ from
      boundary_frontCapChain 1 2 g μ, hlin]
    simp only [pow_one, neg_smul, one_smul]
    abel
  have hfz : singularChainBoundary X 2 (frontCapChain 2 2 (2 + 2) φ₁ μ) = 0 := by
    rw [show singularChainBoundary X 2 (frontCapChain 2 2 (2 + 2) φ₁ μ) = _ from
        boundary_frontCapChain 2 1 φ₁ μ,
      frontCapChain_eq_zero_of_mem_relativeCochains hg.1 hμ.2.1,
      (mem_relativeCocycles_iff.1 hg).2]
    simp [frontCapChain, linearCombination_apply]
  obtain ⟨b, hb⟩ := exists_singularChainPush_eq_of_isEmbedding hi (hr.symm ▸ hw)
  have hbc : singularChainBoundary M 2 b = 0 := singularChainPush_injective 1 hi.injective (by
    rw [← singularChainBoundary_singularChainPush 2 i b, hb, map_sub, map_sub, hfz, hz, map_zero,
      sub_zero, singularChainBoundary_singularChainBoundary 1 w, sub_zero])
  obtain ⟨a, ha⟩ := exists_boundary_eq_of_subsingleton h2 hbc
  have hrev : reversal 2 (reversal 2 φ₁) = φ₁ := reversal_reversal_cochain 2 φ₁
  have hα := reversal_mem_relativeCocycles hg
  obtain ⟨v, hv⟩ := exists_boundary_eq_capChain_sub_frontCap_of_mem 1 2 3 rfl hα hμ.2.1
    (by rw [hrev]; exact hfz)
  have hcap := singularChainBoundary_capChain_of_mem_relativeCocycles 2 2 (2 + 2) rfl hα hμ.2.1
  refine ⟨⟨reversal 2 φ₁, hα⟩,
    (Manifold.IsHomologyIntersectionForm.isCapClass_iff hα hμ.2.1).2 ?_⟩
  refine Eq.trans ?_ ((cycleClass_symm_eq_iff z _ hz hcap).2
    ⟨-(v + w - singularChainPush 3 i a), ?_⟩)
  · rw [LinearEquiv.symm_apply_apply, (cycleClass_iCycles _ 2 d).2]
  · rw [map_neg, map_sub, map_add, hv, hrev, singularChainBoundary_singularChainPush 3 i a, ha, hb]
    norm_num
    abel

/-- **The intersection form** of a compact oriented four-manifold bounded by a space without
homology in degrees one and two exists and is unique. -/
theorem existsUnique_form (hi : Topology.IsEmbedding i)
    (hr : Set.range i = (𝓡∂ 4).boundary X)
    (h1 : Subsingleton ((singularChainsOver ℤ M).homology 1)) (h2 : Subsingleton (H₂ M))
    (o : Manifold.Orientation (𝓡∂ 4) X) :
    ∃! Q : LinearMap.BilinForm ℤ (H₂ X), Manifold.IsHomologyIntersectionForm o Q :=
  Manifold.existsUnique_isHomologyIntersectionForm_halfSpace o fun _ hμ x =>
    exists_isCapClass hi hr h1 h2 hμ x

end SimplyConnectedFour.Forms
