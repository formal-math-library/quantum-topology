/-
The intersection form of a closed surface read in a piece whose complement is contractible.
-/
import Canon.Bridge.Proofs.Manifold.FundamentalCycleRelUnique
import Canon.Lemmas.AlgebraicTopology.CapClass
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.Manifold.HomologyIntersectionFormMap
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.HomologyIntersectionForm
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.RealFundamentalClass
import Canon.Lemmas.RelativeCohomology.SphereLineSection

/-!
# The intersection form of a closed surface read in a piece

Let a bordered surface be embedded in a closed one, preserving the orientation, and let the rest
be contractible, as for a disc.  Then the image of a fundamental cycle is a fundamental cycle up to
chains in the rest, and every first homology class has a dual cocycle that vanishes there.  So the
intersection form of the closed surface restricts to that of the piece.

## Main results

* `Surface.homologousRel_push`: the fundamental cycles.
-/

open Set Function AlgebraicTopology CategoryTheory Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S'] [T2Space S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡 2) S'}

/-- **The image of a fundamental cycle** of the piece is a fundamental cycle of the closed surface
up to chains in the rest. -/
theorem homologousRel_push [CompactSpace S'] [ConnectedSpace S'] {e : C(S, S')} (hi : Injective e)
    (hes : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ e) (hor : o.Preserves o' e) {D : Set S'} [ContractibleSpace D]
    (hD : ∀ p ∈ (𝓡∂ 2).boundary S, e p ∈ D) {x : S} (hx : (𝓡∂ 2).IsInteriorPoint x)
    (hxD : e x ∉ D) {μ : singularChain S 2} (hμ : IsFundamentalCycle o μ) {μ' : singularChain S' 2}
    (hμ' : IsFundamentalCycle o' μ') : HomologousRel D μ' (singularChainPush 2 e μ) := by
  -- the boundary of the image bounds in the rest
  have hb : singularChainBoundary S' 2 (singularChainPush 2 e μ) ∈ singularChainsIn S' D 1 := by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn 1 e hD hμ.2.1
  have hb' := hb
  rw [singularChainsIn_eq_range_singularChainPush] at hb'
  obtain ⟨c, hc⟩ := hb'
  set j := (ContinuousMap.id S').restrict D
  have hji : Injective j := fun y z h => Subtype.ext h
  have hc0 : singularChainBoundary D 1 c = 0 := by
    refine singularChainPush_injective 0 hji ?_
    rw [map_zero]
    refine (singularChainBoundary_singularChainPush 1 j c).symm.trans ?_
    rw [hc]
    exact singularChainBoundary_singularChainBoundary _ _
  obtain ⟨y, ⟨H⟩⟩ := id_nullhomotopic D
  obtain ⟨v, hv⟩ := exists_boundary_eq_of_contractible_one H hc0
  have hvD : singularChainPush 2 j v ∈ singularChainsIn S' D 2 := ⟨v, rfl⟩
  -- so the image is a multiple of the fundamental cycle up to a chain of the rest
  obtain ⟨m, w, hw⟩ := hμ'.exists_boundary_eq_sub_zsmul (d := 1)
    (c := singularChainPush 2 e μ - singularChainPush 2 j v) (by
      rw [map_sub, ← hc, ← hv, sub_eq_zero]
      exact (singularChainBoundary_singularChainPush 2 j v).symm)
  -- the multiple is seen at a point of the piece
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1 := finrank_euclideanSpace_fin
  have hx' : (𝓡 2).IsInteriorPoint (e x) := BoundarylessManifold.isInteriorPoint
  have h1 := ((isFundamentalCycle_iff.1 hμ).2.2 x hx).push hE e hx hx'
    (hes.mdifferentiableAt (by simp)) (hor x) fun y h => hi h
  have h2 := (isFundamentalCycle_iff.1 hμ').2.2 _ hx'
  have h3 : HomologousRel {e x}ᶜ (m • μ') (singularChainPush 2 e μ) :=
    ⟨w, singularChainPush 2 j v, singularChainsIn_mono (fun y hy (h : y = e x) => hxD (h ▸ hy)) 2
      hvD, by rw [hw]; abel⟩
  have hm : m = 1 := by
    by_contra hne
    refine h2.zsmul_not_homologousRel_zero hE hx' (sub_ne_zero.2 hne) ?_
    have h4 := (h3.trans (h1.homologousRel hE hx' h2)).add (.refl _ (-μ'))
    rwa [add_neg_cancel, ← sub_one_zsmul] at h4
  refine ⟨w, _, hvD, ?_⟩
  rw [hw, hm, one_smul]
  abel

/-- A one-cocycle is cohomologous to one that vanishes on a given contractible set. -/
theorem exists_isVanishingOn_sub_mem {X : Type} [TopologicalSpace X] {α : singularCochain X ℤ 1}
    (hα : α ∈ singularCocyclesB ℤ X ℤ 1) (D : Set X) [ContractibleSpace D] :
    ∃ β ∈ singularCocyclesB ℤ X ℤ 1, IsVanishingOn β D ∧
      α - β ∈ singularCoboundariesB ℤ X ℤ 1 := by
  let i : C(D, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcoc : singularCochainMap ℤ ℤ 1 i α ∈ singularCocyclesB ℤ D ℤ 1 := by
    refine mem_singularCocycles_iff.2 ?_
    rw [← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 hα, map_zero]
  have hD : Subsingleton (singularCohomologyB ℤ D ℤ 1) :=
    subsingleton_singularCohomology_of_contractibleSpace ℤ D ℤ one_ne_zero
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1
    ((Submodule.Quotient.mk_eq_zero _).1 (hD.elim
      (Submodule.Quotient.mk (⟨_, hcoc⟩ : singularCocyclesB ℤ D ℤ 1) :
        singularCohomologyB ℤ D ℤ 1) 0))
  set ψ := singularCochainExtend ℤ ℤ 0 i η
  set β := α - singularCoboundary ℤ X ℤ 0 ψ with hβdef
  have hβ : β ∈ singularCocyclesB ℤ X ℤ 1 := by
    rw [mem_singularCocycles_iff, hβdef, map_sub, mem_singularCocycles_iff.1 hα,
      singularCoboundary_singularCoboundary, sub_zero]
  have hres : singularCochainMap ℤ ℤ 1 i β = 0 := by
    rw [hβdef, map_sub, singularCochainMap_singularCoboundary,
      singularCochainMap_singularCochainExtend (R := ℤ) (A := ℤ) 0 i Subtype.val_injective,
      sub_eq_zero]
    exact hη.symm
  refine ⟨β, hβ, fun σ hσ => ?_, mem_singularCoboundaries_succ_iff.2
    ⟨ψ, (sub_sub_cancel α _).symm⟩⟩
  have h := congrFun hres (SingularSimplex.ofMap
    ⟨fun t => ⟨SingularSimplex.toMap σ t, hσ t⟩, by fun_prop⟩)
  refine Eq.trans (congrArg β (SingularSimplex.ext_toMap fun t => ?_)) h
  rfl

/-- **The intersection form of the closed surface restricts to that of the piece.** -/
theorem intersectionForm_push [CompactSpace S] [T2Space S] [CompactSpace S'] [ConnectedSpace S']
    {e : C(S, S')} (hi : Injective e) (hes : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ e) (hor : o.Preserves o' e)
    {D : Set S'} [ContractibleSpace D] (hD : ∀ p ∈ (𝓡∂ 2).boundary S, e p ∈ D) {x₀ : S}
    (hx₀ : (𝓡∂ 2).IsInteriorPoint x₀) (hx₀D : e x₀ ∉ D)
    (hinj : Injective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e)))
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    {Q' : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S'))}
    (hQ : IsHomologyIntersectionForm o (k := 1) Q)
    (hQ' : IsHomologyIntersectionForm o' (k := 1) Q')
    (x y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) :
    Q' (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e) x)
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e) y) = Q x y := by
  obtain ⟨μ, hμ, -⟩ := hQ.1
  obtain ⟨μ', hμ', hs⟩ := hQ'.1
  obtain ⟨α, hα⟩ := hs (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e) x)
  obtain ⟨β, hβ, hβD, hαβ⟩ := exists_isVanishingOn_sub_mem α.2.2 D
  have hn : ∀ z z' : singularChain S' (1 + 1), IsFundamentalCycle o' z →
      IsFundamentalCycle o' z' → ∃ v ∈ singularChainsIn S' ((𝓡 2).boundary S') (1 + 1),
        ∃ w : singularChain S' (1 + 1 + 1), singularChainBoundary S' (1 + 1 + 1) w = z - z' - v :=
    fun z z' hz hz' => by
      obtain ⟨w, hw⟩ := hz'.exists_boundary_eq_sub hz
      exact ⟨0, Submodule.zero_mem _, w, hw.trans (sub_zero _).symm⟩
  -- the cocycle vanishing in the rest is a relative cocycle of the piece
  have hβ' : singularCochainMap ℤ ℤ 1 e β ∈ relativeCocycles ℤ S ℤ ((𝓡∂ 2).boundary S) 1 := by
    refine ⟨mem_relativeCochains_iff_forall.2 fun s hs => hβD _ fun t => hD _ (hs t), ?_⟩
    refine mem_singularCocycles_iff.2 ?_
    rw [← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 hβ, map_zero]
  obtain ⟨x₁, hx₁⟩ := IsHomologyIntersectionForm.exists_isCapClass (p := 1) hβ' hμ.2.1
  have hβr : β ∈ relativeCocycles ℤ S' ℤ D 1 :=
    ⟨mem_relativeCochains_iff_forall.2 fun s hs => hβD s hs, hβ⟩
  obtain ⟨w, v, hv, hw⟩ := homologousRel_push hi hes hor hD hx₀ hx₀D hμ hμ'
  have hμ0 : singularChainBoundary S' (1 + 1) μ' = 0 := hμ'.boundary_eq_zero
  have hx : x₁ = x := hinj <| by
    refine (hx₁.map e).eq_cycleClass.trans (.trans ?_ hα.eq_cycleClass.symm)
    refine (cycleClass_capChain_eq_of_sub_sub_mem hβr ?_ ?_ hv hw).trans
      (cycleClass_capChain_eq (mem_singularCocycles_iff.1 α.2.2) (mem_singularCocycles_iff.1 hβ)
        hαβ hμ0 hμ0 ⟨0, by rw [map_zero, sub_self]⟩).symm
    · rw [singularChainBoundary_singularChainPush (1 + 1) e μ]
      exact singularChainPush_mem_singularChainsIn 1 e hD hμ.2.1
    · rw [hμ0]
      exact Submodule.zero_mem _
  subst hx
  rw [hQ'.apply_eq_singularCocycleEval hn hμ' hα, hQ.apply_eq_singularCocycleEval
    (fun z z' hz hz' => hz.exists_boundary_eq_sub_sub_halfSpace (m := 0) hz') hμ
    (α := ⟨_, hβ'⟩) hx₁]
  refine Eq.trans ?_ (singularCohomologyB.kronecker_map ℤ e (Submodule.Quotient.mk ⟨β, hβ⟩) y).symm
  exact congrArg (fun a => singularCohomologyB.kronecker ℤ S' ℤ 1 a
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e) y))
    ((Submodule.Quotient.eq _).2 hαβ)

end Surface
