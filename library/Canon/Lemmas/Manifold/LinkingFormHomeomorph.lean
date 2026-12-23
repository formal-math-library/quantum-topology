import Canon.Manifold.LinkingForm
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.SingularCohomology.Kronecker

/-!
# Fundamental cycles and the linking form under homeomorphisms

A homeomorphism between connected oriented manifolds without boundary that is differentiable and
preserves orientation at one point carries fundamental cycles to fundamental cycles: the image of
a fundamental cycle represents the orientation at the image of that point, and a cycle that
represents the orientation at one point of a connected manifold represents it everywhere.  So such
a homeomorphism carries the linking form of the first manifold to that of the second.

## Main results

* `Manifold.IsFundamentalCycle.push_homeomorph`: the image of a fundamental cycle under a
  homeomorphism that preserves orientation at one point is a fundamental cycle.
* `Manifold.IsLinkingValue.map_homeomorph`: the linking form is natural under the homeomorphisms
  that preserve orientation at one point.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold Topology

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {M' : Type} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']

/-- **Homeomorphisms that preserve orientation at one point carry fundamental cycles to
fundamental cycles.**  Let `M` and `M'` be manifolds without boundary with the same model, `M'`
connected and Hausdorff, and let `e : M → M'` be a homeomorphism that is differentiable at a
point `x0` and preserves orientation there.  Then the image under `e` of a fundamental cycle of
`M` is a fundamental cycle of `M'`. -/
theorem IsFundamentalCycle.push_homeomorph [FiniteDimensional ℝ E] [T2Space M']
    [PreconnectedSpace M'] [BoundarylessManifold I M] [BoundarylessManifold I M']
    {o : Orientation I M} {o' : Orientation I M'} {n : ℕ} {z : singularChain M n}
    (hz : IsFundamentalCycle o z) (e : M ≃ₜ M') {x0 : M} (hd : MDifferentiableAt I I e x0)
    (ho : o.PreservesAt o' e x0) :
    IsFundamentalCycle o' (singularChainPush n ⟨e, e.continuous⟩ z) := by
  obtain ⟨hn, hb, hloc⟩ := isFundamentalCycle_iff.1 hz
  have hempty : I.boundary M = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  have hbd : singularChainBoundary M' n (singularChainPush n ⟨e, e.continuous⟩ z) ∈
      singularChainsIn M' (Set.univ : Set M')ᶜ (n - 1) := by
    rw [singularChainBoundary_singularChainPush]
    refine singularChainPush_mem_singularChainsIn _ _ (fun x hx => ?_) hb
    rw [hempty] at hx
    exact hx.elim
  refine isFundamentalCycle_iff.2 ⟨hn, ?_, fun x' _ => ?_⟩
  · rw [singularChainBoundary_singularChainPush]
    refine singularChainPush_mem_singularChainsIn _ _ (fun x hx => ?_) hb
    rw [hempty] at hx
    exact hx.elim
  · have h0 : IsLocalCycleAt o' (singularChainPush n ⟨e, e.continuous⟩ z) (e x0) :=
      IsLocalCycleAt.push hn (⟨e, e.continuous⟩ : C(M, M'))
        BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint hd ho
        (fun y hy => e.injective hy) (hloc x0 BoundarylessManifold.isInteriorPoint)
    exact IsLocalCycleAt.of_isPreconnected hn isOpen_univ isPreconnected_univ
      (fun x _ => BoundarylessManifold.isInteriorPoint) hbd (Set.mem_univ _) (Set.mem_univ _) h0

/-- **The linking form is natural under the homeomorphisms that preserve orientation at one
point.**  Let `M` and `M'` be manifolds with the same model, `M'` connected and without boundary,
and let `e : M → M'` be a homeomorphism that is differentiable at a point `x0` and preserves
orientation there.  If `q` is a value `λ(y, z)` of the linking form of `M`, then `q` is a value
`λ(e_* y, e_* z)` of the linking form of `M'`. -/
theorem IsLinkingValue.map_homeomorph [FiniteDimensional ℝ E] [PreconnectedSpace M']
    [BoundarylessManifold I M'] {o : Orientation I M} {o' : Orientation I M'} {k : ℕ}
    {y z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)}
    {q : AddCircle (1 : ℚ)} (h : IsLinkingValue o y z q) (e : M ≃ₜ M') {x0 : M}
    (hd : MDifferentiableAt I I e x0) (ho : o.PreservesAt o' e x0) :
    IsLinkingValue o'
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨e, e.continuous⟩)).hom y)
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨e, e.continuous⟩)).hom z) q := by
  obtain ⟨h1, h2, h3, hy, hz, μ, α, α', γ, γ', c, c', hμ, hγ, hγ', hc, hcy, hc', hcz, rfl⟩ := h
  have hT2 : T2Space M' := e.t2Space
  set f : C(M, M') := ⟨e, e.continuous⟩ with hf
  set g : C(M', M) := ⟨e.symm, e.symm.continuous⟩ with hg
  have hgf : g.comp f = ContinuousMap.id M := by
    ext x
    exact e.symm_apply_apply x
  -- pulling back along `e⁻¹` and then along `e` gives the cochain back
  have hback : ∀ (A : Type) [AddCommGroup A] [Module ℤ A] (n : ℕ) (θ : singularCochain M A n),
      singularCochainMap ℤ A n f (singularCochainMap ℤ A n g θ) = θ := by
    intro A _ _ n θ
    have h4 := congrArg (fun L => L θ) (singularCochainMap_comp ℤ A n g f)
    simp only [LinearMap.comp_apply] at h4
    rw [← h4, hgf, singularCochainMap_id]
    rfl
  -- the pairing of a pulled back cochain with a chain
  have hpush : ∀ (A : Type) [AddCommGroup A] [Module ℤ A] (n : ℕ) (θ : singularCochain M' A n)
      (w : singularChain M n),
      Finsupp.linearCombination ℤ θ (singularChainPush n f w) =
        Finsupp.linearCombination ℤ (singularCochainMap ℤ A n f θ) w := by
    intro A _ _ n θ w
    rw [singularChainPush, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
    rfl
  -- the cup product of pulled back cochains
  have hcup : ∀ (θ : singularCochain M' ℤ k) (β : singularCochain M' ℤ (k + 1)),
      singularCochainMap ℤ ℤ (k + (k + 1)) f (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) θ β) =
        cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) (singularCochainMap ℤ ℤ k f θ)
          (singularCochainMap ℤ ℤ (k + 1) f β) := by
    intro θ β
    funext s
    exact (cochainCup_naturality (TopCat.toSSet.map (TopCat.ofHom f)) (LinearMap.mul ℤ ℤ) k
      (k + 1) θ β s).symm
  have hcup' : ∀ (θ : singularCochain M' (AddCircle (1 : ℚ)) k)
      (β : singularCochain M' ℤ (k + 1)),
      singularCochainMap ℤ (AddCircle (1 : ℚ)) (k + (k + 1)) f
          (cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1) θ β) =
        cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
          (singularCochainMap ℤ (AddCircle (1 : ℚ)) k f θ)
          (singularCochainMap ℤ ℤ (k + 1) f β) := by
    intro θ β
    funext s
    exact (cochainCup_naturality (TopCat.toSSet.map (TopCat.ofHom f))
      (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1) θ β s).symm
  have hcap : ∀ (α : singularCochain M ℤ (k + 1))
      (c : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)).cycles k),
      (∀ φ : singularCochain M ℤ k,
        singularChainEval ℤ k φ
            (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)).iCycles k).hom c) =
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α) μ) →
      ∀ φ : singularCochain M' ℤ k,
        singularChainEval ℤ k φ
            (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M')).iCycles k).hom
                ((HomologicalComplex.cyclesMap
                  (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
                    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)) k).hom c)) =
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ
            (singularCochainMap ℤ ℤ (k + 1) g α)) (singularChainPush (k + (k + 1)) f μ) := by
    intro α c hc φ
    have h5 : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M')).iCycles k).hom
            ((HomologicalComplex.cyclesMap
              (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)) k).hom c) =
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).f k).hom
            (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)).iCycles k).hom c) :=
      congrArg (fun F => F.hom c) (HomologicalComplex.cyclesMap_i
        (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)) k)
    rw [h5, ← singularChainEval_singularCochainMap, hc, hpush, hcup, hback]
  refine ⟨hT2, e.compactSpace, inferInstance, ?_, ?_,
    singularChainPush (k + (k + 1)) f μ, singularCochainMap ℤ ℤ (k + 1) g α,
    singularCochainMap ℤ ℤ (k + 1) g α', singularCochainMap ℤ ℚ k g γ,
    singularCochainMap ℤ ℚ k g γ',
    (HomologicalComplex.cyclesMap (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)) k).hom c,
    (HomologicalComplex.cyclesMap (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)) k).hom c',
    hμ.push_homeomorph e hd ho, fun σ => ?_, fun σ => ?_, hcap α c hc, ?_, hcap α' c' hc', ?_,
    ?_⟩
  · exact AddMonoidHom.isOfFinAddOrder (LinearMap.toAddMonoidHom _) hy
  · exact AddMonoidHom.isOfFinAddOrder (LinearMap.toAddMonoidHom _) hz
  · rw [← singularCochainMap_singularCoboundary, singularCochainMap_apply, hγ,
      singularCochainMap_apply]
  · rw [← singularCochainMap_singularCoboundary, singularCochainMap_apply, hγ',
      singularCochainMap_apply]
  · rw [← hcy]
    exact (congrArg (fun F => F.hom c) (HomologicalComplex.homologyπ_naturality
      (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)) k)).symm
  · rw [← hcz]
    exact (congrArg (fun F => F.hom c') (HomologicalComplex.homologyπ_naturality
      (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)) k)).symm
  · have h6 : singularCochainMap ℤ (AddCircle (1 : ℚ)) k f
        (fun σ => ((singularCochainMap ℤ ℚ k g γ σ : ℚ) : AddCircle (1 : ℚ))) =
        fun σ => ((γ σ : ℚ) : AddCircle (1 : ℚ)) := by
      funext σ
      exact congrArg (fun r : ℚ => (r : AddCircle (1 : ℚ))) (congrFun (hback ℚ k γ) σ)
    rw [hpush, hcup', hback, h6]

end Manifold
