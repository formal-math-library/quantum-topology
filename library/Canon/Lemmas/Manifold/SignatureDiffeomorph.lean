/-
The signature is a diffeomorphism invariant, also across model spaces.
-/
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.Manifold.SignaturePointValue

/-!
# The signature under diffeomorphisms

An orientation-preserving diffeomorphism, of manifolds of the same dimension over possibly
different models with corners, carries fundamental cycles to fundamental cycles and the pull-back
of relative classes is an isometry of the intersection forms, so the signature is the same.

## Main results

* `Manifold.IsSignature.map_diffeomorph`.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o : Orientation I M} {o' : Orientation I' M'}

/-- **An orientation-preserving diffeomorphism keeps the signature.** -/
theorem IsSignature.map_diffeomorph {k : ℕ} {s : ℤ} (h : IsSignature k o s)
    (ψ : M ≃ₘ^∞⟮I, I'⟯ M') (hψ : o.Preserves o' ψ) (hE : finrank ℝ E' = finrank ℝ E) :
    IsSignature k o' s := by
  obtain ⟨z, Q, hz, hQ, rfl⟩ := isSignature_iff_exists_sigPos_sub_sigNeg.1 h
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hn := hz.1
  let f : C(M, M') := ⟨ψ, ψ.continuous⟩
  let g : C(M', M) := ⟨ψ.symm, ψ.symm.continuous⟩
  have hf : Set.MapsTo f (I.boundary M) (I'.boundary M') := fun x hx =>
    ((ψ.isLocalDiffeomorph x).isBoundaryPoint_iff h0).1 hx
  have hg : Set.MapsTo g (I'.boundary M') (I.boundary M) := fun x hx =>
    ((ψ.symm.isLocalDiffeomorph x).isBoundaryPoint_iff h0).1 hx
  have hz' : IsFundamentalCycle o' (singularChainPush (2 * k + 2 * k) f z) := by
    refine ⟨hE.trans hn, ?_, fun x' hx' => ?_⟩
    · rw [singularChainBoundary_singularChainPush]
      exact singularChainPush_mem_singularChainsIn _ _ hf hz.2.1
    · obtain ⟨x, rfl⟩ := ψ.surjective x'
      have hx : I.IsInteriorPoint x := ((ψ.isLocalDiffeomorph x).isInteriorPoint_iff h0).2 hx'
      exact IsLocalCycleAt.push hn f hx hx' (ψ.mdifferentiable h0 x) (hψ x)
        (fun y hy => ψ.injective hy) (hz.2.2 x hx)
  have hgf' : Set.MapsTo (g.comp f) (I.boundary M) (I.boundary M) := hg.comp hf
  have hfg' : Set.MapsTo (f.comp g) (I'.boundary M') (I'.boundary M') := hf.comp hg
  let F := relativeCohomology.map ℝ ℝ (2 * k) f hf
  let G := relativeCohomology.map ℝ ℝ (2 * k) g hg
  have hgf : g.comp f = ContinuousMap.id M := ContinuousMap.ext ψ.symm_apply_apply
  have hfg : f.comp g = ContinuousMap.id M' := ContinuousMap.ext ψ.apply_symm_apply
  have hidM : Set.MapsTo (ContinuousMap.id M) (I.boundary M) (I.boundary M) := fun _ hx => hx
  have hidM' : Set.MapsTo (ContinuousMap.id M') (I'.boundary M') (I'.boundary M') :=
    fun _ hx => hx
  have hFG : ∀ c, F (G c) = c := fun c => by
    show relativeCohomology.map ℝ ℝ (2 * k) f hf (relativeCohomology.map ℝ ℝ (2 * k) g hg c) = c
    rw [relativeCohomology.map_map ℝ ℝ (2 * k) g f hg hf c hgf',
      relativeCohomology.map_congr ℝ ℝ (2 * k) hgf' hidM hgf, relativeCohomology.map_id,
      LinearMap.id_apply]
  have hGF : ∀ c, G (F c) = c := fun c => by
    show relativeCohomology.map ℝ ℝ (2 * k) g hg (relativeCohomology.map ℝ ℝ (2 * k) f hf c) = c
    rw [relativeCohomology.map_map ℝ ℝ (2 * k) f g hf hg c hfg',
      relativeCohomology.map_congr ℝ ℝ (2 * k) hfg' hidM' hfg, relativeCohomology.map_id,
      LinearMap.id_apply]
  let e : relativeCohomology ℝ M' ℝ (I'.boundary M') (2 * k) ≃ₗ[ℝ]
      relativeCohomology ℝ M ℝ (I.boundary M) (2 * k) :=
    LinearEquiv.ofLinearMap F G (LinearMap.ext hFG) (LinearMap.ext hGF)
  let iso : QuadraticMap.IsometryEquiv (Q.comp e.toLinearMap) Q :=
    { e with map_app' := fun x => rfl }
  refine isSignature_iff_exists_sigPos_sub_sigNeg.2
    ⟨singularChainPush (2 * k + 2 * k) f z, Q.comp e.toLinearMap, hz', fun φ => ?_, ?_⟩
  · show Q (F (Submodule.Quotient.mk φ)) = _
    rw [relativeCohomology.map_mk, hQ, linearCombination_singularChainPush]
    refine congrArg (fun θ => Finsupp.linearCombination ℤ θ z) (funext fun σ => ?_)
    exact cochainCup_naturality (TopCat.toSSet.map (TopCat.ofHom f)) (LinearMap.mul ℝ ℝ) _ _
      φ.1 φ.1 σ
  · have hneg : QuadraticMap.Equivalent (-(Q.comp e.toLinearMap)) (-Q) :=
      ⟨{ e with map_app' := fun x => rfl }⟩
    rw [QuadraticMap.Equivalent.sigPos_eq ⟨iso⟩, ← sigPos_neg (Q := Q.comp e.toLinearMap),
      hneg.sigPos_eq, sigPos_neg]

end Manifold
