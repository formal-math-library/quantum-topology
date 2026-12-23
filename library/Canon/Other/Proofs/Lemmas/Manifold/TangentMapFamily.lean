import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The tangent maps of a smooth family of maps

If `g : Q → M → N`, with parameters in a normed space `Q`, is smooth in both variables, then so
is the family of tangent maps of `g s`, as a map on `Q × TangentBundle I M`.
-/

open scoped Manifold ContDiff

namespace Canon

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The tangent maps of a smooth family of maps form a smooth family. -/
theorem contMDiff_tangentMap_family {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold I ∞ M] [IsManifold J ∞ N]
    {g : Q → M → N} (hg : ContMDiff (𝓘(ℝ, Q).prod I) J ∞ (fun p : Q × M => g p.1 p.2)) :
    ContMDiff (𝓘(ℝ, Q).prod I.tangent) J.tangent ∞
      (fun p : Q × TangentBundle I M => tangentMap I J (g p.1) p.2) := by
  have h := hg.contMDiff_tangentMap (m := ∞) le_rfl
  have e := contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, Q)) (I' := I) (M := Q) (M' := M)
    (n := ∞)
  have : (fun p : Q × TangentBundle I M => tangentMap I J (g p.1) p.2) =
      tangentMap (𝓘(ℝ, Q).prod I) J (fun p : Q × M => g p.1 p.2) ∘
        (equivTangentBundleProd 𝓘(ℝ, Q) Q I M).symm ∘
        (fun p : Q × TangentBundle I M => ((⟨p.1, 0⟩ : TangentBundle 𝓘(ℝ, Q) Q), p.2)) := by
    funext p
    obtain ⟨s, ⟨x, v⟩⟩ := p
    simp only [Function.comp_apply, equivTangentBundleProd, tangentMap]
    have hd := hg.mdifferentiable (by simp) (s, x)
    congr 1
    show mfderiv I J (g s) x v =
      mfderiv (𝓘(ℝ, Q).prod I) J (fun p : Q × M => g p.1 p.2) (s, x) ((0 : Q), v)
    refine ((mfderiv_prod_eq_add_apply hd).trans ?_).symm
    show mfderiv 𝓘(ℝ, Q) J (fun z : Q => g z x) s (0 : Q) + mfderiv I J (g s) x v = _
    exact (congrArg (· + _) (map_zero _)).trans (zero_add _)
  rw [this]
  exact h.comp (e.comp
    (((Bundle.contMDiff_zeroSection ℝ _).comp contMDiff_fst).prodMk contMDiff_snd))

end Canon
