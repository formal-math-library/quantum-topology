/-
Families smooth in a parameter, a time and a point.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TimeFamily
import Canon.Lemmas.Manifold.Divergence.WeakDerivative

/-!
# Families of a parameter, a time and a point

The derivative in time of a family smooth in a parameter, a time and a point is smooth in them,
each member is a smooth family of the time and the point, and the family is smooth in each chart.

## Main results

* `FarTopology.InstantonClosed.contMDiff_deriv_parameterFamily`: the derivative in time.
* `FarTopology.InstantonClosed.isSmoothFamily_member`: the members.
* `FarTopology.InstantonClosed.contDiffOn_chart_parameterFamily`: the family in a chart.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The derivative in time of a family smooth in a parameter, the time and the point is smooth in
them. -/
theorem contMDiff_deriv_parameterFamily {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℝ → ℝ → M → V}
    (hF : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞
      fun p : (ℝ × ℝ) × M => F p.1.1 p.1.2 p.2) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞
      fun p : (ℝ × ℝ) × M => deriv (fun s => F p.1.1 s p.2) p.1.2 := by
  set X : Fin 1 → (p : (ℝ × ℝ) × M) → TangentSpace (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) p :=
    fun _ _ => (((0 : ℝ), (1 : ℝ)), 0) with hX
  have hXs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)).tangent ∞
      fun p => (⟨p, X 0 p⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) ((ℝ × ℝ) × M)) := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ)).tangent ∞
        fun q : ℝ × ℝ => (⟨q, ((0 : ℝ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
      (contMDiff_vectorSpace_iff_contDiff (V := fun _ : ℝ × ℝ => ((0 : ℝ), (1 : ℝ)))).2
        contDiff_const
    exact contMDiff_equivTangentBundleProd_symm.comp ((h1.comp contMDiff_fst).prodMk
      ((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : M → Type _)).comp contMDiff_snd))
  refine (Manifold.contMDiff_frameDeriv hXs hF).congr fun p => ?_
  simp only [Manifold.frameDeriv]
  rw [mfderiv_prod_eq_add_apply (hF.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  simp only [hX]
  erw [map_zero, add_zero]
  have hd : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 q.2 p.2 :=
    (hF.comp (contMDiff_id.prodMk (contMDiff_const (c := p.2)))).contDiff
  exact ((hd.differentiable (by simp) p.1).hasFDerivAt.comp_hasDerivAt p.1.2
    ((hasDerivAt_const p.1.2 p.1.1).prodMk (hasDerivAt_id p.1.2))).deriv

omit [IsManifold (𝓡 3) ∞ M] in
/-- The member of a family smooth in a parameter, the time and the point at one parameter. -/
theorem isSmoothFamily_member {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {F : P → ℝ → M → V}
    (hF : ContMDiff (𝓘(ℝ, P × ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞
      fun p : (P × ℝ) × M => F p.1.1 p.1.2 p.2) (r : P) : IsSmoothFamily (F r) :=
  hF.comp (((contDiff_const.prodMk contDiff_id).comp_contMDiff contMDiff_fst).prodMk contMDiff_snd)

/-- A family smooth in parameters and a point is smooth in a chart. -/
theorem contDiffOn_chart_parameterFamily {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : ℝ × ℝ → M → V}
    (hu : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun q : (ℝ × ℝ) × M => u q.1 q.2)
    (x₀ : M) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) =>
        u q.1 ((extChartAt (𝓡 3) x₀).symm q.2))
      (univ ×ˢ (extChartAt (𝓡 3) x₀).target) := by
  refine contMDiffOn_iff_contDiffOn.1 ?_
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hu.comp_contMDiffOn (contMDiffOn_fst.prodMk
    ((contMDiffOn_extChartAt_symm x₀).comp contMDiffOn_snd fun q hq => hq.2))

end FarTopology.InstantonClosed

end
