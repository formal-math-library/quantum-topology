/-
Chains on one side of a Lagrangian are pushed off it.
-/
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.SkeinCount.SingularBrane.DualField
import Canon.Lemmas.SkeinCount.SingularBrane.ThinCones

/-!
# Chains on one side of a Lagrangian

## Main result

* `SkeinsOnBranes.CotangentTube.exists_eq_add_boundary_of_pos`: a chain near a Lagrangian, in the
  covectors that are positive on a vector field, is one off the Lagrangian up to a boundary.
-/

open AlgebraicTopology Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [T2Space X] [SigmaCompactSpace X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {i : M → X} {k : ℕ}

/-- **Pushing a chain off the Lagrangian, on one side**: a chain in the Lagrangian and the
half-spaces of the covectors that are positive on `v`. -/
theorem CotangentTube.exists_eq_add_boundary_of_pos (T : CotangentTube σ IM i)
    (hi : IsClosedEmbedding i) {v : ∀ m : M, TangentSpace IM m}
    (hv : ContMDiff IM IM.tangent ∞ fun m => (⟨m, v m⟩ : TangentBundle IM M)) (hv0 : ∀ m, v m ≠ 0)
    {d : locallyFiniteChains X (k + 1)}
    (hd : d ∈ locallyFiniteChainsIn (T.toFun '' {p ∈ T.domain | 0 < p.2 (v p.1) ∨ p.2 = 0}) (k + 1))
    (hd' : locallyFiniteBoundary k d ∈ locallyFiniteChainsIn (range i)ᶜ k) :
    ∃ t ∈ locallyFiniteChainsIn (range i)ᶜ (k + 1), ∃ b : locallyFiniteChains X (k + 2),
      d = t + locallyFiniteBoundary (k + 1) b := by
  have : T2Space M := hi.isEmbedding.t2Space
  have : SigmaCompactSpace M := hi.sigmaCompactSpace
  obtain ⟨g⟩ := FloerAnalysis.exists_riemannianMetric_of_modelWithCorners (M := M) (I := IM)
  let V : Set (Manifold.CotangentBundle IM M) := {p | 0 < p.2 (v p.1)}
  have hV : IsOpen V := by
    have h1 := Continuous.clm_bundle_apply (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ)
      (b := fun p : Manifold.CotangentBundle IM M => p.1) (ϕ := fun p => p.2) continuous_id
      (hv.continuous.comp (FiberBundle.continuous_proj _ _))
    exact isOpen_lt continuous_const
      (continuous_snd.comp ((Bundle.Trivial.homeomorphProd M ℝ).continuous.comp h1))
  have hV' : IsCone V := fun p hp s hs => mul_pos hs hp
  have hαV (m : M) : ⟨m, g.inner m (v m)⟩ ∈ V := g.pos m _ (hv0 m)
  have hVα : V ⊆ innerCone V fun m => g.inner m (v m) := fun p hp a b ha hb hab => by
    change 0 < a * g.inner p.1 (v p.1) (v p.1) + b * p.2 (v p.1)
    rcases ha.eq_or_lt with rfl | ha
    · exact add_pos_of_nonneg_of_pos (zero_mul _).ge (mul_pos (by simpa using hab) hp)
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (hαV p.1)) (mul_nonneg hb hp.le)
  obtain ⟨y, hy, b, -, h⟩ := T.exists_eq_add_boundary hi.isClosed_range
    (contMDiff_dualField g hv).continuous hV hV' hαV (z := d) (fun s hs t => by
      obtain ⟨p, ⟨hp, hp'⟩, h⟩ := hd s hs t
      exact ⟨p, ⟨hp, hp'.symm.imp_right fun h => hVα h⟩, h⟩) fun s hs t => .inl (hd' s hs t)
  refine ⟨y, fun s hs t ⟨m, hm⟩ => ?_, b, h⟩
  obtain ⟨p, ⟨hp, hpV⟩, h⟩ := hy s hs t
  obtain rfl : p = ⟨m, 0⟩ :=
    T.injOn hp (T.zero_mem_domain m) (h.trans (hm.symm.trans (T.apply_zero m).symm))
  exact lt_irrefl (0 : ℝ) hpV

end SkeinsOnBranes
