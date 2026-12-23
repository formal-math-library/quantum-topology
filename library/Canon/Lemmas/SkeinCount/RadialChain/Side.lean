/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.Cotangent.BaseFunction
import Canon.Lemmas.ComplementaryLemmas.Cotangent.ZeroSection
import Canon.Lemmas.Manifold.PositiveNearBoundary
import Canon.Lemmas.SkeinCount.Compatible
import Canon.Lemmas.SkeinCount.RadialChain

/-!
# The sides of a Lagrangian

A vector field without zeros on a Lagrangian `L` divides the covectors near the zero section of
`T*L` into those that are positive and those that are negative on it, so it gives `L` two sides in a
neighbourhood that is identified with one of the zero section.  A map of a manifold with boundary on
`L` takes its values on one side, near a boundary point where an outward vector goes to the other.

## Main results

* `SkeinsOnBranes.CotangentTube.exists_apply_eq`: the value on the vector field as a function on the
  ambient manifold.
* `SkeinsOnBranes.CotangentTube.eventually_mem_image`: maps leave the Lagrangian on one side.
-/

open Filter Manifold Set Topology
open scoped ContDiff

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {v : ∀ m : M, TangentSpace IM m}

/-- The value of a covector on a smooth vector field is a smooth function of the covector. -/
theorem contMDiff_covector_apply
    (hv : ContMDiff IM IM.tangent ∞ fun m => (⟨m, v m⟩ : TangentBundle IM M)) :
    ContMDiff (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) ∞
      fun p : CotangentBundle IM M => (p.2 (v p.1) : ℝ) := fun p => by
  have h := ContMDiff.clm_bundle_apply (E₂ := Bundle.Trivial M ℝ) (F₂ := ℝ)
    (contMDiff_id (I := IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (M := CotangentBundle IM M))
    (hv.comp (Bundle.contMDiff_proj _))
  exact (Bundle.contMDiffAt_totalSpace.1 (h p)).2

variable [FiniteDimensional ℝ F] {i : M → X} (T : CotangentTube σ IM i)

/-- **The value of the covectors on a vector field** as a function near the Lagrangian.  The form
makes its derivative of the vector field. -/
theorem CotangentTube.exists_apply_eq (hi : σ.IsLagrangianEmbedding IM i)
    (hv : ContMDiff IM IM.tangent ∞ fun m => (⟨m, v m⟩ : TangentBundle IM M)) (m : M) :
    ∃ k : X → ℝ, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ k (i m) ∧
      (∀ᶠ x in 𝓝 (i m), ∃ p ∈ T.domain, T.toFun p = x ∧ k x = p.2 (v p.1)) ∧
      ∀ u : E, @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k (i m) u) =
        σ.toFun (i m) ![mfderiv IM 𝓘(ℝ, E) i m (v m), u] := by
  obtain ⟨Φ, hq, hΦ⟩ := T.isLocalDiffeomorphOn ⟨⟨m, 0⟩, T.zero_mem_domain m⟩
  have him : Φ ⟨m, 0⟩ = i m := (hΦ hq).symm.trans (T.apply_zero m)
  have hq' : Φ.symm (i m) = ⟨m, 0⟩ := him ▸ Φ.left_inv hq
  have ht : i m ∈ Φ.target := him ▸ Φ.map_source hq
  let k : X → ℝ := fun x => (Φ.symm x).2 (v (Φ.symm x).1)
  have hs : ContMDiffAt 𝓘(ℝ, E) (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ Φ.symm (i m) :=
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds ht)
  have hk : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ k (i m) :=
    (contMDiff_covector_apply hv).contMDiffAt.comp (i m) hs
  have hkΦ {p : CotangentBundle IM M} (hp : p ∈ Φ.source) : k (T.toFun p) = p.2 (v p.1) :=
    congrArg (fun q : CotangentBundle IM M => (q.2 (v q.1) : ℝ))
      ((congrArg Φ.symm (hΦ hp)).trans (Φ.left_inv hp))
  refine ⟨k, hk, ?_, fun u => ?_⟩
  · filter_upwards [Φ.open_target.mem_nhds ht, hs.continuousAt.preimage_mem_nhds
      (hq' ▸ T.isOpen_domain.mem_nhds (T.zero_mem_domain m))] with x hx hx'
    exact ⟨Φ.symm x, hx', (hΦ (Φ.map_target hx)).trans (Φ.right_inv hx), rfl⟩
  · let D : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k (i m)
    have hD {x : X} (hx : x = i m) : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k x D := by
      subst hx
      exact (hk.mdifferentiableAt (by simp)).hasMFDerivAt
    let B := ConifoldTransition.pullbackBilinear (.id ℝ E) (σ.toFun (i m))
    have hB (v w : E) : B v w = σ.toFun (i m) ![v, w] :=
      ConifoldTransition.pullbackBilinear_apply (.id ℝ E) _ _ _
    let Di : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) i m
    let α : F →L[ℝ] ℝ := (B.flip u).comp Di
    -- along the fibres
    let γ : ℝ → CotangentBundle IM M := fun t => ⟨m, t • α⟩
    have hγ0 : γ 0 = ⟨m, 0⟩ := congrArg (Bundle.TotalSpace.mk m) (zero_smul ℝ α)
    have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) γ 0 := by
      have h : HasDerivAt (fun t : ℝ => t • α) α 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const α
      exact (hasMFDerivWithinAt_univ.1 (ComplementaryLemmas.hasMFDerivWithinAt_fibre (x := m)
        h.hasDerivWithinAt)).mdifferentiableAt
    have hTγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (T.toFun ∘ γ) 0 := by
      refine MDifferentiableAt.comp (0 : ℝ) ?_ hγ
      rw [hγ0]
      exact (T.isLocalDiffeomorphOn ⟨_, T.zero_mem_domain m⟩).mdifferentiableAt (by simp)
    let N : E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (T.toFun ∘ γ) 0 (1 : ℝ)
    have hN : D N = α (v m) := by
      have h1 := (hD ((congrArg T.toFun hγ0).trans (T.apply_zero m))).comp (0 : ℝ) hTγ.hasMFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => t * α (v m)) (α (v m)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (α (v m))
      have h3 : k ∘ T.toFun ∘ γ =ᶠ[𝓝 0] fun t => t * α (v m) := by
        filter_upwards [hγ.continuousAt.preimage_mem_nhds
          (by rw [hγ0]; exact Φ.open_source.mem_nhds hq)] with t ht
        exact hkΦ ht
      have h4 := hasMFDerivAt_unique h1 (h2.hasFDerivAt.hasMFDerivAt.congr_of_eventuallyEq h3)
      exact (DFunLike.congr_fun h4 (1 : ℝ)).trans (one_smul ℝ (α (v m)))
    -- along the Lagrangian
    obtain ⟨w, hw⟩ := hi.exists_mfderiv_eq m (u - N) fun w => by
      refine (hB _ _).symm.trans ?_
      rw [map_sub, sub_eq_zero]
      exact ((hB _ _).trans (T.pairing m α w)).symm
    have hDi : D (Di w) = 0 := by
      have h1 := (hD rfl).comp m (hi.1.contMDiff.mdifferentiable (by simp) m).hasMFDerivAt
      have h2 : k ∘ i =ᶠ[𝓝 m] fun _ => 0 := by
        filter_upwards [(ComplementaryLemmas.hasMFDerivAt_zeroSection m).continuousAt.preimage_mem_nhds
          (Φ.open_source.mem_nhds hq)] with y hy
        exact (congrArg k (T.apply_zero y).symm).trans (hkΦ hy)
      exact DFunLike.congr_fun (hasMFDerivAt_unique h1
        ((hasMFDerivAt_const (0 : ℝ) m).congr_of_eventuallyEq h2)) w
    have h1 : u = N + Di w := (add_eq_of_eq_sub' hw).symm
    refine (congrArg D h1).trans ?_
    rw [map_add, hN, hDi, add_zero]
    exact hB _ _

/-- **A map leaves the Lagrangian on one side.**  Let a map of a manifold send a point of the
boundary, and the boundary near it, to the Lagrangian, and let the form pair the vector field
negatively with the image of an outward vector.  Near the point the map takes its values in the
covectors that are positive on the vector field, and on the Lagrangian. -/
theorem CotangentTube.eventually_mem_image (hi : σ.IsLagrangianEmbedding IM i)
    (hv : ContMDiff IM IM.tangent ∞ fun m => (⟨m, v m⟩ : TangentBundle IM M)) {m : M} {n : ℕ}
    [NeZero n] {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace n) W]
    [IsManifold (𝓡∂ n) ∞ W] {f : W → X} {p : W} (hf : ContMDiffAt (𝓡∂ n) 𝓘(ℝ, E) ∞ f p)
    (hfp : f p = i m) (hfb : ∀ᶠ w in 𝓝 p, (𝓡∂ n).IsBoundaryPoint w → f w ∈ range i)
    {ν : TangentSpace (𝓡∂ n) p} (hν : IsOutwardPointing (𝓡∂ n) p ν)
    (hd : σ.toFun (i m) ![mfderiv IM 𝓘(ℝ, E) i m (v m), mfderiv (𝓡∂ n) 𝓘(ℝ, E) f p ν] < 0) :
    ∀ᶠ w in 𝓝 p, f w ∈ T.toFun '' {q ∈ T.domain | 0 < q.2 (v q.1) ∨ q.2 = 0} := by
  obtain ⟨k, hk, hkT, hkd⟩ := T.exists_apply_eq hi hv m
  have hkf : ContMDiffAt (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ (k ∘ f) p :=
    ContMDiffAt.comp p (hfp.symm ▸ hk) hf
  have hT : ∀ᶠ w in 𝓝 p, ∃ q ∈ T.domain, T.toFun q = f w ∧ k (f w) = q.2 (v q.1) :=
    hf.continuousAt.eventually (hfp.symm ▸ hkT)
  -- the covectors vanish on the Lagrangian
  have h0 {w : W} {q : CotangentBundle IM M} (hq : q ∈ T.domain) (hqw : T.toFun q = f w)
      (hw : f w ∈ range i) : q.2 = 0 := by
    obtain ⟨m', hm'⟩ := hw
    rw [T.injOn hq (T.zero_mem_domain m') (hqw.trans (hm'.symm.trans (T.apply_zero m').symm))]
  have hpos := eventually_pos_of_isOutwardPointing (hkf.of_le (by simp))
    (by
      filter_upwards [hfb, hT] with w hw ⟨q, hq, hqw, hkq⟩ hwb
      rw [Function.comp_apply, hkq, h0 hq hqw (hw hwb)]
      rfl) hν (by
        have h1 {x : X} (hx : x = i m) (u : E) : @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k x u) =
            σ.toFun (i m) ![mfderiv IM 𝓘(ℝ, E) i m (v m), u] := by
          subst hx
          exact hkd u
        have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k (f p) := by
          rw [hfp]
          exact hk.mdifferentiableAt (by simp)
        refine lt_of_eq_of_lt (α := ℝ) ?_ hd
        exact (mfderiv_comp_apply p h2 (hf.mdifferentiableAt (by simp)) ν).trans (h1 hfp _))
  filter_upwards [hfb, hT, hpos] with w hw ⟨q, hq, hqw, hkq⟩ hwi
  refine ⟨q, ⟨hq, ?_⟩, hqw⟩
  rcases (𝓡∂ n).isInteriorPoint_or_isBoundaryPoint w with h | h
  · exact .inl (hkq ▸ hwi h)
  · exact .inr (h0 hq hqw (hw h))

end SkeinsOnBranes
