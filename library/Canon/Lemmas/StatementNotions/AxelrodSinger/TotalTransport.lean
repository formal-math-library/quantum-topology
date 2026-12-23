/-
The smooth part of a propagator on the diagonal under isomorphisms of flat bundles.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Transport.Kernel
import Canon.Lemmas.StatementNotions.AxelrodSinger.NearbyVectors
import Canon.Lemmas.StatementNotions.AxelrodSinger.TotalKernel

/-!
# Naturality of the values on the diagonal

The smooth part of a kernel at one point is a limit along pairs of vectors equal in a chart.  A
diffeomorphism carries them to pairs which differ by a multiple of the distance of the points, on
which a polar kernel has the same limit.  So a kernel that is polar off the diagonal has its smooth
part as value on the diagonal if its image has.

## Main results

* `StatementNotions.AxelrodSinger.hasDiagonalValue_of_pushKernel`.
-/

open Set Filter Module Asymptotics Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.AxelrodSinger

open Jacobi.Diagram (transferDeriv tangentCoordChange_transferDeriv)

/-- The model space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A smooth function differs from its value at a point by the order of the distance to the
point in a chart. -/
private theorem isBigO_sub_extChartAt {f : M → E₃} {x : M}
    (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, E₃) ∞ f x) :
    (fun y => f y - f x) =O[𝓝[≠] x] fun y => extChartAt (𝓡 3) x y - extChartAt (𝓡 3) x x := by
  set e := extChartAt (𝓡 3) x
  have hg : ContDiffWithinAt ℝ ∞ (f ∘ e.symm) (range (𝓡 3)) (e x) := (contMDiffAt_iff.1 hf).2
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at hg
  have h1 := ((hg.differentiableAt (by simp)).hasFDerivAt.isBigO_sub).comp_tendsto
    ((continuousAt_extChartAt (I := 𝓡 3) x).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {x}ᶜ)))
  refine h1.congr' ?_ EventuallyEq.rfl
  filter_upwards [nhdsWithin_le_nhds (extChartAt_source_mem_nhds (I := 𝓡 3) x)] with y hy
  simp only [Function.comp_apply]
  rw [e.left_inv hy, e.left_inv (mem_extChartAt_source x)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E] {hP : P.IsSmooth (𝓡 3) I I'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {Q : PrincipalBundle G N} [ChartedSpace H'' Q.E]
  [IsManifold I'' ∞ Q.E] {hQ : Q.IsSmooth (𝓡 3) I I''}
  {Θ : P.flatConnections I I' hP} {Θ' : Q.flatConnections I I'' hQ}
  {φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N} {Φ : P.E ≃ₘ^∞⟮I', I''⟯ Q.E}
  {B : LinearMap.BilinForm ℝ E}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) univ}
  {L L₀ : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

/-- **A kernel which is polar off the diagonal and whose image has its smooth part on the diagonal
has its own there.** -/
theorem hasDiagonalValue_of_pushKernel (h : IsConnectionIso Θ Θ' φ Φ)
    (hL : IsPolarKernel Θ B τ hτ L₀ ρ) (hB : ∀ x y, B x y = B y x)
    (heq : ∀ p q : P.E, P.proj p ≠ P.proj q → L p q = L₀ p q)
    (h0 : Gauge.HasDiagonalValue Θ' (pullKernel φ.symm Φ.symm L)) :
    Gauge.HasDiagonalValue Θ L := by
  intro U s hs x hx v w ξ ζ
  have hne : (𝓝[≠] x).NeBot := neBot_punctured_nhds x
  have hoff : ∀ᶠ y in 𝓝[≠] x, y ∈ U ∧ L (s x) (s y) = L₀ (s x) (s y) := by
    filter_upwards [nhdsWithin_le_nhds (hs.1.mem_nhds hx), self_mem_nhdsWithin] with y hy hyx
    exact ⟨hy, heq _ _ (by rw [(hs.2.2 x hx).1, (hs.2.2 y hy).1]; exact Ne.symm hyx)⟩
  -- the limit along the chart at `x`
  have hX := tendsto_antisymmetric_part hL hB hs hx ξ ζ v w (fun _ => v) (fun _ => w)
    (by simpa using isBigO_zero _ _) (by simpa using isBigO_zero _ _)
  -- the vectors carried from the chart at the image
  let T : E₃ →L[ℝ] E₃ := mfderiv (𝓡 3) (𝓡 3) φ x
  let V : E₃ → M → E₃ := fun u y => transferDeriv φ.symm (φ x) x (φ y) (T u)
  have hVs : ∀ u, ContMDiffAt (𝓡 3) 𝓘(ℝ, E₃) ∞ (V u) x := by
    intro u
    have hA := (φ.symm.contMDiff.contMDiffAt (x := φ x)).mfderiv_const (m := ∞) le_rfl
    have hA' : ContMDiffAt (𝓡 3) 𝓘(ℝ, E₃ →L[ℝ] E₃) ∞ (transferDeriv φ.symm (φ x) x) (φ x) := by
      refine hA.congr_of_eventuallyEq ?_
      filter_upwards [(chartAt E₃ (φ x)).open_source.mem_nhds (mem_chart_source E₃ (φ x)),
        φ.symm.continuous.continuousAt.preimage_mem_nhds
          ((chartAt E₃ (φ.symm (φ x))).open_source.mem_nhds
            (mem_chart_source E₃ (φ.symm (φ x))))] with z hz hz'
      refine Eq.trans ?_ (inTangentCoordinates_eq _ _ _ hz hz').symm
      show transferDeriv φ.symm (φ x) x z = transferDeriv φ.symm (φ x) (φ.symm (φ x)) z
      rw [φ.symm_apply_apply]
    exact (hA'.comp x φ.contMDiff.contMDiffAt).clm_apply contMDiffAt_const
  have hVx : ∀ u, V u x = u := by
    intro u
    show transferDeriv φ.symm (φ x) x (φ x) (T u) = u
    unfold Jacobi.Diagram.transferDeriv
    rw [φ.symm_apply_apply]
    show tangentCoordChange (𝓡 3) x x x (mfderiv (𝓡 3) (𝓡 3) φ.symm (φ x)
      (tangentCoordChange (𝓡 3) (φ x) (φ x) (φ x) (T u))) = u
    rw [tangentCoordChange_self (mem_extChartAt_source (I := 𝓡 3) (φ x))]
    exact (tangentCoordChange_self (mem_extChartAt_source (I := 𝓡 3) x)).trans
      (Manifold.mfderiv_symm_mfderiv φ (by simp) x _ rfl u)
  have hV : ∀ u, (fun y => V u y - u) =O[𝓝[≠] x]
      fun y => extChartAt (𝓡 3) x y - extChartAt (𝓡 3) x x := fun u =>
    (isBigO_sub_extChartAt (hVs u)).congr_left fun y => by rw [hVx]
  have hY := tendsto_antisymmetric_part hL hB hs hx ξ ζ v w (V v) (V w) (hV v) (hV w)
  -- the limit along the chart at the image
  have hφ : Tendsto φ (𝓝[≠] x) (𝓝[≠] φ x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((φ.continuous.tendsto x).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun y hy e => hy (φ.injective e))
  have hlim := (h0 _ _ (h.isParallelSection_map hs) (φ x)
    (show φ.symm (φ x) ∈ U by rwa [φ.symm_apply_apply]) (T v) (T w) ξ ζ).comp hφ
  have hsecond : ∀ {y : M}, y ∈ (extChartAt (𝓡 3) x).source → ∀ u,
      tangentCoordChange (𝓡 3) x y y (V u y) =
        mfderiv (𝓡 3) (𝓡 3) φ.symm (φ y) (tangentCoordChange (𝓡 3) (φ x) (φ y) (φ y) (T u)) := by
    intro y hys u
    have key : ∀ z : M, z = y → tangentCoordChange (𝓡 3) x z z (V u y) =
        tangentCoordChange (𝓡 3) x y y (V u y) := by
      rintro z rfl; rfl
    rw [← key _ (φ.symm_apply_apply y)]
    exact tangentCoordChange_transferDeriv φ.symm (by rw [φ.symm_apply_apply]; exact hys) (T u)
  have hread : ∀ {y : M}, y ∈ U → y ∈ (extChartAt (𝓡 3) x).source → ∀ ξ ζ : E,
      pullKernel φ.symm Φ.symm L (Φ (s (φ.symm (φ x)))) (Φ (s (φ.symm (φ y))))
          ![(T v, tangentCoordChange (𝓡 3) (φ x) (φ y) (φ y) (T v)),
            (T w, tangentCoordChange (𝓡 3) (φ x) (φ y) (φ y) (T w))] ξ ζ =
        L (s x) (s y) ![(v, tangentCoordChange (𝓡 3) x y y (V v y)),
          (w, tangentCoordChange (𝓡 3) x y y (V w y))] ξ ζ := by
    intro y hy hys ξ ζ
    show L (Φ.symm (Φ (s (φ.symm (φ x))))) (Φ.symm (Φ (s (φ.symm (φ y))))) _ ξ ζ = _
    dsimp only
    rw [φ.symm_apply_apply, φ.symm_apply_apply, h.proj, h.proj, (hs.2.2 x hx).1,
      (hs.2.2 y hy).1, Φ.symm_apply_apply, Φ.symm_apply_apply]
    refine congrArg (fun f => L (s x) (s y) f ξ ζ) (funext fun j => ?_)
    fin_cases j
    · exact Prod.ext (Manifold.mfderiv_symm_mfderiv φ (by simp) x _ rfl v) (hsecond hys v).symm
    · exact Prod.ext (Manifold.mfderiv_symm_mfderiv φ (by simp) x _ rfl w) (hsecond hys w).symm
  have hval : pullKernel φ.symm Φ.symm L (Φ (s (φ.symm (φ x)))) (Φ (s (φ.symm (φ x))))
      ![(T v, T v), (T w, T w)] ξ ζ = L (s x) (s x) ![(v, v), (w, w)] ξ ζ := by
    have h1 := hread hx (mem_extChartAt_source x) ξ ζ
    rw [hVx, hVx, tangentCoordChange_self (mem_extChartAt_source (I := 𝓡 3) (φ x)),
      tangentCoordChange_self (mem_extChartAt_source (I := 𝓡 3) (φ x)),
      tangentCoordChange_self (mem_extChartAt_source (I := 𝓡 3) x),
      tangentCoordChange_self (mem_extChartAt_source (I := 𝓡 3) x)] at h1
    exact h1
  have hρ : L (s x) (s x) ![(v, v), (w, w)] ξ ζ = ρ (s x) ![v, w] ξ ζ := by
    refine hval.symm.trans (tendsto_nhds_unique (hlim.congr' ?_) hY)
    filter_upwards [hoff, nhdsWithin_le_nhds (extChartAt_source_mem_nhds (I := 𝓡 3) x)]
      with y hy hys
    rw [← hy.2]
    exact congrArg (· / 2) (congrArg₂ (· - ·) (hread hy.1 hys ξ ζ) (hread hy.1 hys ζ ξ))
  rw [hρ]
  refine hX.congr' ?_
  filter_upwards [hoff] with y hy
  rw [hy.2]

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun y : N => TangentSpace (𝓡 3) y)}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}

/-- **The contributions of a metric and of its pull-back are equal.**  The propagators are assumed
to agree off the diagonal with polar kernels. -/
theorem isLoopContribution_pullback (h : IsConnectionIso Θ Θ' φ Φ) (ho : o.Preserves o' φ)
    (hX : ∀ L, IsPropagatorKernel Θ (Manifold.pullbackMetric φ g) o B L →
      ∃ (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
        (hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) univ)
        (L₀ : P.E → P.E → (E₃ × E₃) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
        (ρ : P.E → E₃ [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)),
        IsPolarKernel Θ B τ hτ L₀ ρ ∧ ∀ p q, P.proj p ≠ P.proj q → L p q = L₀ p q)
    (hY : ∀ L, IsPropagatorKernel Θ' g o' B L →
      ∃ (τ : (p : N) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
        (hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) univ)
        (L₀ : Q.E → Q.E → (E₃ × E₃) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
        (ρ : Q.E → E₃ [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)),
        IsPolarKernel Θ' B τ hτ L₀ ρ ∧ ∀ p q, Q.proj p ≠ Q.proj q → L p q = L₀ p q)
    {l : ℕ} {r : ℝ} (hr : IsLoopContribution (I := I) Θ' g o' B l r) :
    IsLoopContribution (I := I) Θ (Manifold.pullbackMetric φ g) o B l r := by
  obtain ⟨hB, hac, ⟨L', hL', hd'⟩, hall⟩ := hr
  refine ⟨hB, h.isAcyclic hac, ⟨_, h.isPropagatorKernel_pullKernel ho hL', ?_⟩, fun L₀ hL₀ hd₀ => ?_⟩
  · obtain ⟨τ, hτ, L₀, ρ, hp, heq⟩ := hX _ (h.isPropagatorKernel_pullKernel ho hL')
    refine hasDiagonalValue_of_pushKernel h hp hL'.1.1.eq heq ?_
    have e := h.symm.pullKernel_pullKernel_symm L'
    exact e.symm ▸ hd'
  · have hpush := h.isPropagatorKernel_pushKernel ho hL₀
    obtain ⟨τ, hτ, L₁, ρ, hp, heq⟩ := hY _ hpush
    obtain ⟨J, hJ, hsum⟩ := hall _ hpush (hasDiagonalValue_of_pushKernel h.symm hp
      hL₀.1.1.eq heq ((h.pullKernel_pullKernel_symm L₀).symm ▸ hd₀))
    refine ⟨J, fun D hD => ?_, hsum⟩
    have := h.isGraphIntegral_pullKernel ho D (hJ D hD)
    rwa [h.pullKernel_pullKernel_symm] at this

end StatementNotions.AxelrodSinger

end
