/-
Limits of families of maps taken in the index and the point together.
-/
import Canon.Lemmas.Riemannian.FlowLimit.SmoothLimit

/-!
# Limits in the index and the point together

A family that converges uniformly near a point to a map continuous there converges to its value
in the index and the point together, and limits of this kind commute with the algebraic
operations. `SmoothLimit.hasFDerivAt_of_tendsto_prod` differentiates such a limit.
-/

open Set Filter Topology

namespace SmoothLimit

variable {ι X F : Type*} {l : Filter ι}

/-- Uniform convergence near a point to a map continuous there is convergence in the index and
the point together. -/
theorem tendsto_prod_of_tendstoUniformlyOn [TopologicalSpace X] [PseudoMetricSpace F]
    {f : ι → X → F} {g : X → F} {V : Set X} {x : X} (hV : V ∈ 𝓝 x)
    (h : TendstoUniformlyOn f g l V) (hg : ContinuousAt g x) :
    Tendsto (fun p : ι × X => f p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (g x)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [prod_mem_prod (Metric.tendstoUniformlyOn_iff.1 h (ε / 2) (half_pos hε))
    (inter_mem hV (Metric.tendsto_nhds.1 hg (ε / 2) (half_pos hε)))] with p hp
  calc dist (f p.1 p.2) (g x) ≤ dist (g p.2) (f p.1 p.2) + dist (g p.2) (g x) :=
        dist_triangle_left _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hp.1 p.2 hp.2.1) hp.2.2
    _ = ε := add_halves ε

/-- A family uniformly Cauchy on two sets is uniformly Cauchy on their union. -/
theorem uniformCauchySeqOn_union [UniformSpace F] {f : ι → X → F} {s t : Set X}
    (hs : UniformCauchySeqOn f l s) (ht : UniformCauchySeqOn f l t) :
    UniformCauchySeqOn f l (s ∪ t) := fun u hu => by
  filter_upwards [hs u hu, ht u hu] with p h1 h2 x hx using hx.elim (h1 x) (h2 x)

/-- A family uniformly Cauchy near each point is uniformly Cauchy on compact sets. -/
theorem uniformCauchySeqOn_of_nhds [TopologicalSpace X] [UniformSpace F] {f : ι → X → F}
    {K : Set X} (hK : IsCompact K) (h : ∀ x ∈ K, ∃ V ∈ 𝓝 x, UniformCauchySeqOn f l V) :
    UniformCauchySeqOn f l K := by
  refine hK.induction_on (p := fun s => UniformCauchySeqOn f l s) ?_ ?_ ?_ ?_
  · exact fun u _ => Eventually.of_forall fun _ x hx => hx.elim
  · exact fun s t hst ht => ht.mono hst
  · exact fun s t hs ht => uniformCauchySeqOn_union hs ht
  · intro x hx
    obtain ⟨V, hV, hVC⟩ := h x hx
    exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, hVC⟩

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- If derivatives converge in the index and the point together, and the maps converge near the
point, then the limit is differentiable there, with the limit as derivative. -/
theorem hasFDerivAt_of_tendsto_prod [NeBot l] {f : ι → E → G} {f' : ι → E → E →L[ℝ] G}
    {g : E → G} {g' : E →L[ℝ] G} {x : E}
    (hd : ∀ᶠ p : ι × E in l ×ˢ 𝓝 x, HasFDerivAt (f p.1) (f' p.1 p.2) p.2)
    (hf' : Tendsto (fun p : ι × E => f' p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 g'))
    (hg : ∀ᶠ z in 𝓝 x, Tendsto (fun i => f i z) l (𝓝 (g z))) : HasFDerivAt g g' x :=
  hasFDerivAt_of_tendstoUniformlyOnFilter (g' := fun _ => g')
    (tendstoUniformlyOnFilter_iff_tendsto.2
      (((tendsto_const_nhds (x := g')).prodMk_nhds hf').mono_right (nhds_le_uniformity g')))
    hd hg

end SmoothLimit
