/-
Orientations of totally branched completions.
-/
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.FlatTubes
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.OrientationExtension

/-!
# Orientations of completions

Let `p` be a covering of the complement of a closed surface `Z`, flat in a four-manifold, that is
totally branched over `Z`.  The covering is dense in its completion and meets the charts at the
branch set in connected sets, so its orientations extend to the completion; maps of completions
keep the extensions when the maps of the coverings keep the orientations.

## Main results

* `FarTopology.CG.IsTotallyBranched.denseRange_ofCover`: density.
* `FarTopology.CG.IsTotallyBranched.exists_orientation`: the orientation of the completion.
* `FarTopology.CG.IsTotallyBranched.mapsOrientation_completion`: maps keep it.
-/

open Set Topology CassonGordon AlgebraicTopology TopManifold

noncomputable section

namespace FarTopology.CG

variable {X : Type} [TopologicalSpace X] {Z : Set X} {E : Type} [TopologicalSpace E]
  {p : E → ↥Zᶜ} {T : E ≃ₜ E}

/-- The covering, included in the completion. -/
def coverInclusion (hp : IsCoveringMap p) : C(E, Completion p) :=
  ⟨Completion.ofCover, (Completion.isOpenEmbedding_ofCover hp.continuous).continuous⟩

/-- **Density.**  A totally branched covering is dense in its completion. -/
theorem IsTotallyBranched.denseRange_ofCover (h : IsTotallyBranched p T) :
    DenseRange (Completion.ofCover (p := p)) := fun u => by
  rcases Completion.exists_eq u with ⟨a, rfl⟩ | ⟨z, rfl⟩
  · exact subset_closure (mem_range_self a)
  · rw [mem_closure_iff_nhds]
    intro U hU
    rw [Completion.nhds_ofBranch] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨e, he⟩ := h.2.2 z z.2 V hV
    exact ⟨_, hVU (show Completion.proj (Completion.ofCover e) ∈ V from he.source_mem),
      mem_range_self e⟩

variable [T2Space X]

/-- **The orientation of the completion.** -/
theorem IsTotallyBranched.exists_orientation (h : IsTotallyBranched p T) (hp : IsCoveringMap p)
    {n : ℕ} (hn : 0 < n) (hcard : ∀ y, Nat.card (p ⁻¹' {y}) = n)
    (hflat : ∀ z ∈ Z, HasFlatChartAt 4 2 Z z) {O : singularChain E 4 → E → Prop}
    (hO : IsOrientation O) :
    ∃ O' : singularChain (Completion p) 4 → Completion p → Prop,
      IsOrientation O' ∧ MapsOrientation (coverInclusion hp) O O' := by
  have : T2Space E := hp.t2Space
  have : T2Space (Completion p) := Completion.t2Space
  refine exists_orientation_extension (by norm_num)
    (Completion.isOpenEmbedding_ofCover hp.continuous) h.denseRange_ofCover hO fun u hu => ?_
  rcases Completion.exists_eq u with ⟨a, rfl⟩ | ⟨z, rfl⟩
  · exact absurd (mem_range_self a) hu
  · obtain ⟨Φ, hx, hΦ⟩ := hflat z z.2
    obtain ⟨b, Φ', -, hsrc, -, -, hpc⟩ := h.exists_chart hp hn hcard
      (fun b _ hr => ⟨(convex_ball b _).contractibleSpace ⟨b, Metric.mem_ball_self hr⟩,
        Metric.isOpen_ball.locallyPathConnectedSpace⟩)
      planeTubeCoordinates planeTubeCoordinates_mem_coordPlane Φ hx hΦ z.2
    exact ⟨Φ', hsrc, hpc.isConnected.isPreconnected⟩

/-- **Maps of completions keep the extended orientations.** -/
theorem IsTotallyBranched.mapsOrientation_completion {X' : Type} [TopologicalSpace X']
    [T2Space X'] {Z' : Set X'} {E' : Type} [TopologicalSpace E'] {p' : E' → ↥Z'ᶜ}
    (h : IsTotallyBranched p T) (hp : IsCoveringMap p) (hp' : IsCoveringMap p')
    {O : singularChain E 4 → E → Prop} {O' : singularChain E' 4 → E' → Prop}
    (hO : IsOrientation O) {P : singularChain (Completion p) 4 → Completion p → Prop}
    {P' : singularChain (Completion p') 4 → Completion p' → Prop} (hP : IsOrientation P)
    (hP' : IsOrientation P') (hι : MapsOrientation (coverInclusion hp) O P)
    (hι' : MapsOrientation (coverInclusion hp') O' P') {f : C(Completion p, Completion p')}
    (hf : IsOpenEmbedding f) {g : C(E, E')} (hg : MapsOrientation g O O')
    (hfg : ∀ a, f (Completion.ofCover a) = Completion.ofCover (g a)) : MapsOrientation f P P' := by
  have : T2Space E := hp.t2Space
  have : T2Space E' := hp'.t2Space
  have : T2Space (Completion p) := Completion.t2Space
  have : T2Space (Completion p') := Completion.t2Space
  refine mapsOrientation_of_denseRange (by norm_num) hP hP' hO
    (j := coverInclusion hp) h.denseRange_ofCover hι hf fun z a hz => ?_
  have e : f.comp (coverInclusion hp) = (coverInclusion hp').comp g := ContinuousMap.ext hfg
  rw [e, singularChainPush_comp]
  exact hι' _ _ (hg z a hz)

end FarTopology.CG
