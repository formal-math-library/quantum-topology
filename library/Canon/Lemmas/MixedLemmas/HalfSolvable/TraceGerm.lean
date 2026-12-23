/-
Closed cochains of the infinite cyclic covering near the sphere in the trace.
-/
import Canon.Lemmas.TopologicalTheories.CG.PieceP.SphereDiscs
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.TraceComplement
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverEnd
import Canon.Lemmas.MixedLemmas.HalfSolvable.SphereGerm

/-!
# Closed cochains near the sphere in the trace

Let `P` be the trace of the zero-framed surgery along a knot on a filling of the 3-sphere in which
the knot bounds a flat disc, and let `S` be the sphere in `P`.  Let a map from the interior of `P`
without `S` to the circle have winding number one on loops near every point of `S`.  Then the
1-cochains of its infinite cyclic covering that are closed near `S` are exact nearer to `S`.

## Main results

* `MixedLemmas.HalfSolvable.isExactNear_traceSphere`.
-/

open AlgebraicTopology FarTopology.CG Function Knot Knot.CassonGordon Metric Set SingularSimplex
  TopManifold TopManifold.SolidTorusGluing Topology
open Knot.CappedTube (Sphere₃)
open scoped Manifold

noncomputable section

namespace MixedLemmas.HalfSolvable

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {Q : Type} [TopologicalSpace Q]
  {e : C(Sphere₃, Q)} {D : Set Q}

/-- **Closed cochains near the sphere in the trace are exact** on the covering given by a map from
the interior of the trace without the sphere to the circle, if the phase of the map is a cocycle
that is one on loops near every point of the sphere. -/
theorem isExactNear_traceSphere [CompactSpace Q] (hQ : IsTopologicalManifold 4 Q)
    (he : IsEmbedding e) (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' L.carrier))
    {aS : singularCochain ↥(traceSphere T e D)ᶜ ℤ 1}
    (hmer : ∀ x ∈ traceSphere T e D, ∀ U ∈ 𝓝 x, ∃ (y : ↥(traceSphere T e D)ᶜ) (γ : Path y y),
      (∀ t, (γ t : Glued (e ∘ T.circleTubeMap) handleTorus) ∈ U) ∧ aS (ofPath γ) = 1)
    {j : C(↥(traceInterior T e D),
      ↥(manifoldInterior 4 (Glued (e ∘ T.circleTubeMap) handleTorus)))} (hj : ∀ x, (j x).1 = x.1)
    {f : C(↥(traceInterior T e D), Circle)}
    (hf : ∀ (x : ↥(traceInterior T e D)) (c : Path x x), phaseCochain f (ofPath c) =
      aS (ofPath (c.map (ContinuousMap.inclusion (compl_subset_compl.2 subset_union_right :
        traceInterior T e D ⊆ (traceSphere T e D)ᶜ)).continuous))) : IsExactNear j f := by
  have hjT : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  have hP := isTopologicalManifold_glued hQ hjT ((range_comp_subset_range _ _).trans heb.subset)
    isTopologicalManifold_handle isEmbedding_handleTorus range_handleTorus_subset
  have := hP.t2Space
  have hi := hP.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
  obtain ⟨hS, hflat⟩ := traceSphere_interior (T := T) hQ he heb hD
  have hSi := hS.trans (Subtype.range_coe (s := manifoldInterior 4 _)).superset
  obtain ⟨c, k, hc, hk, hck, hcon⟩ := exists_discs_of_isOpenEmbedding hQ he heb hD hi hSi
  have hr : (range j)ᶜ = Subtype.val ⁻¹' traceSphere T e D := by
    ext y
    constructor
    · refine fun hy => by_contra fun hyS => hy ⟨⟨y.1, fun h => h.elim y.2 hyS⟩, Subtype.ext (hj _)⟩
    · rintro hy ⟨x, rfl⟩
      exact x.2 (Or.inr (hj x ▸ hy))
  have hS' := hr.trans hck.symm
  have hj' : IsOpenEmbedding j := by
    refine ⟨.of_comp j.continuous continuous_subtype_val ?_, isClosed_compl_iff.1 ?_⟩
    · rw [show Subtype.val ∘ j = Subtype.val from funext hj]
      exact .subtypeVal
    · rw [hS']
      exact ((isCompact_range c.continuous).union (isCompact_range k.continuous)).isClosed
  refine fun N hN => exists_cocyclesOn_le_of_flat hj' c k hc hk hcon.isPreconnected hS'
    (hr ▸ hflat hi hSi) (fun x hx U hU => ?_) hN
  rw [hr] at hx
  obtain ⟨y, γ, hγ, h1⟩ := hmer x.1 hx (Subtype.val '' U) (hi.image_mem_nhds.2 hU)
  have hmem : ∀ t, (γ t).1 ∈ traceInterior T e D := fun t h => by
    obtain ⟨u, -, hu⟩ := hγ t
    exact h.elim (hu ▸ u.2) (γ t).2
  let γ' : Path (⟨y.1, γ.source ▸ hmem 0⟩ : ↥(traceInterior T e D)) ⟨y.1, γ.source ▸ hmem 0⟩ :=
    { toFun := fun t => ⟨(γ t).1, hmem t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (congrArg (fun z => z.1) γ.source)
      target' := Subtype.ext (congrArg (fun z => z.1) γ.target) }
  refine ⟨_, γ', fun t => ?_, (hf _ γ').trans h1⟩
  obtain ⟨u, hu, hut⟩ := hγ t
  rwa [show j (γ' t) = u from Subtype.ext ((hj _).trans hut.symm)]

end MixedLemmas.HalfSolvable
