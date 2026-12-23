/-
The trace of a surface on the tori of a sutured manifold.
-/
import Canon.Lemmas.Sutured.Proofs.TraceClass.Tube

/-!
# The trace on the tori

## Main results

* `Sutured.TraceClass.IsTube.hasParallelToralTrace_iff`: the condition of a decomposing surface on
  the tori says that the boundary curves of the surface there are homotopically nontrivial and, in
  one torus, homologous.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.Isotopy HeegaardFloer
open StandardForms.Blanchfield
open scoped Manifold ContDiff Real

noncomputable section

namespace Sutured.TraceClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {c : S × ℝ → M}

/-- A connected set in the boundary that meets the tori lies in them. -/
theorem subset_tori {s : Set M} (hs : IsPreconnected s) (hsb : s ⊆ (𝓡∂ 3).boundary M)
    (h : (s ∩ γ.tori).Nonempty) : s ⊆ γ.tori := by
  have hd : Disjoint γ.tori (γ.surfaceR ∪ γ.annuli) := disjoint_union_right.2
    ⟨γ.disjoint_tori, disjoint_iUnion_right.2 fun i =>
      (γ.disjoint_tori_collar i).mono_right (image_subset_range _ _)⟩
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hs γ.tori (γ.surfaceR ∪ γ.annuli)
    γ.isClosed_tori ((γ.isClosed_rPlus.union γ.isClosed_rMinus).union γ.isClosed_annuli)
    (fun x hx => ?_) (by rw [hd.inter_eq, inter_empty])).resolve_right fun h' => ?_
  · by_contra hn
    rw [mem_union, mem_union, not_or, not_or] at hn
    exact hn.2.1 (γ.mem_or_mem_of_mem_boundary (hsb hx) hn.2.2 hn.1)
  · obtain ⟨x, hx, hxt⟩ := h
    exact hd.ne_of_mem hxt (h' hx) rfl

namespace IsTube

variable (hc : IsTube γ c) [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S]
include hc

/-- The components of the trace on the tori are boundary loops. -/
theorem exists_loop_tori {y : M} (hy : y ∈ c '' {p | p.2 = 0} ∩ γ.tori) :
    ∃ b, IsBoundaryLoop o c b ∧ (∀ z, c (b z, 0) ∈ connectedComponentIn γ.tori y) ∧
      connectedComponentIn (c '' {p | p.2 = 0} ∩ γ.tori) y = range fun z => c (b z, 0) := by
  have := hc.isEmbedding_zero.t2Space
  have hT : γ.tori ⊆ (𝓡∂ 3).boundary M := fun q hq => by
    rw [γ.boundary_eq]
    exact .inl (.inr hq)
  obtain ⟨⟨⟨x, t⟩, ht, rfl⟩, hyt⟩ := hy
  obtain rfl : t = 0 := ht
  have hx : x ∈ (𝓡∂ 2).boundary S := (hc.mem_boundary_iff (x, 0)).1 (hT hyt)
  obtain ⟨b, hb, hr⟩ := exists_isBoundaryLoop hc.contMDiff hc.bijective
    (fun x hx t => hc.mem_boundary hx t) o hx
  obtain ⟨z₀, rfl⟩ : x ∈ range b := hr ▸ mem_connectedComponentIn hx
  have hp : IsPreconnected (range fun z => c (b z, 0)) :=
    isPreconnected_range (hc.isEmbedding_zero.continuous.comp hb.contMDiff.continuous)
  have hsub : (range fun z => c (b z, 0)) ⊆ γ.tori := subset_tori hp
    (range_subset_iff.2 fun z => hc.mem_boundary (hb.mem_boundary z) 0) ⟨_, mem_range_self z₀, hyt⟩
  exact ⟨b, hb, fun z => hp.subset_connectedComponentIn (mem_range_self z₀) hsub (mem_range_self z),
    hc.connectedComponentIn_trace hT hb (fun z => hsub (mem_range_self z)) z₀⟩

/-- **The trace on the tori.**  The curves in which the surface meets the tori satisfy the condition
of a decomposing surface exactly when each, with its orientation as a boundary curve of the surface,
is homotopically nontrivial in its torus and homologous there to any other one. -/
theorem hasParallelToralTrace_iff : HasParallelToralTrace γ.tori c ↔
    ∀ y ∈ γ.tori, ∀ l : C(Circle, connectedComponentIn γ.tori y), IsBoundaryCurve o c l →
      ¬ l.Nullhomotopic ∧ ∀ l' : C(Circle, connectedComponentIn γ.tori y), IsBoundaryCurve o c l' →
        Disjoint (range l) (range l') → curveClass l = curveClass l' := by
  have := hc.isEmbedding_zero.t2Space
  have hT : γ.tori ⊆ (𝓡∂ 3).boundary M := fun q hq => by
    rw [γ.boundary_eq]
    exact .inl (.inr hq)
  constructor
  · intro h y hy l ⟨b, hb, hl⟩
    have hmem : ∀ {b₀ : Circle → S} {l₀ : C(Circle, connectedComponentIn γ.tori y)},
        (∀ z, (l₀ z : M) = c (b₀ z, 0)) → ∀ z, c (b₀ z, 0) ∈ connectedComponentIn γ.tori y :=
      fun h z => h z ▸ Subtype.coe_prop _
    have hF : ∀ {b₀ : Circle → S}, IsBoundaryLoop o c b₀ →
        (∀ z, c (b₀ z, 0) ∈ connectedComponentIn γ.tori y) →
        c (b₀ 1, 0) ∈ c '' {p | p.2 = 0} ∩ γ.tori ∧
          connectedComponentIn γ.tori (c (b₀ 1, 0)) = connectedComponentIn γ.tori y ∧
          connectedComponentIn (c '' {p | p.2 = 0} ∩ γ.tori) (c (b₀ 1, 0)) =
            range fun z => c (b₀ z, 0) := fun hb₀ h₀ =>
      ⟨⟨mem_image_of_mem c (show ((_, (0 : ℝ)) : S × ℝ).2 = 0 from rfl),
        connectedComponentIn_subset _ _ (h₀ 1)⟩, (connectedComponentIn_eq (h₀ 1)).symm,
        hc.connectedComponentIn_trace hT hb₀ (fun z => connectedComponentIn_subset _ _ (h₀ z)) 1⟩
    obtain ⟨h1, h2, h3⟩ := hF hb (hmem hl)
    obtain ⟨-, h4, h5⟩ := h _ h1
    rw [h2, h3] at h4
    have hn := (hc.isPreconnected_sdiff_iff hy hb hl).1 h4
    refine ⟨hn, fun l' ⟨b', hb', hl'⟩ hd => ?_⟩
    obtain ⟨h1', h2', h3'⟩ := hF hb' (hmem hl')
    have hbd : Disjoint (range b) (range b') := disjoint_left.2 fun _ ⟨z, hz⟩ ⟨w, hw⟩ =>
      hd.ne_of_mem (mem_range_self z) (mem_range_self w)
        (Subtype.ext (by rw [hl, hl', hz, hw]))
    have h6 := h5 _ h1' (h2'.trans h2.symm) fun e => by
      obtain ⟨z, hz⟩ : c (b 1, 0) ∈ range fun z => c (b' z, 0) := h3' ▸ e ▸ h3 ▸ mem_range_self 1
      exact hbd.ne_of_mem (mem_range_self 1) (mem_range_self z)
        (hc.isEmbedding_zero.injective hz).symm
    rw [h2, h3, h3'] at h6
    exact (hc.curveClass_eq_iff_areCoorientedInParallel hy hb hb' hl hl' hbd hn
      (((hc.isPreconnected_sdiff_iff hy hb' hl').1 (h2' ▸ h3' ▸ (h _ h1').2.1)))).2 h6
  · intro h y hy
    obtain ⟨b, hb, hbm, hbr⟩ := hc.exists_loop_tori hy
    have hce := hc.isEmbedding_zero.continuous
    let l : C(Circle, connectedComponentIn γ.tori y) :=
      ⟨fun z => ⟨c (b z, 0), hbm z⟩, (hce.comp hb.contMDiff.continuous).subtype_mk _⟩
    obtain ⟨hn, hall⟩ := h y hy.2 l ⟨b, hb, fun z => rfl⟩
    rw [hbr]
    refine ⟨⟨((hce.comp hb.contMDiff.continuous).isClosedEmbedding
      (hc.isEmbedding_zero.injective.comp hb.injective)).isEmbedding.toHomeomorph.symm⟩,
      (hc.isPreconnected_sdiff_iff hy.2 hb fun z => rfl).2 hn, fun y' hy' hyy hne => ?_⟩
    obtain ⟨b', hb', hbm', hbr'⟩ := hc.exists_loop_tori hy'
    rw [hyy] at hbm'
    rw [hbr'] at hne ⊢
    have hbd : Disjoint (range b) (range b') := disjoint_left.2 fun _ ⟨z, hz⟩ ⟨w, hw⟩ => hne (by
      have hr := hb.range_eq hc.contMDiff hc.bijective (fun x hx t => hc.mem_boundary hx t) z
      have hr' := hb'.range_eq hc.contMDiff hc.bijective (fun x hx t => hc.mem_boundary hx t) w
      rw [hz, ← hw, ← hr'] at hr
      exact (range_comp (fun x => c (x, 0)) b').trans
        ((congrArg _ hr.symm).trans (range_comp (fun x => c (x, 0)) b).symm))
    let l' : C(Circle, connectedComponentIn γ.tori y) :=
      ⟨fun z => ⟨c (b' z, 0), hbm' z⟩, (hce.comp hb'.contMDiff.continuous).subtype_mk _⟩
    exact (hc.curveClass_eq_iff_areCoorientedInParallel hy.2 hb hb' (l := l) (l' := l')
      (fun z => rfl) (fun z => rfl) hbd hn (h y hy.2 l' ⟨b', hb', fun z => rfl⟩).1).1
      (hall l' ⟨b', hb', fun z => rfl⟩ (disjoint_left.2 fun _ ⟨z, hz⟩ ⟨w, hw⟩ =>
        hbd.ne_of_mem (mem_range_self z) (mem_range_self w)
          (hc.isEmbedding_zero.injective (congrArg Subtype.val (hz.trans hw.symm)))))

end IsTube

end Sutured.TraceClass
