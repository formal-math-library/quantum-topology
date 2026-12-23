/-
Families of diffeomorphisms isotopic to the identity relative to the ends of a surface.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.Proofs.TwistsNone
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Closing
import Canon.Lemmas.StatementNotions.OpenModuli.HalfDiscs
import Canon.Lemmas.StatementNotions.OpenModuli.IsotopyTransport
import Canon.Lemmas.StatementNotions.OpenModuli.Proofs.SmoothGroup

/-!
# Diffeomorphisms isotopic to the identity relative to the ends

On a surface with ends at its boundary, families of diffeomorphisms isotopic to the identity
relative to the ends and to some components, given on the boundary hyperplanes of an extended
simplex, extend to the simplex, if no other component is a disc or an annulus without ends.

## Main results

* `StatementNotions.OpenModuli.hasExtensions_of_isEnds`.
-/

open Set Function Topology Manifold TopologicalSpace Metric Filter
open StableMappingClass.EarleEells
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {ι : Type} [Finite ι] {o : Manifold.Orientation (𝓡∂ 2) S}
  {e : ι → EuclideanHalfSpace 2 → S}

/-- **Families of diffeomorphisms isotopic to the identity relative to the ends extend.** -/
theorem hasExtensions_of_isEnds {r R : ℝ} (h : IsEnds R o e) (hr : 1 < r) (hr' : r < R)
    (hb : ∀ x : S, (connectedComponent x ∩ (𝓡∂ 2).boundary S).Nonempty) {D : Set S}
    (hD : IsClopen D) (heD : ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ ≤ r → e i z ∉ D)
    (hx : ∀ x ∉ D, (∃ i z, 1 < ‖z.1‖ ∧ ‖z.1‖ < r ∧ e i z ∈ connectedComponent x) ∨
      IsEmpty (connectedComponent x ≃ₜ closedBall (0 : ℂ) 1) ∧
        IsEmpty (connectedComponent x ≃ₜ Circle × I)) :
    (smoothIsotopyGroup (𝓡∂ 2)
      ((⋃ i, e i '' {z | 1 < ‖z.1‖ ∧ ‖z.1‖ < r}) ∪ D)).HasExtensions := by
  obtain ⟨M, j, hj, hinj, -, hrange, hcap⟩ := h.exists_cappedSurface hr hr'
  have hDc : IsCompact D := (h.isCompact r hr hr').of_isClosed_subset
    hD.1 fun x hx hx' => by
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx'
      exact heD i z hz.1 hz.2.le hx
  have hjD : IsClopen (j '' D) :=
    ⟨(hDc.image hj.contMDiff.continuous).isClosed, hj.isLocalHomeomorph.isOpenMap _ hD.2⟩
  -- a point of every cap near the open end
  obtain ⟨z₀, hz₀⟩ : ∃ z : EuclideanHalfSpace 2, 1 < ‖z.1‖ ∧ ‖z.1‖ < r := by
    refine ⟨(𝓡∂ 2).symm (EuclideanSpace.single 0 ((1 + r) / 2)), ?_⟩
    rw [HalfSpace.val_symm (by simp; linarith), PiLp.norm_single,
      Real.norm_of_nonneg (by linarith)]
    constructor <;> linarith
  have hcapD : ∀ i y, M.cap i y ∉ j '' D := fun i y hy => by
    have h1 := (isPreconnected_range (M.isLocalDiffeomorph_cap i).contMDiff.continuous
      ).subset_isClopen hjD ⟨_, ⟨mem_range_self y, hy⟩⟩ (mem_range_self z₀)
    rw [← hcap i z₀ hz₀.1 hz₀.2.le] at h1
    exact heD i z₀ hz₀.1 hz₀.2.le (hinj.mem_set_image.1 h1)
  let N : Opens M.carrier := ⟨(j '' D)ᶜ, hjD.1.isOpen_compl⟩
  let S' : Opens S := ⟨Dᶜ, hD.1.isOpen_compl⟩
  have : CompactSpace N := isCompact_iff_compactSpace.1 hjD.2.isClosed_compl.isCompact
  let c : ι → EuclideanHalfSpace 2 → N := fun i y => ⟨M.cap i y, hcapD i y⟩
  have hc : ∀ i, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (c i) := fun i y =>
    isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (isLocalDiffeomorph_subtype_val N _) (M.isLocalDiffeomorph_cap i y)
  have hcinj : ∀ i, Injective (c i) := fun i y z hyz =>
    M.injective_cap i (congrArg Subtype.val hyz)
  have hcdisj : Pairwise fun i i' => Disjoint (range (c i)) (range (c i')) := fun i i' hii' =>
    disjoint_left.2 fun _ ⟨y, hy⟩ ⟨z, hz⟩ =>
      disjoint_left.1 (M.disjoint_cap hii') ⟨y, rfl⟩ ⟨z, congrArg Subtype.val (hz.trans hy.symm)⟩
  let k : S' → N := fun x => ⟨j x, fun hx => x.2 (hinj.mem_set_image.1 hx)⟩
  have hk : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ k := fun x =>
    isLocalDiffeomorphAt_of_comp_left Subtype.val_injective (isLocalDiffeomorph_subtype_val N _)
      (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_subtype_val S' x) (hj x))
  have hkinj : Injective k := fun x y hxy => Subtype.ext (hinj (congrArg Subtype.val hxy))
  set K : Set N := ⋃ i, c i '' {y | ‖y.1‖ < r} with hK
  have hKo : IsOpen K := isOpen_iUnion fun i => (hc i).isLocalHomeomorph.isOpenMap _
    (isOpen_lt continuous_subtype_val.norm continuous_const)
  -- the points of the closed surface
  have hN : ∀ x : N, x ∈ range k ∨ ∃ i y, ‖y.1‖ ≤ 1 ∧ c i y = x := fun x => by
    by_cases hxj : x.1 ∈ range j
    · obtain ⟨y, hy⟩ := hxj
      exact .inl ⟨⟨y, fun hyD => x.2 ⟨y, hyD, hy⟩⟩, Subtype.ext hy⟩
    · rw [hrange, CappedSurface.opened, notMem_compl_iff] at hxj
      obtain ⟨i, y, hy, hyx⟩ := mem_iUnion.1 hxj
      exact .inr ⟨i, y, hy, Subtype.ext hyx⟩
  have hkc : ∀ i z (hz : 1 < ‖z.1‖) (hz' : ‖z.1‖ ≤ r), k ⟨e i z, heD i z hz hz'⟩ = c i z :=
    fun i z hz hz' => Subtype.ext (hcap i z hz hz')
  have hpre : k ⁻¹' K =
      Subtype.val ⁻¹' ((⋃ i, e i '' {z | 1 < ‖z.1‖ ∧ ‖z.1‖ < r}) ∪ D) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, y, hy, hyx⟩ := mem_iUnion.1 hx
      have h1 : M.cap i y = j x := congrArg Subtype.val hyx
      have hy1 : 1 < ‖y.1‖ := by
        by_contra hy1
        exact (hrange ▸ mem_range_self x.1 : j x ∈ M.opened)
          (mem_iUnion.2 ⟨i, y, not_lt.1 hy1, h1⟩)
      rw [← hcap i y hy1 hy.le] at h1
      exact .inl (mem_iUnion.2 ⟨i, y, ⟨hy1, hy⟩, hinj h1⟩)
    · rintro (hx | hx)
      · obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.1 hx
        refine mem_iUnion.2 ⟨i, z, hz.2, ?_⟩
        rw [← hkc i z hz.1 hz.2.le]
        exact congrArg k (Subtype.ext hzx)
      · exact absurd hx x.2
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have h0 : ∀ i, c i ((𝓡∂ 2).symm 0) ∈ (𝓡∂ 2).boundary N := fun i =>
    ((hc i _).isBoundaryPoint_iff (by simp)).1 (isBoundaryPoint_halfSpace_self_iff.2 (by
      rw [HalfSpace.val_symm (by simp)]
      rfl))
  -- a component without caps is a component of the surface
  have hcomp : ∀ x : N, (∃ i, c i ((𝓡∂ 2).symm 0) ∈ connectedComponent x) ∨
      (connectedComponent x ∩ (𝓡∂ 2).boundary N).Nonempty ∧
        IsEmpty (connectedComponent x ≃ₜ closedBall (0 : ℂ) 1) ∧
        IsEmpty (connectedComponent x ≃ₜ Circle × I) := fun x => by
    refine or_iff_not_imp_left.2 fun hno => ?_
    push Not at hno
    have hno' : ∀ i y, c i y ∉ connectedComponent x := fun i y hy => hno i <| by
      rw [connectedComponent_eq hy]
      exact (isPreconnected_range (hc i).contMDiff.continuous).subset_connectedComponent
        (mem_range_self y) (mem_range_self _)
    obtain ⟨x', rfl⟩ := (hN x).resolve_right fun ⟨i, y, _, hy⟩ =>
      hno' i y (hy ▸ mem_connectedComponent)
    have hC : connectedComponent (x' : S) ⊆ Dᶜ :=
      isPreconnected_connectedComponent.subset_isClopen hD.compl ⟨x', mem_connectedComponent, x'.2⟩
    let f : connectedComponent (x' : S) → N := fun y => k ⟨y, hC y.2⟩
    have hf : IsOpenEmbedding f :=
      (hk.isLocalHomeomorph.isOpenEmbedding_of_injective hkinj).comp
        (IsOpenEmbedding.of_comp (fun y : connectedComponent (x' : S) => (⟨y, hC y.2⟩ : S'))
          S'.isOpenEmbedding' isOpen_connectedComponent.isOpenEmbedding_subtypeVal)
    have hfr : range f = connectedComponent (k x') := by
      have : ConnectedSpace (connectedComponent (x' : S)) :=
        isConnected_iff_connectedSpace.1 isConnected_connectedComponent
      have h1 : range f ⊆ connectedComponent (k x') :=
        (isPreconnected_range hf.continuous).subset_connectedComponent
          ⟨⟨x', mem_connectedComponent⟩, rfl⟩
      refine h1.antisymm (IsClopen.connectedComponent_subset ⟨⟨?_⟩, hf.isOpen_range⟩
        ⟨⟨x', mem_connectedComponent⟩, rfl⟩)
      have h2 : (range f)ᶜ = k '' (Subtype.val ⁻¹' (connectedComponent (x' : S))ᶜ) ∪
          ⋃ i, range (c i) := by
        ext y
        constructor
        · intro hy
          rcases hN y with ⟨z, rfl⟩ | ⟨i, z, -, rfl⟩
          · exact .inl ⟨z, fun hz => hy ⟨⟨z, hz⟩, rfl⟩, rfl⟩
          · exact .inr (mem_iUnion.2 ⟨i, mem_range_self z⟩)
        · rintro (⟨z, hz, rfl⟩ | hy) hy'
          · obtain ⟨w, hw⟩ := hy'
            exact hz (congrArg Subtype.val (hkinj hw) ▸ w.2)
          · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hy
            exact hno' i z (h1 hy')
      rw [h2]
      exact (hk.isLocalHomeomorph.isOpenMap _ (isClosed_connectedComponent.isOpen_compl.preimage
        continuous_subtype_val)).union (isOpen_iUnion fun i => (hc i).isOpen_range)
    let φ : connectedComponent (x' : S) ≃ₜ connectedComponent (k x') :=
      hf.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hfr)
    refine ⟨?_, ?_⟩
    · obtain ⟨b, hbC, hb⟩ := hb x'
      exact ⟨f ⟨b, hbC⟩, hfr.subset (mem_range_self _), ((hk _).isBoundaryPoint_iff (by simp)).1
        (((isLocalDiffeomorph_subtype_val (n := ∞) S' ⟨b, hC hbC⟩).isBoundaryPoint_iff
          (by simp)).2 hb)⟩
    · rcases hx x' x'.2 with ⟨i, z, hz, hz', hzC⟩ | ⟨h1, h2⟩
      · exact absurd (hfr.subset ⟨⟨_, hzC⟩, hkc i z hz hz'.le⟩) (hno' i z)
      · exact ⟨⟨fun g => h1.false (φ.trans g)⟩, ⟨fun g => h2.false (φ.trans g)⟩⟩
  have key : (smoothIsotopyGroup (𝓡∂ 2) K).HasExtensions := fun l g hg =>
    exists_extension_isotopyGroup (M.orientation.restrictOpens N)
      (fun x => (hcomp x).elim (fun ⟨i, hi⟩ => ⟨_, hi, h0 i⟩) And.left)
      (isSqueezable_halfDiscs hc hcinj hcdisj (by linarith))
      (range_subset_iff.2 h0) (twistsNone (M.orientation.restrictOpens N) fun x =>
        (hcomp x).imp (fun ⟨i, hi⟩ => ⟨_, ⟨hi, h0 i⟩, mem_iUnion.2 ⟨i, _, by
          show ‖((𝓡∂ 2).symm 0).1‖ < r
          rw [HalfSpace.val_symm (by simp), norm_zero]
          linarith, rfl⟩⟩) And.right) hg
  refine (hasExtensions_preimage_iff Subtype.val_injective
    (isLocalDiffeomorph_subtype_val S') ?_).1 (hpre ▸ (hasExtensions_preimage_iff hkinj hk
      ?_).2 key)
  · rw [Subtype.range_coe]
    exact (compl_compl D).subset.trans
      (interior_maximal subset_union_right hD.2)
  · rw [hKo.interior_eq]
    intro x hx
    obtain ⟨i, y, hy, rfl⟩ := (hN x).resolve_left hx
    exact mem_iUnion.2 ⟨i, y, hy.trans_lt hr, rfl⟩

end StatementNotions.OpenModuli
