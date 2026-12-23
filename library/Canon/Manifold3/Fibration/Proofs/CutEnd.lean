/-
An end of a manifold cut along a collar of an annulus.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Manifold3.Fibration.Proofs.CutGroups
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible

/-!
# An end of a manifold cut along a collar of an annulus

A surface that carries the fundamental group of a manifold and lies as a clopen part in its
boundary meets an annulus, injective on fundamental groups, in one of the circles of the annulus.
What a collar of the annulus leaves of the surface then carries the group of what it leaves of the
manifold, and the latter is connected if the annulus does not separate the surface.

## Main results

* `Manifold3.mem_range_collar_iff`
* `Manifold3.isPathConnected_cut`
* `Manifold3.isPathConnected_cutEnd_and_bijective`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval Manifold ContDiff

namespace Manifold3

open Canon (IsPi1Injective SurfaceBand)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  {P : Type} [TopologicalSpace P] {A : Set X} {e : A × ℝ → X}
  (he0 : ∀ s, e (s, 0) = s)
  (hebd : ∀ s t, e (s, t) ∈ (𝓡∂ 3).boundary X ↔ (s : X) ∈ (𝓡∂ 3).boundary X)
  {i : C(P, X)} (hC : range i ⊆ (𝓡∂ 3).boundary X) (hrange : IsClosed (range i))
  (hrest : IsClosed ((𝓡∂ 3).boundary X \ range i))

include he0 hebd hC hrange hrest in
/-- A collar that follows the boundary follows each of its clopen parts. -/
theorem mem_range_collar_iff (he : Continuous e) (s : A) (t : ℝ) :
    e (s, t) ∈ range i ↔ (s : X) ∈ range i := by
  by_cases hs : (s : X) ∈ (𝓡∂ 3).boundary X
  · let g : ℝ → X := fun r => e (s, r)
    have hg : Continuous g := he.comp (by fun_prop)
    have hclopen : IsClopen (g ⁻¹' range i) := by
      refine ⟨hrange.preimage hg, ?_⟩
      rw [show g ⁻¹' range i = (g ⁻¹' ((𝓡∂ 3).boundary X \ range i))ᶜ by
        ext r
        simp [g, (hebd s r).2 hs]]
      exact (hrest.preimage hg).isOpen_compl
    rw [← he0 s]
    rcases isClopen_iff.1 hclopen with h | h
    · exact iff_of_false (fun ht => (h ▸ ht : t ∈ (∅ : Set ℝ)))
        (fun h0 => (h ▸ h0 : (0 : ℝ) ∈ (∅ : Set ℝ)))
    · exact iff_of_true (h.ge (mem_univ t)) (h.ge (mem_univ (0 : ℝ)))
  · exact iff_of_false (fun h => hs ((hebd s t).1 (hC h))) (fun h => hs (hC h))

variable [T2Space X] [ConnectedSpace X]
  [T2Space P] [CompactSpace P] [ConnectedSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  (he : IsOpenEmbedding e) {W : Set X} (hW : (e '' {q | |q.2| < 1})ᶜ = W)
  (eA : Circle × I ≃ₜ A) (hAinj : IsPi1Injective A) (hi : IsEmbedding i)
  (hπ : ∀ p, Bijective (FundamentalGroup.map i p)) {c : I}
  (hc : ∀ p, (eA p : X) ∈ range i ↔ p.2 = c)

include he0 hebd hC hrest he hW eA hAinj hi hπ hc in
/-- What a collar leaves of the manifold and of the end, compared through the bands it gives. -/
private theorem cut_facts : (IsPreconnected (i ⁻¹' A)ᶜ → IsPathConnected W) ∧
    (IsPathConnected W → IsPathConnected (range i ∩ W) ∧ ∀ x, Bijective (FundamentalGroup.map
      (ContinuousMap.inclusion (inter_subset_right : range i ∩ W ⊆ W)) x)) := by
  have hiff := mem_range_collar_iff he0 hebd hC (isCompact_range i.continuous).isClosed hrest
    he.continuous
  have : CompactSpace ↥A := eA.compactSpace
  have : PathConnectedSpace Circle :=
    Surjective.pathConnectedSpace (f := Circle.exp) (fun z => ⟨_, Circle.exp_arg z⟩)
      Circle.exp.continuous
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hA : IsCompact A := isCompact_iff_compactSpace.2 ‹_›
  have : PathConnectedSpace ↥A := eA.surjective.pathConnectedSpace eA.continuous
  have : LocallyPathConnectedSpace X := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : LocallyPathConnectedSpace P := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2)
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace P := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  set K := i ⁻¹' A
  have hK : IsCompact K := (hA.isClosed.preimage i.continuous).isCompact
  have hKA : MapsTo i K A := fun p hp => hp
  have : CompactSpace ↥K := isCompact_iff_compactSpace.1 hK
  -- the trace of the annulus is a circle, onto which it carries the group
  have hmem : ∀ z, hi.toHomeomorph.symm ⟨eA (z, c), (hc (z, c)).2 rfl⟩ ∈ K := fun z => by
    show i _ ∈ A
    rw [show i (hi.toHomeomorph.symm ⟨eA (z, c), _⟩) = eA (z, c) from
      congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply _)]
    exact (eA (z, c)).2
  let κ : C(Circle, ↥K) := ⟨fun z => ⟨_, hmem z⟩, ((hi.toHomeomorph.symm.continuous.comp
    ((continuous_subtype_val.comp (eA.continuous.comp
      (continuous_id.prodMk continuous_const))).subtype_mk _)).subtype_mk _)⟩
  have hκi : ∀ z, i (κ z) = eA (z, c) := fun z =>
    congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply _)
  let g : C(↥K, ↥A) := ⟨hKA.restrict i K A, i.continuous.restrict hKA⟩
  have hκb : Bijective κ := by
    refine ⟨fun z z' h => (Prod.ext_iff.1 (eA.injective (Subtype.ext ((hκi z).symm.trans
      ((congrArg (fun x : ↥K => i x) h).trans (hκi z')))))).1, fun x => ?_⟩
    obtain ⟨⟨z, t⟩, hz⟩ := eA.surjective ⟨i x, x.2⟩
    have hz' : (eA (z, t) : X) = i x := congrArg Subtype.val hz
    obtain rfl : t = c := (hc (z, t)).1 (hz' ▸ mem_range_self _)
    exact ⟨z, Subtype.ext (hi.injective ((hκi z).trans hz'))⟩
  let κH : Circle ≃ₜ ↥K :=
    κ.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective κ hκb)
  have : PathConnectedSpace ↥K := κH.surjective.pathConnectedSpace κH.continuous
  have hg : ∀ x, Bijective (FundamentalGroup.map g x) := fun x => by
    obtain ⟨z, rfl⟩ := κH.surjective x
    refine (Bijective.of_comp_iff _ (FundamentalGroup.map_homeomorph_bijective κH z)).1 ?_
    have hgκ : g.comp κ = (eA : C(Circle × I, ↥A)).comp (FundamentalGroup.sliceLeft c) :=
      ContinuousMap.ext fun z => Subtype.ext (hκi z)
    have hb : ∀ f, g.comp κ = f → Bijective (FundamentalGroup.map f z) →
        Bijective (FundamentalGroup.map (g.comp κ) z) := fun f h h' => by subst h; exact h'
    have hb' := hb _ hgκ (by
      rw [funext fun p => FundamentalGroup.map_comp_apply (eA : C(Circle × I, ↥A))
        (FundamentalGroup.sliceLeft c) z p]
      exact (FundamentalGroup.map_homeomorph_bijective eA _).comp
        (FundamentalGroup.fstMulEquiv z c).symm.bijective)
    have hcomp := fun p => FundamentalGroup.map_comp_apply g (κH : C(Circle, ↥K)) z p
    exact ⟨fun p q h => hb'.1 ((hcomp p).trans (h.trans (hcomp q).symm)), fun y =>
      (hb'.2 y).imp fun p hp => (hcomp p).symm.trans hp⟩
  have hKinj : IsPi1Injective K := fun x p q h => by
    have hcomm := fun l => (FundamentalGroup.map_comp_apply i
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥K, P)) x l).symm.trans
      (FundamentalGroup.map_comp_apply (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X)) g x l)
    have h' := (hcomm p).symm.trans ((congrArg (FundamentalGroup.map i (x : P)) h).trans (hcomm q))
    exact (hg x).1 (hAinj _ h')
  -- the bands
  let J : Icc (-2 : ℝ) 2 → ℝ := Subtype.val
  have hbe : IsClosedEmbedding fun q : ↥A × Icc (-2 : ℝ) 2 => e (q.1, (q.2 : ℝ)) :=
    (he.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp
      continuous_snd))).isClosedEmbedding fun q q' h => by
        have h' := Prod.ext_iff.1 (he.injective h)
        exact Prod.ext h'.1 (Subtype.ext h'.2)
  have himage : ∀ r : ℝ, r ≤ 2 →
      (fun q : ↥A × Icc (-2 : ℝ) 2 => e (q.1, (q.2 : ℝ))) '' {q | |(q.2 : ℝ)| < r} =
        e '' {q | |q.2| < r} := by
    intro r hr
    refine Subset.antisymm (image_subset_iff.2 fun q hq => ⟨(q.1, (q.2 : ℝ)), hq, rfl⟩) ?_
    rintro _ ⟨⟨s, t⟩, ht, rfl⟩
    have ht' : |t| < r := ht
    exact ⟨(s, ⟨t, abs_le.1 (ht'.le.trans hr)⟩), ht, rfl⟩
  have hopen : ∀ r : ℝ, IsOpen (e '' {q | |q.2| < r}) := fun r =>
    he.isOpenMap _ (isOpen_lt continuous_snd.abs continuous_const)
  let u : SurfaceBand (∅ : Set X) A :=
    { band := fun q => e (q.1, (q.2 : ℝ))
      isClosedEmbedding := hbe
      isOpen_inside := by rw [himage 2 le_rfl]; exact hopen 2
      band_zero := he0
      band_mem_iff := fun _ => iff_of_false id id }
  have hmemP : ∀ (x : ↥K) (t : ℝ), e (⟨i x, x.2⟩, t) ∈ range i := fun x t =>
    (hiff _ _).2 (mem_range_self _)
  let bP : C(↥K × Icc (-2 : ℝ) 2, P) := ⟨fun q => hi.toHomeomorph.symm ⟨_, hmemP q.1 q.2⟩,
    hi.toHomeomorph.symm.continuous.comp ((he.continuous.comp
      (((i.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _)⟩
  have hbP : ∀ q, i (bP q) = u.band (⟨i q.1, q.1.2⟩, q.2) := fun q =>
    congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply _)
  have hinside : ∀ r : ℝ, r ≤ 2 → bP '' {q | |(q.2 : ℝ)| < r} = i ⁻¹' (e '' {q | |q.2| < r}) := by
    intro r hr
    rw [← himage r hr]
    refine Subset.antisymm (image_subset_iff.2 fun q hq => ⟨_, hq, (hbP q).symm⟩) ?_
    rintro p ⟨⟨s, t⟩, ht, hp⟩
    obtain ⟨p', hp'⟩ := (hiff s (t : ℝ)).1 ⟨p, hp.symm⟩
    have hp'A : i p' ∈ A := hp' ▸ s.2
    obtain rfl : s = ⟨i p', hp'A⟩ := Subtype.ext hp'.symm
    exact ⟨(⟨p', hp'A⟩, t), ht, hi.injective ((hbP _).trans hp)⟩
  let uP : SurfaceBand (∅ : Set P) K :=
    { band := bP
      isClosedEmbedding := bP.continuous.isClosedEmbedding fun q q' h => by
        have h' := Prod.ext_iff.1 (hbe.injective (((hbP q).symm.trans (congrArg i h)).trans
          (hbP q') : u.band _ = u.band _))
        exact Prod.ext (Subtype.ext (hi.injective (congrArg Subtype.val h'.1))) h'.2
      isOpen_inside := by rw [hinside 2 le_rfl]; exact (hopen 2).preimage i.continuous
      band_zero := fun x => hi.injective ((hbP _).trans (u.band_zero _))
      band_mem_iff := fun _ => iff_of_false id id }
  obtain rfl : W = u.core := by
    rw [← hW, ← himage 1 one_le_two]
    rfl
  have hPcore : uP.core = i ⁻¹' u.core := by
    show (bP '' {q | |(q.2 : ℝ)| < 1})ᶜ = i ⁻¹' u.slabᶜ
    rw [hinside 1 one_le_two, preimage_compl, ← himage 1 one_le_two]
    rfl
  have hcore : MapsTo i uP.core u.core := fun p hp => hPcore.subset hp
  have hlocP := Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 2) (M := P)
  have hlocX := Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := X)
  have hconn := SurfaceBand.isPathConnected_core_iff_of_map hlocP hlocX i hπ uP u hK hA hKA
    (fun _ hp => hp) hcore (fun s t => hbP (s, t)) fun x => (hg x).2
  refine ⟨fun h => hconn.1 (uP.isPathConnected_core hK.isClosed h), fun h => ⟨?_, fun x => ?_⟩⟩
  · rw [← image_preimage_eq_range_inter, ← hPcore]
    exact (hconn.2 h).image i.continuous
  obtain ⟨p, hp⟩ := x.2.1
  have hpc : p ∈ uP.core := hPcore.superset (show i p ∈ u.core from hp ▸ x.2.2)
  let gc : C(↥uP.core, ↥u.core) := ⟨hcore.restrict i uP.core u.core, i.continuous.restrict hcore⟩
  have hgc : Bijective (FundamentalGroup.map gc ⟨p, hpc⟩) :=
    SurfaceBand.bijective_map_core_of_map hlocP hlocX i hπ uP u hK hA hKA (fun _ hp => hp) hcore
      (fun s t => hbP (s, t)) (fun x => (hg x).2)
      (fun y O hO => by
        obtain ⟨N, hNO, hN, hy, hs⟩ :=
          Canon.exists_isOpen_isSimplyConnected_subset (𝓡∂ 2) y O hO
        exact ⟨N, hN, hy, hNO, hs.simplyConnectedSpace⟩)
      (fun y O hO => by
        obtain ⟨N, hNO, hN, hy, hs⟩ :=
          Canon.exists_isOpen_isSimplyConnected_subset (𝓡∂ 3) y O hO
        exact ⟨N, hN, hy, hNO, hs.simplyConnectedSpace⟩)
      hKinj hAinj _
  let r : C(↥uP.core, ↥(range i ∩ u.core)) :=
    ⟨fun q => ⟨i q, mem_range_self _, hcore q.2⟩,
      (i.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hr : Bijective r := by
    refine ⟨fun q q' h => Subtype.ext (hi.injective (congrArg Subtype.val h)), fun y => ?_⟩
    obtain ⟨q, hq⟩ := y.2.1
    exact ⟨⟨q, hPcore.superset (show i q ∈ u.core from hq ▸ y.2.2)⟩, Subtype.ext hq⟩
  have : CompactSpace ↥uP.core := isCompact_iff_compactSpace.1 uP.isClosed_core.isCompact
  let rH : ↥uP.core ≃ₜ ↥(range i ∩ u.core) :=
    r.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective r hr)
  obtain rfl : rH ⟨p, hpc⟩ = x := Subtype.ext hp
  refine (Bijective.of_comp_iff _ (FundamentalGroup.map_homeomorph_bijective rH ⟨p, hpc⟩)).1 ?_
  rw [show FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) (rH ⟨p, hpc⟩) ∘
      FundamentalGroup.map (rH : C(↥uP.core, ↥(range i ∩ u.core))) ⟨p, hpc⟩ =
    FundamentalGroup.map gc ⟨p, hpc⟩ from funext fun l =>
      (FundamentalGroup.map_comp_apply (ContinuousMap.inclusion inter_subset_right)
        (rH : C(↥uP.core, ↥(range i ∩ u.core))) ⟨p, hpc⟩ l).symm]
  exact hgc

include he0 hebd hC hrest he hW eA hAinj hi hπ hc in
/-- **What a collar of the annulus leaves of the manifold is connected**, if the annulus does not
separate the end. -/
theorem isPathConnected_cut (h : IsPreconnected (i ⁻¹' A)ᶜ) : IsPathConnected W :=
  (cut_facts he0 hebd hC hrest he hW eA hAinj hi hπ hc).1 h

include he0 hebd hC hrest he hW eA hAinj hi hπ hc in
/-- **What a collar of the annulus leaves of the end carries the group of what it leaves of the
manifold**, and is connected if the latter is. -/
theorem isPathConnected_cutEnd_and_bijective (h : IsPathConnected W) :
    IsPathConnected (range i ∩ W) ∧ ∀ x, Bijective (FundamentalGroup.map
      (ContinuousMap.inclusion (inter_subset_right : range i ∩ W ⊆ W)) x) :=
  (cut_facts he0 hebd hC hrest he hW eA hAinj hi hπ hc).2 h

end Manifold3

end
