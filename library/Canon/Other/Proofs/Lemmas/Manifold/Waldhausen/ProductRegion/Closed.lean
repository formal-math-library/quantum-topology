import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundaryParts
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.HakenBoundary
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.Collars
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.Sides

/-!
# The closed region between two parts

A region between parts of two crossing surfaces has as its closure a compact connected manifold
whose boundary consists of the two parts. It is irreducible if the region lies in an irreducible
open set no ball of which contains the first part. If the first part is π₁-injective in it and
holds every class of paths of the second between rim points, the first part carries its groupoid.

## Main results

* `Canon.Crossing.PieceRegion.isIrreducible_closure`
* `Canon.Crossing.PieceRegion.bijective_map_leftIncl`
-/

noncomputable section

open Set Metric Function Topology
open scoped Topology.Homotopy
open Path.Homotopic (Quotient)

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A map bijective on the fundamental group at one point of a path connected space is bijective
on the classes of paths between any two. -/
private theorem bijective_map_classes {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [PathConnectedSpace A] (f : C(A, B)) {a : A} (h : Bijective (FundamentalGroup.map f a))
    (x y : A) : Bijective fun γ : Quotient x y => γ.map f := by
  let u : Quotient a x := .mk (PathConnectedSpace.somePath a x)
  let v : Quotient y a := .mk (PathConnectedSpace.somePath y a)
  refine ⟨fun γ δ hγδ => ?_, fun η => ?_⟩
  · replace hγδ : γ.map f = δ.map f := hγδ
    have h1 : u.trans (γ.trans v) = u.trans (δ.trans v) := h.1 (by
      show (u.trans (γ.trans v)).map f = (u.trans (δ.trans v)).map f
      rw [quotient_map_trans, quotient_map_trans, hγδ, quotient_map_trans, quotient_map_trans])
    simpa [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc u.symm u]
      using congrArg (fun q => u.symm.trans (q.trans v.symm)) h1
  · obtain ⟨δ, hδ⟩ : ∃ δ : Quotient a a, δ.map f = (u.map f).trans (η.trans (v.map f)) :=
      h.2 ((u.map f).trans (η.trans (v.map f)))
    refine ⟨u.symm.trans (δ.trans v.symm), ?_⟩
    show (u.symm.trans (δ.trans v.symm)).map f = η
    rw [quotient_map_trans, quotient_map_trans, hδ, quotient_map_symm, quotient_map_symm]
    simp [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc (u.map f).symm]

namespace Crossing.PieceRegion

variable {X : Type} [TopologicalSpace X] {S T O : Set X} {C : Crossing S T O} (R : C.PieceRegion)

/-- The frontier is connected, the two parts meeting in the rim. -/
theorem isPreconnected_frontier : IsPreconnected (frontier R.inner) := by
  obtain ⟨p, hp⟩ := R.rim_nonempty
  rw [R.frontier_inner]
  have h := R.inter_parts.superset (mem_image_of_mem Subtype.val hp)
  exact (R.isConnected_leftPart.isPreconnected.image _ continuous_subtype_val.continuousOn).union
    (p : X) h.1 h.2 (R.isConnected_rightPart.isPreconnected.image _
      continuous_subtype_val.continuousOn)

variable [T2Space X] [SecondCountableTopology X] [ChartedSpace E3 X]

/-- The closed region is compact and connected, and irreducible if it lies in an irreducible open
set no ball of which contains the first part. -/
theorem isIrreducible_closure (hS : HasPlaneCharts (S ∩ O : Set X))
    (hT : HasPlaneCharts (T ∩ O : Set X)) {V : Set X} (hV : IsOpen V) (hirr : IsIrreducible V)
    (hUV : R.inner ⊆ V)
    (hball : ∀ f : closedBall (0 : E3) 1 → X, IsEmbedding f → range f ⊆ V →
      ¬ Subtype.val '' R.leftPart ⊆ range f) :
    CompactSpace (closure R.inner) ∧ ConnectedSpace (closure R.inner) ∧
      IsIrreducible (closure R.inner) := by
  refine ⟨isCompact_iff_compactSpace.1 R.isCompact_closure,
    isConnected_iff_connectedSpace.1 R.isConnected_inner.closure,
    (R.isFlatSide_inner hS hT).isIrreducible hV hirr hUV fun y hy f hf hfV hsub => ?_⟩
  exact hball f hf hfV (((subset_union_left.trans R.frontier_inner.symm.subset).trans
    (R.isPreconnected_frontier.subset_connectedComponentIn hy subset_rfl)).trans hsub)

omit [SecondCountableTopology X] [ChartedSpace E3 X] in
/-- The second part is not inside the first. -/
theorem not_range_rightIncl_subset : ¬ range R.rightIncl ⊆ range R.leftIncl := by
  intro hsub
  obtain ⟨p, hp⟩ := R.rim_nonempty
  let z : R.rightPart := ⟨R.rightCollar (⟨p, hp⟩, 1), (R.rimCollar_right.mem_iff _).2 zero_le_one⟩
  obtain ⟨w, hw⟩ := hsub (mem_range_self z)
  obtain ⟨q, hq, hqz⟩ := R.inter_parts.subset
    (⟨⟨w, w.2, congrArg Subtype.val hw⟩, mem_image_of_mem _ z.2⟩ :
      (z.1 : X) ∈ Subtype.val '' R.leftPart ∩ Subtype.val '' R.rightPart)
  refine one_ne_zero (α := ℝ) (congrArg Prod.snd (R.rimCollar_right.isOpenEmbedding.injective
    (a₁ := (⟨p, hp⟩, 1)) (a₂ := (⟨q, hq⟩, 0)) (Subtype.ext ?_)))
  show (z.1 : X) = C.crossRight (q, R.squash 0)
  rw [R.squash_zero, ← hqz]
  exact (C.tube_zero q).symm

variable {ι : Type} [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]

/-- If the first part is π₁-injective in the irreducible closed region and every class of paths of
the second between rim points is one of the first, the first carries the classes of paths of the
closed region. -/
theorem bijective_map_leftIncl (hX : IsOrientableManifold 3 X)
    (hS : HasPlaneCharts (S ∩ O : Set X)) (hT : HasPlaneCharts (T ∩ O : Set X))
    (e : ι × Circle ≃ₜ R.rim) (hirr : IsIrreducible (closure R.inner))
    (hQ : ∀ y, Injective (FundamentalGroup.map R.leftIncl y))
    (hclass : ∀ z z' : R.rightPart, (z : X) ∈ Subtype.val '' R.rim →
      (z' : X) ∈ Subtype.val '' R.rim → ∀ θ : Path z z', ∃ (w w' : R.leftPart) (η : Path w w')
        (hw : R.leftIncl w = R.rightIncl z) (hw' : R.leftIncl w' = R.rightIncl z'),
        ((η.map R.leftIncl.continuous).cast hw.symm hw'.symm).Homotopic
          (θ.map R.rightIncl.continuous)) (x y : R.leftPart) :
    Bijective fun γ : Quotient x y => γ.map R.leftIncl := by
  obtain ⟨p, hp⟩ := R.rim_nonempty
  obtain ⟨w₀, hw₀⟩ := R.isConnected_leftPart.nonempty
  obtain ⟨z₀, hz₀⟩ := R.isConnected_rightPart.nonempty
  have : Nonempty (S ∩ O : Set X) := ⟨w₀⟩
  have : Nonempty (T ∩ O : Set X) := ⟨z₀⟩
  obtain ⟨_, _⟩ := R.rimCollar_left.pathConnectedSpace hS (C.isOrientableManifold_inter hX hS) e
    R.isCompact_leftPart R.isConnected_leftPart
  obtain ⟨_, _⟩ := R.rimCollar_right.pathConnectedSpace hT
    (C.swap.isOrientableManifold_inter hX hT) e R.isCompact_rightPart R.isConnected_rightPart
  have : CompactSpace R.leftPart := isCompact_iff_compactSpace.1 R.isCompact_leftPart
  have : CompactSpace R.rightPart := isCompact_iff_compactSpace.1 R.isCompact_rightPart
  have : CompactSpace (closure R.inner) := isCompact_iff_compactSpace.1 R.isCompact_closure
  have : ConnectedSpace (closure R.inner) :=
    isConnected_iff_connectedSpace.1 R.isConnected_inner.closure
  have hflat := R.isFlatSide_inner hS hT
  have hbd : manifoldBoundary 3 (closure R.inner) = range R.leftIncl ∪ range R.rightIncl := by
    rw [hflat.manifoldBoundary_eq, R.frontier_inner, preimage_union]
    congr 1 <;> ext z <;>
      exact ⟨fun ⟨w, hw, he⟩ => ⟨⟨w, hw⟩, Subtype.ext he⟩, fun ⟨w, hw⟩ =>
        ⟨w, w.2, congrArg Subtype.val hw⟩⟩
  have hi : IsEmbedding R.leftIncl :=
    .of_comp (g := Subtype.val) R.leftIncl.continuous continuous_subtype_val
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal :
        IsEmbedding (Subtype.val ∘ Subtype.val : R.leftPart → X))
  have hj : IsEmbedding R.rightIncl :=
    .of_comp (g := Subtype.val) R.rightIncl.continuous continuous_subtype_val
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal :
        IsEmbedding (Subtype.val ∘ Subtype.val : R.rightPart → X))
  let eQ : R.leftPart ≃ₜ range R.leftIncl := hi.toHomeomorph
  let eP : R.rightPart ≃ₜ range R.rightIncl := hj.toHomeomorph
  have := eQ.surjective.pathConnectedSpace eQ.continuous
  have := eP.surjective.pathConnectedSpace eP.continuous
  have := eQ.symm.isOpenEmbedding.locallyPathConnectedSpace
  have := eP.symm.isOpenEmbedding.locallyPathConnectedSpace
  let w : R.leftPart := R.rimCollar_left.rimIncl ⟨p, hp⟩
  let z : R.rightPart := R.rimCollar_right.rimIncl ⟨p, hp⟩
  have hwz : R.rightIncl z = R.leftIncl w := Subtype.ext (by
    show (C.crossRight (p, R.squash 0) : X) = C.crossLeft (p, R.squash 0)
    rw [R.squash_zero]
    exact (C.tube_zero p).trans (C.crossLeft_zero p).symm)
  let iQ : C(range R.leftIncl, closure R.inner) := ⟨Subtype.val, continuous_subtype_val⟩
  have he : (fun δ => FundamentalGroup.map iQ (eQ w)
      (FundamentalGroup.map (eQ : C(R.leftPart, range R.leftIncl)) w δ)) =
        fun δ => FundamentalGroup.map R.leftIncl w δ := funext fun δ => by
    induction δ using Path.Homotopic.Quotient.ind with | mk d => rfl
  have heb := bijective_fundamentalGroup_map_homeomorph eQ w
  refine bijective_map_classes R.leftIncl (a := w) ?_ x y
  show Bijective fun δ => FundamentalGroup.map R.leftIncl w δ
  rw [← he]
  refine (Bijective.of_comp_iff (FundamentalGroup.map iQ (eQ w)) heb).2 ?_
  refine hflat.isTopologicalManifoldWithBoundary.bijective_map_of_boundary_parts
    (hirr.subsingleton_piTwo_of_manifoldBoundary_nonempty
      (hflat.isOrientableManifold R.isConnected_inner.nonempty hX)
      (hbd ▸ ⟨_, .inl (mem_range_self w)⟩)) (isCompact_range R.leftIncl.continuous).isClosed
    (isCompact_range R.rightIncl.continuous).isClosed hbd.symm R.not_range_rightIncl_subset
    (mem_range_self w) ⟨z, hwz⟩
    (Injective.of_comp_right ((congrArg Injective he).mpr (hQ w)) heb.surjective) ?_
  rintro x hxQ hxP γ
  induction γ using Path.Homotopic.Quotient.ind with | mk c => ?_
  obtain ⟨z', hz'⟩ := hxP
  obtain ⟨v, hv⟩ := hxQ
  have hz'r : (z' : X) ∈ Subtype.val '' R.rim := R.inter_parts.subset
    ⟨⟨v, v.2, congrArg Subtype.val (hv.trans hz'.symm)⟩, mem_image_of_mem _ z'.2⟩
  have hzr : (z : X) ∈ Subtype.val '' R.rim := ⟨p, hp, by
    show (p : X) = C.crossRight (p, R.squash 0)
    rw [R.squash_zero]
    exact (C.tube_zero p).symm⟩
  let c' : Path z z' := (c.map eP.symm.continuous).cast
    (eP.symm_apply_eq.2 (Subtype.ext hwz.symm) :
      eP.symm (⟨_, z, hwz⟩ : range R.rightIncl) = z).symm
    (eP.symm_apply_eq.2 (Subtype.ext hz'.symm) :
      eP.symm (⟨x, z', hz'⟩ : range R.rightIncl) = z').symm
  obtain ⟨u, u', η, hu, hu', hη⟩ := hclass z z' hzr hz'r c'
  refine ⟨.mk ((η.map eQ.continuous).cast (Subtype.ext (hwz.symm.trans hu.symm))
    (Subtype.ext (hz'.symm.trans hu'.symm))), ?_⟩
  have hcc : ∀ t, R.rightIncl (c' t) = (c t : closure R.inner) := fun t =>
    congrArg Subtype.val (eP.apply_symm_apply (c t))
  exact (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)).trans
    ((Path.Homotopic.Quotient.eq.2 (hη.pathCast hwz.symm hz'.symm)).trans
      (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hcc))))

end Crossing.PieceRegion

end Canon

end
