import Canon.Other.Proofs.Lemmas.Manifold.FlatSide
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective.Range
import Canon.Other.Proofs.Lemmas.Manifold.PushInterior
import Canon.Other.Proofs.Lemmas.Manifold.Surface.RimCollarMap
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PiecePush
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.Collars

/-!
# The groups of a region between parts of two crossing sets

A part of a region with π₁-injective rest off the rim is π₁-injective, being pushed off the rim
along the collar, and so is the closure of a flat side with π₁-injective inside.

## Main results

* `Canon.Crossing.PieceRegion.injective_map_leftPart`
* `Canon.Crossing.PieceRegion.injective_map_rightPart`
* `Canon.IsFlatSide.isPi1Injective_range`
-/

noncomputable section

open Set Function Topology

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M]

/-- A map of a part with a compact collared rim is injective on groups when its rest is. -/
private theorem injective_map_of_rimCollar {Y Z : Type*} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] [CompactSpace Z] {κ : Z × ℝ → Y} {A : Set Y} (hκ : RimCollar κ A)
    (hA : IsCompact A) {ι : C(A, M)} (hι : IsEmbedding ι)
    (hP : IsPi1Injective (ι '' {y | ∀ p, (y : Y) ≠ κ (p, 0)})) (a : A) :
    Injective (FundamentalGroup.map ι a) := by
  obtain ⟨φ, H, -, -, -, -, hlow⟩ := hκ.exists_push hA
  exact fundamentalGroup_map_injective_of_push hι hP (image_subset_range _ _) ⟨H.symm⟩
    (fun y => ⟨φ y, fun p hp => one_ne_zero (hlow y p 0 hp zero_le_one).1.symm, rfl⟩) a

namespace Crossing.PieceRegion

variable {X : Type*} [TopologicalSpace X] [T2Space X] {S T O : Set X} {C : Crossing S T O}
  (R : C.PieceRegion)

omit [T2Space X] in
private theorem compactSpace_rim : CompactSpace R.rim :=
  have : CompactSpace (S ∩ T ∩ O : Set X) := isCompact_iff_compactSpace.1 C.isCompact_inter
  isCompact_iff_compactSpace.1 R.isClopen_rim.isClosed.isCompact

/-- The part of the first set is injective on groups in a space in which its rest off the rim
is. -/
theorem injective_map_leftPart {ι : C(R.leftPart, M)} (hι : IsEmbedding ι)
    (hP : IsPi1Injective (ι '' {y | (y.1 : X) ∉ Subtype.val '' R.rim})) (y : R.leftPart) :
    Injective (FundamentalGroup.map ι y) := by
  have := R.compactSpace_rim
  have h0 : ∀ p : R.rim, (R.leftCollar (p, 0) : X) = p.1 := fun p => by
    show (C.crossLeft (p.1, R.squash 0) : X) = p.1
    rw [R.squash_zero, C.crossLeft_zero]
  refine injective_map_of_rimCollar R.rimCollar_left R.isCompact_leftPart hι ?_ y
  convert hP using 2
  ext z
  exact ⟨fun h ⟨p, hp, e⟩ => h ⟨p, hp⟩ (Subtype.ext (e.symm.trans (h0 ⟨p, hp⟩).symm)),
    fun h p e => h ⟨p.1, p.2, ((congrArg Subtype.val e).trans (h0 p)).symm⟩⟩

/-- The part of the second set is injective on groups in a space in which its rest off the rim
is. -/
theorem injective_map_rightPart {ι : C(R.rightPart, M)} (hι : IsEmbedding ι)
    (hP : IsPi1Injective (ι '' {y | (y.1 : X) ∉ Subtype.val '' R.rim})) (y : R.rightPart) :
    Injective (FundamentalGroup.map ι y) := by
  have := R.compactSpace_rim
  have h0 : ∀ p : R.rim, (R.rightCollar (p, 0) : X) = p.1 := fun p => by
    show (C.crossRight (p.1, R.squash 0) : X) = p.1
    rw [R.squash_zero]
    exact C.tube_zero p.1
  refine injective_map_of_rimCollar R.rimCollar_right R.isCompact_rightPart hι ?_ y
  convert hP using 2
  ext z
  exact ⟨fun h ⟨p, hp, e⟩ => h ⟨p, hp⟩ (Subtype.ext (e.symm.trans (h0 ⟨p, hp⟩).symm)),
    fun h p e => h ⟨p.1, p.2, ((congrArg Subtype.val e).trans (h0 p)).symm⟩⟩

end Crossing.PieceRegion

/-- An embedded compact closure of a flat side is π₁-injective when the image of the side is. -/
theorem IsFlatSide.isPi1Injective_range {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E3 X] {U : Set X} (hU : IsFlatSide U)
    (hc : IsCompact (closure U)) {j : C(closure U, M)} (hj : IsEmbedding j)
    (hP : IsPi1Injective (j '' (Subtype.val ⁻¹' U))) : IsPi1Injective (range j) := by
  have : CompactSpace (closure U) := isCompact_iff_compactSpace.1 hc
  obtain ⟨F, hF0, -, -, hF1⟩ :=
    hU.isTopologicalManifoldWithBoundary.exists_push_into_interior isOpen_univ isCompact_univ
      subset_rfl
  let H : ContinuousMap.Homotopy (ContinuousMap.id (closure U))
      ⟨fun x => F (1, x), F.continuous.comp (Continuous.prodMk_right _)⟩ :=
    { toFun := F
      continuous_toFun := F.continuous
      map_zero_left := hF0
      map_one_left := fun _ => rfl }
  refine Canon.isPi1Injective_range hj fun a l hl => Path.Homotopic.Quotient.eq.1
    ((fundamentalGroup_map_injective_iff j a).1 (fundamentalGroup_map_injective_of_push hj hP
      (image_subset_range _ _) ⟨H.symm⟩ (fun x => ⟨_, ?_, rfl⟩) a) (.mk l)
      (Path.Homotopic.Quotient.eq.2 hl))
  by_contra hx
  refine (hU.manifoldBoundary_eq.ge ?_ : F (1, x) ∈ manifoldBoundary 3 (closure U))
    (hF1 x (mem_univ x))
  rw [mem_preimage, hU.1.frontier_eq]
  exact ⟨(F (1, x)).2, hx⟩

end Canon

end
