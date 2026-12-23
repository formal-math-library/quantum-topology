/-
Colours kept by a homeomorphism and by the map of mirror groups that it follows.
-/
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.IsoSign
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceSpace.Follows
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.PieceMaps

/-!
# Colours through a followed map

A mirror goes to a conjugate of the mirror at a label exactly when the homeomorphism carries the
component of the first label to that of the second, and colours are constant on components.  So
the homeomorphism keeps the colours exactly when the map does.

## Main results

* `LowDimensionalTopology.FollowsMap.isConj_iff_joined`.
* `LowDimensionalTopology.FollowsMap.mirrorKeepsColours_iff`.
-/

open Set Topology
open LowDimensionalTopology.ListedGroup LowDimensionalTopology.Refuter
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (mem_tetrahedraSpace labelPoint_mem convex_faceSet mem_faceSet
  faceSet_subset exists_isStraight)

noncomputable section

namespace LowDimensionalTopology

variable {x y : PieceInput} {hx : IsPiece x} {hy : IsPiece y} {a b : ℕ}
  {P Q : List (List ℕ)} {hP : treeTest x.1 a P = true} {hQ : treeTest y.1 b Q = true}
  {Ψ : listedGroup (mirrorPresentation x.1 P (sideList x.1)) →*
    listedGroup (mirrorPresentation y.1 Q (sideList y.1))} {h : x.space ≃ₜ y.space}

namespace IsPiece

/-- The colour is constant along the walks of the sides. -/
theorem getD_eq_of_walk (hx : IsPiece x) {v w : ℕ} {l : List ℕ}
    (hl : isWalk x.sides v w l) : x.2.2.getD v 0 = x.2.2.getD w 0 := by
  induction hl using walk_induction with
  | base hb => rfl
  | step p q r hw hpq hr ih =>
    obtain ⟨-, -, m, hm, hp, hq⟩ := hpq
    rw [← ih, hx.colour_side m hm p hp, hx.colour_side m hm q hq]

/-- A point of a side is joined to its first label, whose colour is that of the side. -/
theorem exists_joined_side (hx : IsPiece x) {u : List ℕ} (hu : u ∈ sideList x.1)
    (p : tetrahedraSpace x.sides)
    (hp : (p : Fin (x.1.1 + 1) → ℝ) ∈ tetrahedraSpace (x.1.1, [u])) :
    ∃ (v : ℕ) (hv : SameMember x.sides v v),
      Joined (labelVertex hv) p ∧ x.colourOf u = x.2.2.getD v 0 := by
  obtain ⟨h3, hle⟩ := hx.sides_shape u hu
  have hv : SameMember x.sides (u.getD 0 0) (u.getD 0 0) :=
    sameMember_getD hx.sides_shape hu (by omega) (by omega)
  refine ⟨_, hv, ?_, rfl⟩
  have hmem : u.getD 0 0 ∈ u := by
    rw [List.getD_eq_getElem _ _ (by omega : 0 < u.length)]
    exact List.getElem_mem _
  obtain ⟨m, hm, hs, hz⟩ := mem_tetrahedraSpace.1 hp
  obtain rfl : m = u := by simpa using hm
  exact ⟨(exists_isStraight (labelVertex hv) p (((convex_faceSet x.1.1 m).segment_subset
    (labelPoint_mem hv.1 hmem) (mem_faceSet.2 ⟨hs, hz⟩)).trans
      (faceSet_subset (c := x.sides) hu (List.Subset.refl m)))).choose⟩

/-- A point of the sides lies in one of them. -/
theorem exists_mem_side (p : tetrahedraSpace x.sides) :
    ∃ u ∈ sideList x.1, (p : Fin (x.1.1 + 1) → ℝ) ∈ tetrahedraSpace (x.1.1, [u]) := by
  obtain ⟨m, hm, h⟩ := mem_tetrahedraSpace.1 p.2
  exact ⟨m, hm, mem_tetrahedraSpace.2 ⟨m, List.mem_singleton_self m, h⟩⟩

end IsPiece

/-- **The images of the mirrors are those of the images of the components.** -/
theorem FollowsMap.isConj_iff_joined (F : FollowsMap hx hy hP hQ Ψ h) {v w : ℕ}
    (hv : SameMember x.sides v v) (hw : SameMember y.sides w w) :
    IsConj (Ψ (mirrorVal x.1 P (sideList x.1) v)) (mirrorVal y.1 Q (sideList y.1) w) ↔
      Joined (hx.sideMap hy h (labelVertex hv)) (labelVertex hw) := by
  obtain ⟨w', hw', z, hj, hz, -⟩ := F v hv
  have hzc : IsConj (mirrorVal y.1 Q (sideList y.1) w')
      (Ψ (mirrorVal x.1 P (sideList x.1) v)) := isConj_iff.2 ⟨z, hz.symm⟩
  constructor
  · intro hc
    exact hj.trans ((joined_iff_exists_walk hw' hw).2
      (exists_walk_of_isConj_mirrorVal hQ hw' hw (hzc.trans hc)))
  · intro hc
    obtain ⟨l, hl⟩ := (joined_iff_exists_walk hw' hw).1 (hj.symm.trans hc)
    refine hzc.symm.trans
      (isConj_iff.2 ⟨(mirrorIncl hQ (sideList y.1) (walkElt y.1 Q l))⁻¹, ?_⟩)
    rw [inv_inv, mirrorVal_eq_conj_of_walk hQ hl]

/-- **The homeomorphism keeps the colours exactly when the map does.** -/
theorem FollowsMap.mirrorKeepsColours_iff (F : FollowsMap hx hy hP hQ Ψ h) :
    MirrorKeepsColours (pieceList x P) (pieceList y Q) x.2.2 y.2.2 Ψ ↔ KeepsColours x y h := by
  constructor
  · intro hk p u hu u' hu' hp hp'
    have hps : (p : Fin (x.1.1 + 1) → ℝ) ∈ tetrahedraSpace x.sides := by
      obtain ⟨m, hm, hmp⟩ := mem_tetrahedraSpace.1 hp
      obtain rfl : m = u := by simpa using hm
      exact mem_tetrahedraSpace.2 ⟨m, hu, hmp⟩
    obtain ⟨v, hv, hjv, hcv⟩ := hx.exists_joined_side hu ⟨_, hps⟩ hp
    have himg := hx.coe_sideMap hy h ⟨_, hps⟩ p rfl
    obtain ⟨w, hw, hjw, hcw⟩ := hy.exists_joined_side hu' (hx.sideMap hy h ⟨_, hps⟩)
      (by rw [← himg]; exact hp')
    rw [hcv, hcw]
    exact hk v w hv hw ((F.isConj_iff_joined hv hw).2
      ((hjv.map (hx.sideMap hy h).continuous).trans hjw.symm))
  · intro hk v w hv hw hc
    have hv' : SameMember x.sides v v := hv
    have hw' : SameMember y.sides w w := hw
    have hj := (F.isConj_iff_joined hv' hw').1 hc
    obtain ⟨-, -, u, hu, hvu, -⟩ := id hv'
    have hp : ((labelVertex hv' : tetrahedraSpace x.sides) : Fin (x.1.1 + 1) → ℝ) ∈
        tetrahedraSpace (x.1.1, [u]) :=
      mem_tetrahedraSpace.2 ⟨u, List.mem_singleton_self u,
        mem_faceSet.1 (labelPoint_mem hv'.1 hvu)⟩
    obtain ⟨u', hu', hp'⟩ := IsPiece.exists_mem_side (hx.sideMap hy h (labelVertex hv'))
    obtain ⟨w₀, hw₀, hjw₀, hcw₀⟩ := hy.exists_joined_side hu' _ hp'
    have himg := hx.coe_sideMap hy h (labelVertex hv')
      ⟨_, hx.sides_subset (labelVertex hv').2⟩ rfl
    have hcol := hk ⟨_, hx.sides_subset (labelVertex hv').2⟩ u hu u' hu' hp
      (by rw [himg]; exact hp')
    obtain ⟨l, hl⟩ := (joined_iff_exists_walk hw₀ hw').1 (hjw₀.trans hj)
    show x.2.2.getD v 0 = y.2.2.getD w 0
    rw [hx.colour_side u hu v hvu, hcol, hcw₀]
    exact hy.getD_eq_of_walk hl

end LowDimensionalTopology

end
