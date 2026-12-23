import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.InverseThirdMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.MirrorThirdMove

/-!
# Values of a third move in the second configuration at canonical colourings

A map of the inverse of such a move has value zero unless the colours, read at the points of the
mirror images, agree off the sides of the triangle, and then a unit: this is read off the columns
of the projections. A map of the move is its homotopy inverse, so the same holds for it.

## Main results

* `ReidemeisterThreeData.colour_eq_of_mirrorInverse`,
  `ReidemeisterThreeData.isUnit_colourEntry_mirrorInverse`;
* `ReidemeisterThreeData.colour_eq_of_mirrorMove`,
  `ReidemeisterThreeData.isUnit_colourEntry_mirrorMove`.
-/

noncomputable section

namespace Canon.LinkHomology.ReidemeisterThreeData

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D.mirror D'.mirror)
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {φ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD'}
  {ψ : (ofLinkDiagram D').bracket ℤ hD' ⟶ (ofLinkDiagram D).bracket ℤ hD} {r : ℤ}
  {B : (ofLinkDiagram D).Layer r} {B' : (ofLinkDiagram D').Layer r} {k : PointColouring D}
  {k' : PointColouring D'}

section Inverse

variable (hψ : (ReidemeisterMove.mirrorThree M).IsFormalInverseMoveMap ℤ hD hD' ψ)
  (hk : IsCanonicalColour D B.1 k) (hk' : IsCanonicalColour D' B'.1 k')

include hψ hk hk'

theorem colour_eq_of_mirrorInverse
    (h : colourEntry k' k (chainEntry ℤ hD' hD ψ r B' B) ≠ 0) :
    M.AgreesOffTriangle (k ∘ mirrorPoint D) (k' ∘ mirrorPoint D') := by
  intro p hp
  by_contra hne
  refine h ?_
  have hk'm := isColoured_mirror_iff.2 hk'.toIsColoured
  by_cases hS : M.InSummand (oppositeState B)
  · exact (mul_eq_zero.1 ((M.colourEntry_column_of_inSummand hψ hS hk k').trans
      (colourEntry_mirrorEntry_eq_zero (hDm := isPlanar_ofLinkDiagram_mirror hD')
        (hDm' := isPlanar_ofLinkDiagram_mirror hD) hk'.toIsColoured hk.toIsColoured
        (M.colourEntry_rightLink_eq_zero hS (isColoured_mirror_iff.2 hk.toIsColoured) hk'm hp
          hne)))).resolve_right
            (M.isUnit_colourEntry_projection_self (hD := hD) hk.toIsColoured).ne_zero
  obtain ⟨l, hl⟩ := exists_comp_mirrorPoint_eq (M.fillTriangle (k ∘ mirrorPoint D))
  have hkm : IsCanonicalColour D.mirror (oppositeState B) (k ∘ mirrorPoint D) :=
    isCanonicalColour_mirror_iff.2 hk
  obtain ⟨⟨haB, hbB, hcB⟩, -, -⟩ := M.of_not_inSummand hkm hS
  have hne' : (k' ∘ mirrorPoint D') (M.slidPoint p) ≠ (l ∘ mirrorPoint D) p := by
    rwa [hl, M.fillTriangle_of_not hp]
  have col : ∀ j, (∀ c, (∀ i, M.corner i ≠ c) → c ≠ j) → IsColoured D.mirror
      (insert j ((oppositeState B).erase M.crossingB)) (l ∘ mirrorPoint D) := fun j hj =>
    hl.symm ▸ M.isColoured_fillTriangle_of_not hkm hS (M.outer_iff hj (oppositeState B))
  have hzero : ∀ (X : Finset (Fin D.mirror.numCrossings)), M.InSummand X →
      IsColoured D.mirror X (l ∘ mirrorPoint D) → colourEntry k' l (mirrorEntry ℤ hD' hD B'.1
        (Xᶜ : Finset (Fin D.mirror.numCrossings)) (M.rightLink X (oppositeState B'))) = 0 :=
    fun X hX hXl => colourEntry_mirrorEntry_eq_zero (hDm := isPlanar_ofLinkDiagram_mirror hD')
      (hDm' := isPlanar_ofLinkDiagram_mirror hD) hk'.toIsColoured
      (isColoured_compl_of_mirror rfl hXl)
      (M.colourEntry_rightLink_eq_zero hX hXl hk'm hp hne') (compl_compl X)
  have hsum₁ : M.InSummand (insert M.crossingA ((oppositeState B).erase M.crossingB)) :=
    .inr ⟨Finset.mem_insert_self _ _, by simp [M.crossing_ne.1.symm]⟩
  have h₁ := M.colourEntry_column_of_small hψ hk hk' hS hl rfl rfl
    (T₁ := ((insert M.crossingA ((oppositeState B).erase M.crossingB))ᶜ :
      Finset (Fin D.mirror.numCrossings)))
    (T₃ := ((insert M.crossingC ((oppositeState B).erase M.crossingB))ᶜ :
      Finset (Fin D.mirror.numCrossings))) (compl_compl _) (compl_compl _)
    (hzero _ (.inl (Finset.mem_insert_self _ _)) (col _ fun c hi => (hi 2).symm))
  rw [hzero _ hsum₁ (col _ fun c hi => (hi 0).symm)] at h₁
  set X := insert M.crossingA ((oppositeState B).erase M.crossingB) with hX
  have hc₁ : M.crossingC ∉ X := by simp [X, M.crossing_ne.2.1.symm, hcB]
  have hB₁ : oppositeState B = insert M.crossingB (X.erase M.crossingA) := by
    rw [hX, Finset.erase_insert fun e => haB (Finset.mem_of_mem_erase e), Finset.insert_erase hbB]
  have hne₁ : oppositeState B ≠ X := fun e => haB (e ▸ Finset.mem_insert_self _ _)
  refine (mul_eq_zero.1 h₁).resolve_right (IsUnit.ne_zero ?_)
  refine isUnit_colourEntry_mirrorEntry (hDm := isPlanar_ofLinkDiagram_mirror hD)
    (X := X)
    (hDm' := isPlanar_ofLinkDiagram_mirror hD) hk.toIsColoured
    (isColoured_compl_of_mirror rfl (col _ fun c hi => (hi 0).symm)) ?_ (compl_compl _)
  exact M.isUnit_colourEntry_leftLink hc₁ hB₁ hne₁
      (col _ fun c hi => (hi 0).symm) (isColoured_mirror_iff.2 hk.toIsColoured) fun x hx => by
        rw [hl, M.fillTriangle_of_not hx]

theorem isUnit_colourEntry_mirrorInverse
    (h : M.AgreesOffTriangle (k ∘ mirrorPoint D) (k' ∘ mirrorPoint D')) :
    IsUnit (colourEntry k' k (chainEntry ℤ hD' hD ψ r B' B)) := by
  have hkm : IsCanonicalColour D.mirror (oppositeState B) (k ∘ mirrorPoint D) :=
    isCanonicalColour_mirror_iff.2 hk
  have hkm' : IsCanonicalColour D'.mirror (oppositeState B') (k' ∘ mirrorPoint D') :=
    isCanonicalColour_mirror_iff.2 hk'
  by_cases hS : M.InSummand (oppositeState B)
  · have hu := isUnit_colourEntry_mirrorEntry (hD := hD') (hD' := hD)
      (l := M.rightLink (oppositeState B) (oppositeState B'))
      (hDm := isPlanar_ofLinkDiagram_mirror hD') (hDm' := isPlanar_ofLinkDiagram_mirror hD)
      hk'.toIsColoured hk.toIsColoured (M.isUnit_colourEntry_rightLink hS h hkm hkm')
    rw [← M.colourEntry_column_of_inSummand hψ hS hk k'] at hu
    exact isUnit_of_mul_isUnit_left hu
  obtain ⟨l, hl⟩ := exists_comp_mirrorPoint_eq (M.fillTriangle (k ∘ mirrorPoint D))
  obtain ⟨hu, h3⟩ := M.isUnit_colourEntry_rightLink_small
    (hD := isPlanar_ofLinkDiagram_mirror hD) (hD' := isPlanar_ofLinkDiagram_mirror hD') h hkm hS
    hkm' rfl
  have col : ∀ j, (∀ c, (∀ i, M.corner i ≠ c) → c ≠ j) → IsColoured D
      ((insert j ((oppositeState B).erase M.crossingB))ᶜ : Finset (Fin D.mirror.numCrossings))
      l := fun j hj => isColoured_compl_of_mirror hl
        (M.isColoured_fillTriangle_of_not hkm hS (M.outer_iff hj (oppositeState B)))
  rw [← hl] at hu h3
  have h₁ := M.colourEntry_column_of_small hψ hk hk' hS hl rfl rfl
    (T₁ := ((insert M.crossingA ((oppositeState B).erase M.crossingB))ᶜ :
      Finset (Fin D.mirror.numCrossings)))
    (T₃ := ((insert M.crossingC ((oppositeState B).erase M.crossingB))ᶜ :
      Finset (Fin D.mirror.numCrossings))) (compl_compl _) (compl_compl _)
    (colourEntry_mirrorEntry_eq_zero (hDm := isPlanar_ofLinkDiagram_mirror hD')
      (hDm' := isPlanar_ofLinkDiagram_mirror hD) hk'.toIsColoured (col _ fun c hi => (hi 2).symm)
      h3 (compl_compl _))
  have hu' := isUnit_colourEntry_mirrorEntry (hD := hD') (hD' := hD)
    (l := M.rightLink (insert M.crossingA ((oppositeState B).erase M.crossingB))
      (oppositeState B'))
    (B' := ((insert M.crossingA ((oppositeState B).erase M.crossingB))ᶜ :
      Finset (Fin D.mirror.numCrossings)))
    (hDm := isPlanar_ofLinkDiagram_mirror hD') (hDm' := isPlanar_ofLinkDiagram_mirror hD)
    hk'.toIsColoured (col _ fun c hi => (hi 0).symm) hu (compl_compl _)
  rw [← h₁] at hu'
  exact isUnit_of_mul_isUnit_left hu'

end Inverse

variable (hφ : (ReidemeisterMove.mirrorThree M).IsFormalMoveMap ℤ hD hD' φ)
  (hk : IsCanonicalColour D B.1 k) (hk' : IsCanonicalColour D' B'.1 k')

include hφ in
/-- A formal map of the move is inverse up to homotopy to some formal map of the inverse move. -/
theorem exists_inverse_mirrorThree :
    ∃ ψ, (ReidemeisterMove.mirrorThree M).IsFormalInverseMoveMap ℤ hD hD' ψ ∧
      Nonempty (Homotopy (φ ≫ ψ) (𝟙 _)) ∧ Nonempty (Homotopy (ψ ≫ φ) (𝟙 _)) := by
  obtain ⟨-, ψ, hψ, -⟩ := M.exists_isFormalMoveMap_mirror ℤ hD hD'
  obtain ⟨e, -, -, -, -, -, he, -⟩ := M.exists_homotopyEquiv_carrying_projections ℤ hD hD'
  obtain ⟨h₁⟩ := ReidemeisterMove.IsFormalMoveMap.nonempty_homotopy_comp hφ hψ
  obtain ⟨h₂⟩ := nonempty_homotopy_comp_of_homotopyEquiv e
    (ReidemeisterMove.IsFormalMoveMap.nonempty_homotopy_comp he hψ).some
  obtain ⟨h₃⟩ := ReidemeisterMove.IsFormalMoveMap.homotopic_mirrorThree hφ he
  exact ⟨ψ, hψ, ⟨h₁⟩, ⟨(h₃.compLeft ψ).trans h₂⟩⟩

include hφ hk hk'

theorem colour_eq_of_mirrorMove (h : colourEntry k k' (chainEntry ℤ hD hD' φ r B B') ≠ 0) :
    M.AgreesOffTriangle (k ∘ mirrorPoint D) (k' ∘ mirrorPoint D') := by
  obtain ⟨ψ, hψ, ⟨h₁⟩, ⟨h₂⟩⟩ := M.exists_inverse_mirrorThree hφ
  exact (colour_rel_of_inverse h₂ h₁
    (A := fun l' l => M.AgreesOffTriangle (l ∘ mirrorPoint D) (l' ∘ mirrorPoint D') ∧
      ∃ S, IsCanonicalColour D S l)
    (fun hl' hl hne => ⟨M.colour_eq_of_mirrorInverse hψ hl hl' hne, _, hl⟩)
    (fun hl' hl a => M.isUnit_colourEntry_mirrorInverse hψ hl hl' a.1)
    (fun hl' hm' a a' => (mirrorPoint_surjective D').injective_comp_right
      (a.1.eq_right a'.1 (isCanonicalColour_mirror_iff.2 a.2.choose_spec)
        (isCanonicalColour_mirror_iff.2 hl') (isCanonicalColour_mirror_iff.2 hm')))
    hk' hk h).1

theorem isUnit_colourEntry_mirrorMove
    (h : M.AgreesOffTriangle (k ∘ mirrorPoint D) (k' ∘ mirrorPoint D')) :
    IsUnit (colourEntry k k' (chainEntry ℤ hD hD' φ r B B')) := by
  obtain ⟨ψ, hψ, -, ⟨h₂⟩⟩ := M.exists_inverse_mirrorThree hφ
  exact LinkHomology.isUnit_colourEntry_inverse h₂
    (A := fun l' l => M.AgreesOffTriangle (l ∘ mirrorPoint D) (l' ∘ mirrorPoint D') ∧
      ∃ S, IsCanonicalColour D' S l')
    (fun hl' hl hne => ⟨M.colour_eq_of_mirrorInverse hψ hl hl' hne, _, hl'⟩)
    (fun hm hl a a' => (mirrorPoint_surjective D).injective_comp_right
      (a.1.eq_left a'.1 (isCanonicalColour_mirror_iff.2 hm) (isCanonicalColour_mirror_iff.2 hl)
        (isCanonicalColour_mirror_iff.2 a.2.choose_spec))) hk' hk ⟨h, _, hk'⟩

end Canon.LinkHomology.ReidemeisterThreeData
