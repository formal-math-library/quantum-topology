import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleParts

/-!
# Leaving the sides of a triangle

In the two resolutions between which the saddle at the triangle runs, a point on a side lies with
one and the same point off the sides; the same holds after the slide.
-/

namespace Canon.LinkHomology

namespace Triangle

theorem exists_not_side : ∀ l, side l ≠ l → ∃ m, side m = m ∧
    OnCircle (pairing (bits true false false)) l m ∧
    OnCircle (pairing (bits true true false)) l m := by
  decide +kernel

theorem exists_not_side_slid : ∀ l, side l ≠ l → ∃ m, side m = m ∧
    OnCircle (slidPairing (bits false true false)) l m ∧
    OnCircle (slidPairing (bits true true false)) l m := by
  decide +kernel

end Triangle

namespace ReidemeisterThreeData

open Triangle

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')

theorem exists_not_isSidePoint_both {B U : Finset (Fin D.numCrossings)}
    (hB : M.cornerBits B = bits true false false) (hU : M.cornerBits U = bits true true false)
    (u : MarkedPoint D.toUnorientedDiagram) :
    ∃ v, ¬ M.IsSidePoint v ∧ markedCircle v B = markedCircle u B ∧
      markedCircle v U = markedCircle u U := by
  by_cases hu : M.IsSidePoint u
  swap
  · exact ⟨u, hu, rfl, rfl⟩
  obtain ⟨l, hl, rfl⟩ := hu
  obtain ⟨m, hm, h₁, h₂⟩ := exists_not_side l hl
  have key : ∀ C : Finset (Fin D.numCrossings), OnCircle (pairing (M.cornerBits C)) l m →
      markedCircle (.inl (M.localSlot m)) C = markedCircle (.inl (M.localSlot l)) C := fun C h =>
    ((markedCircle_inl_eq_iff C).2
      ((M.isLocalPicture C).rel ((onCircle_iff (pairing_involutive _) _ _).1 h))).symm
  exact ⟨_, fun h => (M.isSidePoint_inl_iff m).1 h hm, key B (hB ▸ h₁), key U (hU ▸ h₂)⟩

theorem exists_not_isSlidSidePoint_both {B U : Finset (Fin D'.numCrossings)}
    (hB : M.cornerBits' B = bits false true false) (hU : M.cornerBits' U = bits true true false)
    (u : MarkedPoint D'.toUnorientedDiagram) :
    ∃ v, ¬ M.IsSlidSidePoint v ∧ markedCircle v B = markedCircle u B ∧
      markedCircle v U = markedCircle u U := by
  by_cases hu : M.IsSlidSidePoint u
  swap
  · exact ⟨u, hu, rfl, rfl⟩
  obtain ⟨l, hl, rfl⟩ := hu
  obtain ⟨m, hm, h₁, h₂⟩ := exists_not_side_slid l hl
  have key : ∀ C : Finset (Fin D'.numCrossings), OnCircle (slidPairing (M.cornerBits' C)) l m →
      markedCircle (M.slidPoint (.inl (M.localSlot m))) C =
        markedCircle (M.slidPoint (.inl (M.localSlot l))) C := fun C h =>
    ((M.markedCircle_slide_iff C _ _).2
      ((M.isLocalPicture' C).rel ((onCircle_iff (slidPairing_involutive _) _ _).1 h))).symm
  exact ⟨_, fun h => (M.isSlidSidePoint_inl_iff m).1 h hm, key B (hB ▸ h₁), key U (hU ▸ h₂)⟩

end ReidemeisterThreeData

end Canon.LinkHomology
