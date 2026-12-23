import Canon.Other.Proofs.Lemmas.Knot.FramedIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockShadow
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.LevelPicture
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.RowTraced
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Tubes
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.WordTraced

/-!
# The picture of the Crane–Yetter word

Pictures of the blocks of both signs, put side by side with their legs, arches and meridians, are
a framed link that the word represents, and picture the level set of a combinatorial 4-manifold
in stars along its arches.

## Main results

* `Canon.CraneYetter.exists_picturedWord_of_blocks`
-/

noncomputable section

open Set

namespace Canon.CraneYetter

open SlicedTangle

attribute [local instance high] instBEqOfDecidableEq

variable {V : Type} [DecidableEq V] [Fintype V] {W : OrientedCombinatorialFourManifold V}

/-- **The pictured word.** Pictures of the blocks of both signs with one chart of the faces and
one map of angles give a framed link that the word represents, with arches and tubes of its
framing, along which the level set is pictured in stars with the regions carried by the
4-simplices. -/
theorem exists_picturedWord_of_blocks (W : OrientedCombinatorialFourManifold V)
    {A : Bool → BlockArcs} (hA : ∀ b, HasBlockShadow b (A b))
    (hend : ∀ b, (A b).endAt = arcEnd b) {H : (Fin 4 → ℝ) → ℂ × ℝ} {g : Circle ≃ₜ Circle}
    (hP : ∀ b, Nonempty (BlockPicture (A b) (blockExterior (ι := Fin 5) level corner)
      (blockFaceSet b)
      (fun k y => if fingerSign b k then H (y ∘ (fingerFace b k).succAbove)
        else fingerMirror (H (y ∘ (fingerFace b k).succAbove)))
      blockRim fun j y => g (meridian (arcTriangle j) y)))
    {m : ℕ} (e : W.Simplex 2 ⊕ W.Simplex 3 ≃ Fin m) :
    ∃ (L : SpatialFramedLink) (A : ArchSystem L.toLink (W.Simplex 3))
      (P : StarPicture A (W.Simplex 4) (W.Simplex 2)
        (levelSet W.toAbstractSimplicialComplex level)),
      (word W (e ∘ Sum.inl) (e ∘ Sum.inr) :
        SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.RepresentsFramed L ∧
      L.toLink.HasTubeFramings A.tube L.framingNumber ∧
      ∀ t, ∀ y ∈ P.region t, ∀ v ∉ t.vertices, y.1 v = 0 := by
  obtain ⟨K, tube, ring, comp, hK, -, T, himm, hframe⟩ :=
    exists_picturedTubes (isBlockRow_level W hend)
  obtain ⟨Q, hQ, -⟩ := exists_levelPicture W hend (fun b => (hP b).some) T _
    (fun ξ a => by simp [IsBlockRow.rowArcs, blockEnd, hend])
    (fun ξ a => by simp [IsBlockRow.rowArcs, blockEnd, hend]) hK
  obtain ⟨Xb, hblocks, hlow, hXb⟩ := (isBlockRow_level W hend).exists_traced_blocks
    (e ∘ Sum.inl) (fun ξ => hA (isPositive W ξ)) hK fun ξ => hend (isPositive W ξ)
  exact ⟨K.blackboard himm, T.archSystem (isPairedRow_capRow W), Q,
    ⟨K, hK.isProjectionOf_word _ _ himm hblocks hlow hXb, SpatialFramedLink.isIsotopic_refl _⟩,
    hframe, hQ⟩

end Canon.CraneYetter

end
