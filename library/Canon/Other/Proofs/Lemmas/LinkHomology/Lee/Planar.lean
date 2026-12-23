import Canon.Other.Proofs.Lemmas.LinkHomology.DifferentialSquared
import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.Rank

/-!
# Lee homology of planar diagrams

For a planar diagram every edge of the cube is a saddle, the differential squares to zero and a
checkerboard shading gives an alternating colouring, so Lee homology has a basis of surviving
coloured states.
-/

namespace Canon

open LinkHomology

namespace UnorientedDiagram

variable {D : UnorientedDiagram}

lemma isMergeSaddle_of_isMerge {a : Fin D.numCrossings} {B B' : Finset (Fin D.numCrossings)}
    (h : IsMerge (D.circleSetoid B) (D.circleSetoid B') (.inl (a, 0)) (.inl (a, 2))) :
    D.IsMergeSaddle a B B' := by
  let φ : D.Circle B → D.Circle B' := fun C =>
    D.circleOf B' (Function.surjInv (D.circleOf_surjective B) C)
  have hφ : ∀ z, φ (D.circleOf B z) = D.circleOf B' z := fun z =>
    h.le (Function.surjInv_eq (D.circleOf_surjective B) (D.circleOf B z))
  refine ⟨φ, ⟨h.not_rel, ?_, ?_, ?_⟩, fun x => hφ (.inl x), fun i => hφ (.inr i)⟩
  · exact ((hφ (.inl (a, 0))).trans h.rel).trans (hφ (.inl (a, 2))).symm
  · intro C
    obtain ⟨z, rfl⟩ := D.circleOf_surjective B' C
    exact ⟨D.circleOf B z, hφ z⟩
  · intro C C'
    obtain ⟨z, rfl⟩ := D.circleOf_surjective B C
    obtain ⟨z', rfl⟩ := D.circleOf_surjective B C'
    rw [hφ, hφ]
    exact h.rel_iff.1

theorem IsPlanar.hasSaddles (hD : D.IsPlanar) : D.HasSaddles := fun _ _ ha =>
  (hD.isSaddle ha).imp isMergeSaddle_of_isMerge isMergeSaddle_of_isMerge

theorem IsPlanar.leeGeneratorMatrix_mul_self (hD : D.IsPlanar) :
    D.leeGeneratorMatrix * D.leeGeneratorMatrix = 0 := by
  have h := bracketDifferential_comp_self (R := ℚ) 0 1 hD
  simp only [bracketDifferential, ← Matrix.mulVecLin_mul] at h
  rw [← Matrix.toLin'_apply', map_eq_zero_iff _ (Matrix.toLin' (R := ℚ)).injective] at h
  rw [← Matrix.transpose_eq_zero, Matrix.transpose_mul]
  exact h

end UnorientedDiagram

namespace LinkDiagram

variable {D : LinkDiagram}

/-- A planar diagram has an alternating colouring that its oriented resolution respects. -/
theorem exists_orientedColouring (hD : D.IsPlanar) :
    ∃ col : Fin D.numCrossings × Fin 4 → Bool, D.IsAlternatingColouring col ∧
      ∀ x, col (D.smoothPartner (Finset.univ.filter fun c => D.isPositive c = false) x) =
        col x := by
  obtain ⟨S⟩ := hD.nonempty_shading
  exact ⟨_, isAlternatingColouring_xor S.shaded_edge S.shaded_turn,
    xor_isOutgoing_smoothPartner S.shaded_turn⟩

end LinkDiagram

namespace LinkHomology

variable {D : LinkDiagram}

/-- The basis of Lee homology given by the surviving coloured states of a planar diagram. -/
noncomputable def planarSurvivorEquiv (hD : D.IsPlanar) :
    (D.SurvivingState → ℚ) ≃ₗ[ℚ] leeHomology D :=
  survivorEquiv hD.hasSaddles hD.leeGeneratorMatrix_mul_self

/-- The Lee homology of a planar diagram has dimension `2` to the number of components. -/
theorem finrank_leeHomology_of_isPlanar (hD : D.IsPlanar) :
    Module.finrank ℚ (leeHomology D) = 2 ^ D.numComponents := by
  obtain ⟨col, hcol, -⟩ := LinkDiagram.exists_orientedColouring hD
  exact finrank_leeHomology_of_colouring hD.hasSaddles hD.leeGeneratorMatrix_mul_self hcol

end LinkHomology

end Canon
