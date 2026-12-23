/-
The homeomorphism of the 2–3 move on the figure-eight triangulation.
-/
import Canon.Lemmas.Links3.ThreeDIndex.BipyramidSpaces
import Canon.Lemmas.ThreeDIndex.MoveWitness
import Canon.Published3.ThreeDIndex.TwoThreeHomeomorph

/-!
# The 2–3 move on the figure-eight triangulation

The homeomorphism between the space glued from the two tetrahedra of the figure-eight triangulation
and that glued from the three tetrahedra of its neighbour is the homeomorphism of the 2–3 move.

## Main results

* `Published3.Links.figureEightMove`: the move.
* `Published3.Links.isTwoThreeHomeomorph_figureEightHomeo`: its homeomorphism.
-/

noncomputable section

namespace Published3.Links

open TuraevViro GluedTetrahedra IdealExamples IndexExamples MoveWitness Bipyramid

/-- The 2–3 move on the two tetrahedra of the figure-eight triangulation. -/
def figureEightMove : TwoThreeMove figureEight figureEightThree where
  oldTet := hereOld
  oldTet_injective := by decide
  newTet := hereNew
  newTet_injective _ _ h := h
  keep := hereKeep
  oldOrder := hereOldOrder
  sign_oldOrder := by decide
  newOrder := hereNewOrder
  sign_newOrder := by decide
  glue_old := by decide +kernel
  glue_new := by decide +kernel
  glue_outer := by
    have none : ∀ t : Bool, t ∈ Set.range hereOld :=
      fun t => match t with | false => ⟨0, rfl⟩ | true => ⟨1, rfl⟩
    rintro x ⟨u, b⟩ φ (⟨h, -⟩ | ⟨j, k, h₁, h₂, h₃, h₄, h₅, h₆⟩) ⟨u', b'⟩ ψ
      (⟨h', -⟩ | ⟨j', k', g₁, g₂, g₃, g₄, g₅, g₆⟩)
    · exact absurd (none _) h
    · exact absurd (none _) h
    · exact absurd (none _) h'
    · obtain rfl : u = k := h₃
      obtain rfl : u' = k' := g₃
      obtain ⟨hx0, hx⟩ := outer x j u b φ h₁ h₂ h₄ h₅ h₆
      obtain ⟨-, hy⟩ := outer _ j' u' b' ψ g₁ g₂ g₄ g₅ g₆
      have h := glued x hx0
      rw [← hx, ← hy] at h
      exact h
  ideal_keep _ _ := Iff.rfl
  ideal_bipyramid _ _ _ _ _ := Iff.rfl

/-- The homeomorphism of the two glued spaces is that of the move. -/
theorem isTwoThreeHomeomorph_figureEightHomeo :
    IsTwoThreeHomeomorph figureEightMove figureEightHomeo := by
  refine ⟨fun t => absurd (match t.1 with | false => ⟨0, rfl⟩ | true => ⟨1, rfl⟩) t.2,
    fun j k y hj hk hy s hs hx hx' => ?_⟩
  have hw {v : Fin 5 → ℝ} (h : v (missedOld j) = 0) :
      oldWeights (hereOld j) (v ∘ figureEightMove.oldLabel j) = v := by
    funext i
    fin_cases j <;> fin_cases i <;> first | rfl | exact h.symm
  have hk' : y 1 = 0 ∨ y 2 = 0 ∨ y 3 = 0 := by
    fin_cases k
    exacts [.inl hk, .inr (.inl hk), .inr (.inr hk)]
  have h0 {c : Fin 5 → ℝ} {i : Fin 5} (hc : c i = 0) (hi : y i = 0) :
      AffineMap.lineMap c y s i = 0 := by
    rw [AffineMap.pi_lineMap_apply, hc, hi, AffineMap.lineMap_same_apply]
  have hb := congrFun (bend_lineMap (hw hj ▸ isOldPoint_oldWeights (hereOld j) ⟨_, hy⟩) hk' hs.1)
  rw [← hw (h0 (c := oldCentre) (by fin_cases j <;> rfl) hj)] at hb
  fin_cases k
  · refine (landNew_zero _ ((hb 1).trans (h0 rfl hk))).trans
      (congrArg (Quot.mk _) (Sigma.subtype_ext rfl (funext fun a => (hb _).trans ?_)))
    fin_cases a <;> rfl
  · refine (landNew_one _ ((hb 2).trans (h0 rfl hk))).trans
      (congrArg (Quot.mk _) (Sigma.subtype_ext rfl (funext fun a => (hb _).trans ?_)))
    fin_cases a <;> rfl
  · refine (landNew_two _ ((hb 3).trans (h0 rfl hk))).trans
      (congrArg (Quot.mk _) (Sigma.subtype_ext rfl (funext fun a => (hb _).trans ?_)))
    fin_cases a <;> rfl

end Published3.Links

end
