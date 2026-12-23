import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreClass
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.CircleCut

/-!
# The faces off the cores divided along a circle

The faces off a subcomplex are those of a closed set of them, the circle, and the others; the
differential is block triangular, and restriction to the parts commutes with the inclusion and the
projection.

## Main definitions

* `Canon.BasedChainComplex.offSplit`

## Main results

* `Canon.BasedChainComplex.submatrix_offSplit`
-/

noncomputable section

open Finset Matrix

namespace Canon.BasedChainComplex

variable {σ : Type*} [Fintype σ] {deg : σ → ℕ} {off onU off' : σ → Prop} [DecidablePred off]
  [DecidablePred onU] [DecidablePred off'] (hU : ∀ s, onU s → off s)
  (hoff' : ∀ s, off' s ↔ off s ∧ ¬onU s)

variable (deg) in
/-- The faces of one degree off the cores as those on the circle and those off both. -/
def offSplit (i : ℕ) :
    Fin (Fintype.card {s : Subtype off // deg s = i}) ≃
      Fin (Fintype.card {s : Subtype onU // deg s = i}) ⊕
        Fin (Fintype.card {s : Subtype off' // deg s = i}) :=
  ((faceEquiv (fun s : Subtype off => deg s) i).trans
    { toFun := fun s => if h : onU s.1.1 then .inl ⟨⟨s.1.1, h⟩, s.2⟩
        else .inr ⟨⟨s.1.1, (hoff' _).2 ⟨s.1.2, h⟩⟩, s.2⟩
      invFun := Sum.elim (fun s => ⟨⟨s.1.1, hU _ s.1.2⟩, s.2⟩)
        fun s => ⟨⟨s.1.1, ((hoff' _).1 s.1.2).1⟩, s.2⟩
      left_inv := fun s => by by_cases h : onU s.1.1 <;> simp [h]
      right_inv := by
        rintro (⟨⟨s, hs⟩, hi⟩ | ⟨⟨s, hs⟩, hi⟩)
        · simp [hs]
        · simp [((hoff' s).1 hs).2] }).trans
    (Equiv.sumCongr (faceEquiv (fun s : Subtype onU => deg s) i).symm
      (faceEquiv (fun s : Subtype off' => deg s) i).symm)

@[simp]
theorem faceEquiv_offSplit_symm_inl (i : ℕ)
    (k : Fin (Fintype.card {s : Subtype onU // deg s = i})) :
    (faceEquiv (fun s : Subtype off => deg s) i ((offSplit deg hU hoff' i).symm (.inl k))).1.1 =
      (faceEquiv (fun s : Subtype onU => deg s) i k).1.1 := by
  simp [offSplit]

@[simp]
theorem faceEquiv_offSplit_symm_inr (i : ℕ)
    (k : Fin (Fintype.card {s : Subtype off' // deg s = i})) :
    (faceEquiv (fun s : Subtype off => deg s) i ((offSplit deg hU hoff' i).symm (.inr k))).1.1 =
      (faceEquiv (fun s : Subtype off' => deg s) i k).1.1 := by
  simp [offSplit]

/-- The circle is closed, so the differential is block triangular. -/
theorem submatrix_offSplit {R : Type*} [CommRing R] {a : σ → σ → R}
    (hclosed : ∀ r s, onU s → a r s ≠ 0 → onU r)
    (hQ : IsSquareZero (fun s : Subtype off => deg s) fun r s => a r s)
    (hA : IsSquareZero (fun s : Subtype onU => deg s) fun r s => a r s)
    (hQ' : IsSquareZero (fun s : Subtype off' => deg s) fun r s => a r s) (i : ℕ) :
    ((ofFaces _ _ hQ).differential i).submatrix (offSplit deg hU hoff' i).symm
        (offSplit deg hU hoff' (i + 1)).symm =
      fromBlocks ((ofFaces _ _ hA).differential i)
        (Matrix.of fun k j => a (faceEquiv (fun s : Subtype onU => deg s) i k).1
          (faceEquiv (fun s : Subtype off' => deg s) (i + 1) j).1)
        0 ((ofFaces _ _ hQ').differential i) := by
  ext (k | k) (j | j)
  · exact congr_arg₂ a (faceEquiv_offSplit_symm_inl ..) (faceEquiv_offSplit_symm_inl ..)
  · exact congr_arg₂ a (faceEquiv_offSplit_symm_inl ..) (faceEquiv_offSplit_symm_inr ..)
  · show a _ _ = 0
    rw [faceEquiv_offSplit_symm_inr, faceEquiv_offSplit_symm_inl]
    by_contra h
    exact ((hoff' _).1 (faceEquiv (fun s : Subtype off' => deg s) i k).1.2).2
      (hclosed _ _ (faceEquiv (fun s : Subtype onU => deg s) (i + 1) j).1.2 h)
  · exact congr_arg₂ a (faceEquiv_offSplit_symm_inr ..) (faceEquiv_offSplit_symm_inr ..)

variable {d : σ → σ → ℤ}
  (hQ : IsSquareZero (fun s : Subtype off => deg s) fun r s => (d r s : ℝ))
  (hA : IsSquareZero (fun s : Subtype onU => deg s) fun r s => (d r s : ℝ))
  (hQ' : IsSquareZero (fun s : Subtype off' => deg s) fun r s => (d r s : ℝ))

/-- Projecting off the circle is restricting. -/
theorem quotChain_offChain (i : ℕ) (z : σ → ℝ) :
    quotChain (C := offComplex hQ) (A := offComplex hA) (B := offComplex hQ')
      (offSplit deg hU hoff') i (offChain hQ i z) = offChain hQ' i z :=
  funext fun k => congrArg z (faceEquiv_offSplit_symm_inr hU hoff' i k)

/-- Including the circle is extending by zero. -/
theorem subIncl_offChain (i : ℕ) (z : σ → ℝ) :
    subIncl (C := offComplex hQ) (A := offComplex hA) (B := offComplex hQ')
      (offSplit deg hU hoff') i (offChain hA i z) =
        offChain hQ i fun s => if onU s then z s else 0 := by
  funext k
  obtain ⟨l, rfl⟩ := (offSplit deg hU hoff' i).symm.surjective k
  show Sum.elim (offChain hA i z) 0
      (offSplit deg hU hoff' i ((offSplit deg hU hoff' i).symm l)) =
    if onU _ then z _ else 0
  rw [Equiv.apply_symm_apply]
  rcases l with l | l
  · rw [faceEquiv_offSplit_symm_inl, if_pos (faceEquiv (fun s : Subtype onU => deg s) i l).1.2]
    rfl
  · rw [faceEquiv_offSplit_symm_inr,
      if_neg ((hoff' _).1 (faceEquiv (fun s : Subtype off' => deg s) i l).1.2).2]
    rfl

end Canon.BasedChainComplex

end
