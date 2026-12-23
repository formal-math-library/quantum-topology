/-
Squares of first Chern classes of a gluing along torsion structures.
-/
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists
import Canon.Lemmas.NegativeDefiniteFilling.Domain.EndPieces
import Canon.Lemmas.NegativeDefiniteFilling.Domain.PulledPair
import Canon.Lemmas.NegativeDefiniteFilling.Domain.SeamSquare
import Canon.Lemmas.NegativeDefiniteFilling.Domain.TorsionEnd

/-!
# Squares of first Chern classes of a gluing

The rational first Chern class of a bordism vanishes on the ends where the structure is torsion.
So a structure which is torsion on both ends has a square, and for a structure of a gluing which is
torsion on the ends and on the seam the squares of the first Chern classes of the pieces add.

## Main results

* `FloerAnalysis.IsChernSquare.eq`: the square is one number.
* `FloerAnalysis.exists_isChernSquare`: it exists if the structure is torsion on the ends.
* `FloerAnalysis.IsChernSquare.add`: squares of the pieces of a gluing add.
* `FloerAnalysis.restrictsTo_inEnd_iff`, `FloerAnalysis.restrictsTo_outEnd_iff`: the ends of a
  gluing.
-/

open scoped Manifold ContDiff
open Set Function AlgebraicTopology

noncomputable section

namespace FloerAnalysis

private theorem halfLineMk_zero : Manifold.halfLineMk 0 = 0 :=
  Subtype.ext (PiLp.ext fun i => by simp [Manifold.halfLineMk]; rfl)

/-- **The square of the first Chern class is one number.** -/
theorem IsChernSquare.eq {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    {oX : Manifold.Orientation (𝓡∂ 4) X} {s : SpinCStructure oX} {q q' : ℚ}
    (h : IsChernSquare oX s q) (h' : IsChernSquare oX s q') : q = q' := by
  obtain ⟨S, c, d, rfl, hc, hd, hq⟩ := h
  obtain ⟨S', c', d', hS', hc', hd', hq'⟩ := h'
  obtain rfl := S.existsUnique_isChernClass.unique hc
    ((AlmostComplexPair.isChernClass_iff_of_spinC_eq hS' c').1 hc')
  obtain rfl := (existsUnique_isRationalImage c).unique hd hd'
  exact hq.eq hq'

variable {A B C : BordismB.ClosedOrientedManifold 3} {W₁ : BordismB A B} {W₂ : BordismB B C}
  {W : BordismB A C} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}
  {tA : Manifold.VectorFieldClass (𝓡 3) A.carrier} {tB : Manifold.VectorFieldClass (𝓡 3) B.carrier}
  {tC : Manifold.VectorFieldClass (𝓡 3) C.carrier}

section Ends

variable {S : AlmostComplexPair W.orientation}
  {c : relativeCohomology ℤ W.carrier ℤ (∅ : Set W.carrier) 2} (hc : S.IsChernClass c)
  {c' : relativeCohomology ℚ W.carrier ℚ (∅ : Set W.carrier) 2} (hc' : IsRationalImage c c')
include hc hc'

/-- **The rational first Chern class vanishes on the incoming end** if the structure is torsion
there. -/
theorem map_inEnd_eq_zero_of_torsion (hr : RestrictsTo A.orientation W.inEnd S.spinC tA)
    (ht : HasTorsionChernClass A.orientation tA) :
    relativeCohomology.map ℚ ℚ 2 W.inEnd (mapsTo_empty _ _) c' =
      (0 : relativeCohomology ℚ A.carrier ℚ ∅ 2) := by
  obtain ⟨F⟩ := InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace A.orientation
  exact (isEndFrame_inEnd W (Manifold.halfLineMk 0)
    (isPositiveFrame_frameMap F)).map_isRationalImage_eq_zero (j := W.inEnd) hr.1 hr ht hc hc'

/-- **The rational first Chern class vanishes on the outgoing end** if the structure is torsion
there. -/
theorem map_outEnd_eq_zero_of_torsion (hr : RestrictsTo C.orientation W.outEnd S.spinC tC)
    (ht : HasTorsionChernClass C.orientation tC) :
    relativeCohomology.map ℚ ℚ 2 W.outEnd (mapsTo_empty _ _) c' =
      (0 : relativeCohomology ℚ C.carrier ℚ ∅ 2) := by
  obtain ⟨F⟩ := InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace C.orientation
  exact (isEndFrame_outEnd W (Manifold.halfLineMk 0)
    (isPositiveFrame_frameMap F)).map_isRationalImage_eq_zero (j := W.outEnd) hr.1 hr ht hc hc'

end Ends

/-- **The square of the first Chern class exists** if the structure is torsion on the ends. -/
theorem exists_isChernSquare {s : SpinCStructure W.orientation}
    (hA : RestrictsTo A.orientation W.inEnd s tA) (htA : HasTorsionChernClass A.orientation tA)
    (hC : RestrictsTo C.orientation W.outEnd s tC) (htC : HasTorsionChernClass C.orientation tC) :
    ∃ q, IsChernSquare W.orientation s q := by
  obtain ⟨S, rfl⟩ := Quot.exists_rep s
  obtain ⟨c, hc, -⟩ := S.existsUnique_isChernClass
  obtain ⟨d, hd, -⟩ := existsUnique_isRationalImage c
  obtain ⟨q, hq⟩ := exists_isCupSquare_of_ends d (map_inEnd_eq_zero_of_torsion hc hd hA htA)
    (map_outEnd_eq_zero_of_torsion hc hd hC htC)
  exact ⟨q, S, c, d, rfl, hc, hd, hq⟩

variable (h : BordismB.IsGluing W₁ W₂ W j₁ j₂) {S : AlmostComplexPair W.orientation}
include h

/-- **The incoming end of a gluing**: a pair restricts there as its first piece does. -/
theorem restrictsTo_inEnd_iff {S₁ : AlmostComplexPair W₁.orientation}
    (h₁ : ∀ x v, mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ x (S₁.J x v) =
      S.J (j₁ x) (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ x v)) :
    RestrictsTo A.orientation W.inEnd S.spinC tA ↔
      RestrictsTo A.orientation W₁.inEnd S₁.spinC tA := by
  obtain ⟨F⟩ := InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace A.orientation
  have hF := isPositiveFrame_frameMap F
  simp only [BordismB.inEnd, ContinuousMap.coe_mk, halfLineMk_zero]
  refine ((isEndFrame_inEnd W 0 hF).restrictsTo_iff (isBoundaryPiece_inEnd W rfl) S tA).trans
    (Iff.trans ?_ ((isEndFrame_inEnd W₁ 0 hF).restrictsTo_iff (isBoundaryPiece_inEnd W₁ rfl) S₁
      tA).symm)
  have := endField_inEnd_of_isGluing h hF S.J S₁.J fun y v => (h₁ _ v).symm
  simp only [this]

/-- **The outgoing end of a gluing**: a pair restricts there as its second piece does. -/
theorem restrictsTo_outEnd_iff {S₂ : AlmostComplexPair W₂.orientation}
    (h₂ : ∀ x v, mfderiv (𝓡∂ 4) (𝓡∂ 4) j₂ x (S₂.J x v) =
      S.J (j₂ x) (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₂ x v)) :
    RestrictsTo C.orientation W.outEnd S.spinC tC ↔
      RestrictsTo C.orientation W₂.outEnd S₂.spinC tC := by
  obtain ⟨F⟩ := InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace C.orientation
  have hF := isPositiveFrame_frameMap F
  simp only [BordismB.outEnd, ContinuousMap.coe_mk, halfLineMk_zero]
  refine ((isEndFrame_outEnd W 0 hF).restrictsTo_iff (isBoundaryPiece_outEnd W rfl) S tC).trans
    (Iff.trans ?_ ((isEndFrame_outEnd W₂ 0 hF).restrictsTo_iff (isBoundaryPiece_outEnd W₂ rfl) S₂
      tC).symm)
  have := endField_outEnd_of_isGluing h hF S.J S₂.J fun y v => (h₂ _ v).symm
  simp only [this]

/-- **The squares of the first Chern classes of the pieces of a gluing add** if the structure is
torsion on the ends and on the seam. -/
theorem IsChernSquare.add {S₁ : AlmostComplexPair W₁.orientation}
    {S₂ : AlmostComplexPair W₂.orientation}
    (h₁ : ∀ x v, mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ x (S₁.J x v) =
      S.J (j₁ x) (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ x v))
    (h₂ : ∀ x v, mfderiv (𝓡∂ 4) (𝓡∂ 4) j₂ x (S₂.J x v) =
      S.J (j₂ x) (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₂ x v))
    (hA : RestrictsTo A.orientation W₁.inEnd S₁.spinC tA)
    (htA : HasTorsionChernClass A.orientation tA)
    (hB : RestrictsTo B.orientation W₁.outEnd S₁.spinC tB)
    (htB : HasTorsionChernClass B.orientation tB)
    (hC : RestrictsTo C.orientation W₂.outEnd S₂.spinC tC)
    (htC : HasTorsionChernClass C.orientation tC) {q₁ q₂ : ℚ}
    (hq₁ : IsChernSquare W₁.orientation S₁.spinC q₁)
    (hq₂ : IsChernSquare W₂.orientation S₂.spinC q₂) :
    IsChernSquare W.orientation S.spinC (q₁ + q₂) := by
  obtain ⟨c, hc, -⟩ := S.existsUnique_isChernClass
  obtain ⟨d, hd, -⟩ := existsUnique_isRationalImage c
  have hA' := (restrictsTo_inEnd_iff h h₁).2 hA
  have hC' := (restrictsTo_outEnd_iff h h₂).2 hC
  obtain ⟨hP₁, rfl⟩ := AlmostComplexPair.exists_eq_pullback h.preserves_left h.injective_left
    h.contMDiff_left h₁
  obtain ⟨hP₂, rfl⟩ := AlmostComplexPair.exists_eq_pullback h.preserves_right h.injective_right
    h.contMDiff_right h₂
  have hc₁ := hc.pullback (hji := h.injective_left) (hj := h.contMDiff_left) (hP := hP₁)
    h.preserves_left
  have hc₂ := hc.pullback (hji := h.injective_right) (hj := h.contMDiff_right) (hP := hP₂)
    h.preserves_right
  obtain ⟨p₁, p₂, hp, hp₁, hp₂⟩ := exists_isCupSquare_of_isGluing h d
    (map_inEnd_eq_zero_of_torsion hc hd hA' htA) (by
      rw [relativeCohomology.map_comp ℚ ℚ 2 _ _ (mapsTo_empty _ ∅) (mapsTo_empty _ _)]
      exact map_outEnd_eq_zero_of_torsion hc₁ (hd.map _) hB htB)
    (map_outEnd_eq_zero_of_torsion hc hd hC' htC)
  rw [hq₁.eq ⟨_, _, _, rfl, hc₁, hd.map _, hp₁⟩, hq₂.eq ⟨_, _, _, rfl, hc₂, hd.map _, hp₂⟩]
  exact ⟨S, c, d, rfl, hc, hd, hp⟩

end FloerAnalysis

end
