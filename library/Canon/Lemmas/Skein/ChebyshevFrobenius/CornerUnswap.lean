/-
The ∞-smoothing of the new crossing of the corner model is isotopic to the crossing.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerStrands
import Canon.Lemmas.Skein.ChebyshevFrobenius.PlanStrandMove
import Canon.Lemmas.Skein.ChebyshevFrobenius.UnswapChain
import Canon.Lemmas.Skein.ChebyshevFrobenius.UnswapGraph
import Canon.Lemmas.Skein.ChebyshevFrobenius.UnswapOutside
import Canon.Lemmas.Skein.ChebyshevFrobenius.UnswapStrandOne
import Canon.Lemmas.Skein.ChebyshevFrobenius.UnswapStrandTwo

/-!
# The `∞`-smoothing of the corner model is isotopic to the crossing

In the corner model of the finger move (`Canon.Lemmas.Skein.ChebyshevFrobenius.CornerModel`) the
`∞`-smoothing of the new crossing, `Skein.KCF.cornerSmoothing inftySmoothing`, consists inside
the cube of two strands: `Skein.KCF.cornerStrandOne` from the western to the eastern face and
`Skein.KCF.cornerStrandTwo` from the southern to the northern face, the first above the second
wherever their plans meet.  So a framed link which is `L₊` outside the ball of a skein triple and
this picture inside is isotopic to `L₊`.  The isotopy is made of three moves of one band, each
inside a slab cell of the cube (`Skein.KCF.isStrandMove_slab`):

1. the upper band of the standard crossing is lifted to an arch (`Skein.KCF.unswapArchStrip`),
   in a cell which the lower band misses;
2. the lower band is moved to the second strand, under the arch;
3. the arch is lowered to the first strand, in a cell above a floor which separates the two
   strands (`Skein.KCF.unswapSep`).

The chain of the three moves is `Skein.KCF.IsSkeinTripleAt.isotopicB_of_isStrandMove`.

## Main statement

* `Skein.KCF.isotopic_of_coe_eq_cornerSmoothing_infty`: a framed link which is `L₊` outside the
  ball and the `∞`-smoothing of the corner model inside is isotopic to `L₊`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

/-- The first move: the upper band of the crossing becomes the arch, in the first cell; the
lower band is outside this cell. -/
private theorem isStrandMove_unswapArch :
    IsStrandMove (triangularChart unswapAxisPlan unswapHeightOne) unswapOverStrip
      unswapArchStrip (underStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
  refine isStrandMove_slab contDiff_unswapAxisPlan injective_unswapAxisPlan
    unswapAxisPlan_det_pos contDiff_unswapFloorOne contDiff_unswapCeilOne
    unswapFloorOne_lt_unswapCeilOne isOrientedBall_unswapCellOne.2.2
    isPlanStrand_unswapOverStrip isPlanStrand_unswapArchStrip_one ?_
  rw [Set.disjoint_left]
  rintro x ⟨q, hq, rfl⟩
  exact underStrip_notMem_unswapCellOne q.1 (abs_le.2 hq.2)

/-- The second move: the lower band of the crossing becomes the second strand, in the second
cell; the arch is outside this cell. -/
private theorem isStrandMove_cornerStrandTwo :
    IsStrandMove (triangularChart unswapTurnPlan unswapHeightTwo) unswapUnderStrip
      (fun q => cornerStrandTwo (unswapClock q.1, q.2))
      (unswapArchStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
  refine isStrandMove_slab contDiff_unswapTurnPlan injective_unswapTurnPlan
    unswapTurnPlan_det_pos contDiff_const contDiff_unswapCeilTwo
    neg_two_lt_unswapCeilTwo isOrientedBall_unswapCellTwo.2.2
    isPlanStrand_unswapUnderStrip isPlanStrand_cornerStrandTwo ?_
  rw [Set.disjoint_left]
  rintro x ⟨q, hq, rfl⟩
  exact unswapArchStrip_notMem_unswapCellTwo q.1 (abs_le.2 hq.2)

/-- The third move: the arch becomes the first strand, in the third cell; the second strand is
outside this cell. -/
private theorem isStrandMove_cornerStrandOne :
    IsStrandMove (triangularChart unswapAxisPlan unswapHeightThree) unswapArchStrip
      (fun q => cornerStrandOne (unswapClock q.1, q.2))
      ((fun q : ℝ × ℝ => cornerStrandTwo (unswapClock q.1, q.2)) ''
        (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
  refine isStrandMove_slab contDiff_unswapAxisPlan injective_unswapAxisPlan
    unswapAxisPlan_det_pos contDiff_unswapSep contDiff_unswapCeilThree
    unswapSep_lt_unswapCeilThree isOrientedBall_unswapCellThree.2.2
    isPlanStrand_unswapArchStrip_three isPlanStrand_cornerStrandOne ?_
  rw [Set.disjoint_left]
  rintro x ⟨q, hq, rfl⟩
  exact cornerStrandTwo_notMem_unswapCellThree (abs_le.2 hq.2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ}
  {b : Fin n → ℝ × ℝ → M} [T2Space M] {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}
  {Lp L0 Li : FramedLink I M}

/-- **Unswapping, corner model.**  The `∞`-smoothing of the crossing of the corner model is
isotopic to `L₊`: a framed link which is `L₊` outside the ball of a skein triple and the image
of `cornerSmoothing inftySmoothing` inside is isotopic to `L₊`. -/
theorem isotopic_of_coe_eq_cornerSmoothing_infty
    (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) {X : FramedLink I M}
    (hX : (X : Set M) = (Lp : Set M) \ φ '' standardBall ∪
      φ '' (cornerSmoothing inftySmoothing ∩ standardBall)) : X.IsotopicB Lp := by
  refine h.isotopicB_of_isStrandMove (κ := unswapLength) (lam := 1 / 10) (by norm_num)
    (by norm_num) contDiff_unswapLength.continuous.continuousOn
    (fun t ht => by rw [unswapLength_of_le ht.2]; ring)
    (fun t ht => by rw [unswapLength_of_ge ht.1]; ring)
    (fun t ht => abs_unswapLength_le_three_iff.2 (abs_le.2 ht))
    isStrandMove_unswapArch isStrandMove_cornerStrandTwo isStrandMove_cornerStrandOne ?_ hX
  rw [cornerSmoothing_inftySmoothing_inter_standardBall, image_comp_unswapClock,
    image_comp_unswapClock]

end Skein.KCF
