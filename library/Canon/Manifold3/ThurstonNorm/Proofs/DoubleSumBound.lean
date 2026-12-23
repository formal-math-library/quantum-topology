/-
The complexity of the double sum of two fibres without pieces of positive weight.
-/
import Canon.Lemmas.CircleFibration.StepMap
import Canon.Lemmas.Surface.ChiMinus
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.SheetMul
import Canon.Manifold3.ThurstonNorm.Proofs.PieceReduced

/-!
# The complexity of a double sum

For a transverse pair of maps to the circle whose fibres over one have no piece of positive weight,
the product of their steps has over `-1` the double sum of the two fibres. Its complexity is at
most the sum of the two.

## Main results

* `Manifold3.DoubleSum.collapsed_eq_neg_stepMap`
* `Manifold3.exists_regular_hasChiMinus_stepMap_mul_le`
-/

noncomputable section

open Set Filter Topology Function Real
open scoped Manifold ContDiff

namespace Manifold3

open DoubleSum Canon Canon.Sutured

/-- In a window the collapsed map is the step of the circle, turned by a half. -/
theorem DoubleSum.collapsed_eq_neg_stepMap {X : Type} {w : ℝ} (hw : IsWindow w) (hw' : w < 1 / 2)
    {φ : X → ℂ} {x : X} {z : Circle} (hz : φ x = z) :
    collapsed w φ x = -(Circle.stepMap hw.1 hw' z : ℂ) := by
  have hn : ‖φ x‖ = 1 := by rw [hz, Circle.norm_coe]
  have hpi : Circle.exp π = -1 := Circle.ext (by
    rw [Circle.coe_exp, Circle.coe_neg, Circle.coe_one]; exact Complex.exp_pi_mul_I)
  rcases le_or_gt (1 / 4) (φ x).re with hre | hre
  · set t := nearTurn (φ x) with ht_def
    have ht : t = signedTurn (φ x) := nearTurn_eq hre
    have hzt : Circle.exp (2 * π * t) = z := Circle.ext (by
      rw [ht, exp_signedTurn hn (by linarith), hz])
    have htI : t ∈ Icc (((0 : ℤ) : ℝ) - 1 / 2) ((0 : ℤ) + 1 / 2) := by
      obtain ⟨h1, h2⟩ := ht ▸ signedTurn_mem_Ioo (φ x)
      constructor <;> push_cast <;> linarith
    rw [collapsed_eq_exp hw hn hre, ← ht_def, ← hzt, Circle.stepMap_exp hw.1 hw' t,
      Topology.Grid.step_eq_transition hw.1 hw' htI, ← Circle.coe_neg]
    refine congrArg Subtype.val ?_
    show Circle.exp (2 * π * windowStep w t) = _
    rw [show (2 * π * (((0 : ℤ) : ℝ) - 1 / 2 + smoothTransition ((t - (0 : ℤ) + w) / (2 * w)))) =
      2 * π * windowStep w t - π by rw [windowStep]; push_cast; ring_nf, Circle.exp_sub,
      hpi, div_neg, div_one, neg_neg]
  · rw [collapsed_eq_one hw hn fun h => by linarith [h.1]]
    have hb : |2 * π * w| ≤ 1 / 5 := by
      rw [abs_of_pos (mul_pos two_pi_pos hw.1)]
      nlinarith [mul_le_mul pi_lt_four.le hw.2 hw.1.le (by norm_num : (0 : ℝ) ≤ 4)]
    have hg : 0 ≤ gap φ w x := by
      simp only [gap]
      nlinarith [one_sub_sq_div_two_le_cos (x := 2 * π * w),
        sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2]
    rw [gap, sub_nonneg] at hg
    obtain ⟨hne, hI⟩ := (turnWidth_le_normSq_sub_one_iff hn hw.1 hw').1 (by
      rw [normSq_sub_one hn, turnWidth]; linarith)
    have hzt : Circle.exp (2 * π * sheetTurn (φ x)) = z := Circle.ext (by
      rw [exp_sheetTurn hn hne, hz])
    have hI' : sheetTurn (φ x) ∈ Icc (((0 : ℤ) : ℝ) + w) ((0 : ℤ) + 1 - w) := by
      simpa using hI
    rw [← hzt, Circle.stepMap_exp, Topology.Grid.step_eq_add_half hw.1 hw' hI', Int.cast_zero,
      zero_add, show 2 * π * (1 / 2) = π by ring, hpi, Circle.coe_neg, Circle.coe_one,
      neg_neg]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [T2Space N] [CompactSpace N] [Nonempty N] [IsManifold (𝓡∂ 3) ∞ N]

/-- For small windows the double sum of two fibres without pieces of positive weight is regular,
also on the boundary, and has at most the sum of their complexities. -/
theorem exists_regular_hasChiMinus_stepMap_mul_le (o : Manifold.Orientation (𝓡∂ 3) N)
    {f g : C(N, Circle)} (hfg : Circle.IsTransversePair f g) (hr : IsPieceReduced f g)
    (hr' : IsPieceReduced g f) {a b : ℕ} (ha : Surface.HasChiMinus ↥(f ⁻¹' {1}) a)
    (hb : Surface.HasChiMinus ↥(g ⁻¹' {1}) b) :
    ∃ ε > (0 : ℝ), ∀ (w : ℝ) (hw : 0 < w) (hw' : w < 1 / 2), w < ε →
      (∀ y, Circle.stepMap hw hw' (f y) * Circle.stepMap hw hw' (g y) = -1 →
        ∃ V : EuclideanSpace ℝ (Fin 3), ((𝓡∂ 3).IsBoundaryPoint y → V 0 = 0) ∧
          Circle.angularSpeed (𝓡∂ 3)
            (fun z => Circle.stepMap hw hw' (f z) * Circle.stepMap hw hw' (g z)) y V ≠ 0) ∧
      ∀ c, Surface.HasChiMinus
          {x | Circle.stepMap hw hw' (f x) * Circle.stepMap hw hw' (g x) = -1} c → c ≤ a + b := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    (𝓡∂ 3).isClosedEmbedding.isEmbedding.secondCountableTopology
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  obtain ⟨X, _, _, _, _, _, _, h, s, r, φ, ψ, hm, hX, hφ, hφn, hφs, hψ, hψn, hψs⟩ :=
    exists_isSideModel_pair o hfg.contMDiff_left hfg.contMDiff_right
  have hc := hm.isCrossing hφ hφn hφs hψ hψn hψs hfg
  obtain ⟨ε, hε, hres⟩ := ((hm.isPieceReduced_iff hφs hψs).1 hr).exists_eulerBound_resolved
    ((hm.isPieceReduced_iff hψs hφs).1 hr') hX hc
    (EulerBound.of_hasChiMinus (ha.of_homeomorph (hm.sheetHomeomorph hφs).symm))
    (EulerBound.of_hasChiMinus (hb.of_homeomorph (hm.sheetHomeomorph hψs).symm))
  refine ⟨min ε (1 / 40), lt_min hε (by norm_num), fun w hw hw' hwε => ?_⟩
  obtain ⟨hwε, hw40⟩ := lt_min_iff.1 hwε
  have hwin : IsWindow w := ⟨hw, hw40.le⟩
  obtain ⟨hsheet, hbound⟩ := hres w ⟨hw, hwε⟩
  have hF : ∀ y, resolved w φ ψ (s y) =
      ((-(Circle.stepMap hw hw' (f y) * Circle.stepMap hw hw' (g y)) : Circle) : ℂ) := fun y => by
    rw [resolved_apply, collapsed_eq_neg_stepMap hwin hw' (hφs y),
      collapsed_eq_neg_stepMap hwin hw' (hψs y), Circle.coe_neg, Circle.coe_mul]
    ring
  refine ⟨fun y hy => ?_, fun c hc' => hbound.le_of_hasChiMinus hsheet.isCompact_sheet
    ((hc'.of_homeomorph (Homeomorph.setCongr (Set.ext fun y =>
      neg_eq_iff_eq_neg.symm))).of_homeomorph
      (hm.sheetHomeomorph hF).symm)⟩
  obtain ⟨V, hV0, hV⟩ := hm.regular_fibre hF hsheet (neg_eq_iff_eq_neg.2 hy)
  refine ⟨V, hV0, fun h0 => hV ((angularSpeed_eq_mfderiv_im (N := N)
    (g := fun z => -(Circle.stepMap hw hw' (f z) * Circle.stepMap hw hw' (g z)))
    (neg_eq_iff_eq_neg.2 hy) V).symm.trans ?_)⟩
  have hp : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) 1 fun z =>
      ((Circle.stepMap hw hw' (f z) * Circle.stepMap hw hw' (g z) : Circle) : ℂ) :=
    (Circle.contMDiff_mul (Circle.contMDiff_stepMap_comp hw hw' hfg.contMDiff_left)
      (Circle.contMDiff_stepMap_comp hw hw' hfg.contMDiff_right)).of_le (by simp)
  rw [show (fun z => -(Circle.stepMap hw hw' (f z) * Circle.stepMap hw hw' (g z))) =
    fun z => -1 * (Circle.stepMap hw hw' (f z) * Circle.stepMap hw hw' (g z)) from
      funext fun z => (neg_one_mul _).symm, Circle.angularSpeed_mul contMDiff_const hp,
    Circle.angularSpeed_const, h0, add_zero]
  rfl

end Manifold3

end
