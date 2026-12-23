/-
The cylinder is a unit for gluing of open-closed cobordisms.
-/
import Canon.Bordism.OpenClosed.Cylinder
import Canon.Bordism.OpenClosed.Glue
import Canon.Lemmas.Bordism.CylinderChart
import Canon.Lemmas.Bordism.CylinderReparam
import Canon.Lemmas.Bordism.CylinderStacking
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.Manifold.SeamSqueeze

/-!
# The unit laws for gluing

A cobordism is a gluing of itself with the cylinder over its target, and of the cylinder over its
source with itself: squeeze it into itself along a collar and fill the room by the cylinder.

## Main results

* `OpenClosedBordism.exists_isGluing_self_cylinder`,
  `OpenClosedBordism.exists_isGluing_cylinder_self`.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace OpenClosedBordism

variable {X Y : CompactOrientedCurve} (W : OpenClosedBordism X Y)

/-- The end of a collar has height zero. -/
theorem halfLineCoord_end : halfLineCoord (halfLineMk 0) = 0 :=
  halfLineCoord_mk_of_nonneg le_rfl

/-- A cobordism is a gluing of itself with the cylinder over its target. -/
theorem exists_isGluing_self_cylinder :
    ∃ (j₁ : W.carrier → W.carrier) (j₂ : (cylinder Y).carrier → W.carrier),
      IsGluing W (cylinder Y) W j₁ j₂ := by
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := exists_diffeomorph_shift_eq_id (a := 1) one_pos
  obtain ⟨β, hβ⟩ := BordismB.exists_isCylinderReparam
  have hc := W.isLocalDiffeomorph_outCollar
  have hinj := W.injective_outCollar
  have hloc : ∀ w : (cylinder Y).carrier,
      0 < ((show Icc (0 : ℝ) 1 × Y.carrier from w).1 : ℝ) →
      IsLocalDiffeomorphAt quarterPlane quarterPlane ∞
        (BordismB.cylinderChartDown β Y.carrier) w := fun w hw =>
    BordismB.isLocalDiffeomorphAt_cylinderChartDown (𝓡∂ 1) hβ hw
  have hgo : ∀ w : (cylinder Y).carrier,
      0 < ((show Icc (0 : ℝ) 1 × Y.carrier from w).1 : ℝ) →
      (-(cylinder Y).orientation).PreservesAt (BordismB.halfLine.prod Y.orientation)
        (BordismB.cylinderChartDown β Y.carrier) w := fun w hw =>
    Orientation.preservesAt_of_collar_chart one_pos
      BordismB.isLocalDiffeomorph_cylinderOutCollar
      (BordismB.reverses_cylinderOutCollar Y.orientation) (BordismB.continuous_cylinderChartDown hβ)
      (BordismB.injective_cylinderChartDown hβ) (BordismB.range_cylinderChartDown hβ)
      (fun w' hw' => hloc w' ((BordismB.halfLineCoord_cylinderChartDown_lt_one_iff hβ w').1 hw'))
      ⟨1 / 14, by norm_num,
        fun p hp => BordismB.cylinderChartDown_cylinderOutCollar hβ p hp.le⟩
      ((BordismB.halfLineCoord_cylinderChartDown_lt_one_iff hβ w).2 hw)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := squeeze_seam_right
    (c₀ := W.outCollar) (k := BordismB.cylinderInCollar Y.carrier) (g := BordismB.cylinderChartDown β Y.carrier)
    hc hinj ⟨1, one_pos, fun _ _ => rfl⟩ Φ hmono one_pos hΦ0 hΦR
    (BordismB.continuous_cylinderChartDown hβ) (BordismB.injective_cylinderChartDown hβ)
    (BordismB.range_cylinderChartDown hβ)
    (fun w hw => hloc w (BordismB.fst_pos_of_notMem_image_cylinderInCollar hw))
    ⟨1 / 14, by norm_num,
      fun s y hs hs' => BordismB.cylinderChartDown_cylinderInCollar hβ hs hs'.le y⟩
  have h0 : (0 : ℝ) ≤ Φ 0 := by rw [hΦ0 0 zero_le_one]; norm_num
  refine ⟨collarTwist W.outCollar Φ, W.outCollar ∘ BordismB.cylinderChartDown β Y.carrier,
    ⟨W.outCollar, BordismB.cylinderInCollar Y.carrier, W.isEndCollar_outCollar,
      ⟨BordismB.isLocalDiffeomorph_cylinderInCollar, BordismB.injective_cylinderInCollar,
        fun _ => rfl⟩, h1, h2, h3, fun a ha => ⟨h4 a ha, ?_⟩, fun b hb => ⟨h5 b hb, ?_⟩, h6,
      BordismB.isFaceCollar_of_compactSpace hc hinj,
      BordismB.isFaceCollar_of_compactSpace BordismB.isLocalDiffeomorph_cylinderInCollar
        BordismB.injective_cylinderInCollar⟩, fun x => ?_, fun y => ?_⟩
  · exact W.orientation.preservesAt_collarTwist_of_notMem_zero hc hinj Φ hmono h0 hΦR ha
  · have hb' := BordismB.fst_pos_of_notMem_image_cylinderInCollar hb
    exact Orientation.preservesAt_neg_neg_iff.1 ((W.reverses_outCollar _).comp (hgo b hb')
      ((hc _).mdifferentiableAt (by simp)) ((hloc b hb').mdifferentiableAt (by simp)))
  · exact collarTwist_of_notMem_range
      (fun h => Set.disjoint_left.1 W.disjoint_range ⟨_, W.inCollar_zero x⟩ h) Φ
  · exact (congrArg W.outCollar (BordismB.cylinderChartDown_cylinderOutCollar hβ (halfLineMk 0, y)
      (by rw [halfLineCoord_end]; norm_num))).trans (W.outCollar_zero y)

/-- A cobordism is a gluing of the cylinder over its source with itself. -/
theorem exists_isGluing_cylinder_self :
    ∃ (j₁ : (cylinder X).carrier → W.carrier) (j₂ : W.carrier → W.carrier),
      IsGluing (cylinder X) W W j₁ j₂ := by
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := exists_diffeomorph_shift_eq_id (a := 1) one_pos
  obtain ⟨β, hβ⟩ := BordismB.exists_isCylinderReparam
  have hc := W.isLocalDiffeomorph_inCollar
  have hinj := W.injective_inCollar
  have hloc : ∀ w : (cylinder X).carrier,
      ((show Icc (0 : ℝ) 1 × X.carrier from w).1 : ℝ) < 1 →
      IsLocalDiffeomorphAt quarterPlane quarterPlane ∞
        (BordismB.cylinderChartUp β X.carrier) w := fun w hw =>
    BordismB.isLocalDiffeomorphAt_cylinderChartUp (𝓡∂ 1) hβ hw
  have hgo : ∀ w : (cylinder X).carrier,
      ((show Icc (0 : ℝ) 1 × X.carrier from w).1 : ℝ) < 1 →
      (cylinder X).orientation.PreservesAt (BordismB.halfLine.prod X.orientation)
        (BordismB.cylinderChartUp β X.carrier) w := fun w hw =>
    Orientation.preservesAt_of_collar_chart one_pos
      BordismB.isLocalDiffeomorph_cylinderInCollar
      (BordismB.preserves_cylinderInCollar X.orientation) (BordismB.continuous_cylinderChartUp hβ)
      (BordismB.injective_cylinderChartUp hβ) (BordismB.range_cylinderChartUp hβ)
      (fun w' hw' => hloc w' ((BordismB.halfLineCoord_cylinderChartUp_lt_one_iff hβ w').1 hw'))
      ⟨1 / 14, by norm_num, fun p hp => BordismB.cylinderChartUp_cylinderInCollar hβ p hp.le⟩
      ((BordismB.halfLineCoord_cylinderChartUp_lt_one_iff hβ w).2 hw)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := squeeze_seam_left
    (c₀ := W.inCollar) (k := BordismB.cylinderOutCollar X.carrier) (g := BordismB.cylinderChartUp β X.carrier)
    hc hinj ⟨1, one_pos, fun _ _ => rfl⟩ Φ hmono one_pos hΦ0 hΦR
    (BordismB.continuous_cylinderChartUp hβ) (BordismB.injective_cylinderChartUp hβ)
    (BordismB.range_cylinderChartUp hβ)
    (fun w hw => hloc w (BordismB.fst_lt_one_of_notMem_image_cylinderOutCollar hw))
    ⟨1 / 14, by norm_num,
      fun s y hs hs' => BordismB.cylinderChartUp_cylinderOutCollar hβ hs hs'.le y⟩
  have h0 : (0 : ℝ) ≤ Φ 0 := by rw [hΦ0 0 zero_le_one]; norm_num
  refine ⟨W.inCollar ∘ BordismB.cylinderChartUp β X.carrier, collarTwist W.inCollar Φ,
    ⟨BordismB.cylinderOutCollar X.carrier, W.inCollar,
      ⟨BordismB.isLocalDiffeomorph_cylinderOutCollar, BordismB.injective_cylinderOutCollar,
        fun _ => rfl⟩, W.isEndCollar_inCollar, h1, h2, h3, fun a ha => ⟨h4 a ha, ?_⟩, fun b hb => ⟨h5 b hb, ?_⟩, h6,
      BordismB.isFaceCollar_of_compactSpace BordismB.isLocalDiffeomorph_cylinderOutCollar
        BordismB.injective_cylinderOutCollar,
      BordismB.isFaceCollar_of_compactSpace hc hinj⟩, fun x => ?_, fun y => ?_⟩
  · have ha' := BordismB.fst_lt_one_of_notMem_image_cylinderOutCollar ha
    exact (W.preserves_inCollar _).comp (hgo a ha') ((hc _).mdifferentiableAt (by simp))
      ((hloc a ha').mdifferentiableAt (by simp))
  · exact W.orientation.preservesAt_collarTwist_of_notMem_zero hc hinj Φ hmono h0 hΦR hb
  · exact (congrArg W.inCollar (BordismB.cylinderChartUp_cylinderInCollar hβ (halfLineMk 0, x)
      (by rw [halfLineCoord_end]; norm_num))).trans (W.inCollar_zero x)
  · exact collarTwist_of_notMem_range
      (fun h => Set.disjoint_right.1 W.disjoint_range ⟨_, W.outCollar_zero y⟩ h) Φ

end OpenClosedBordism
