/-
The complexes of an exact field for homotopic directions of the spinors.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldPath
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedEnergy
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedLevels

/-!
# Complexes of an exact field for homotopic directions

The spin-c structure of the monopole equations of an exact field is given by a field of directions.
If the directions are turned by a map to the unit quaternions which is homotopic to a constant map,
the spin-c structure and the complexes stay the same, and the levels change little.

## Main results

* `SeibergWitten.HeegaardPlug.IsFieldPath.eventually_exists_withLevel`: the complexes.
* `SeibergWitten.HeegaardPlug.IsFieldPath.isOver_of_isUnitHomotopic`: the spin-c structure.
-/

open Filter Manifold FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {F : ExactField o} {P P' : DataPath Y} {h : Y → ℍ[ℝ]} {b b' : ℝ}

omit [ConnectedSpace Y] in
/-- Data of the same exact field have the same opposite frames. -/
private theorem IsFieldPath.frame_opposite_eq (hP : IsFieldPath P F) (hP' : IsFieldPath P' F) :
    P'.opposite.frame = P.opposite.frame :=
  funext fun t => congrArg (fun e i y => -e i y) ((hP'.frame_eq t).trans (hP.frame_eq t).symm)

/-- **The complexes for a turned field** are the same, and their levels change little. -/
theorem IsFieldPath.eventually_exists_withLevel (hF : F.HasMildZeros) (hP : IsFieldPath P F)
    (hP' : IsFieldPath P' F) (hh : IsUnitHomotopic h)
    (hd : ∀ y, imQ (P'.direction y) = star (h y) * imQ (P.direction y) * h y)
    (hb : F.IsZeroEnergy P.direction b) (hb' : F.IsZeroEnergy P'.direction b') (N : ℕ) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ r in atTop, ∀ δ > 0, ∃ δ' > 0, ∀ K ∈ reebComplexes P' N b' r δ',
      ∃ t, |t| ≤ η ∧ K.withLevel (· + t) ∈ reebComplexes P N b r δ := by
  have h1 := ExactField.IsZeroEnergy.tendsto_sub_turnShift hF hP hP' hh hd hb hb'
  filter_upwards [Metric.tendsto_nhds.1 h1 (η / 2) (half_pos hη)] with r hr δ hδ
  obtain ⟨C, hC, h2⟩ := exists_withLevel_mem_complexes (P := P.opposite) (P' := P'.opposite)
    (hP.frame_opposite_eq hP')
    (funext₂ fun t y => (hP'.form_eq t y).trans (hP.form_eq t y).symm) hh hd (Real.pi * r)⁻¹ b r
    ⌊r⌋ N
  set u := b - (Real.pi * r)⁻¹ * turnShift P.opposite P'.opposite h r
  have hC1 : 0 < 1 + C := by positivity
  refine ⟨min δ (η / 2 / (1 + C)), by positivity, fun K hK => ?_⟩
  have h3 := SliceDatum.withLevel_add_mem_complexes hK (u - b')
  rw [add_sub_cancel] at h3
  obtain ⟨s, hs, h4⟩ := h2 _ (by positivity) _ h3
  refine ⟨u - b' + s, ?_, ?_⟩
  · have h5 : C * min δ (η / 2 / (1 + C)) ≤ η / 2 := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ hC1]
      linarith
    exact (abs_add_le _ _).trans ((add_le_add hr.le (hs.trans h5)).trans_eq (add_halves η))
  · have h5 : K.withLevel (· + (u - b' + s)) = (K.withLevel (· + (u - b'))).withLevel (· + s) :=
      congrArg K.withLevel (funext fun x => (add_assoc x _ s).symm)
    rw [h5]
    exact P.opposite.monotone_complexes _ _ _ _ _ _ (min_le_left _ _) h4

/-- **The spin-c structure** of a turned field is the same. -/
theorem IsFieldPath.isOver_of_isUnitHomotopic {F : ExactField (-o)} (hP : IsFieldPath P F)
    (hP' : IsFieldPath P' F) (hh : IsUnitHomotopic h)
    (hd : ∀ y, imQ (P'.direction y) = star (h y) * imQ (P.direction y) * h y)
    (hs : (P.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞)) :
    (P'.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) := by
  have he := P.opposite.isLocalFrameOn 0
  have h1 {E : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (hE : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ E Set.univ)
      (h : E = P.opposite.frame 0) (u : (y : Y) → TangentSpace (𝓡 3) y) :
      direction he u = direction hE u := by
    subst h
    rfl
  have h2 (y : Y) : imQ (direction he (P'.opposite.datum 0).field y) =
      star (h y) * imQ (direction he (P.opposite.datum 0).field y) * h y := by
    have h3 := (congrFun (h1 (P'.opposite.isLocalFrameOn 0) (congrFun (hP.frame_opposite_eq hP') 0)
      (P'.opposite.datum 0).field) y).trans (P'.opposite.direction_datum 0 y)
    exact (congrArg imQ h3).trans ((imQ_inv_sqrt_smul (hh.norm_eq y) (hd y)).trans
      (congrArg (fun w => star (h y) * imQ w * h y) (P.opposite.direction_datum 0 y)).symm)
  have h3 := homologous_of_conjugation he (P.opposite.datum 0).contMDiff_field
    (P.opposite.datum 0).field_ne_zero (P'.opposite.datum 0).contMDiff_field
    (P'.opposite.datum 0).field_ne_zero hh.contMDiff.continuous (fun y => by
      rw [Quaternion.normSq_eq_norm_mul_self, hh.norm_eq, one_mul]) h2
  exact hP'.isOver_of_homologous h3.symm hs

end SeibergWitten.HeegaardPlug
