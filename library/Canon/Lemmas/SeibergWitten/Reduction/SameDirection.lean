/-
Reduction of the invariance of the count to fields with the same coordinates in the two frames.
-/
import Canon.EulerStructure.RelativeVectorField
import Canon.Lemmas.Manifold.TangentExtension
import Canon.Lemmas.Manifold.TangentSection
import Canon.Lemmas.SeibergWitten.Reduction.Main

/-!
# Fields with the same coordinates in two frames

If the matrix `P` of a frame `e'` in a frame `e` is positive definite, the segment from the
identity to `P` consists of invertible matrices.  So the field with the coordinates in `e'` which
`u` has in `e` is homologous to `u`: it may replace `u` for the second frame, and then the two
directions are one function.

## Main results

* `SeibergWitten.exists_homologous_direction_eq`: the field.
* `SeibergWitten.exists_count_eq_of_posDef_of_direction`: the reduction.
-/

open scoped Manifold ContDiff Matrix
open Set Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- **A homologous field with the same coordinates**: if the matrix of `e'` in `e` is positive
definite, the field with the coordinates in `e'` of `u` in `e` is homologous to `u`. -/
theorem exists_homologous_direction_eq (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hpos : ∀ x, (frameMatrix he e' x).PosDef)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) :
    ∃ u' : (x : M) → TangentSpace I x,
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧
      (∀ x, u' x ≠ 0) ∧ SmoothEulerStructure.Homologous I u u' ∧
      ∀ x, direction he' u' x = direction he u x := by
  set v : Fin 3 → M → ℝ := fun j x => he.coeff j x (u x)
  have hv : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (v j) := fun j => contMDiff_frame_coeff_apply he hu j
  set B : ℝ → (x : M) → Matrix (Fin 3) (Fin 3) ℝ := fun t x =>
    (1 - t) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + t • frameMatrix he e' x
  have hB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (B t x).PosDef := by
    intro t ht x
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · simp [B, ← h0, Matrix.PosDef.one]
    · exact Matrix.PosDef.posSemidef_add (Matrix.PosSemidef.one.smul (sub_nonneg.2 ht.2))
        ((hpos x).smul h0)
  set F : ℝ → (x : M) → TangentSpace I x := fun t x =>
    ∑ j, v j x • ((1 - t) • e j x + t • e' j x)
  have hF0 : ∀ x, F 0 x = u x := fun x => by
    simp only [F, sub_zero, one_smul, zero_smul, add_zero]
    exact (he.coeff_sum_eq u (mem_univ x)).symm
  have hFne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F t x ≠ 0 := by
    intro t ht x
    have hFB : F t x = ∑ k, (Matrix.vecMul (fun j => v j x) (B t x)) k • e k x := by
      simp only [F, Matrix.vecMul, dotProduct, Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.smul_sum]
      congr 1
      simp only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul, mul_smul,
        Finset.sum_add_distrib, ← Finset.smul_sum, sum_frameMatrix_smul]
      simp [Matrix.one_apply]
    intro h0
    have h1 : Matrix.vecMul (fun j => v j x) (B t x) = 0 := by
      funext k
      exact Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ x))
        (Matrix.vecMul (fun j => v j x) (B t x)) (hFB ▸ h0) k
    have h2 : (fun j => v j x) = 0 :=
      Matrix.vecMul_injective_iff_isUnit.2 (hB t ht x).isUnit (by simpa using h1)
    refine hu0 x ?_
    rw [← hF0 x]
    simp [F, funext_iff.1 h2]
  have hb : ∀ k, Continuous fun p : ℝ × M => (⟨p.2, e k p.2⟩ : TangentBundle I M) := fun k =>
    (contMDiff_totalSpace_of_isLocalFrameOn he k).continuous.comp continuous_snd
  have hb' : ∀ k, Continuous fun p : ℝ × M => (⟨p.2, e' k p.2⟩ : TangentBundle I M) := fun k =>
    (contMDiff_totalSpace_of_isLocalFrameOn he' k).continuous.comp continuous_snd
  have hu' : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, F 1 x⟩ : TangentBundle I M)) :=
    contMDiffOn_univ.1 <| ContMDiffOn.sum_section fun j _ => by
      have h1 := (hv j).contMDiffOn (s := univ) |>.smul_section (he'.contMDiffOn j)
      simpa using h1
  refine ⟨F 1, hu', fun x => hFne 1 ⟨zero_le_one, le_rfl⟩ x,
    fun _ => ⟨F, ContinuousOn.mono ?_ (prod_mono_right (subset_univ _)), fun t ht y _ =>
      ⟨hFne t ht y, fun hy => absurd hy
        (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])⟩,
      fun y _ => ⟨hF0 y, rfl⟩⟩,
    fun x => ?_⟩
  · refine (continuous_tangent_finset_sum _ continuous_snd fun j _ => ?_).continuousOn
    have h1 := continuous_tangent_smul_add_smul (hb j) (hb' j)
      (a := fun p : ℝ × M => 1 - p.1) (b := fun p : ℝ × M => p.1)
      (continuous_const.sub continuous_fst) continuous_fst
    have h2 := continuous_tangent_smul_add_smul h1 h1 (a := fun p : ℝ × M => v j p.2)
      (b := fun _ => (0 : ℝ)) ((hv j).continuous.comp continuous_snd) continuous_const
    simpa using h2
  · have hc : ∀ i, he'.coeff i x (F 1 x) = v i x := by
      intro i
      simp only [F, sub_self, zero_smul, zero_add, one_smul, map_sum, map_smul,
        he'.coeff_self (mem_univ x), smul_eq_mul, mul_ite, mul_one, mul_zero]
      simp
    simp only [direction, hc]
    rfl

variable [T2Space M] [CompactSpace M]

/-- **The reduction of the invariance of the count, with equal directions.**  It is enough to
compare the counts of `(e, u)` and `(e'', u'')` for the frames `e''` with positive definite
symmetric matrix in `e` and the fields `u''` whose direction in `e''` is that of `u` in `e`. -/
theorem exists_count_eq_of_posDef_of_direction (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hdet : ∀ x, 0 < (frameMatrix he e' x).det) {u u' : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0)
    (hu' : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)))
    (hu'0 : ∀ x, u' x ≠ 0) (huu' : SmoothEulerStructure.Homologous I u u') {k : ℕ}
    {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : IsSuitable he u k η) (hη' : IsSuitable he' u' k η')
    (H : ∀ (e'' : Fin 3 → (x : M) → TangentSpace I x) (he'' : IsLocalFrameOn I E ∞ e'' univ)
      (u'' : (x : M) → TangentSpace I x) (η'' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ x, (frameMatrix he e'' x).PosDef) →
      (∀ x, direction he'' u'' x = direction he u x) → IsSuitable he'' u'' k η'' →
      ∀ n n' : ℤ, IsMonopoleCount he u η n → IsMonopoleCount he'' u'' η'' n' → n = n') :
    ∃ n : ℤ, (∀ m : ℤ, IsMonopoleCount he u η m ↔ m = n) ∧
      ∀ m : ℤ, IsMonopoleCount he' u' η' m ↔ m = n := by
  refine exists_count_eq_of_posDef hE he he' hdet hu hu0 hu' hu'0 huu' hη hη'
    fun e'' he'' η'' hpos hs n n' hn hn' => ?_
  obtain ⟨u'', h1, h2, h3, h4⟩ := exists_homologous_direction_eq he he'' hpos hu hu0
  obtain ⟨h5, h6⟩ := isSuitable_and_isMonopoleCount_iff_of_homologous (he := he'') hE hu hu0 h1
    h2 h3 k η''
  exact H e'' he'' u'' η'' hpos h4 (h5.1 hs) n n' hn ((h6 n').1 hn')

end SeibergWitten
