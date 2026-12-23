/-
The linearised equations at the monopoles of a resting leg are almost complex linear.
-/
import Canon.Lemmas.MonopoleFloer.Levels.AlmostLinear
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscExchange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingLeg

/-!
# Almost complex linear equations on a resting leg

The monopoles on a resting leg are nearly parallel to the moving field, away from the line of their
generator. If the one-forms are turned to the direction of the field of the plug, the linearised
equations at these monopoles are almost complex linear there.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.StripLabel.IsRestingLeg.exists_isAlmostLinear`
-/

open HeegaardFloer Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexSurface Set
open scoped ContDiff Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

section Room

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d}

/-- The zeros are cut off only in the room around the exchange. -/
theorem AlignedField.zeroCutoff_eq_one_of_notMem (hB : s.right + s.room ≤ B) {y : M}
    (hy : y ∉ N.exchangeRoom s) : N.zeroCutoff y = 1 := by
  refine N.zeroCutoff_eq_one fun j h => hy ?_
  obtain ⟨p, hp, rfl⟩ := h
  have h1 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 < (1 / 10) ^ 2 := by
    rw [← Fin.sum_univ_three (fun i => p i ^ 2), ← EuclideanSpace.real_norm_sq_eq]
    exact pow_lt_pow_left₀ (mem_ball_zero_iff.1 hp) (norm_nonneg p) two_ne_zero
  have h2 := abs_lt_of_sq_lt_sq' (a := p 0) (b := 1 / 10) (by nlinarith) (by norm_num)
  exact mem_interior_iff_mem_nhds.2 (N.eventually_roomCutoff_eq_one s hB j
    ⟨by linarith, by linarith [s.right_pos, s.room_pos, s.nine_le_room]⟩ (by nlinarith))

end Room

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {n₀ : ℕ} {s : FineScale w d}
  {m : Y → Fin 3 → ℝ} {l : N.StripLabel Ω s n₀ m} {ε₁ : ℝ} {K : ℝ → ExactField (-o)} {B₀ B₁ : Set Y}

namespace AlignedField.StripLabel.IsRestingLeg

variable (hK : l.IsRestingLeg ε₁ K B₀ B₁) (hB : s.right + s.room ≤ B) (hH : H.core < B)
include hK hB hH

omit hH in
/-- Away from the line and from the exchange the directions are not cut off. -/
theorem zeroCutoff_eq_one {y : Y} (hy : y ∉ B₀) : N.zeroCutoff y = 1 :=
  zeroCutoff_eq_one_of_notMem hB fun h =>
    hy (interior_subset (hK.closure_exchangeRoom_subset (subset_closure h)))

/-- The field has no zeros there. -/
theorem field_ne_zero {y : Y} (hy : y ∉ B₀) : N.field y ≠ 0 := fun h =>
  one_ne_zero ((hK.zeroCutoff_eq_one hB hy).symm.trans (image_eq_zero_of_notMem_tsupport
    (notMem_tsupport_zeroCutoff (H.core_pos.trans hH) hH h)))

/-- **Almost complex linear equations** at the monopoles of a resting leg. -/
theorem exists_isAlmostLinear (hm1 : ∀ y, m y ⬝ᵥ m y = 1) {P₀ : DataPath Y ℝ}
    (hP₀ : ∀ t, P₀.frame t = fun k y => -(K t).frame k y) {τ : ℝ} (hτ : τ ^ 2 = 1) (C : ℝ) :
    ∃ C₁ : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ {J T T' : C(Y, SpinorPair →L[ℝ] SpinorPair)}
      {a φ : Y → ℍ[ℝ]},
      (∀ y ∉ B₀, ∀ p, J y p =
        τ • VortexSurface.turnPair (N.exchangeUnit (N.inFrame (K t)).field y) (m y) p) →
      (∀ y p, T y p = fieldTerm 1 (m y) (a y) (φ y) p) →
      (∀ y ∉ B₀, ‖betaPart ((√((K t).field y ⬝ᵥ (K t).field y))⁻¹ • (K t).field y) (m y) (φ y)‖ ≤
        C) →
      (∀ y, T' y = (P₀.datum t).turnedPart (N.exchangeUnit (K t).field)
        (N.exchangeUnit (N.inFrame (K t)).field) T 1 y) → DataPath.IsAlmostLinear J B₀ C₁ T' := by
  have hB1 : 1 / 10 < B := by linarith [s.right_pos, s.room_pos, s.nine_le_room]
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hσI (z : ℝ) : Real.smoothTransition z ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg z, Real.smoothTransition.le_one z⟩
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × Y => (Real.smoothTransition p.1, p.2) :=
    (hσ.comp_contMDiff contMDiff_fst).prodMk contMDiff_snd
  have h2 := contMDiff_exchangeUnit_prod (N := N) hB1 hH
    (v := fun z => (K (Real.smoothTransition z)).field) (hK.contMDiff_field.comp h1)
    fun z x h => hK.eq_zero (hσI z) h
  have h3 := (contMDiff_exchangeUnit_frames (N := N) hB1 hH (Q := P₀)
    (G := fun z => N.inFrame (K z)) (fun _ => rfl) hP₀).comp h1
  obtain ⟨c, hc, h4⟩ := hK.exists_le
  obtain ⟨C₁, h5⟩ := (P₀.comp hσ).exists_forall_isAlmostLinear h2 h3 (S := Icc 0 1)
    (fun z _ y => hc.trans_le (h4 _ (hσI z) y)) isCompact_Icc
  refine ⟨2 * (C + C₁), fun t ht J T T' a φ hJ hT hφ hT' => ?_⟩
  obtain ⟨z, hz, rfl⟩ : t ∈ Real.smoothTransition '' Icc 0 1 :=
    intermediate_value_Icc zero_le_one hσ.continuous.continuousOn (by
      rwa [Real.smoothTransition.zero_of_nonpos le_rfl, Real.smoothTransition.one_of_one_le le_rfl])
  have h6 {y : Y} (hy : y ∉ B₀) := hK.zeroCutoff_eq_one hB hy
  have h7 {y : Y} (hy : y ∉ B₀) := hK.field_ne_zero hB hH hy
  refine h5 z hz (fun y hy => ⟨hm1 y, dotProduct_exchangeUnit (h6 hy) fun h =>
    h7 hy (hK.eq_zero ht h), dotProduct_exchangeUnit (h6 hy) fun h =>
      h7 hy (ExactField.eq_zero_of_inFrame h)⟩) hJ hτ hT (fun y hy => ?_) hT'
  have h8 := hφ y hy
  rwa [← one_div, ← h6 hy] at h8

end AlignedField.StripLabel.IsRestingLeg

end SeibergWitten.HeegaardPlug
