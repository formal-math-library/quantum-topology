/-
The positive chamber by the pairing with a map to the circle.
-/
import Canon.Lemmas.SeibergWitten.Chambers.Wall
import Canon.Lemmas.SeibergWitten.HalfChernIndependence

/-!
# The positive chamber by the pairing with a map to the circle

Let `F` be a map to the circle whose class is positive on `t`.  A closed two-form lies in the
positive chamber of `t` exactly when its pairing with the angular form of `F` exceeds `4π` times
that of the half Chern form.  The pairings need only the orientation, not the metric.

## Main results

* `SeibergWitten.Chambers.mem_positiveChamber_iff_integral`: the criterion.
* `SeibergWitten.Chambers.mem_restrictedPerturbations_of_integral_ne`: off the wall, for every
  first Betti number.
-/

universe u

open Set MeasureTheory AlgebraicTopology CategoryTheory Manifold Manifold.FrameHodge Module
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten

open IsHalfChernClass (halfChernForm)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x} {k : ℕ}
  {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

omit [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The half Chern form depends only on the direction. -/
theorem halfChernForm_eq_of_direction_eq {e' : Fin 3 → (x : M) → TangentSpace I x}
    {he' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
    {u' : (x : M) → TangentSpace I x} (h : direction he' u' = direction he u) :
    halfChernForm he' u' = halfChernForm he u := by
  unfold IsHalfChernClass.halfChernForm detChernForm
  rw [h]

omit [T2Space M] [BoundarylessManifold I M] in
/-- The components of an angular form times those of a square integrable form are integrable. -/
theorem integrable_sum_angularForm_mul (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {F : M → ℂ} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) {κ : M → Fin 3 → ℝ}
    (hκ : MemLp κ 2 (frameVolume e)) :
    Integrable (fun x => ∑ i, angularForm I F x (fun _ => e i x) * κ x i) (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  exact integrable_finsetSum _ fun i _ => ((contMDiff_angularForm_frame he hF i).continuous
    |>.memLp_of_hasCompactSupport (p := 2) (HasCompactSupport.of_compactSpace _)).integrable_mul
      (memLp_pi_iff.1 hκ i)

/-- The pairing of an angular form and a closed two-form in a frame. -/
theorem integral_wedgeOne_angularForm_eq (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {F : M → ℂ} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hη : η ∈ closedTwoForms he k) :
    integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F) η) =
      ∫ x, ∑ i, angularForm I F x (fun _ => e i x) * η x ![e (i + 1) x, e (i + 2) x]
        ∂frameVolume e :=
  integral_wedgeOne_eq_integral_frameVolume I o he ho _ _
    (integrable_sum_angularForm_mul he hF (memLp_pi_iff.2 fun _ => (hη.1 _ _).memLp))

namespace Chambers

variable {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
  (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}

omit [T2Space M] in
/-- Only the harmonic part of a closed one-form pairs with a closed two-form. -/
theorem integral_mul_of_harmonic_add_frameDeriv {h b : M → Fin 3 → ℝ} (hh : h ∈ harmonicForms he)
    {c : ℝ} {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (hgh : ∀ x i, b x i = c * h x i + frameDeriv e i g x)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hη : η ∈ closedTwoForms he k) :
    ∫ x, ∑ i, b x i * η x ![e (i + 1) x, e (i + 2) x] ∂frameVolume e =
      c * ∫ x, ∑ i, η x ![e (i + 1) x, e (i + 2) x] * h x i ∂frameVolume e := by
  obtain ⟨i2, h2⟩ := hη.2 g hg (HasCompactSupport.of_compactSpace _)
  have i1 := (integrable_sum_mul_harmonic (memLp_apply_frame hη) hh).const_mul c
  have hfun : (fun x => ∑ i, b x i * η x ![e (i + 1) x, e (i + 2) x]) = fun x =>
      c * ∑ i, η x ![e (i + 1) x, e (i + 2) x] * h x i +
        ∑ i, frameDeriv e i g x * η x ![e (i + 1) x, e (i + 2) x] := by
    funext x
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hgh x i]
    ring
  rw [hfun, integral_add i1 i2, h2, add_zero, integral_const_mul]

/-- The difference of the pairings with the half Chern form and with a perturbation is the wall
coordinate along the harmonic part. -/
theorem integral_wedgeOne_sub_eq_wallCoord (o : Manifold.Orientation I M)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    {F : M → ℂ} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) {h : M → Fin 3 → ℝ} (hh : h ∈ harmonicForms he)
    {c : ℝ} {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (hgh : ∀ x i, angularForm I F x (fun _ => e i x) = c * h x i + frameDeriv e i g x)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hη : η ∈ closedTwoForms he k) :
    4 * Real.pi * integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F)
          (halfChernForm he u)) -
        integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F) η) =
      c * wallCoord he u η h := by
  set A := frameTwoForm he (fun x i => areaComponent e (direction he u) (i + 1) (i + 2) x)
  have hA : A ∈ closedTwoForms he k := frameTwoForm_areaComponent_mem_closedTwoForms he hu hu0 k
  have hAF := integral_mul_of_harmonic_add_frameDeriv hh hg hgh hA
  simp only [A, frameTwoForm_apply_succ] at hAF
  rw [integral_wedgeOne_angularForm_halfChernForm o he ho hF he u hu hu0, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul, hAF, integral_wedgeOne_angularForm_eq o he ho hF hη,
    integral_mul_of_harmonic_add_frameDeriv hh hg hgh hη, wallCoord_eq_sub hu hu0 hη hh, mul_sub]

/-- **Off the wall by the pairing with a map to the circle**, for every first Betti number. -/
theorem mem_restrictedPerturbations_of_integral_ne (o : Manifold.Orientation I M)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    {F : M → ℂ} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) (h1 : ∀ x, ‖F x‖ = 1)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hη : η ∈ closedTwoForms he k)
    (hne : 4 * Real.pi * integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F)
          (halfChernForm he u)) ≠
        integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F) η)) :
    η ∈ restrictedPerturbations he u k := by
  refine ⟨hη, fun hex => hne (sub_eq_zero.1 ?_)⟩
  obtain ⟨h, g, hh, hg, hgh⟩ := exists_harmonic_angularForm he hF h1
  rw [integral_wedgeOne_sub_eq_wallCoord o ho hu hu0 hF (c := 1) hh hg
    (fun x i => by rw [one_mul, hgh x i]) hη,
    (exists_reducible_iff_wallCoord he hu hu0 hη).1 hex h hh, mul_zero]

/-- **The positive chamber by the pairing with a map to the circle.** -/
theorem mem_positiveChamber_iff_integral [ConnectedSpace M]
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hb : bettiNumber 1 M = 1) (ht : ¬ IsOfFinAddOrder t) (o : Manifold.Orientation I M)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    {F : M → ℂ}
    {β : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ}
    (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) (hβ : IsWindingHom F β) (hβt : 0 < β t)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} :
    η ∈ IsChamberInvariant.positiveChamber o he u k t ↔ η ∈ closedTwoForms he k ∧
      4 * Real.pi * integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F)
          (halfChernForm he u)) <
        integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F) η) := by
  obtain ⟨L⟩ := nonempty_chamberLine he hb ht
  rw [mem_positiveChamber_iff hu hu0 L o ho]
  refine and_congr_right fun hη => ?_
  obtain ⟨g, hg, hge⟩ := L.angular F β hF hβ
  have h := integral_wedgeOne_sub_eq_wallCoord o ho hu hu0 hF L.harmonic hg hge hη
  conv_rhs => rw [← sub_neg, h]
  exact ⟨fun hw => mul_neg_of_pos_of_neg
    (div_pos (by exact_mod_cast hβt) (by exact_mod_cast L.cls_pos)) hw,
    fun hw => neg_of_mul_neg_right hw
      (div_pos (by exact_mod_cast hβt) (by exact_mod_cast L.cls_pos)).le⟩

end Chambers

end SeibergWitten
