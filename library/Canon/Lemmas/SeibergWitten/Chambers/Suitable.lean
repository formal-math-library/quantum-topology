/-
Suitable perturbations in the chambers of a three-manifold with first Betti number one.
-/
import Canon.Lemmas.SeibergWitten.Chambers.Wall
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.EndForm
import Canon.Lemmas.SeibergWitten.Generic.Density

/-!
# Suitable perturbations in each chamber

The positive chamber of a class of infinite order contains a multiple of the harmonic two-form,
smooth and so off the wall for every Sobolev index, and arbitrarily small co-closed moves of it
make it suitable without leaving the chamber, as the pairing with the harmonic form moves affinely.

## Main results

* `SeibergWitten.Chambers.exists_suitable_mem_positiveChamber`: suitable perturbations in the
  positive chamber, of every Sobolev index at once.
-/

universe u

open Set MeasureTheory AlgebraicTopology CategoryTheory Manifold Manifold.FrameHodge Module
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten.Chambers

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {u : (x : M) → TangentSpace I x}
  {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}

/-- Off the wall, small moves give suitable perturbations on the same side of it. -/
theorem exists_suitable_wallCoord_mul_pos [ConnectedSpace M] (L : ChamberLine he t)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ k, η ∈ restrictedPerturbations he u k) :
    ∃ η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ, (IsSmoothForm I η → IsSmoothForm I η') ∧
      (∀ k, IsSuitable he u k η') ∧
        0 < wallCoord he u η L.form * wallCoord he u η' L.form := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨s, hs⟩ := exists_suitable_near hE ⟨hu, hu0⟩ hη
  obtain ⟨v, -, hpath, hsuit⟩ := hs 1 one_pos
  set κ : coclosedForms he := ∑ i : s, v i • (i : coclosedForms he)
  refine ⟨_, fun h => h.add (isSmoothForm_frameTwoForm he (contMDiff_pi_space.1 κ.2.1)), hsuit, ?_⟩
  have hLc : Continuous L.form := (contMDiff_and_signature_eq_zero L.harmonic).1.continuous
  set W := wallCoord he u η L.form
  set K := ∫ x, ∑ i, (κ : M → Fin 3 → ℝ) x i * L.form x i ∂frameVolume e
  -- the pairing is affine along the segment and has no zero on it
  have hline : ∀ r ∈ Icc (0 : ℝ) 1, W - r * K ≠ 0 := fun r hr => by
    have hsum : ∑ i : s, (r * v i) • (i : coclosedForms he) = r • κ := by
      simp only [κ, Finset.smul_sum, smul_smul]
    have h := fun k => hsum ▸ hpath r hr k
    have hne := (mem_restrictedPerturbations_iff hu hu0 L (h 2).1).1 (h 2)
    rw [wallCoord_add_frameTwoForm hu hu0 (hη 2).1 (r • κ).2.1.continuous hLc] at hne
    refine fun h0 => hne ?_
    rw [← h0]
    show W - _ = W - r * K
    simp only [K, ← integral_const_mul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
  have heq : wallCoord he u (η + frameTwoForm he (κ : M → Fin 3 → ℝ)) L.form = W - K :=
    wallCoord_add_frameTwoForm hu hu0 (hη 2).1 κ.2.1.continuous hLc
  rw [heq]
  by_contra! hle
  have hW : W ≠ 0 := by simpa using hline 0 (by simp)
  have hWK : W - K ≠ 0 := by simpa using hline 1 (by simp)
  have hlt : W * (W - K) < 0 := lt_of_le_of_ne hle (mul_ne_zero hW hWK)
  have hK : K ≠ 0 := fun h => by rw [h, sub_zero] at hlt; nlinarith
  refine hline (W / K) ?_ (by field_simp; ring)
  rcases lt_or_gt_of_ne hW with hW' | hW'
  · have h1 : K < W := by nlinarith
    exact ⟨(div_nonneg_iff.2 (Or.inr ⟨hW'.le, by linarith⟩)),
      (div_le_one_of_neg (by linarith)).2 h1.le⟩
  · have h1 : W < K := by nlinarith
    exact ⟨div_nonneg hW'.le (by linarith), (div_le_one (by linarith)).2 h1.le⟩

/-- **The positive chamber has suitable perturbations**, smooth and suitable for every Sobolev
index. -/
theorem exists_suitable_mem_positiveChamber [ConnectedSpace M] (hb : bettiNumber 1 M = 1)
    (ht : ¬ IsOfFinAddOrder t) (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0) :
    ∃ η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ, IsSmoothForm I η ∧ ∀ k,
      η ∈ IsChamberInvariant.positiveChamber o he u k t ∧ IsSuitable he u k η := by
  obtain ⟨L⟩ := nonempty_chamberLine he hb ht
  set A := ∫ x, ∑ i, areaComponent e (direction he u) (i + 1) (i + 2) x * L.form x i
    ∂frameVolume e
  set Q := ∫ x, ∑ i, L.form x i * L.form x i ∂frameVolume e
  have hQ : 0 < Q := integral_sum_sq_pos L
  set c : ℝ := (|A| + 1) / Q
  have hh : c • L.form ∈ harmonicForms he := (harmonicForms he).smul_mem c L.harmonic
  have hneg : wallCoord he u (frameTwoForm he (c • L.form)) L.form < 0 := by
    rw [wallCoord_eq_sub hu hu0 (frameTwoForm_mem_closedTwoForms hh 2) L.harmonic]
    simp only [frameTwoForm_apply_succ, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      integral_const_mul]
    show A - c * Q < 0
    rw [div_mul_cancel₀ _ hQ.ne']
    linarith [le_abs_self A]
  obtain ⟨η, hs, hη, hpos⟩ := exists_suitable_wallCoord_mul_pos L hu hu0 fun k =>
    (mem_restrictedPerturbations_iff hu hu0 L (frameTwoForm_mem_closedTwoForms hh k)).2 hneg.ne
  refine ⟨η, hs (isSmoothForm_frameTwoForm he (contMDiff_pi_space.1
    (contMDiff_and_signature_eq_zero hh).1)), fun k =>
      ⟨(mem_positiveChamber_iff hu hu0 L o ho).2 ⟨(hη k).1.1, ?_⟩, hη k⟩⟩
  by_contra! h
  exact (mul_nonpos_of_nonpos_of_nonneg hneg.le h).not_gt hpos

end SeibergWitten.Chambers
