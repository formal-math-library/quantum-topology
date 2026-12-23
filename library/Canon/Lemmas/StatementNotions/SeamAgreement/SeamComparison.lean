/-
Comparison of two embeddings at a seam by a propagator with their image charges.
-/
import Canon.Lemmas.StatementNotions.SeamAgreement.SeamCoefficient

/-!
# Comparison of two embeddings at a seam

A propagator with the image charges of an embedded glued manifold determines the solid angles in the
directions of the seam.

## Main results

* `StatementNotions.HasProductShape.solidAngle_eq_fst`: the comparison of two embeddings by image
  charges in the second point, as on the first piece.
* `StatementNotions.HasProductShape.solidAngle_eq_snd`: by those in the first point, as on the second.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology
open AngularForm BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions

/-- The images of a basis and one more vector span a volume. -/
theorem detForm_cons_ne_zero {m : ℕ}
    {D : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1 + 1))}
    (hD : Injective D) {Y : EuclideanSpace ℝ (Fin (m + 1 + 1))} (hY : ∀ u, D u ≠ Y) :
    detForm (AngularForm.stdBasis (m + 1 + 1)) (Fin.cons (D (EuclideanSpace.single 0 1))
      (Fin.cons (-Y) fun i : Fin m => D (-EuclideanSpace.single i.succ 1))) ≠ 0 := by
  set v : Fin (m + 1 + 1) → EuclideanSpace ℝ (Fin (m + 1 + 1)) :=
    Fin.cons (D (EuclideanSpace.single 0 1))
      (Fin.cons (-Y) fun i : Fin m => D (-EuclideanSpace.single i.succ 1)) with hv
  have hli : LinearIndependent ℝ v := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hg
    set z : EuclideanSpace ℝ (Fin (m + 1)) := g 0 • EuclideanSpace.single 0 1 +
      ∑ i : Fin m, g i.succ.succ • -EuclideanSpace.single i.succ 1 with hz
    have h0 : D z = g 1 • Y := by
      rw [hz, map_add, map_smul, map_sum]
      simp only [map_smul]
      have h1 : g 0 • D (EuclideanSpace.single 0 1) + (g 1 • -Y +
          ∑ i : Fin m, g i.succ.succ • D (-EuclideanSpace.single i.succ 1)) = 0 := hg
      rw [smul_neg, add_left_comm, neg_add_eq_zero] at h1
      exact h1.symm
    have h1 : g 1 = 0 := by
      by_contra h
      refine hY ((g 1)⁻¹ • z) ?_
      rw [map_smul, h0, inv_smul_smul₀ h]
    rw [h1, zero_smul] at h0
    have h2 : z = 0 := hD (h0.trans (map_zero D).symm)
    have h3 : ∀ i, z i = 0 := fun i => by rw [h2]; rfl
    refine Fin.cases ?_ (Fin.cases h1 fun i => ?_)
    · have h := h3 0
      simpa [hz] using h
    · have h := h3 i.succ
      simpa [hz, Pi.single_apply] using h
  exact ((Module.Basis.is_basis_iff_det (AngularForm.stdBasis (m + 1 + 1))).1 ⟨hli,
    hli.span_eq_top_of_card_eq_finrank (by simp)⟩).ne_zero

variable {m N N' : ℕ} {P₁ P₂ P : PolarisedManifold (m + 1)} {G : BoundaryGluing P₁ P₂ P}
  {e : P.M → EuclideanSpace ℝ (Fin N)} {e' : P.M → EuclideanSpace ℝ (Fin N')} {r r' : P.M → P.M}

/-- A vector off the seam for which the leading forms determine the solid angle. -/
theorem exists_solidAngle_eq (G : BoundaryGluing P₁ P₂ P) (s : G.S) :
    ∃ (Z : EuclideanSpace ℝ (Fin (m + 1 + 1))) (u : Fin m → EuclideanSpace ℝ (Fin (m + 1))),
      ∀ {N N' : ℕ} {e : P.M → EuclideanSpace ℝ (Fin N)} {e' : P.M → EuclideanSpace ℝ (Fin N')},
        angleForm e (G.seam s) (seamTangent G s (EuclideanSpace.single 0 1))
            (Fin.cons Z fun i => seamTangent G s (u i)) =
          angleForm e' (G.seam s) (seamTangent G s (EuclideanSpace.single 0 1))
            (Fin.cons Z fun i => seamTangent G s (u i)) →
        solidAngle (differentialAt e (G.seam s)) (seamTangent G s (EuclideanSpace.single 0 1)) =
          solidAngle (differentialAt e' (G.seam s))
            (seamTangent G s (EuclideanSpace.single 0 1)) := by
  have hD : Injective (seamTangent G s) := G.isCutAlong.2.1.2.2.1 s
  obtain ⟨Y, hY⟩ : ∃ Y, ∀ u, seamTangent G s u ≠ Y := by
    by_contra! h
    have h1 := (seamTangent G s).toLinearMap.finrank_range_of_inj hD
    rw [LinearMap.range_eq_top.2 h, finrank_top, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin] at h1
    omega
  have hs : chartSign P (G.seam s) ≠ 0 := fun h0 => by
    have h1 := _root_.BVBFV.chartSign_mul_self P (G.seam s)
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact ⟨-Y, fun i => -EuclideanSpace.single i.succ 1, fun h =>
    mul_right_cancel₀ (detForm_cons_ne_zero hD hY) (mul_left_cancel₀ hs h)⟩

variable {Q : PolarisedManifold (m + 1)} {f : Q.M → P.M} {j : G.S → Q.M} {s : G.S}

/-- Vectors of a piece with given images in the glued manifold. -/
theorem exists_piece_vectors (hf : ContMDiff (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) ∞ f)
    (hj : ContMDiff (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) ∞ j)
    (hjb : ∀ s, (𝓡∂ (m + 1 + 1)).IsBoundaryPoint (j s)) (hfj : ∀ s, f (j s) = G.seam s)
    {D : EuclideanSpace ℝ (Fin (m + 1 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1 + 1))}
    (hD : mfderiv (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) f (j s) = D) (hDs : Surjective D)
    (w : EuclideanSpace ℝ (Fin (m + 1))) (V : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1 + 1))) :
    ∃ (x : EuclideanSpace ℝ (Fin (m + 1 + 1)))
      (ξ : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1 + 1))),
      x 0 = 0 ∧ D x = seamTangent G s w ∧ ∀ i, D (ξ i) = V i := by
  choose ξ hξ using fun i => hDs (V i)
  exact ⟨mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) j s w, ξ,
    Manifold.mfderiv_apply_zero_eq_zero (hj.mdifferentiableAt (by simp))
      BoundarylessManifold.isInteriorPoint (hjb s) w, mfderiv_piece hf hj hfj hD w, hξ⟩

/-- The reflected map of a piece. -/
theorem HasProductShape.reflected (h : HasProductShape G e r)
    (hf : ContMDiff (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) ∞ f) {b : Q.M} (hfb : f b = G.seam s)
    {D R : EuclideanSpace ℝ (Fin (m + 1 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1 + 1))}
    (hD : mfderiv (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) f b = D)
    (hR : mfderiv (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) r (G.seam s) = R) :
    ContMDiffAt (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) 1 (r ∘ f) b ∧ (r ∘ f) b = G.seam s ∧
      mfderiv (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) (r ∘ f) b = R ∘L D := by
  obtain ⟨hrs, hr, -⟩ := h.reflection s
  have hr1 : ContMDiffAt (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) ∞ r (f b) := hfb ▸ hr
  refine ⟨(hr1.comp b (hf b)).of_le (by simp), (congrArg r hfb).trans hrs, ?_⟩
  have h1 : ∀ x, x = G.seam s → (mfderiv (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) r x :
      EuclideanSpace ℝ (Fin (m + 1 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1 + 1))) = R := by
    rintro _ rfl
    exact hR
  subst hD
  refine ContinuousLinearMap.ext fun v => ?_
  exact (DFunLike.congr_fun (mfderiv_comp b (hr1.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))) v).trans (DFunLike.congr_fun (h1 (f b) hfb) _)

/-- **Two embeddings with the same image charges in the second point.** -/
theorem HasProductShape.solidAngle_eq_fst (h : HasProductShape G e r)
    (h' : HasProductShape G e' r') (hf : ContMDiff (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) ∞ f)
    (hj : ContMDiff (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) ∞ j)
    (hjb : ∀ s, (𝓡∂ (m + 1 + 1)).IsBoundaryPoint (j s)) (hfj : ∀ s, f (j s) = G.seam s)
    (hfs : Surjective (mfderiv (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) f (j s))) {η : Q.PairForm (m + 1)}
    (hη : HaveSameSingularityAt (j s) η (pairPullback f f (symmetricAngularForm e) -
      pairPullback f (r ∘ f) (symmetricAngularForm e)))
    (hη' : HaveSameSingularityAt (j s) η (pairPullback f f (symmetricAngularForm e') -
      pairPullback f (r' ∘ f) (symmetricAngularForm e'))) :
    solidAngle (differentialAt e (G.seam s)) (seamTangent G s (EuclideanSpace.single 0 1)) =
      solidAngle (differentialAt e' (G.seam s))
        (seamTangent G s (EuclideanSpace.single 0 1)) := by
  set D : EuclideanSpace ℝ (Fin (m + 1 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1 + 1)) :=
    mfderiv (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) f (j s) with hD
  obtain ⟨Z, u, hZ⟩ := exists_solidAngle_eq G s
  obtain ⟨x, ξ, hx, hxw, hξ⟩ := exists_piece_vectors hf hj hjb hfj hD.symm hfs
    (EuclideanSpace.single 0 1) (Fin.cons (-Z) fun i => seamTangent G s (-u i))
  have hw : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (m + 1))) ≠ 0 := by simp
  have key : ∀ {N : ℕ} {e : P.M → EuclideanSpace ℝ (Fin N)} {r : P.M → P.M},
      HasProductShape G e r → HaveSameSingularityAt (j s) η (pairPullback f f
        (symmetricAngularForm e) - pairPullback f (r ∘ f) (symmetricAngularForm e)) →
      Tendsto (fun ρ : ℝ => ρ ^ (m + 1) * Manifold.formInChartB
        ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (j s, j s) η
          (extChartAt (𝓡∂ (m + 1 + 1)) (j s) (j s) + ρ • x,
            extChartAt (𝓡∂ (m + 1 + 1)) (j s) (j s) +
              ρ • (0 : EuclideanSpace ℝ (Fin (m + 1 + 1)))) fun i => (0, ξ i))
        (𝓝[>] 0) (𝓝 (2 * angleForm e (G.seam s) (seamTangent G s (EuclideanSpace.single 0 1))
          (Fin.cons Z fun i => seamTangent G s (u i)))) := fun {N e r} h hη => by
    obtain ⟨-, -, R, hR, hRt, -⟩ := h.reflection s
    obtain ⟨h1, h2, h3⟩ := h.reflected hf (hfj s) hD.symm hR
    have hf1 := (hf (j s)).of_le (m := 1) (by simp)
    refine h.tendsto_image hf1 hf1 h1 (hfj s) (hfj s) h2 hD.symm hD.symm h3 hη hx.ge le_rfl hw
      (by rw [map_zero, sub_zero, hxw]) (by rw [map_zero, sub_zero, hxw]) hR ?_ ?_
    · funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [hξ]
      · simp [hξ]
    · funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [hξ]
      · simp [hξ, hRt]
  exact hZ (mul_left_cancel₀ two_ne_zero (tendsto_nhds_unique (key h hη) (key h' hη')))

/-- **Two embeddings with the same image charges in the first point.** -/
theorem HasProductShape.solidAngle_eq_snd (h : HasProductShape G e r)
    (h' : HasProductShape G e' r') (hf : ContMDiff (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) ∞ f)
    (hj : ContMDiff (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) ∞ j)
    (hjb : ∀ s, (𝓡∂ (m + 1 + 1)).IsBoundaryPoint (j s)) (hfj : ∀ s, f (j s) = G.seam s)
    (hfs : Surjective (mfderiv (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) f (j s))) {η : Q.PairForm (m + 1)}
    (hη : HaveSameSingularityAt (j s) η (pairPullback f f (symmetricAngularForm e) -
      pairPullback (r ∘ f) f (symmetricAngularForm e)))
    (hη' : HaveSameSingularityAt (j s) η (pairPullback f f (symmetricAngularForm e') -
      pairPullback (r' ∘ f) f (symmetricAngularForm e'))) :
    solidAngle (differentialAt e (G.seam s)) (seamTangent G s (EuclideanSpace.single 0 1)) =
      solidAngle (differentialAt e' (G.seam s))
        (seamTangent G s (EuclideanSpace.single 0 1)) := by
  set D : EuclideanSpace ℝ (Fin (m + 1 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1 + 1)) :=
    mfderiv (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) f (j s) with hD
  obtain ⟨Z, u, hZ⟩ := exists_solidAngle_eq G s
  obtain ⟨x, ξ, hx, hxw, hξ⟩ := exists_piece_vectors hf hj hjb hfj hD.symm hfs
    (EuclideanSpace.single 0 1) (Fin.cons Z fun i => seamTangent G s (u i))
  have hw : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (m + 1))) ≠ 0 := by simp
  have key : ∀ {N : ℕ} {e : P.M → EuclideanSpace ℝ (Fin N)} {r : P.M → P.M},
      HasProductShape G e r → HaveSameSingularityAt (j s) η (pairPullback f f
        (symmetricAngularForm e) - pairPullback (r ∘ f) f (symmetricAngularForm e)) →
      Tendsto (fun ρ : ℝ => ρ ^ (m + 1) * Manifold.formInChartB
        ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (j s, j s) η
          (extChartAt (𝓡∂ (m + 1 + 1)) (j s) (j s) + ρ • x,
            extChartAt (𝓡∂ (m + 1 + 1)) (j s) (j s) +
              ρ • (0 : EuclideanSpace ℝ (Fin (m + 1 + 1)))) fun i => (ξ i, 0))
        (𝓝[>] 0) (𝓝 (2 * angleForm e (G.seam s) (seamTangent G s (EuclideanSpace.single 0 1))
          (Fin.cons Z fun i => seamTangent G s (u i)))) := fun {N e r} h hη => by
    obtain ⟨-, -, R, hR, hRt, -⟩ := h.reflection s
    obtain ⟨h1, h2, h3⟩ := h.reflected hf (hfj s) hD.symm hR
    have hf1 := (hf (j s)).of_le (m := 1) (by simp)
    refine h.tendsto_image hf1 h1 hf1 (hfj s) h2 (hfj s) hD.symm h3 hD.symm hη hx.ge le_rfl hw
      (by rw [map_zero, sub_zero, hxw])
      (by rw [map_zero, sub_zero, ContinuousLinearMap.comp_apply, hxw, hRt]) hR ?_ ?_
    · funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [hξ]
      · simp [hξ]
    · funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [hξ]
      · simp [hξ, hRt]
  exact hZ (mul_left_cancel₀ two_ne_zero (tendsto_nhds_unique (key h hη) (key h' hη')))

end StatementNotions
