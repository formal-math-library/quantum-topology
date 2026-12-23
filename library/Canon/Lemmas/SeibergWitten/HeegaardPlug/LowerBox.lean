/-
Flow boxes below and above a Heegaard surface.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PositiveLines

/-!
# Flow boxes below and above the surface

The lines above a Heegaard surface are those below it if the time and the orientation are reversed.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsLowerBox`: flow boxes below the surface.

## Main results

* `SeibergWitten.HeegaardPlug.Skeleton.reverse_source`: the domain of the reversed lines.
* `SeibergWitten.HeegaardPlug.IsPositiveLine.reverse`: the reversed lines are positive for the other
  orientation.
-/

open Complex Manifold Metric Module Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}

/-- The chart `P` is a flow box below the surface. Its lines at the distance more than `1 / 2` from
the axis are those of the points `‖c‖ < 2`, read with `1 / c`. The others end at the time one. -/
structure IsLowerBox (time : M → ℝ) (line : OpenPartialHomeomorph (S × ℝ) M)
    (c : OpenPartialHomeomorph S ℂ) (P : OpenPartialHomeomorph (ℂ × ℝ) M) : Prop where
  isSmoothChart : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) P
  source_eq : P.source = {q | q.2 ∈ Ioo (-1) 2 ∧ (1 ≤ q.2 → 1 / 2 < ‖q.1‖)}
  time_apply (q : ℂ × ℝ) (hq : q ∈ P.source) : time (P q) = q.2
  apply_inv (w : ℂ) (hw : w ≠ 0) (hw' : ‖w‖ < 2) (t : ℝ) (ht : t ∈ Ioo 0 2) :
    P (w⁻¹, t) = line (c.symm w, t)

/-- The reversal of the time is smooth. -/
theorem isSmoothChart_reverseTime : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
    (reverseTime : OpenPartialHomeomorph (S × ℝ) (S × ℝ)) := by
  have h : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞
      fun q : S × ℝ => (q.1, 3 - q.2) :=
    contMDiff_fst.prodMk ((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_snd)
  refine ⟨h.contMDiffOn, h.contMDiffOn.congr fun q _ => ?_⟩
  exact Prod.ext rfl (by simp [reverseTime]; ring)

/-- The differential of the reversal of the time. -/
theorem mfderiv_reverseTime (q : S × ℝ) (v : ℂ × ℝ) :
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) reverseTime q v = (v.1, -v.2) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 3 - t) q.2 (-ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id q.2).const_sub 3).hasMFDerivAt
  have h2 := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ)) q).prodMk
    (h1.comp q (hasMFDerivAt_snd (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ)) q))
  exact congrArg (fun A : ℂ × ℝ →L[ℝ] ℂ × ℝ => A v) h2.mfderiv

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S}

/-- The domain of the reversed lines. -/
theorem Skeleton.reverse_source (L : Skeleton o ι a b) :
    (reverseTime.trans L.line).source = pageDomain b a ∅ (-1) 4 := by
  ext q
  have h : q ∈ (reverseTime.trans L.line).source ↔ (q.1, 3 - q.2) ∈ L.line.source :=
    and_iff_right (mem_univ q)
  rw [h, L.line_source]
  simp only [pageDomain, mem_ofPred_eq, mem_Ioo]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, ⟨by linarith, by linarith⟩, fun h => h4 (by linarith), fun h => h3 (by linarith)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, ⟨by linarith, by linarith⟩, fun h => h4 (by linarith), fun h => h3 (by linarith)⟩

/-- The time of the reversed lines. -/
theorem Skeleton.time_reverse (L : Skeleton o ι a b) {q : S × ℝ}
    (hq : q ∈ (reverseTime.trans L.line).source) :
    3 - L.time (reverseTime.trans L.line q) = q.2 := by
  have h : L.time (L.line (reverseTime q)) = 3 - q.2 := L.time_line _ hq.2
  exact (congrArg (3 - ·) h).trans (sub_sub_cancel 3 q.2)

/-- The reversed lines are positive for the other orientation. -/
theorem IsPositiveLine.reverse {line : OpenPartialHomeomorph (S × ℝ) M} (ho : IsPositiveLine o line)
    (hl : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) line) :
    IsPositiveLine (-o) (reverseTime.trans line) := by
  intro q hq v hv
  have hq2 : reverseTime q ∈ line.source := hq.2
  let L := (hl.isLocalDiffeomorphAt hq2).mfderivToContinuousLinearEquiv (by simp)
  let w : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (line (reverseTime q))) :=
    lineBasis.map L.toLinearEquiv
  have h1 := ho (reverseTime q) hq2 w (fun k => by
    rw [← coe_lineBasis]
    rfl)
  have h2 : ∀ k, v k = L ((lineBasis k).1, -(lineBasis k).2) := by
    intro k
    rw [hv, ← coe_lineBasis, ← mfderiv_reverseTime q]
    exact mfderiv_comp_apply (I := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      (I'' := 𝓡 3) q ((hl.isLocalDiffeomorphAt hq2).mdifferentiableAt (by simp))
      ((isSmoothChart_reverseTime.isLocalDiffeomorphAt hq.1).mdifferentiableAt (by simp))
      (lineBasis k)
  let A : ℂ × ℝ →L[ℝ] ℂ × ℝ := (ContinuousLinearMap.id ℝ ℂ).prodMap (-ContinuousLinearMap.id ℝ ℝ)
  have h3 : A.det = -1 :=
    (LinearMap.det_prodMap (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)).trans (by simp)
  have h4 : w.det v = -1 := (det_map_lineBasis (E := EuclideanSpace ℝ (Fin 3)) L A h2).trans h3
  have h5 := (orientation_reindex_eq_iff (E := EuclideanSpace ℝ (Fin 3))
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm) v w).not.2 fun h =>
      absurd (h.trans_eq h4) (by norm_num)
  refine Eq.trans ?_ (Orientation.neg_toFun o (line (reverseTime q))).symm
  rw [← h1]
  exact (Basis.orientation_ne_iff_eq_neg _ _).1 h5

end SeibergWitten.HeegaardPlug
