import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.LevelCollar

/-!
# Positive frames of an oriented regular level

For the orientation of a regular zero set in space for which a collar with the sign of the function
is positive, a frame is positive exactly when its image followed by a vector along which the
function increases has positive determinant.

## Main results

* `RegularFunction.LevelCollar.isPositiveFrame_iff`.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon.RegularFunction.LevelCollar

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {f : RegularFunction} (C : f.LevelCollar)

/-- A frame of the level is positive when, with a vector along which the function increases, it is
a positive frame of space. -/
theorem isPositiveFrame_iff {o : ManifoldOrientation (𝓡 2) f.ZeroSet}
    (ho : IsOrientationPreserving (o.prod ManifoldOrientation.real) (standardOrientation 3)
      C.toFun)
    (p : f.ZeroSet) (v v' : E2) {N : E3} (hN : 0 < fderiv ℝ f.toFun (incl p) N) :
    IsPositiveFrame (o.orient p) (![v, v'] ∘ Fin.cast finrank_euclideanSpace_fin) ↔
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![differential (𝓡 2) (𝓡 3) (incl (f := f)) p v,
          differential (𝓡 2) (𝓡 3) (incl (f := f)) p v', N] := by
  set D := differential (𝓡 2) (𝓡 3) (incl (f := f)) p
  set A : E2 × ℝ →L[ℝ] E3 := differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C.toFun (p, 0) with hA
  have hbij : Function.Bijective A :=
    bijective_differential (C.isLocalDiffeomorph _) (by simp)
  have hmd : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C.toFun (p, 0) :=
    C.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp)
  have hAfst : ∀ u : E2, A (u, 0) = D u := fun u => by
    have h := mfderiv_comp p hmd ((mdifferentiableAt_id (I := 𝓡 2)).prodMk
      (mdifferentiableAt_const (I' := 𝓘(ℝ)) (c := (0 : ℝ))))
    rw [show C.toFun ∘ (fun q : f.ZeroSet => (id q, (0 : ℝ))) = incl from funext C.apply_zero,
      mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const, mfderiv_id, mfderiv_const] at h
    exact (DFunLike.congr_fun h u).symm
  have hdD : ∀ u, fderiv ℝ f.toFun (incl p) (D u) = 0 := fun u => by
    have h := mfderiv_comp p
      ((f.contDiff.contMDiff).mdifferentiableAt (x := incl p) (by simp : (∞ : WithTop ℕ∞) ≠ 0))
      (contMDiff_incl.mdifferentiableAt (by simp))
    rw [show f.toFun ∘ incl = fun _ : f.ZeroSet => (0 : ℝ) from funext toFun_incl,
      mfderiv_const, mfderiv_eq_fderiv] at h
    exact (DFunLike.congr_fun h u).symm
  set d₀ := fderiv ℝ f.toFun (incl p) (A (0, 1)) with hd₀
  have hsplit : ∀ z : E2 × ℝ, A z = D z.1 + z.2 • A (0, 1) := fun z => by
    rw [← hAfst, ← map_smul, ← map_add]
    congr 1
    simp
  have hd₀pos : 0 < d₀ := by
    have hne : d₀ ≠ 0 := fun h0 => by
      obtain ⟨z, rfl⟩ := hbij.surjective N
      rw [hsplit, map_add, map_smul, hdD, ← hd₀, h0] at hN
      simp at hN
    refine hne.symm.lt_of_le ?_
    have hline : HasDerivAt (fun s : ℝ => f.toFun (C.toFun (p, s))) d₀ 0 := by
      have h1 : HasMFDerivAt 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) (fun s : ℝ => (p, s)) 0
          ((0 : ℝ →L[ℝ] E2).prod (ContinuousLinearMap.id ℝ ℝ)) :=
        (hasMFDerivAt_const p (0 : ℝ)).prodMk (hasMFDerivAt_id (0 : ℝ))
      have h2 : HasFDerivAt (fun s : ℝ => C.toFun (p, s))
          (A.comp ((0 : ℝ →L[ℝ] E2).prod (ContinuousLinearMap.id ℝ ℝ))) 0 :=
        (hmd.hasMFDerivAt.comp (0 : ℝ) h1).hasFDerivAt
      have h3 := (f.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        h2.hasDerivAt
      rw [show C.toFun (p, 0) = incl p from C.apply_zero p] at h3
      exact h3.congr_deriv (by simp [d₀])
    refine ge_of_tendsto
      ((hasDerivAt_iff_tendsto_slope.1 hline).mono_left (nhdsGT_le_nhdsNE 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : (0 : ℝ) < s)
    rw [slope_def_field, show f.toFun (C.toFun (p, 0)) = 0 by rw [C.apply_zero, toFun_incl],
      sub_zero, sub_zero]
    exact (div_pos ((C.pos_iff p s).2 hs) hs).le
  obtain ⟨z, hz⟩ := hbij.surjective N
  have hc : 0 < z.2 := by
    rw [← hz, hsplit, map_add, map_smul, hdD, zero_add, smul_eq_mul] at hN
    exact pos_of_mul_pos_left hN hd₀pos.le
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hdet : b.det ![D v, D v', N] = z.2 * b.det ![D v, D v', A (0, 1)] := by
    have e : ∀ y, b.det ![D v, D v', y] = b.det (Function.update ![D v, D v', 0] 2 y) :=
      fun y => by congr 1; ext i; fin_cases i <;> rfl
    have hzero : b.det ![D v, D v', D z.1] = 0 := by
      refine AlternatingMap.map_linearDependent _ _ fun hli => ?_
      rw [show ![D v, D v', D z.1] = D.toLinearMap ∘ ![v, v', z.1] by
        ext i; fin_cases i <;> rfl] at hli
      have hli' : LinearIndependent ℝ ![v, v', z.1] := LinearIndependent.of_comp _ hli
      have := hli'.fintype_card_le_finrank
      simp at this
    rw [← hz, hsplit, e, AlternatingMap.map_update_add, AlternatingMap.map_update_smul, ← e,
      ← e, hzero, zero_add, smul_eq_mul]
  rw [hdet, mul_pos_iff_of_pos_left hc]
  obtain ⟨hfin, hpres⟩ := ho (p, 0)
  have hreal : IsPositiveFrame realOrientation (fun _ : Fin (finrank ℝ ℝ) => (1 : ℝ)) := by
    unfold realOrientation
    rw [Basis.isPositiveFrame_orientation, Basis.det_reindex]
    simp [Basis.det_apply, Basis.toMatrix_apply]
  have hiff := hpres (prodFrame (![v, v'] ∘ Fin.cast finrank_euclideanSpace_fin) fun _ => 1)
  change IsPositiveFrame (prodOrientation (o.orient p) realOrientation) _ ↔
    IsPositiveFrame (euclideanOrientation 3) (frameMap A.toLinearMap hfin _) at hiff
  rw [isPositiveFrame_prodOrientation_iff, euclideanOrientation,
    Basis.isPositiveFrame_orientation, Basis.det_reindex] at hiff
  rw [and_iff_left hreal, or_iff_left (fun h => hreal.not_neg h.2)] at hiff
  rw [hiff]
  refine iff_of_eq (congrArg (0 < b.det ·) (funext fun i => ?_))
  obtain ⟨s, hs⟩ := (prodFrameEquiv E2 ℝ).surjective
    (Fin.cast hfin ((finCongr finrank_euclideanSpace_fin.symm) i))
  have hval := congrArg (fun j : Fin (finrank ℝ (E2 × ℝ)) => (j : ℕ)) hs
  show A (prodFrame _ _ (Fin.cast hfin _)) = _
  rw [← hs]
  simp only [prodFrame, Function.comp_apply, Equiv.symm_apply_apply]
  rcases s with s | s
  · have hsv : (s : ℕ) = i := by simpa [prodFrameEquiv] using hval
    have hs2 : (i : ℕ) < 2 := hsv ▸ s.2.trans_eq finrank_euclideanSpace_fin
    rw [Sum.elim_inl, hAfst]
    fin_cases i
    · rw [show Fin.cast finrank_euclideanSpace_fin s = (0 : Fin 2) from Fin.ext hsv]; rfl
    · rw [show Fin.cast finrank_euclideanSpace_fin s = (1 : Fin 2) from Fin.ext hsv]; rfl
    · simp at hs2
  · have hsv : 2 = (i : ℕ) := by
      have h1 : (s : ℕ) = 0 := by have := s.2; simp only [finrank_self] at this; omega
      simpa [prodFrameEquiv, h1] using hval
    rw [Sum.elim_inr, show i = 2 from Fin.ext hsv.symm]
    rfl

end Canon.RegularFunction.LevelCollar
