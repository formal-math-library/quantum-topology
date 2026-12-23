import Canon.Other.Proofs.Knot.Tangle.Basic
import Canon.Other.Proofs.Lemmas.Manifold.SliceMotion
import Canon.Other.Proofs.Lemmas.Manifold.TransverseHomotopy

/-!
# Framed arcs of the slice under motions

A slice motion keeps the side on which a vector of the plane lies of another. A field to the left
of an arc of the plane is transversely homotopic to the quarter turn of its velocity if it is a
multiple of it at both ends, and a change of parameter carries transverse homotopies along.
Transverse homotopy is symmetric, and the differential of a motion is injective.

## Main results

* `Canon.IsSliceMotion.im_conj_fderiv`, `Canon.isTransverselyHomotopic_left`,
  `Canon.IsTransverselyHomotopic.symm`, `Canon.IsTransverselyHomotopic.reparam`.
-/

noncomputable section

open Set Function Complex
open scoped ComplexConjugate ContDiff

namespace Canon

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The area of two vectors of the plane under a linear map is the determinant times theirs. -/
theorem im_conj_map (A : ℂ →L[ℝ] ℂ) (v w : ℂ) :
    (conj (A v) * A w).im = A.det * (conj v * w).im := by
  have h : ∀ z : ℂ, A z = z.re • A 1 + z.im • A I := fun z ↦ by
    conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • I by simp [real_smul]]
    rw [map_add, map_smul, map_smul]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.basisOneI, h v, h w]
  ring

namespace IsHalfSpaceMotion

variable {D : Set E3} {h : E3 → E3}

/-- The differential of a motion is undone by that of a left inverse. -/
theorem fderiv_leftInverse (hh : IsHalfSpaceMotion D h) {g : E3 → E3} (hg : Differentiable ℝ g)
    (hgh : LeftInverse g h) (x v : E3) : fderiv ℝ g (h x) (fderiv ℝ h x v) = v := by
  have h1 := ((hg (h x)).hasFDerivAt.comp x
    (hh.contDiff.differentiable (by simp) x).hasFDerivAt).unique
      ((hasFDerivAt_id x).congr_of_eventuallyEq (Filter.Eventually.of_forall hgh))
  exact DFunLike.congr_fun h1 v

/-- The differential of a motion is injective. -/
theorem injective_fderiv (hh : IsHalfSpaceMotion D h) (x : E3) : Injective (fderiv ℝ h x) := by
  obtain ⟨g, hg, hl, -⟩ := hh.exists_inverse
  exact LeftInverse.injective (hh.fderiv_leftInverse (hg.contDiff.differentiable (by simp)) hl x)

end IsHalfSpaceMotion

namespace IsSliceMotion

variable {D : Set E3} {h : E3 → E3}

/-- On vectors of the plane the differential of a slice motion is that of its slice map. -/
theorem fderiv_slicePoint (hh : IsSliceMotion D h) (q v : ℂ) :
    fderiv ℝ h (slicePoint q) (slicePoint v) = slicePoint (fderiv ℝ (sliceMap h) q v) := by
  have h1 := ((hh.1.contDiff.differentiable (by simp) _).hasFDerivAt.comp q
    slicePoint.hasFDerivAt).unique
      ((slicePoint.hasFDerivAt.comp q
        (hh.contDiff_sliceMap.differentiable (by simp) q).hasFDerivAt).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ (hh.slicePoint_sliceMap x).symm))
  exact DFunLike.congr_fun h1 v

/-- A slice motion keeps the side of a vector. -/
theorem im_conj_fderiv (hh : IsSliceMotion D h) (q : ℂ) {v w : ℂ} (hvw : 0 < (conj v * w).im) :
    0 < (conj (fderiv ℝ (sliceMap h) q v) * fderiv ℝ (sliceMap h) q w).im := by
  rw [im_conj_map]
  exact mul_pos (hh.2.2 q) hvw

end IsSliceMotion

/-- A field to the left of a plane arc that is normal to it at the ends is transversely homotopic
to the quarter turn of the velocity. -/
theorem isTransverselyHomotopic_left {g n : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hn : ContDiffOn ℝ ∞ n (Icc 0 1))
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (conj (deriv g t) * n t).im)
    (hend : ∀ t ∈ ({0, 1} : Set ℝ), (conj (deriv g t) * n t).re = 0) :
    IsTransverselyHomotopic (fun t ↦ slicePoint (g t)) (fun t ↦ slicePoint (n t))
      (fun t ↦ slicePoint (I * deriv g t)) := by
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, deriv g t ≠ 0 := fun t ht h ↦ by
    simpa [h] using hpos t ht
  refine .of_linear (slicePoint.contDiff.comp_contDiffOn hn)
    (slicePoint.contDiff.comp (contDiff_const.mul (contDiff_infty_iff_deriv.1 hg).2)).contDiffOn
    (fun u hu t ht ↦ ?_) fun t ht ↦ ?_
  · rw [show deriv (fun t ↦ slicePoint (g t)) t = slicePoint (deriv g t) from
      (slicePoint.hasFDerivAt.comp_hasDerivAt t
        (hg.differentiable (by simp) t).hasDerivAt).deriv, ← map_smul, ← map_smul, ← map_add]
    set v := deriv g t
    set w := (1 - u) • n t + u • (I * v)
    have hw : 0 < (conj v * w).im := by
      have h2 : (conj v * (I * v)).im = normSq v := by
        rw [show conj v * (I * v) = I * (conj v * v) by ring, ← normSq_eq_conj_mul_self]
        simp
      have hv := normSq_pos.2 (hne t ht)
      have h1 := hpos t ht
      simp only [w, mul_add, mul_smul_comm, add_im, smul_im, smul_eq_mul, h2]
      rcases hu.1.eq_or_lt with rfl | hu0
      · simpa using h1
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) h1.le) (mul_pos hu0 hv)
    refine LinearIndependent.pair_iff.2 fun a b hab ↦ ?_
    have h := congrArg sliceCoord hab
    rw [map_add, map_smul, map_smul, sliceCoord_slicePoint, sliceCoord_slicePoint, map_zero] at h
    have e := congrArg (fun x ↦ (conj v * x).im) h
    simp only [mul_add, mul_smul_comm, add_im, smul_im, ← normSq_eq_conj_mul_self, ofReal_im,
      zero_add, mul_zero, zero_im, smul_eq_mul] at e
    have hb : b = 0 := (mul_eq_zero.1 e).resolve_right hw.ne'
    subst hb
    rw [zero_smul, add_zero, smul_eq_zero] at h
    exact ⟨h.resolve_right (hne t ht), rfl⟩
  · have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have hv := hne t htI
    refine ⟨normSq (deriv g t) / (conj (deriv g t) * n t).im,
      div_pos (normSq_pos.2 hv) (hpos t htI), ?_⟩
    show slicePoint _ = _ • slicePoint _
    rw [← map_smul]
    congr 1
    have him := (hpos t htI).ne'
    have he : n t = ((conj (deriv g t) * n t).im / normSq (deriv g t)) • (I * deriv g t) := by
      have h1 : conj (deriv g t) * n t = (conj (deriv g t) * n t).im * I := by
        conv_lhs => rw [← re_add_im (conj (deriv g t) * n t), hend t ht]
        simp
      have hc : conj (deriv g t) ≠ 0 := by simpa using hv
      refine mul_left_cancel₀ hc ?_
      rw [h1, real_smul, ofReal_div, normSq_eq_conj_mul_self]
      field_simp
      simp
    obtain ⟨m, hm⟩ : ∃ m, (conj (deriv g t) * n t).im = m := ⟨_, rfl⟩
    rw [hm] at him he ⊢
    rw [he, smul_smul, div_mul_div_cancel₀ him, div_self (normSq_pos.2 hv).ne', one_smul]

/-- Transverse homotopy is symmetric. -/
theorem IsTransverselyHomotopic.symm {c n n' : ℝ → E3} (h : IsTransverselyHomotopic c n n') :
    IsTransverselyHomotopic c n' n := by
  obtain ⟨F, hF, hli, he, hend⟩ := h
  have hu' : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ∈ Icc (0 : ℝ) 1 := fun u hu ↦
    ⟨sub_nonneg.2 hu.2, sub_le_self 1 hu.1⟩
  refine ⟨fun p ↦ F (1 - p.1, p.2), hF.comp ((contDiff_const.sub contDiff_fst).prodMk
    contDiff_snd).contDiffOn fun p hp ↦ ⟨hu' _ hp.1, hp.2⟩, fun u hu t ht ↦ hli _ (hu' u hu) t ht,
    fun t ht ↦ ⟨by simpa using (he t ht).2, by simpa using (he t ht).1⟩, fun u hu t ht ↦ ?_⟩
  obtain ⟨a, ha, ea⟩ := hend _ (hu' u hu) t ht
  obtain ⟨b, hb, eb⟩ := hend 1 (right_mem_Icc.2 zero_le_one) t ht
  rw [(he t (by rcases ht with rfl | rfl <;> simp)).2] at eb
  exact ⟨a / b, div_pos ha hb, by rw [eb, smul_smul, div_mul_cancel₀ _ hb.ne']; exact ea⟩

/-- A change of parameter carries transverse homotopies along. -/
theorem IsTransverselyHomotopic.reparam {c n n' : ℝ → E3} (h : IsTransverselyHomotopic c n n')
    (hc : Differentiable ℝ c) (g : IntervalReparam) :
    IsTransverselyHomotopic (c ∘ g.toFun) (n ∘ g.toFun) (n' ∘ g.toFun) := by
  obtain ⟨F, hF, hli, he, hend⟩ := h
  refine ⟨fun p ↦ F (p.1, g.toFun p.2),
    hF.comp (contDiff_fst.prodMk (g.smooth.comp contDiff_snd)).contDiffOn
      fun p hp ↦ ⟨hp.1, g.mem_Icc hp.2⟩,
    fun u hu t ht ↦ ?_, fun t ht ↦ he _ (g.mem_Icc ht), fun u hu t ht ↦ ?_⟩
  · rw [show deriv (c ∘ g.toFun) t = deriv g.toFun t • deriv c (g.toFun t) from
      ((hc _).hasDerivAt.scomp t (g.differentiable t).hasDerivAt).deriv]
    refine LinearIndependent.pair_iff.2 fun a b hab ↦ ?_
    rw [smul_smul] at hab
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (hli u hu _ (g.mem_Icc ht)) _ _ hab
    exact ⟨(mul_eq_zero.1 h1).resolve_right (g.deriv_pos t).ne', h2⟩
  · refine hend u hu _ ?_
    rcases ht with rfl | rfl
    · simp [g.map_zero]
    · simp [g.map_one]

end Canon

end
