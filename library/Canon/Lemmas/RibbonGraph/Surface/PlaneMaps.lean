/-
Translations, dilations and retractions of the plane as maps of surfaces: their differentials,
their tangent maps and their Jacobian determinants.
-/
import Canon.Lemmas.RibbonGraph.Surface.Boundary
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Translations and dilations of the plane

The translations and the dilations with non-zero ratio are orientation-preserving embeddings of
the plane into itself. This file computes their differentials, as maps of manifolds, their
tangent maps and their Jacobian determinants, also for a dilation followed by a translation.
The maps `(x, y) ↦ (x, c * y)` with `c ≠ 0`, which retract the plane in its second coordinate,
are injective with injective differentials, and for `0 < c ≤ 1` they send the open square into
itself. A family of maps of the plane is smooth as a map of manifolds when it is smooth as a
map of vector spaces.
-/

open Set Bundle
open scoped ContDiff Manifold

noncomputable section

namespace RibbonGraphB

/-- The differential of a translation of the plane is the identity. -/
theorem mfderiv_add_const_plane (a p : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => q + a) p : ℝ × ℝ →L[ℝ] ℝ × ℝ) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  have h : fderiv ℝ (fun q : ℝ × ℝ => q + a) p = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [fderiv_add_const]
    exact fderiv_fun_id
  exact mfderiv_eq_fderiv.trans h

/-- The differential of the dilation of the plane with ratio `c` is the multiplication by
`c`. -/
theorem mfderiv_const_smul_plane (c : ℝ) (p : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => c • q) p : ℝ × ℝ →L[ℝ] ℝ × ℝ) =
      c • ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  have h : fderiv ℝ (fun q : ℝ × ℝ => c • q) p = c • ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    ((hasFDerivAt_id p).const_smul c).fderiv
  exact mfderiv_eq_fderiv.trans h

/-- A translation of the plane moves a tangent vector to the same vector at the translated
point. -/
theorem tangentMap_add_const_plane (a p v : ℝ × ℝ) :
    tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => q + a)
      (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) = ⟨p + a, v⟩ :=
  congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ =>
    (⟨p + a, L v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) (mfderiv_add_const_plane a p)

/-- The dilation of the plane with ratio `c` moves the tangent vector `v` at `p` to the vector
`c • v` at `c • p`. -/
theorem tangentMap_const_smul_plane (c : ℝ) (p v : ℝ × ℝ) :
    tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => c • q)
      (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) = ⟨c • p, c • v⟩ :=
  congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ =>
    (⟨c • p, L v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) (mfderiv_const_smul_plane c p)

/-- The differential of a translation of the plane has determinant `1`. -/
theorem det_mfderiv_add_const_plane (a p : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => q + a) p :
      ℝ × ℝ →L[ℝ] ℝ × ℝ).det = 1 := by
  have h : (ContinuousLinearMap.id ℝ (ℝ × ℝ)).det = 1 := by
    rw [det_plane]
    simp
  exact (congrArg ContinuousLinearMap.det (mfderiv_add_const_plane a p)).trans h

/-- The differential of the dilation of the plane with ratio `c` has determinant `c ^ 2`. -/
theorem det_mfderiv_const_smul_plane (c : ℝ) (p : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => c • q) p :
      ℝ × ℝ →L[ℝ] ℝ × ℝ).det = c ^ 2 := by
  have h : (c • ContinuousLinearMap.id ℝ (ℝ × ℝ)).det = c ^ 2 := by
    rw [det_plane]
    simp [sq]
  exact (congrArg ContinuousLinearMap.det (mfderiv_const_smul_plane c p)).trans h

/-- The differential of a translation of the plane has a positive determinant. -/
theorem det_mfderiv_add_const_plane_pos (a p : ℝ × ℝ) :
    0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => q + a) p :
      ℝ × ℝ →L[ℝ] ℝ × ℝ).det :=
  one_pos.trans_eq (det_mfderiv_add_const_plane a p).symm

/-- The differential of a dilation of the plane with a non-zero ratio has a positive
determinant. -/
theorem det_mfderiv_const_smul_plane_pos {c : ℝ} (hc : c ≠ 0) (p : ℝ × ℝ) :
    0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => c • q) p :
      ℝ × ℝ →L[ℝ] ℝ × ℝ).det :=
  (sq_pos_iff.2 hc).trans_eq (det_mfderiv_const_smul_plane c p).symm

/-- The differential of the dilation of the plane with ratio `c` multiplies the tangent vectors
by `c`. -/
theorem mfderiv_const_smul_plane_apply (c : ℝ) (p v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => c • q) p : ℝ × ℝ →L[ℝ] ℝ × ℝ) v =
      c • v :=
  congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L v) (mfderiv_const_smul_plane c p)

/-- The differential of a dilation of the plane with a non-zero ratio is injective. -/
theorem injective_mfderiv_const_smul_plane {c : ℝ} (hc : c ≠ 0) (p : ℝ × ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => c • q) p) := by
  intro v w h
  have hv := mfderiv_const_smul_plane_apply c p v
  have hw := mfderiv_const_smul_plane_apply c p w
  exact smul_right_injective (ℝ × ℝ) hc (hv.symm.trans (h.trans hw))

/-- The differential of a dilation of the plane followed by a translation is the multiplication
by the ratio. -/
theorem mfderiv_const_smul_add_const_plane (c : ℝ) (b p : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => c • q + b) p : ℝ × ℝ →L[ℝ] ℝ × ℝ) =
      c • ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  have h : fderiv ℝ (fun q : ℝ × ℝ => c • q + b) p = c • ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    (((hasFDerivAt_id p).const_smul c).add_const b).fderiv
  exact mfderiv_eq_fderiv.trans h

/-- The differential of a dilation of the plane followed by a translation multiplies the
tangent vectors by the ratio. -/
theorem mfderiv_const_smul_add_const_plane_apply (c : ℝ) (b p v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => c • q + b) p : ℝ × ℝ →L[ℝ] ℝ × ℝ) v =
      c • v :=
  congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L v) (mfderiv_const_smul_add_const_plane c b p)

/-- The differential of a dilation of the plane with a non-zero ratio followed by a translation
is injective. -/
theorem injective_mfderiv_const_smul_add_const_plane {c : ℝ} (hc : c ≠ 0) (b p : ℝ × ℝ) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => c • q + b) p) := by
  intro v w h
  have hv := mfderiv_const_smul_add_const_plane_apply c b p v
  have hw := mfderiv_const_smul_add_const_plane_apply c b p w
  exact smul_right_injective (ℝ × ℝ) hc (hv.symm.trans (h.trans hw))

/-- The differential of the map `(x, y) ↦ (x, c * y)` of the plane sends `(a, b)` to
`(a, c * b)`. -/
theorem mfderiv_mul_snd_plane_apply (c : ℝ) (p v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => (q.1, c * q.2)) p :
      ℝ × ℝ →L[ℝ] ℝ × ℝ) v = (v.1, c * v.2) := by
  have h : HasFDerivAt (fun q : ℝ × ℝ => (q.1, c * q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_smul c)
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L v) (mfderiv_eq_fderiv.trans h.fderiv)

/-- The differential of the map `(x, y) ↦ (x, c * y)` of the plane, with `c ≠ 0`, is
injective. -/
theorem injective_mfderiv_mul_snd_plane {c : ℝ} (hc : c ≠ 0) (p : ℝ × ℝ) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => (q.1, c * q.2)) p) := by
  intro v w h
  have e := (mfderiv_mul_snd_plane_apply c p v).symm.trans
    (h.trans (mfderiv_mul_snd_plane_apply c p w))
  exact Prod.ext (Prod.mk.inj e).1 (mul_left_cancel₀ hc (Prod.mk.inj e).2)

/-- The map `(x, y) ↦ (x, c * y)` of the plane, with `c ≠ 0`, is injective. -/
theorem injective_mul_snd_plane {c : ℝ} (hc : c ≠ 0) :
    Function.Injective (fun q : ℝ × ℝ => (q.1, c * q.2)) := by
  intro q q' h
  exact Prod.ext (Prod.mk.inj h).1 (mul_left_cancel₀ hc (Prod.mk.inj h).2)

/-- The map `(x, y) ↦ (x, c * y)` with `0 < c ≤ 1` sends the open square into itself. -/
theorem mul_snd_mem_openSquare {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {q : ℝ × ℝ}
    (hq : q ∈ openSquareOpens) : (q.1, c * q.2) ∈ openSquareOpens :=
  ⟨hq.1, mul_pos hc hq.2.1, (mul_le_of_le_one_left hq.2.1.le hc1).trans_lt hq.2.2⟩

/-- The differential of the map `(x, y) ↦ (x, c * y + d)` of the plane sends `(a, b)` to
`(a, c * b)`. -/
theorem mfderiv_mul_snd_add_plane_apply (c d : ℝ) (p v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => (q.1, c * q.2 + d)) p :
      ℝ × ℝ →L[ℝ] ℝ × ℝ) v = (v.1, c * v.2) := by
  have h : HasFDerivAt (fun q : ℝ × ℝ => (q.1, c * q.2 + d))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_smul c).add_const d)
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L v) (mfderiv_eq_fderiv.trans h.fderiv)

/-- The differential of the map `(x, y) ↦ (x, c * y + d)` of the plane, with `c ≠ 0`, is
injective. -/
theorem injective_mfderiv_mul_snd_add_plane {c : ℝ} (hc : c ≠ 0) (d : ℝ) (p : ℝ × ℝ) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => (q.1, c * q.2 + d)) p) := by
  intro v w h
  have e := (mfderiv_mul_snd_add_plane_apply c d p v).symm.trans
    (h.trans (mfderiv_mul_snd_add_plane_apply c d p w))
  exact Prod.ext (Prod.mk.inj e).1 (mul_left_cancel₀ hc (Prod.mk.inj e).2)

/-- The map `(x, y) ↦ (x, c * y + d)` of the plane, with `c ≠ 0`, is injective. -/
theorem injective_mul_snd_add_plane {c : ℝ} (hc : c ≠ 0) (d : ℝ) :
    Function.Injective (fun q : ℝ × ℝ => (q.1, c * q.2 + d)) := by
  intro q q' h
  exact Prod.ext (Prod.mk.inj h).1 (mul_left_cancel₀ hc (add_right_cancel (Prod.mk.inj h).2))

/-- The map `(x, y) ↦ (x, c * y + d)` with `0 < c`, `0 ≤ d` and `c + d ≤ 1` sends the open
square into itself. -/
theorem mul_snd_add_mem_openSquare {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d) (hcd : c + d ≤ 1)
    {q : ℝ × ℝ} (hq : q ∈ openSquareOpens) : (q.1, c * q.2 + d) ∈ openSquareOpens :=
  ⟨hq.1, add_pos_of_pos_of_nonneg (mul_pos hc hq.2.1) hd, by
    have h := mul_lt_mul_of_pos_left hq.2.2 hc
    change c * q.2 + d < 1
    linarith⟩

/-- A family of maps of the plane is smooth between manifolds exactly when it is smooth between
vector spaces. -/
theorem contMDiff_plane_family_iff {σ : ℝ → ℝ × ℝ → ℝ × ℝ} :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × ℝ × ℝ => σ z.1 z.2) ↔
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => σ z.1 z.2) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact contMDiff_iff_contDiff

end RibbonGraphB
