/-
A frame moved along the direction of a field.
-/
import Canon.Lemmas.SeibergWitten.ClosedFormsFrames
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions
import Canon.Lemmas.SeibergWitten.Cylinder.RotatedFlat
import Canon.Lemmas.SeibergWitten.DirectionHomotopy

/-!
# The frame at a nearby class

When the class of the perturbation moves, the metric of the ends has to move so that the closed
one-form of the new class has length one and is dual to the field `v`, whose lines are kept.  The
new frame adds to each field a multiple `w i` of the unit field along `v`: its matrix is
`1 + w ⊗ n` for the direction `n` of `v`.  It keeps the direction of `v`, hence the structures
with that direction on the ends, and the closedness of two-forms, and regions which are flat up to
rotation stay so when `w` is constant there in the turned fields.

## Main definitions

* `SeibergWitten.Cylinder.shiftMatrix`, `SeibergWitten.Cylinder.shiftFrame`: the new frame.

## Main results

* `SeibergWitten.Cylinder.isLocalFrameOn_shiftFrame`: it is a frame.
* `SeibergWitten.Cylinder.direction_shiftFrame_eq_iff`: it keeps the direction of `v`.
* `SeibergWitten.Cylinder.integral_sum_frameDeriv_mul_shiftFrame`: it keeps closedness.
* `SeibergWitten.Cylinder.IsRotatedFlatRegion.shiftFrame`: it keeps flatness.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Quaternion Manifold MeasureTheory Filter Module

noncomputable section

namespace SeibergWitten.Cylinder

/-- The matrix `1 + w ⊗ n`. -/
def shiftMatrix (n w : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + Matrix.vecMulVec w n

theorem shiftMatrix_apply (n w : Fin 3 → ℝ) (i j : Fin 3) :
    shiftMatrix n w i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + w i * n j := rfl

theorem det_shiftMatrix (n w : Fin 3 → ℝ) : (shiftMatrix n w).det = 1 + n ⬝ᵥ w := by
  simp [Matrix.det_fin_three, shiftMatrix_apply, dotProduct, Fin.sum_univ_three]
  ring

theorem sum_shiftMatrix_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (n w : Fin 3 → ℝ)
    (v : Fin 3 → V) (i : Fin 3) :
    ∑ j, shiftMatrix n w i j • v j = v i + w i • ∑ j, n j • v j := by
  simp [shiftMatrix_apply, add_smul, Finset.sum_add_distrib, Matrix.one_apply, Finset.smul_sum,
    smul_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {v : (x : M) → TangentSpace I x} {w : M → Fin 3 → ℝ}

/-- The frame moved along the direction of `v` by the coefficients `w`. -/
def shiftFrame (he : IsLocalFrameOn I E ∞ e univ) (v : (x : M) → TangentSpace I x)
    (w : M → Fin 3 → ℝ) (i : Fin 3) (x : M) : TangentSpace I x :=
  ∑ j, shiftMatrix (direction he v x) (w x) i j • e j x

theorem shiftFrame_apply (i : Fin 3) (x : M) :
    shiftFrame he v w i x = e i x + w x i • ∑ j, direction he v x j • e j x :=
  sum_shiftMatrix_smul _ _ (fun j => e j x) i

theorem frameMatrix_shiftFrame (x : M) :
    frameMatrix he (shiftFrame he v w) x = shiftMatrix (direction he v x) (w x) :=
  frameMatrix_eq_of_forall_eq_sum_smul he fun _ => rfl

theorem isLocalFrameOn_shiftFrame (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he v))
    (hw : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ w) (hpos : ∀ x, 0 < 1 + direction he v x ⬝ᵥ w x) :
    IsLocalFrameOn I E ∞ (shiftFrame he v w) univ :=
  isLocalFrameOn_sum_smul he (fun i j => contMDiff_const.add
    ((contMDiff_pi_space.1 hw i).mul (contMDiff_pi_space.1 hn j))) fun x => by
      rw [det_shiftMatrix]
      exact isUnit_iff_ne_zero.2 (hpos x).ne'

/-- A field whose coefficients are a positive multiple of a unit vector has its direction. -/
theorem direction_eq_of_coeff_eq {u : (x : M) → TangentSpace I x} {x : M} {t : ℝ} (ht : 0 < t)
    {n : Fin 3 → ℝ} (hn : ∑ i, n i ^ 2 = 1) (h : ∀ i, he.coeff i x (u x) = t * n i) :
    direction he u x = n := by
  funext i
  simp only [direction, h, mul_pow, ← Finset.mul_sum, hn, mul_one, Real.sqrt_sq ht.le,
    Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]

/-- A non-zero vector is a positive multiple of the vector with the coefficients of its
direction. -/
theorem exists_pos_eq_smul_sum_direction (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x} {x : M} (hu : u x ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ u x = t • ∑ j, direction he u x j • e j x := by
  have hS : 0 < ∑ j, he.coeff j x (u x) ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) (sum_sq_coeff_ne_zero he hu).symm
  refine ⟨√(∑ j, he.coeff j x (u x) ^ 2), Real.sqrt_pos.2 hS, ?_⟩
  conv_lhs => rw [he.coeff_sum_eq u (mem_univ x)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, direction, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.2 hS).ne', one_mul]

theorem coeff_sum_smul (he : IsLocalFrameOn I E ∞ e univ) (x : M) (c : Fin 3 → ℝ) (i : Fin 3) :
    he.coeff i x (∑ j, c j • e j x) = c i := by
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul, he.coeff_self (mem_univ x), if_pos rfl, smul_eq_mul, mul_one]
  · intro l _ hl
    rw [map_smul, he.coeff_self (mem_univ x), if_neg hl, smul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

theorem sum_direction_smul_shiftFrame {x : M} :
    ∑ i, direction he v x i • shiftFrame he v w i x =
      (1 + direction he v x ⬝ᵥ w x) • ∑ j, direction he v x j • e j x := by
  simp [shiftFrame_apply, smul_add, Finset.sum_add_distrib, add_smul, smul_smul, ← Finset.sum_smul,
    dotProduct]

/-- **The directions equal to that of `v` are the same in both frames.** -/
theorem direction_shiftFrame_eq_iff (he' : IsLocalFrameOn I E ∞ (shiftFrame he v w) univ)
    {u : (x : M) → TangentSpace I x} {x : M} (hu : u x ≠ 0) (hv : v x ≠ 0)
    (hpos : 0 < 1 + direction he v x ⬝ᵥ w x) :
    direction he' u x = direction he v x ↔ direction he u x = direction he v x := by
  constructor <;> intro h
  · obtain ⟨t, ht, hut⟩ := exists_pos_eq_smul_sum_direction he' hu
    rw [h, sum_direction_smul_shiftFrame, smul_smul] at hut
    refine direction_eq_of_coeff_eq (mul_pos ht hpos) (sum_sq_direction he v hv) fun i => ?_
    rw [hut, map_smul, coeff_sum_smul, smul_eq_mul]
  · obtain ⟨t, ht, hut⟩ := exists_pos_eq_smul_sum_direction he hu
    rw [h] at hut
    refine direction_eq_of_coeff_eq (t := t / (1 + direction he v x ⬝ᵥ w x)) (div_pos ht hpos)
      (sum_sq_direction he v hv) fun i => ?_
    rw [hut, show t • ∑ j, direction he v x j • e j x = (t / (1 + direction he v x ⬝ᵥ w x)) •
        ∑ j, direction he v x j • shiftFrame he v w j x by
      rw [sum_direction_smul_shiftFrame, smul_smul, div_mul_cancel₀ _ hpos.ne'],
      map_smul, coeff_sum_smul, smul_eq_mul]

/-- The direction of `v` is kept. -/
theorem direction_shiftFrame (he' : IsLocalFrameOn I E ∞ (shiftFrame he v w) univ) {x : M}
    (hv : v x ≠ 0) (hpos : 0 < 1 + direction he v x ⬝ᵥ w x) :
    direction he' v x = direction he v x :=
  (direction_shiftFrame_eq_iff he' hv hv hpos).2 rfl

/-- **The structures are kept.** -/
theorem isEndField_shiftFrame_iff (he' : IsLocalFrameOn I E ∞ (shiftFrame he v w) univ)
    (hv : ∀ x, v x ≠ 0) (hpos : ∀ x, 0 < 1 + direction he v x ⬝ᵥ w x)
    {u : (x : M) → TangentSpace I x} : IsEndField he' v u ↔ IsEndField he v u := by
  constructor <;>
    rintro ⟨h1, h2, K, hK, h3⟩ <;> refine ⟨h1, h2, K, hK, fun x hx => ?_⟩
  · exact (direction_shiftFrame_eq_iff he' (h2 x) (hv x) (hpos x)).1
      ((h3 x hx).trans (direction_shiftFrame he' (hv x) (hpos x)))
  · exact ((direction_shiftFrame_eq_iff he' (h2 x) (hv x) (hpos x)).2 (h3 x hx)).trans
      (direction_shiftFrame he' (hv x) (hpos x)).symm

/-- The new frame has the orientation of the frame. -/
theorem orientation_shiftFrame (he' : IsLocalFrameOn I E ∞ (shiftFrame he v w) univ) {m : ℕ}
    (σ : Fin 3 ≃ Fin m) {x : M} (hpos : 0 < 1 + direction he v x ⬝ᵥ w x) :
    ((he'.toBasisAt (mem_univ x)).reindex σ).orientation =
      ((he.toBasisAt (mem_univ x)).reindex σ).orientation := by
  symm
  rw [Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
  have h2 : (⇑((he'.toBasisAt (mem_univ x)).reindex σ) ∘ ⇑σ) = fun i => shiftFrame he v w i x := by
    funext i
    simp [IsLocalFrameOn.toBasisAt_coe]
  rw [h2, Basis.det_apply, ← Matrix.det_transpose]
  have h3 : frameMatrix he (shiftFrame he v w) x =
      ((he.toBasisAt (mem_univ x)).toMatrix fun i => shiftFrame he v w i x)ᵀ := by
    ext i j
    rw [Matrix.transpose_apply, Basis.toMatrix_apply]
    exact he.coeff_apply_of_mem (mem_univ x) (shiftFrame he v w i) j
  rwa [← h3, frameMatrix_shiftFrame, det_shiftMatrix]

/-- The derivatives along the new fields. -/
theorem frameDeriv_shiftFrame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (i : Fin 3)
    (f : M → V) (x : M) :
    frameDeriv (shiftFrame he v w) i f x =
      frameDeriv e i f x + w x i • ∑ j, direction he v x j • frameDeriv e j f x := by
  rw [frameDeriv_eq_sum_frameMatrix_smul he, frameMatrix_shiftFrame]
  exact sum_shiftMatrix_smul _ _ (fun j => frameDeriv e j f x) i

/-- Along the direction the new fields turn a covector by `w`. -/
theorem apply_shiftFrame {W : Type*} [AddCommGroup W] [Module ℝ W] {x : M}
    (L : TangentSpace I x →ₗ[ℝ] W) (i : Fin 3) :
    L (shiftFrame he v w i x) = L (e i x) + w x i • ∑ j, direction he v x j • L (e j x) := by
  simp [shiftFrame_apply, map_sum]

section Closed

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- **Closed two-forms stay closed.** -/
theorem integral_sum_frameDeriv_mul_shiftFrame
    (he' : IsLocalFrameOn I E ∞ (shiftFrame he v w) univ)
    (hpos : ∀ x, 0 < 1 + direction he v x ⬝ᵥ w x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (f : M → ℝ) :
    ∫ x, ∑ i : Fin 3, frameDeriv (shiftFrame he v w) i f x *
        η x ![shiftFrame he v w (i + 1) x, shiftFrame he v w (i + 2) x]
      ∂frameVolume (shiftFrame he v w) =
    ∫ x, ∑ i : Fin 3, frameDeriv e i f x * η x ![e (i + 1) x, e (i + 2) x] ∂frameVolume e := by
  rw [integral_frameVolume_eq_integral_frameRatio_smul he he']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hp := hpos x
  simp only [smul_eq_mul]
  rw [sum_frameDeriv_mul_of_frames he, frameRatio, frameMatrix_shiftFrame, det_shiftMatrix,
    abs_of_pos hp, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]

end Closed

section Flat

variable [FiniteDimensional ℝ E] {U : Set M}

omit [FiniteDimensional ℝ E] in
/-- A function without derivatives along the frame has differential zero. -/
theorem mfderiv_apply_eq_zero_of_frameDeriv (he : IsLocalFrameOn I E ∞ e univ) {f : M → ℝ} {x : M}
    (h : ∀ k, frameDeriv e k f x = 0) (y : TangentSpace I x) : mfderiv I 𝓘(ℝ) f x y = 0 := by
  rw [he.coeff_sum_eq (fun _ => y) (mem_univ x), map_sum]
  exact Finset.sum_eq_zero fun k _ => by
    rw [map_smul]
    exact (congrArg (fun z : ℝ => he.coeff k x y * z) (h k)).trans (mul_zero _)

omit [FiniteDimensional ℝ E] in
/-- The turned fields of the new frame. -/
theorem flatField_shiftFrame (he' : IsLocalFrameOn I E ∞ (shiftFrame he v w) univ) {x : M}
    (h2 : direction he v x 2 = 0) (hv : v x ≠ 0) (hpos : 0 < 1 + direction he v x ⬝ᵥ w x)
    (i : Fin 3) :
    flatField he' v i x =
      flatField he v i x + (axisTurn (direction he v x) *ᵥ w x) i • flatField he v 0 x := by
  have h0 : flatField he v 0 x = ∑ j, direction he v x j • e j x := by
    simp [flatField, axisTurn, Fin.sum_univ_three, h2]
  simp only [flatField, direction_shiftFrame he' hv hpos, shiftFrame_apply, smul_add,
    Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul, Matrix.mulVec, dotProduct]
  rw [← h0, flatField]

/-- **Flat regions stay flat** when `w` is horizontal and constant in the turned fields. -/
theorem IsRotatedFlatRegion.shiftFrame (h : IsRotatedFlatRegion he v U)
    (he' : IsLocalFrameOn I E ∞ (Cylinder.shiftFrame he v w) univ)
    (hw : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ w) (hv : ∀ x, v x ≠ 0)
    (hpos : ∀ x, 0 < 1 + direction he v x ⬝ᵥ w x) (hw2 : ∀ x ∈ U, w x 2 = 0)
    (hconst : ∀ x ∈ U, ∀ i k,
      frameDeriv e k (fun y => (axisTurn (direction he v y) *ᵥ w y) i) x = 0) :
    IsRotatedFlatRegion he' v U := by
  have hdir : direction he' v = direction he v :=
    funext fun x => direction_shiftFrame he' (hv x) (hpos x)
  refine ⟨h.isOpen, hdir ▸ h.contMDiffOn_direction, hdir ▸ h.direction_two,
    hdir ▸ h.sum_direction_sq, fun x hx => ?_, fun x hx i j => ?_⟩
  · rw [hdir, frameDeriv_shiftFrame, hw2 x hx, h.frameDeriv_direction x hx]
    simp
  set f : Fin 3 → (x : M) → TangentSpace I x := flatField he v
  set a : Fin 3 → M → ℝ := fun l y => (axisTurn (direction he v y) *ᵥ w y) l
  have hev : ∀ l, flatField he' v l =ᶠ[𝓝 x] f l + a l • f 0 := fun l => by
    filter_upwards [h.isOpen.mem_nhds hx] with y hy
    exact flatField_shiftFrame he' (h.direction_two y hy) (hv y) (hpos y) l
  have hf : ∀ l, MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => (⟨y, f l y⟩ : TangentBundle I M)) x := fun l => by
    have hs : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (fun y => (⟨y, f l y⟩ : TangentBundle I M)) U :=
      ContMDiffOn.sum_section fun k _ =>
        (h.contMDiffOn_axisTurn l k).smul_section ((he.contMDiffOn k).mono (subset_univ U))
    exact (hs.contMDiffAt (h.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have ha : ∀ l, MDifferentiableAt I 𝓘(ℝ) (a l) x := fun l => by
    have hs : ContMDiffOn I 𝓘(ℝ) ∞ (a l) U := by
      simp only [a, Matrix.mulVec, dotProduct]
      exact contMDiffOn_finsetSum fun k _ =>
        (h.contMDiffOn_axisTurn l k).mul (contMDiff_pi_space.1 hw k).contMDiffOn
    exact (hs.contMDiffAt (h.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have haf : ∀ l, MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => (⟨y, (a l • f 0) y⟩ : TangentBundle I M)) x := fun l =>
    (ha l).smul_section (hf 0)
  have hd : ∀ l (y : TangentSpace I x), mfderiv I 𝓘(ℝ) (a l) x y = 0 := fun l y =>
    mfderiv_apply_eq_zero_of_frameDeriv he (hconst x hx l) y
  have hfl := h.mlieBracket_flatField x hx
  rw [(hev i).mlieBracket_vectorField_eq (hev j),
    VectorField.mlieBracket_add_left (hf i) (haf i),
    VectorField.mlieBracket_add_right (hf j) (haf j),
    VectorField.mlieBracket_add_right (hf j) (haf j),
    VectorField.mlieBracket_smul_left (ha i) (hf 0),
    VectorField.mlieBracket_smul_left (ha i) (hf 0),
    VectorField.mlieBracket_smul_right (ha j) (hf 0),
    VectorField.mlieBracket_smul_right (ha j) (hf 0)]
  simp [mvfderiv, hd, hfl, f]

end Flat

end SeibergWitten.Cylinder

end
