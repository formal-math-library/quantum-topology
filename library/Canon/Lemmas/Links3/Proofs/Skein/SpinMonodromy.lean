import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.Skein.FrameSign.Band
import Canon.Lemmas.Skein.FrameSign.SurfaceSpin
import Canon.Lemmas.Skein.SpinMonodromyUnbased
import Canon.Lemmas.Topology.VectorBundleHomeomorph

/-!
# The sign of a band and the spin monodromy

For a parallelization of a three-manifold, `Skein.FrameSign.bandLoop` is the sign of the closed
curve of frames of `ℝ³` along the core of a band. The official `Skein.IsSpinMonodromy` is the
monodromy of the band with respect to a spin structure of a thickened surface. A parallelization of
the thickened surface determines a spin structure, and for it the two agree.

## Main definitions and results

* `Published3.Links.BandSign.parallelSpin`: the spin structure of a parallelization.
* `Published3.Links.BandSign.exists_frameLoop`: every band of a parallelized oriented three-manifold
  has a closed curve of frames.
* `Published3.Links.BandSign.isSpinMonodromy_iff_bandLoop`: the sign of a band is the spin monodromy
  with respect to the spin structure of the parallelization.
-/

open scoped Manifold ContDiff
open Matrix Set FundamentalGroup Skein FrameSign

noncomputable section

namespace Published3.Links.BandSign

/-- The frame of the first two columns of a matrix. -/
def colFrame (B : Matrix (Fin 3) (Fin 3) ℝ) : Frame :=
  flagFrame (B.col 0) (B.col 1)

/-- The first two columns of an invertible matrix have a nonzero cross product. -/
theorem cross_col_ne_zero {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0) :
    B.col 0 ⨯₃ B.col 1 ≠ 0 := fun h => hB <| by
  rw [← columns_col B, det_columns, triple_product_permutation, triple_product_permutation, h,
    dotProduct_zero]

/-- The frame of the first two columns of an invertible matrix depends continuously on the
matrix. -/
theorem continuous_colFrame {X : Type*} [TopologicalSpace X] {B : X → Matrix (Fin 3) (Fin 3) ℝ}
    (hB : Continuous B) (hd : ∀ x, (B x).det ≠ 0) : Continuous fun x => colFrame (B x) := by
  have hcol : ∀ k : Fin 3, Continuous fun x => (B x).col k := fun k =>
    continuous_pi fun l => (continuous_apply k).comp ((continuous_apply l).comp hB)
  exact continuousOn_univ.1 (continuousOn_flagFrame_comp (hcol 0).continuousOn
    (hcol 1).continuousOn fun x _ => cross_col_ne_zero (hd x))

/-- Changing the signs of all entries of an invertible matrix turns the frame of its first two
columns by a half turn. -/
theorem colFrame_neg {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0) :
    colFrame (-B) = colFrame B * rotationLoop 0 1 (by decide) (Circle.exp Real.pi) :=
  flagFrame_neg_neg (cross_col_ne_zero hB)

/-- A rotation of a coordinate plane is the frame of its first two columns. -/
theorem colFrame_rotationLoop (i j : Fin 3) (h : i ≠ j) (z : Circle) :
    colFrame (rotationLoop i j h z).1 = rotationLoop i j h z := by
  have hz : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply]
    exact Circle.normSq_coe z
  set R := (rotationLoop i j h z).1 with hR
  have hRe : ∀ k l, R.col k l = planeRotation i j (z : ℂ) l k := fun _ _ => rfl
  have h0 : R.col 0 ⬝ᵥ R.col 0 = 1 := by
    simp only [dotProduct, Fin.sum_univ_three, hRe, planeRotation_apply]
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> nlinarith
  have h1 : R.col 0 ⨯₃ R.col 1 = R.col 2 := by
    ext l
    simp only [cross_apply, hRe, planeRotation_apply]
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> fin_cases l <;> simp <;> nlinarith
  have h2 : R.col 2 ⬝ᵥ R.col 2 = 1 := by
    simp only [dotProduct, Fin.sum_univ_three, hRe, planeRotation_apply]
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> nlinarith
  have h3 : R.col 2 ⨯₃ R.col 0 = R.col 1 := by
    ext l
    simp only [cross_apply, hRe, planeRotation_apply]
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> fin_cases l <;> simp <;> nlinarith
  refine Subtype.ext ?_
  rw [colFrame, coe_flagFrame (cross_col_ne_zero (rotationLoop i j h z).2.ne')]
  ext l k
  fin_cases k
  · exact congrFun (unit_eq_self h0) l
  · change (unit (R.col 0 ⨯₃ R.col 1) ⨯₃ unit (R.col 0)) l = R l 1
    rw [h1, unit_eq_self h0, unit_eq_self h2, h3]
    rfl
  · change unit (R.col 0 ⨯₃ R.col 1) l = R l 2
    rw [h1, unit_eq_self h2]
    rfl

/-- The columns of a matrix of positive determinant turn once around in the plane of two of them:
the frames of the first two columns have sign `-1`. -/
theorem seg_colFrame_turn (B : Frame) (i j : Fin 3) (h : i ≠ j) :
    seg (fun t : ℝ => colFrame (B * rotationLoop i j h (Circle.exp (2 * Real.pi * t))).1) 0 1 =
      -1 := by
  have Q : Path B 1 := PathConnectedSpace.somePath B 1
  let R : ℝ × ℝ → Frame := fun p =>
    Q.extend p.2 * rotationLoop i j h (Circle.exp (2 * Real.pi * p.1))
  have hR : Continuous R := by
    have h1 : Continuous fun p : ℝ × ℝ => Q.extend p.2 := Q.continuous_extend.comp continuous_snd
    have h2 : Continuous fun p : ℝ × ℝ => rotationLoop i j h (Circle.exp (2 * Real.pi * p.1)) := by
      fun_prop
    exact h1.mul h2
  have hG : Continuous fun p => colFrame (R p).1 :=
    continuous_colFrame (continuous_subtype_val.comp hR) fun p => (R p).2.ne'
  have hper : ∀ u, R (0, u) = R (1, u) := fun u => by
    simp only [R, mul_zero, mul_one, Circle.exp_zero, Circle.exp_two_pi]
  have key := segValue_eq_of_homotopy_loop (φ := spin) (η := spider) (a := 0) (b := 1) (c := 0)
    (d := 1) hG.continuousOn fun u _ => by simp only [hper]
  simp only [R, Path.extend_zero, Path.extend_one, one_mul, colFrame_rotationLoop] at key
  have h1 := seg_turn 1 i j h
  simp only [turn, one_mul, ContinuousMap.coe_mk] at h1
  exact key.trans h1

/-- The columns of an invertible matrix turn once around in the plane of two of them: the frames
of the first two columns have sign `-1`. -/
theorem seg_colFrame_turn_of_det_ne_zero {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0)
    (i j : Fin 3) (h : i ≠ j) :
    seg (fun t : ℝ => colFrame (B * (rotationLoop i j h (Circle.exp (2 * Real.pi * t))).1)) 0 1 =
      -1 := by
  rcases lt_or_gt_of_ne hB with hneg | hpos
  · have hpos : -B ∈ DetPos (Fin 3) := by
      change 0 < (-B).det
      rw [det_neg, Fintype.card_fin]
      linarith
    have hne : ∀ t : ℝ, (B * (rotationLoop i j h (Circle.exp (2 * Real.pi * t))).1).det ≠ 0 :=
      fun t => by
        rw [det_mul]
        exact mul_ne_zero hB (rotationLoop i j h _).2.ne'
    have hc : Continuous fun t : ℝ =>
        colFrame (B * (rotationLoop i j h (Circle.exp (2 * Real.pi * t))).1) := by
      refine continuous_colFrame (continuous_const.mul (continuous_subtype_val.comp ?_)) hne
      fun_prop
    have h1 := seg_colFrame_turn ⟨-B, hpos⟩ i j h
    rw [← seg_mul_right_of_eq hc.continuousOn (by simp)
      (rotationLoop 0 1 (by decide) (Circle.exp Real.pi)), ← h1]
    congr 1
    funext t
    rw [← colFrame_neg (hne t), ← neg_mul]
    rfl
  · exact seg_colFrame_turn ⟨B, hpos⟩ i j h

/-- The entries of a matrix whose columns are turned in the plane of two of them. -/
theorem mul_planeRotation_apply {i j : Fin 3} (h : i ≠ j) (B : Matrix (Fin 3) (Fin 3) ℝ) (z : ℂ)
    (l k : Fin 3) : (B * planeRotation i j z) l k =
      if k = i then z.re * B l i + z.im * B l j
      else if k = j then -z.im * B l i + z.re * B l j else B l k := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [planeRotation_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at h ⊢ <;> ring

section Frames

open Module Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {o : Manifold.Orientation J M} {τ : TangentBundle J M → Fin 3 → ℝ}

/-- The matrix whose columns are the vectors of `ℝ³` that the map `τ` gives to the vectors of a
frame of a three-manifold. -/
def frameMatrix (τ : TangentBundle J M → Fin 3 → ℝ) (h : 3 = finrank ℝ E)
    (p : OrientedFrameBundle o) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun l k => τ (p.1.2 (Fin.cast h k)) l

/-- A parallelization carries the vectors of a frame to the columns of an invertible matrix. -/
theorem det_frameMatrix_ne_zero (hτ : IsParallelization J τ) (h : 3 = finrank ℝ E)
    (p : OrientedFrameBundle o) : (frameMatrix τ h p).det ≠ 0 := by
  obtain ⟨b, -, hv⟩ := p.2
  let A : TangentSpace J p.1.1 →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v => τ ⟨p.1.1, v⟩
      map_add' := hτ.map_add _
      map_smul' := hτ.map_smul _ }
  have hA : LinearMap.ker A = ⊥ := LinearMap.ker_eq_bot'.2 fun v hv => hτ.injective _ v hv
  have h1 : (frameMatrix τ h p).col = (A ∘ b) ∘ Fin.cast h := by
    funext k
    change τ (p.1.2 (Fin.cast h k)) = τ ⟨p.1.1, b (Fin.cast h k)⟩
    rw [hv]
  have h2 : LinearIndependent ℝ (frameMatrix τ h p).col := by
    rw [h1]
    exact (b.linearIndependent.map' A hA).comp _ (Fin.cast_injective h)
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 h2)).ne_zero

/-- Along a rotation loop the columns of the matrix of a frame turn in the plane of two of them. -/
theorem frameMatrix_rotationLoop (hτ : IsParallelization J τ) (h : 3 = finrank ℝ E)
    (p : OrientedFrameBundle o) (i j : Fin 3) (hij : i ≠ j) (z : Circle) :
    frameMatrix τ h (OrientedFrameBundle.rotationLoop p (Fin.cast h i) (Fin.cast h j)
      ((Fin.cast_injective h).ne hij) z) = frameMatrix τ h p * (rotationLoop i j hij z).1 := by
  have hv : ∀ k, τ ⟨p.1.1, OrientedFrameBundle.vec p (Fin.cast h k)⟩ =
      fun l => frameMatrix τ h p l k := fun k => by
    rw [OrientedFrameBundle.totalSpaceMk_vec]
    rfl
  have hsum : ∀ (a b : Fin 3) (x y : ℝ),
      τ ⟨p.1.1, x • OrientedFrameBundle.vec p (Fin.cast h a) +
        y • OrientedFrameBundle.vec p (Fin.cast h b)⟩ =
        fun l => x * frameMatrix τ h p l a + y * frameMatrix τ h p l b := fun a b x y => by
    rw [hτ.map_add, hτ.map_smul, hτ.map_smul, hv, hv]
    rfl
  ext l k
  rw [show (rotationLoop i j hij z).1 = planeRotation i j (z : ℂ) from rfl,
    mul_planeRotation_apply hij]
  change τ ⟨p.1.1, OrientedFrameBundle.rotatedVec p (Fin.cast h i) (Fin.cast h j) z
    (Fin.cast h k)⟩ l = _
  unfold OrientedFrameBundle.rotatedVec
  by_cases h1 : k = i
  · rw [if_pos h1, if_pos (congrArg _ h1), hsum]
  · rw [if_neg h1, if_neg ((Fin.cast_injective h).ne h1)]
    by_cases h2 : k = j
    · rw [if_pos h2, if_pos (congrArg _ h2), hsum]
    · rw [if_neg h2, if_neg ((Fin.cast_injective h).ne h2), hv]

/-- The matrix of a frame depends continuously on the frame. -/
theorem continuous_frameMatrix (hτ : IsParallelization J τ) (h : 3 = finrank ℝ E) :
    Continuous (frameMatrix (o := o) τ h) :=
  continuous_pi fun l => continuous_pi fun _ => (continuous_apply l).comp
    (hτ.continuous.comp ((continuous_apply _).comp (continuous_snd.comp continuous_subtype_val)))

/-- The map that sends a frame of a parallelized three-manifold to the frame of `ℝ³` determined by
its first two vectors. -/
def parallelFrame (hτ : IsParallelization J τ) (h : 3 = finrank ℝ E) :
    C(OrientedFrameBundle o, Frame) where
  toFun p := colFrame (frameMatrix τ h p)
  continuous_toFun :=
    continuous_colFrame (continuous_frameMatrix hτ h) (det_frameMatrix_ne_zero hτ h)

/-- **The spin structure of a parallelization** of an oriented three-manifold: the pull-back of the
sign of closed curves of frames of `ℝ³`. -/
def parallelSpin (o : Manifold.Orientation J M) (hτ : IsParallelization J τ)
    (h : 3 = finrank ℝ E) : IsSpinMonodromy.SpinStructure o := by
  refine ⟨spinPullback (parallelFrame hτ h), fun p q γ g => ?_, fun p q i j hij g hg => ?_⟩
  · obtain ⟨c, hc⟩ := exists_representsLoop_self g
    rw [spinPullback_eq_seg _ hc,
      spinPullback_eq_seg _ ((representsLoop_mulEquivOfPath_iff γ).2 hc)]
  · obtain ⟨i, rfl⟩ : ∃ i' : Fin 3, i = Fin.cast h i' := ⟨Fin.cast h.symm i, by simp⟩
    obtain ⟨j, rfl⟩ : ∃ j' : Fin 3, j = Fin.cast h j' := ⟨Fin.cast h.symm j, by simp⟩
    have hij' : i ≠ j := fun e => hij (congrArg _ e)
    rw [spinPullback_eq_seg _ hg,
      ← seg_colFrame_turn_of_det_ne_zero (det_frameMatrix_ne_zero hτ h q) i j hij']
    congr 1
    funext t
    exact congrArg colFrame (frameMatrix_rotationLoop hτ h q i j hij' _)

/-- The inverse of a parallelization of a three-manifold is continuous. -/
theorem exists_continuous_section (hτ : IsParallelization J τ) (h : 3 = finrank ℝ E) :
    ∃ Ψ : M × (Fin 3 → ℝ) → TangentBundle J M, Continuous Ψ ∧
      ∀ q, (Ψ q).1 = q.1 ∧ τ (Ψ q) = q.2 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let A : ∀ x, TangentSpace J x →ₗ[ℝ] Bundle.Trivial M (Fin 3 → ℝ) x := fun x =>
    { toFun := fun v => τ ⟨x, v⟩
      map_add' := hτ.map_add _
      map_smul' := hτ.map_smul _ }
  have hinj : ∀ x, Function.Injective (A x) := fun x =>
    (injective_iff_map_eq_zero (A x)).2 fun v hv => hτ.injective x v hv
  have hbij : ∀ x, Function.Bijective (A x) := fun x => by
    have h1 : finrank ℝ (TangentSpace J x) = finrank ℝ (Bundle.Trivial M (Fin 3 → ℝ) x) :=
      h.symm.trans (Module.finrank_fin_fun ℝ).symm
    have : FiniteDimensional ℝ (TangentSpace J x) := inferInstanceAs (FiniteDimensional ℝ E)
    have : FiniteDimensional ℝ (Bundle.Trivial M (Fin 3 → ℝ) x) :=
      inferInstanceAs (FiniteDimensional ℝ (Fin 3 → ℝ))
    exact ⟨hinj x, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h1).1 (hinj x)⟩
  have hc := Bundle.isHomeomorph_of_bijective_linear (F₁ := E) (F₂ := Fin 3 → ℝ) A hbij
    ((Bundle.Trivial.homeomorphProd M (Fin 3 → ℝ)).symm.continuous.comp
      ((FiberBundle.continuous_proj E (TangentSpace J : M → Type _)).prodMk hτ.continuous))
  refine ⟨fun q => hc.homeomorph.symm ⟨q.1, q.2⟩, hc.homeomorph.symm.continuous.comp
    (Bundle.Trivial.homeomorphProd M (Fin 3 → ℝ)).symm.continuous, fun q => ?_⟩
  have h1 := hc.homeomorph.apply_symm_apply
    (⟨q.1, q.2⟩ : Bundle.TotalSpace (Fin 3 → ℝ) (Bundle.Trivial M (Fin 3 → ℝ)))
  exact ⟨congrArg Bundle.TotalSpace.proj h1, congrArg
    (fun z : Bundle.TotalSpace (Fin 3 → ℝ) (Bundle.Trivial M (Fin 3 → ℝ)) => z.2) h1⟩

/-- Three tangent vectors whose images under a parallelization have a determinant of the sign of a
frame at the same point form a frame. -/
theorem isOrientedFrame_of_det_pos (hτ : IsParallelization J τ) (h : 3 = finrank ℝ E)
    (p : OrientedFrameBundle o) {v : Fin 3 → TangentBundle J M} (hv : ∀ k, (v k).1 = p.1.1)
    (hd : 0 < (frameMatrix τ h p).det * (Matrix.of fun l k => τ (v k) l).det) :
    IsOrientedFrame o (p.1.1, fun i => v (Fin.cast h.symm i)) := by
  obtain ⟨⟨⟨x, q⟩, c, hc, hq⟩, rfl⟩ : ∃ p' : OrientedFrameBundle o, p' = p := ⟨p, rfl⟩
  have hex : ∀ k, ∃ u : TangentSpace J x, v k = ⟨x, u⟩ := fun k => by
    have h1 := hv k
    revert h1
    generalize v k = z
    obtain ⟨y, u⟩ := z
    rintro (rfl : y = x)
    exact ⟨u, rfl⟩
  choose w hw using hex
  let A : TangentSpace J x →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v => τ ⟨x, v⟩
      map_add' := hτ.map_add _
      map_smul' := hτ.map_smul _ }
  let c' : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace J x) := c
  have hq' : ∀ i, q i = ⟨x, c' i⟩ := hq
  set T := c'.toMatrix fun i => w (Fin.cast h.symm i) with hT
  have hsum : ∀ i, ∑ j, T j i • c' j = w (Fin.cast h.symm i) := fun i =>
    c'.sum_toMatrix_smul_self _ i
  have hmul : (Matrix.of fun l k => τ (v k) l) =
      frameMatrix τ h (⟨(x, q), c, hc, hq⟩ : OrientedFrameBundle o) *
        T.submatrix (finCongr h) (finCongr h) := by
    ext l k
    have h1 : A (w k) = ∑ j, T j (Fin.cast h k) • A (c' j) := by
      rw [show w k = w (Fin.cast h.symm (Fin.cast h k)) from rfl, ← hsum, map_sum]
      simp only [map_smul]
    have h2 : ∑ j, T j (Fin.cast h k) • A (c' j) =
        ∑ a, T (finCongr h a) (Fin.cast h k) • A (c' (finCongr h a)) :=
      (Equiv.sum_comp (finCongr h) fun j => T j (Fin.cast h k) • A (c' j)).symm
    rw [of_apply, hw, Matrix.mul_apply]
    refine (congrFun (h1.trans h2) l).trans ?_
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    change T _ _ * τ ⟨x, c' (Fin.cast h a)⟩ l = τ (q (Fin.cast h a)) l * T _ _
    rw [hq', mul_comm]
    rfl
  have hdet : 0 < T.det := by
    rw [hmul, det_mul, det_submatrix_equiv_self, ← mul_assoc] at hd
    exact pos_of_mul_pos_right hd (mul_self_nonneg _)
  have key := OrientedFrameBundle.isOrientedFrame_sum_smul (o := o) c' hc hdet
  have h2 : (fun i => v (Fin.cast h.symm i)) = fun i => ⟨x, ∑ j, T j i • c' j⟩ := by
    funext i
    rw [hw, hsum]
  exact h2 ▸ key

/-- Every band of a parallelized oriented three-manifold has a closed curve of positively oriented
frames whose first two vectors are the derivatives of the band along and across its core. -/
theorem exists_frameLoop (o : Manifold.Orientation J M) (hτ : IsParallelization J τ)
    (h : 3 = finrank ℝ E) {b : ℝ × ℝ → M} (hb : IsBandFamily J fun _ : Fin 1 => b) :
    ∃ φ : C(Circle, OrientedFrameBundle o), ∀ t : ℝ,
      (φ (Circle.exp (2 * Real.pi * t))).1.2 (Fin.cast h 0) =
          ⟨b (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) J b (t, 0) (1, 0)⟩ ∧
        (φ (Circle.exp (2 * Real.pi * t))).1.2 (Fin.cast h 1) =
          ⟨b (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) J b (t, 0) (0, 1)⟩ := by
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ b := hb.1 0
  have hper : ∀ s t, b (s + 1, t) = b (s, t) := hb.2.1 0
  obtain ⟨Ψ, hΨ, hΨτ⟩ := exists_continuous_section hτ h
  -- a frame along the core, which need not close up
  obtain ⟨p, hp⟩ := OrientedFrameBundle.exists_proj_eq o (by omega) (b (0, 0))
  let γ : C(unitInterval, M) := ⟨fun s => b (s, 0), hsm.continuous.comp (by fun_prop)⟩
  obtain ⟨ℓ, -, hℓ⟩ := OrientedFrameBundle.exists_lift o γ p hp
  let d : unitInterval → ℝ := fun s => (frameMatrix τ h (ℓ s)).det
  have hd0 : ∀ s, d s ≠ 0 := fun s => det_frameMatrix_ne_zero hτ h (ℓ s)
  have hdc : Continuous d := by
    refine Continuous.matrix_det ((continuous_frameMatrix hτ h).comp ℓ.continuous)
  have hd : ∀ s, 0 < d s * d 0 := fun s => by
    by_contra hs
    obtain ⟨s', hs'⟩ := mem_range_of_exists_le_of_exists_ge (c := 0) (hdc.mul_const (d 0))
      ⟨s, not_lt.1 hs⟩ ⟨0, mul_self_nonneg _⟩
    exact (mul_ne_zero (hd0 s') (hd0 0)) hs'
  -- the frame along the core which closes up
  let u : ℝ × ℝ → ℝ → TangentBundle J M := fun w t =>
    ⟨b (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) J b (t, 0) w⟩
  have hu : ∀ w, Continuous (u w) := fun w => (continuous_mfderiv_apply hsm w).comp (by fun_prop)
  let W : TangentBundle J M × TangentBundle J M → Fin 3 → TangentBundle J M := fun z =>
    ![z.1, z.2, Ψ (z.1.1, d 0 • (τ z.1 ⨯₃ τ z.2))]
  have hW : Continuous W := by
    refine continuous_pi fun k => ?_
    fin_cases k
    · exact continuous_fst
    · exact continuous_snd
    · refine hΨ.comp (((FiberBundle.continuous_proj E (TangentSpace J : M → Type _)).comp
        continuous_fst).prodMk ?_)
      exact (continuous_cross.comp ((hτ.continuous.comp continuous_fst).prodMk
        (hτ.continuous.comp continuous_snd))).const_smul (d 0)
  let P : ℝ → M × (Fin (finrank ℝ E) → TangentBundle J M) := fun t =>
    ((u (1, 0) t).1, fun i => W (u (1, 0) t, u (0, 1) t) (Fin.cast h.symm i))
  have hP : Continuous P := by
    refine ((FiberBundle.continuous_proj E (TangentSpace J : M → Type _)).comp (hu _)).prodMk
      (continuous_pi fun i => ?_)
    exact (continuous_apply _).comp (hW.comp ((hu _).prodMk (hu _)))
  have hPper : Function.Periodic P 1 := fun t => by
    have h1 : ∀ w, u w (t + 1) = u w t := fun w => mfderiv_apply_add_one hsm hper t 0 w
    simp only [P, h1]
  have hPo : ∀ s : unitInterval, IsOrientedFrame o (P s) := fun s => by
    have hx : (ℓ s).1.1 = b (s, 0) := hℓ s
    set x := τ (u (1, 0) s) with hx1
    set y := τ (u (0, 1) s) with hy1
    have hne : x ⨯₃ y ≠ 0 := hτ.cross_mfderiv_ne_zero (hb.2.2.1 0 s 0 (by simp))
    have hdet : (Matrix.of fun l k => τ (W (u (1, 0) s, u (0, 1) s) k) l).det =
        d 0 * ((x ⨯₃ y) ⬝ᵥ (x ⨯₃ y)) := by
      have h1 : (Matrix.of fun l k => τ (W (u (1, 0) s, u (0, 1) s) k) l) =
          columns x y (d 0 • (x ⨯₃ y)) := by
        ext l k
        fin_cases k
        · rfl
        · rfl
        · exact congrFun (hΨτ _).2 l
      rw [h1, det_columns, triple_product_permutation, triple_product_permutation, smul_dotProduct,
        smul_eq_mul]
    have h2 := isOrientedFrame_of_det_pos hτ h (ℓ s) (v := W (u (1, 0) s, u (0, 1) s))
      (fun k => by
        rw [hx]
        fin_cases k
        · rfl
        · rfl
        · exact (hΨτ _).1) (by
        rw [hdet, ← mul_assoc]
        exact mul_pos (hd s) (dotProduct_self_pos hne))
    rwa [hx] at h2
  let q : Path (⟨P 0, hPo 0⟩ : OrientedFrameBundle o) ⟨P 0, hPo 0⟩ :=
    { toFun := fun s => ⟨P s, hPo s⟩
      continuous_toFun := (hP.comp continuous_subtype_val).subtype_mk _
      source' := rfl
      target' := Subtype.ext (by simpa using hPper 0) }
  obtain ⟨φ, hφ⟩ := exists_circleMap q
  have key : ∀ t : ℝ, (φ (Circle.exp (2 * Real.pi * t))).1 = P t := fun t => by
    have h1 := hφ ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have h2 : Circle.exp (2 * Real.pi * Int.fract t) = Circle.exp (2 * Real.pi * t) := by
      rw [← Circle.periodic_exp.sub_int_mul_eq ⌊t⌋ (x := 2 * Real.pi * t), Int.fract, mul_sub,
        mul_comm (⌊t⌋ : ℝ)]
    have h3 : P (Int.fract t) = P t := by
      rw [← hPper.sub_int_mul_eq ⌊t⌋ (x := t), Int.fract, mul_one]
    exact (congrArg (fun z => (φ z).1) h2.symm).trans ((congrArg Subtype.val h1).trans h3)
  refine ⟨φ, fun t => ?_⟩
  rw [key]
  exact ⟨rfl, rfl⟩

end Frames

open Module in
/-- **The sign of a band agrees with the spin monodromy.** A parallelization `τ` of the thickened
surface `F × ℝ` determines a spin structure `parallelSpin`. The monodromy of a framed knot with
respect to it is `0` if the sign `bandLoop` of the closed curve of its frames is `1`, and `1` if
this sign is `-1`. -/
theorem isSpinMonodromy_iff_bandLoop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
    (o : Manifold.Orientation I F) {τ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) → Fin 3 → ℝ}
    (hτ : IsParallelization (I.prod 𝓘(ℝ, ℝ)) τ) (h : 3 = finrank ℝ (E × ℝ)) {b : ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => b) (s : ZMod 2) :
    IsSpinMonodromy (parallelSpin (thickenedOrientation o) hτ h) b s ↔
      bandLoop (I.prod 𝓘(ℝ, ℝ)) τ b = (-1) ^ s.val := by
  obtain ⟨φ, hφ⟩ := exists_frameLoop (thickenedOrientation o) hτ h hb
  rw [isSpinMonodromy_iff_of_representsLoop hb hφ (representsLoop_circleClass φ)]
  have h1 : (parallelSpin (thickenedOrientation o) hτ h).1 (φ 1) (circleClass φ) =
      bandLoop (I.prod 𝓘(ℝ, ℝ)) τ b := by
    refine (spinPullback_eq_seg _ (representsLoop_circleClass φ)).trans ?_
    rw [bandLoop]
    congr 1
    funext t
    rw [bandFrame, ← (hφ t).1, ← (hφ t).2]
    rfl
  rw [h1]

end Published3.Links.BandSign
