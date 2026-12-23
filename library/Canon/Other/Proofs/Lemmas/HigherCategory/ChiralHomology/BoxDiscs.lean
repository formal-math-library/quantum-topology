import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscsInDiscs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Open boxes as images of discs

An open box inside the unit disc is the image of a framed embedding of the disc: first onto
Euclidean space, then coordinate by coordinate by arctangents onto the box. Hence finitely many
disjoint boxes inside the discs of a framed embedding are the image of another one.

## Main definitions

* `Canon.BallDiscs.boxDisc`

## Main results

* `Canon.FramedEmbeddingFamily.exists_range_eq_boxes`
-/

open CategoryTheory Set Metric Canon.Bordism
open scoped unitInterval ContDiff

namespace Canon.BallDiscs

variable {n l : ℕ}

/-- The open box with given ends. -/
def box (lo hi : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ v, lo v < y v ∧ y v < hi v}

/-- Euclidean space mapped onto a box by arctangents of the coordinates. -/
noncomputable def arctanBox (lo hi : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun v ↦ lo v + (hi v - lo v) * (2⁻¹ + Real.pi⁻¹ * Real.arctan (x v))

/-- The disc mapped onto a box. -/
noncomputable def toBox (lo hi : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  arctanBox lo hi (OpenPartialHomeomorph.univUnitBall.symm y)

variable {lo hi : Fin n → ℝ}

theorem contDiff_arctanBox : ContDiff ℝ ∞ (arctanBox lo hi) :=
  contDiff_euclidean.2 fun v ↦ by
    show ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin n) ↦
      lo v + (hi v - lo v) * (2⁻¹ + Real.pi⁻¹ * Real.arctan (x v))
    exact contDiff_const.add (contDiff_const.mul (contDiff_const.add (contDiff_const.mul
      (Real.contDiff_arctan.comp
        (EuclideanSpace.proj (𝕜 := ℝ) v : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff))))

theorem contDiffOn_toBox : ContDiffOn ℝ ∞ (toBox lo hi) (ball 0 1) :=
  contDiff_arctanBox.comp_contDiffOn OpenPartialHomeomorph.contDiffOn_univUnitBall_symm

theorem arctanBox_mem (h : ∀ v, lo v < hi v) (x : EuclideanSpace ℝ (Fin n)) :
    arctanBox lo hi x ∈ box lo hi := fun v ↦ by
  have h₁ := Real.neg_pi_div_two_lt_arctan (x v)
  have h₂ := Real.arctan_lt_pi_div_two (x v)
  have hπ := Real.pi_pos
  have h₃ : -2⁻¹ < Real.pi⁻¹ * Real.arctan (x v) := by
    rw [inv_mul_eq_div, lt_div_iff₀ hπ]
    linarith
  have h₄ : Real.pi⁻¹ * Real.arctan (x v) < 2⁻¹ := by
    rw [inv_mul_eq_div, div_lt_iff₀ hπ]
    linarith
  have := sub_pos.2 (h v)
  show lo v < lo v + (hi v - lo v) * _ ∧ lo v + (hi v - lo v) * _ < hi v
  constructor <;> nlinarith

theorem injective_arctanBox (h : ∀ v, lo v < hi v) : Function.Injective (arctanBox lo hi) :=
  fun _ _ he ↦ PiLp.ext fun v ↦ Real.arctan_injective <|
      mul_left_cancel₀ (inv_ne_zero Real.pi_ne_zero)
    (add_left_cancel (mul_left_cancel₀ (sub_ne_zero.2 (h v).ne')
      (add_left_cancel (congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z v) he))))

theorem range_toBox (h : ∀ v, lo v < hi v) :
    toBox lo hi '' ball 0 1 = box lo hi := by
  refine subset_antisymm (image_subset_iff.2 fun y _ ↦ arctanBox_mem h _) fun z hz ↦ ?_
  let θ : Fin n → ℝ := fun v ↦ Real.pi * ((z v - lo v) / (hi v - lo v) - 2⁻¹)
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun v ↦ Real.tan (θ v)
  refine ⟨OpenPartialHomeomorph.univUnitBall x, ?_, ?_⟩
  · exact OpenPartialHomeomorph.univUnitBall.map_source (mem_univ x)
  · rw [toBox, OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ x)]
    refine PiLp.ext fun v ↦ ?_
    have hw := sub_pos.2 (h v)
    have hq₀ : 0 < (z v - lo v) / (hi v - lo v) := div_pos (sub_pos.2 (hz v).1) hw
    have hq₁ : (z v - lo v) / (hi v - lo v) < 1 := (div_lt_one hw).2 (by linarith [(hz v).2])
    have hπ := Real.pi_pos
    show lo v + (hi v - lo v) * (2⁻¹ + Real.pi⁻¹ * Real.arctan (Real.tan (θ v))) = z v
    rw [Real.arctan_tan (by simp only [θ]; nlinarith) (by simp only [θ]; nlinarith)]
    simp only [θ]
    field_simp
    ring

theorem injOn_toBox (h : ∀ v, lo v < hi v) : InjOn (toBox lo hi) (ball 0 1) := fun _ hx _ hy he ↦
  OpenPartialHomeomorph.univUnitBall.symm.injOn hx hy (injective_arctanBox h he)

/-- The slopes of the map onto a box in the coordinates. -/
noncomputable def slope (lo hi : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (v : Fin n) : ℝ :=
  (hi v - lo v) * Real.pi⁻¹ * (1 + x v ^ 2)⁻¹

theorem hasFDerivAt_arctanBox (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (arctanBox lo hi)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (Matrix.diagonal (slope lo hi x))) x := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro v
  rw [hasFDerivWithinAt_univ]
  let π : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj v
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y v) π x := π.hasFDerivAt
  refine ((((hp.arctan).const_mul Real.pi⁻¹).const_add 2⁻¹).const_mul
    (hi v - lo v)).const_add (lo v) |>.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp [π, slope, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  ring

/-- The derivative of the map of the disc onto the box. -/
noncomputable def toBoxDeriv (lo hi : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).symm (fderiv ℝ (toBox lo hi) y)

theorem toEuclideanCLM_toBoxDeriv (y : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (toBoxDeriv lo hi y) = fderiv ℝ (toBox lo hi) y :=
  StarAlgEquiv.apply_symm_apply _ _

theorem continuousOn_toBoxDeriv : ContinuousOn (toBoxDeriv lo hi) (ball 0 1) :=
  (LinearMap.continuous_of_finiteDimensional
    { toFun := fun L ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).symm L
      map_add' := map_add _
      map_smul' := fun r L ↦ map_smul _ r L }).comp_continuousOn
    (contDiffOn_toBox.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))

theorem det_toBoxDeriv_ne_zero (h : ∀ v, lo v < hi v) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) : (toBoxDeriv lo hi y).det ≠ 0 := by
  set x := OpenPartialHomeomorph.univUnitBall.symm y
  have hρ : HasFDerivAt (OpenPartialHomeomorph.univUnitBall.symm)
      (fderiv ℝ (OpenPartialHomeomorph.univUnitBall.symm) y) y :=
    ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := 1)).differentiableOn
      (by simp) |>.differentiableAt (isOpen_ball.mem_nhds hy)).hasFDerivAt
  have hd : fderiv ℝ (toBox lo hi) y =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (Matrix.diagonal (slope lo hi x))).comp
        (fderiv ℝ (OpenPartialHomeomorph.univUnitBall.symm) y) :=
    ((hasFDerivAt_arctanBox x).comp y hρ).fderiv
  have hσ : HasFDerivAt (OpenPartialHomeomorph.univUnitBall :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (fderiv ℝ (OpenPartialHomeomorph.univUnitBall) x) x :=
    ((OpenPartialHomeomorph.contDiff_univUnitBall (n := 1)).differentiable (by simp) x).hasFDerivAt
  have hid : (fderiv ℝ (OpenPartialHomeomorph.univUnitBall) x).comp
      (fderiv ℝ (OpenPartialHomeomorph.univUnitBall.symm) y) = ContinuousLinearMap.id ℝ _ :=
    (hσ.comp y hρ).unique ((hasFDerivAt_id y).congr_of_eventuallyEq
      ((isOpen_ball.eventually_mem hy).mono fun z hz ↦
        OpenPartialHomeomorph.univUnitBall.right_inv hz))
  have hdiag : (Matrix.diagonal (slope lo hi x)).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.2 fun v _ ↦ ne_of_gt ?_
    exact mul_pos (mul_pos (sub_pos.2 (h v)) (inv_pos.2 Real.pi_pos)) (by positivity)
  have hinj : Function.Injective (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
      (toBoxDeriv lo hi y)) := by
    rw [toEuclideanCLM_toBoxDeriv, hd]
    exact (injective_toEuclideanCLM hdiag).comp
      (Function.LeftInverse.injective (g := fderiv ℝ (OpenPartialHomeomorph.univUnitBall) x)
        fun w ↦ DFunLike.congr_fun hid w)
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  refine hv0 ?_
  have := hinj (a₁ := WithLp.toLp 2 v) (a₂ := 0) (by
    rw [map_zero]
    exact WithLp.ofLp_injective 2 ((Matrix.ofLp_toEuclideanCLM _ _).trans hv))
  simpa using congrArg WithLp.ofLp this

theorem toBoxDeriv_zero : toBoxDeriv lo hi 0 =
    Matrix.diagonal fun v ↦ (hi v - lo v) * Real.pi⁻¹ := by
  have hρ : HasFDerivAt (OpenPartialHomeomorph.univUnitBall.symm :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ContinuousLinearMap.id ℝ _) 0 := by
    have ha : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ (√(1 - ‖y‖ ^ 2))⁻¹) 0 :=
      ((differentiableAt_const _).sub (differentiableAt_id.norm_sq ℝ)).sqrt (by simp)
        |>.inv (by simp)
    have h₁ := ha.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin n)))
    refine (h₁.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
    · simp [OpenPartialHomeomorph.univUnitBall_symm_apply]
    · refine ContinuousLinearMap.ext fun w ↦ ?_
      simp
  refine (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).injective ?_
  show Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (toBoxDeriv lo hi 0) =
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) _
  rw [toEuclideanCLM_toBoxDeriv]
  refine (((hasFDerivAt_arctanBox (OpenPartialHomeomorph.univUnitBall.symm 0)).comp 0
    hρ).fderiv).trans ?_
  rw [ContinuousLinearMap.comp_id, OpenPartialHomeomorph.univUnitBall_symm_apply_zero]
  congr 1
  simp [slope]

/-- The matrices of a homotopy of framings for the map onto a box: first the derivative at the
centre is joined to the identity, and the point is moved out from the centre. -/
noncomputable def boxHomotopy (lo hi : Fin n → ℝ) :
    C(((Fin 1 × Disc n) × TopologicalSimplex l) × I, Matrix (Fin n) (Fin n) ℝ) :=
  ⟨fun q ↦ Matrix.diagonal (fun v ↦
      (1 - (q.2 : ℝ)) * ((hi v - lo v) * Real.pi⁻¹)⁻¹ + (q.2 : ℝ)) *
    toBoxDeriv lo hi ((q.2 : ℝ) • q.1.1.2.1), by
    refine (Continuous.matrix_diagonal (by fun_prop)).matrix_mul ?_
    exact continuousOn_toBoxDeriv.comp_continuous (by fun_prop)
      fun q ↦ smul_mem_unitBall q.1.1.2.2 q.2⟩

/-- A box inside the disc as a framed disc in it. -/
noncomputable def boxDisc (h : ∀ v, lo v < hi v) (hb : box lo hi ⊆ ball 0 1) :
    FramedEmbeddingFamily (unitBallManifold n) 1 l where
  toFun _ x _ := ⟨toBox lo hi x.1, hb (range_toBox h ▸ mem_image_of_mem _ x.2)⟩
  homotopy := boxHomotopy lo hi
  smooth _ := (IsSmoothAlongFibres.of_contDiffOn_fst (g := toBox lo hi) isOpen_ball
    contDiffOn_toBox fun _ hq ↦ hq.1).congr (isOpen_ball.prod isOpen_univ) fun q hq ↦ dif_pos hq.1
  injective _ a b he := Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
    (Subtype.ext (injOn_toBox h a.2.2 b.2.2 (congrArg Subtype.val he)))
  det_ne_zero q := by
    simp only [boxHomotopy, ContinuousMap.coe_mk, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun v _ ↦ ne_of_gt ?_)
      (det_toBoxDeriv_ne_zero h (smul_mem_unitBall q.1.1.2.2 q.2))
    have hd : 0 < ((hi v - lo v) * Real.pi⁻¹)⁻¹ :=
      inv_pos.2 (mul_pos (sub_pos.2 (h v)) (inv_pos.2 Real.pi_pos))
    rcases q.2.2.1.lt_or_eq with ht | ht
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 q.2.2.2) hd.le) ht
    · simpa [← ht] using hd
  homotopy_zero p := by
    simp only [boxHomotopy, ContinuousMap.coe_mk, Set.Icc.coe_zero, zero_smul, sub_zero, one_mul,
      add_zero, toBoxDeriv_zero, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun v ↦ inv_mul_cancel₀ ?_)
    exact mul_ne_zero (sub_ne_zero.2 (h v).ne') (inv_ne_zero Real.pi_ne_zero)
  homotopy_one i x s a := by
    have hev : (fun e ↦ discExtend (fun (x : Disc n) (_ : TopologicalSimplex l) ↦
        toBox lo hi x.1) (e, s)) =ᶠ[nhds x.1] toBox lo hi :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds x.2) fun e he ↦ dif_pos he
    rw [fibreDeriv, hev.fderiv_eq, ← toEuclideanCLM_toBoxDeriv, toEuclideanCLM_single]
    simp [boxHomotopy]
    rfl

theorem range_boxDisc (h : ∀ v, lo v < hi v) (hb : box lo hi ⊆ ball 0 1)
    (s : TopologicalSimplex l) :
    range (fun x : Disc n ↦ (((boxDisc h hb).toFun (0 : Fin 1) x s) :
      EuclideanSpace ℝ (Fin n))) = box lo hi := by
  rw [← range_toBox h, image_eq_range]
  rfl

end Canon.BallDiscs

namespace Canon.FramedEmbeddingFamily

variable {n c : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E}

/-- Finitely many disjoint open boxes in the discs of a framed embedding are the image of a framed
embedding of as many discs. -/
theorem exists_range_eq_boxes (j : FramedEmbeddingFamily M c 0) {m : ℕ} (t : Fin m → Fin c)
    (lo hi : Fin m → Fin n → ℝ) (h : ∀ a v, lo a v < hi a v)
    (hb : ∀ a, BallDiscs.box (lo a) (hi a) ⊆ ball 0 1)
    (hdis : ∀ a a', a ≠ a' → t a = t a' →
      Disjoint (BallDiscs.box (lo a) (hi a)) (BallDiscs.box (lo a') (hi a'))) :
    ∃ j' : FramedEmbeddingFamily M m 0,
      range (fun p : Fin m × Disc n ↦ j'.toFun p.1 p.2 base) =
        ⋃ a, (fun y ↦ j.toFun (t a) y base) '' {y | y.1 ∈ BallDiscs.box (lo a) (hi a)} := by
  let d : BallDiscs.Family n (SegalGamma.mk m) (SegalGamma.mk c) 0 :=
    { map := ⟨fun a ↦ some (t a)⟩
      disc := fun a _ ↦ BallDiscs.boxDisc (h a) (hb a)
      inside := fun _ _ _ _ _ _ ↦ trivial
      disjoint := fun a a' _ _ hne he x y s heq ↦
        disjoint_left.1 (hdis a a' hne (Option.some_injective _ he))
          ((BallDiscs.range_boxDisc (h a) (hb a) s).subset ⟨x, rfl⟩)
          ((BallDiscs.range_boxDisc (h a') (hb a') s).subset ⟨y, (congrArg Subtype.val heq).symm⟩) }
  refine ⟨compose j d fun a ↦ Option.some_ne_none _, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨⟨a, x⟩, rfl⟩
    exact mem_iUnion.2 ⟨a, _, (BallDiscs.range_boxDisc (h a) (hb a) base).subset ⟨x, rfl⟩, rfl⟩
  · intro p hp
    obtain ⟨a, y, hy, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨x, hx⟩ := (BallDiscs.range_boxDisc (h a) (hb a) (l := 0) base).symm.subset hy
    exact ⟨(a, x), congrArg (fun z ↦ j.toFun (t a) z base) (Subtype.ext hx)⟩

end Canon.FramedEmbeddingFamily
