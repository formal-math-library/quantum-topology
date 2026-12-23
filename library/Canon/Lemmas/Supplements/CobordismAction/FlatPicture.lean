import Canon.Lemmas.Bordism.Higher.FlatFamily
import Canon.Lemmas.Supplements.CobordismAction.PictureBord

/-!
# Flat bordisms with straight pictures

A flat bordism of dimension three is a part of `ℝ³` with times and positions, framed by the
coordinates.  This file gives it pictures that change each coordinate of `ℝ³` by itself, so that
the strands are parallel to the last axis; the paths of matrices are straight.

## Main definitions

* `Supplements.IsStraightPicture`: the conditions on the functions of such a picture.
* `Supplements.straightPicture`: the picture.
* `Supplements.flatTuple`: the flat bordism with its picture.
-/

open scoped ContDiff Matrix Topology
open CategoryTheory Opposite Bundle HigherBord HigherFusion

noncomputable section

namespace Supplements

/-- The straight path from a matrix to the identity. -/
def matrixLine (A : Matrix (Fin 3) (Fin 3) ℝ) : C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ) :=
  ⟨fun t => (1 - (t : ℝ)) • A + (t : ℝ) • 1, by fun_prop⟩

/-- The straight path depends continuously on its beginning. -/
theorem continuous_matrixLine : Continuous matrixLine :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (by
      change Continuous fun p : Matrix (Fin 3) (Fin 3) ℝ × unitInterval =>
        (1 - (p.2 : ℝ)) • p.1 + (p.2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      fun_prop)

variable {r l : ℕ} {k : Fin 3 → ℕ} {J : Cell} {θ : Fin (l + 1) →o Fin (J.dim + 1)}
  {I : ∀ i : Fin 3, IntSimplex (k i) l} {τ : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Fin 3 → ℝ}
  {D : Set ((Fin 3 → ℝ) × ExtSimplex l)} {p : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Fin r → ℝ}
  {g : Ambient r 3 l → Fin 3 → ℝ} {φ : Fin 3 → ℝ × (Fin (l + 1) → ℝ) → ℝ} {U : Set (SpacePoint l)}

/-- The map of `ℝ³` that changes each coordinate by a function, which may depend on parameters. -/
def coordinateMap (φ : Fin 3 → ℝ × (Fin (l + 1) → ℝ) → ℝ)
    (q : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ)) : Fin 3 → ℝ :=
  fun i => φ i (q.1 i, q.2)

/-- The derivatives of the functions of one coordinate. -/
def coordinateSlope (φ : Fin 3 → ℝ × (Fin (l + 1) → ℝ) → ℝ)
    (q : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ)) : Fin 3 → ℝ :=
  fun i => fderiv ℝ (φ i) (q.1 i, q.2) (1, 0)

/-- The image of a point with a parameter, with the parameter moved along an operator. -/
def coordinateTarget (θ : Fin (l + 1) →o Fin (J.dim + 1)) (φ : Fin 3 → ℝ × (Fin (l + 1) → ℝ) → ℝ)
    (q : SpacePoint l) : SpacePoint J.dim :=
  (coordinateMap φ (q.1, q.2.1), ExtSimplex.map θ q.2)

/-- The functions `φ` of one coordinate each give a picture to the cell `J` on the open set `U` of
points of a flat bordism with the times `τ`. -/
structure IsStraightPicture (J : Cell) (θ : Fin (l + 1) →o Fin (J.dim + 1))
    (I : ∀ i : Fin 3, IntSimplex (k i) l) (τ : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Fin 3 → ℝ)
    (D : Set ((Fin 3 → ℝ) × ExtSimplex l)) (φ : Fin 3 → ℝ × (Fin (l + 1) → ℝ) → ℝ)
    (U : Set (SpacePoint l)) : Prop where
  /-- The functions are smooth. -/
  smooth : ∀ i, ContDiff ℝ ∞ (φ i)
  /-- The set of the strands is open. -/
  isOpen : IsOpen U
  /-- The image lies in the region of strands. -/
  mapsTo : ∀ q ∈ timeDomain I τ D ∩ U, coordinateTarget θ φ q ∈ J.tubeSpace
  /-- The first two functions are increasing. -/
  slope_pos : ∀ q ∈ timeDomain I τ D ∩ U, ∀ i ≠ 2, 0 < coordinateSlope φ (q.1, q.2.1) i
  /-- The height does not decrease. -/
  slope_nonneg : ∀ q ∈ timeDomain I τ D ∩ U, 0 ≤ coordinateSlope φ (q.1, q.2.1) 2
  /-- The height rests only over an interval of the cell. -/
  rest : ∀ q ∈ timeDomain I τ D ∩ U, coordinateSlope φ (q.1, q.2.1) 2 = 0 →
    J.InSlab 2 (coordinateTarget θ φ q)
  /-- The strands avoid the cuts in the first two directions. -/
  avoids : ∀ q ∈ timeDomain I τ D ∩ U, ∀ i ≠ 2, ∀ j,
    ¬ ((I i).a j q.2 ≤ τ (q.1, q.2.1) i ∧ τ (q.1, q.2.1) i ≤ (I i).b j q.2)
  /-- The strands cross the cuts in the last direction over an interval of the cell, with a constant
  height. -/
  cut : ∀ q ∈ timeDomain I τ D ∩ U, ∀ j,
    (I 2).a j q.2 ≤ τ (q.1, q.2.1) 2 → τ (q.1, q.2.1) 2 ≤ (I 2).b j q.2 →
      J.InSlab 2 (coordinateTarget θ φ q) ∧
      (∀ v, fderiv ℝ τ (q.1, q.2.1) (v, 0) 2 = 0 → coordinateSlope φ (q.1, q.2.1) 2 * v 2 = 0) ∧
      ∀ w : Fin 3 → ℝ, ∃ v, fderiv ℝ τ (q.1, q.2.1) (v, 0) 2 = 0 ∧ v 0 = w 0 ∧ v 1 = w 1
  /-- Next to the strands the image lies over intervals of the first two directions. -/
  collapse : ∀ q ∈ timeDomain I τ D ∩ closure U, q ∉ U →
    coordinateTarget θ φ q ∈ boxFamily J.I ∧
      (J.InSlab 0 (coordinateTarget θ φ q) ∨ J.InSlab 1 (coordinateTarget θ φ q))

/-- The functions give a picture on part of the points, with intervals selected among those of the
bordism. -/
theorem IsStraightPicture.mono (h : IsStraightPicture J θ I τ D φ U) {k' : Fin 3 → ℕ}
    (e : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) {D' : Set ((Fin 3 → ℝ) × ExtSimplex l)}
    (hD : D' ⊆ D) : IsStraightPicture J θ (fun i => (I i).reindex (e i)) τ D' φ U := by
  have hT : timeDomain (fun i => (I i).reindex (e i)) τ D' ⊆ timeDomain I τ D :=
    fun _ hq => ⟨hD hq.1, boxFamily_reindex_subset I e hq.2⟩
  exact ⟨h.smooth, h.isOpen, fun q hq => h.mapsTo q ⟨hT hq.1, hq.2⟩,
    fun q hq => h.slope_pos q ⟨hT hq.1, hq.2⟩, fun q hq => h.slope_nonneg q ⟨hT hq.1, hq.2⟩,
    fun q hq => h.rest q ⟨hT hq.1, hq.2⟩,
    fun q hq i hi j => h.avoids q ⟨hT hq.1, hq.2⟩ i hi (e i j),
    fun q hq j => h.cut q ⟨hT hq.1, hq.2⟩ (e 2 j), fun q hq => h.collapse q ⟨hT hq.1, hq.2⟩⟩

/-- The place of a point of `ℝ³` in a flat bordism in `ℝ^∞`. -/
def flatPlace (τ : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Fin 3 → ℝ)
    (p : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Fin r → ℝ) (q : SpacePoint l) : TotalInf 3 l :=
  (extendZero r (p (q.1, q.2.1)), flatTime τ q)

/-- The point of a straight picture over a point of `ℝ³`. -/
def straightPoint (τ : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Fin 3 → ℝ)
    (p : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Fin r → ℝ) (φ : Fin 3 → ℝ × (Fin (l + 1) → ℝ) → ℝ)
    (q : SpacePoint l) : PicturePoint l :=
  (flatPlace τ p q, coordinateMap φ (q.1, q.2.1),
    matrixLine (Matrix.diagonal (coordinateSlope φ (q.1, q.2.1))))

/-- The picture of a flat bordism that changes the coordinates by functions. -/
def straightPicture (I : ∀ i : Fin 3, IntSimplex (k i) l)
    (τ : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Fin 3 → ℝ) (D : Set ((Fin 3 → ℝ) × ExtSimplex l))
    (p : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Fin r → ℝ) (φ : Fin 3 → ℝ × (Fin (l + 1) → ℝ) → ℝ)
    (U : Set (SpacePoint l)) : Set (PicturePoint l) :=
  straightPoint τ p φ '' (timeDomain I τ D ∩ U)

section Matrix

/-- A straight path begins with its matrix. -/
theorem matrixLine_zero (A : Matrix (Fin 3) (Fin 3) ℝ) : matrixLine A 0 = A := by
  change (1 - (0 : ℝ)) • A + (0 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = A
  simp

/-- A straight path ends at the identity. -/
theorem matrixLine_one (A : Matrix (Fin 3) (Fin 3) ℝ) : matrixLine A 1 = 1 := by
  change (1 - (1 : ℝ)) • A + (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1
  simp

/-- The determinant of a diagonal matrix on its straight way to the identity. -/
theorem det_matrixLine_diagonal (a : Fin 3 → ℝ) (t : unitInterval) :
    (matrixLine (Matrix.diagonal a) t).det = ∏ i, ((1 - (t : ℝ)) * a i + t) := by
  have : matrixLine (Matrix.diagonal a) t = Matrix.diagonal fun i => (1 - (t : ℝ)) * a i + t := by
    change (1 - (t : ℝ)) • Matrix.diagonal a + (t : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = _
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul,
      Matrix.diagonal_add]
    congr 1
    funext i
    simp
  rw [this, Matrix.det_diagonal]

/-- The matrix at a point of a straight picture multiplies each coordinate by a slope. -/
theorem mulVec_straightPoint (q : SpacePoint l) (v : Fin 3 → ℝ) (i : Fin 3) :
    ((straightPoint τ p φ q).2.2 0 *ᵥ v) i = coordinateSlope φ (q.1, q.2.1) i * v i := by
  change (matrixLine _ 0 *ᵥ v) i = _
  rw [matrixLine_zero, Matrix.mulVec_diagonal]

end Matrix

section Coordinates

/-- The functions together are smooth. -/
theorem contDiff_coordinateMap (h : ∀ i, ContDiff ℝ ∞ (φ i)) : ContDiff ℝ ∞ (coordinateMap φ) :=
  contDiff_pi.2 fun i => (h i).comp (((contDiff_apply ℝ ℝ i).comp contDiff_fst).prodMk contDiff_snd)

/-- The derivatives of the functions are continuous. -/
theorem continuous_coordinateSlope (h : ∀ i, ContDiff ℝ ∞ (φ i)) : Continuous (coordinateSlope φ) :=
  continuous_pi fun i => (((h i).continuous_fderiv (by simp)).comp
    (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)).clm_apply continuous_const

/-- The image depends continuously on the point. -/
theorem continuous_coordinateTarget (h : ∀ i, ContDiff ℝ ∞ (φ i)) :
    Continuous (coordinateTarget (J := J) θ φ) :=
  ((contDiff_coordinateMap h).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).prodMk
      ((ExtSimplex.continuous_map θ).comp continuous_snd)

/-- The derivative of the functions together in a direction of `ℝ³`. -/
theorem fderiv_coordinateMap (h : ∀ i, ContDiff ℝ ∞ (φ i))
    (q : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ)) (v : Fin 3 → ℝ) :
    fderiv ℝ (coordinateMap φ) q (v, 0) = Matrix.diagonal (coordinateSlope φ q) *ᵥ v := by
  funext i
  let b : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) →L[ℝ] ℝ × (Fin (l + 1) → ℝ) :=
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (ContinuousLinearMap.snd ℝ _ _)
  have h₁ : HasFDerivAt (fun q => φ i (b q)) _ q :=
    (((h i).differentiable (by simp)) (b q)).hasFDerivAt.comp q b.hasFDerivAt
  have h₂ := DFunLike.congr_fun (hasFDerivAt_pi'.1
    ((contDiff_coordinateMap h).differentiable (by simp) q).hasFDerivAt i |>.unique h₁) (v, 0)
  rw [Matrix.mulVec_diagonal]
  refine Eq.trans h₂ ?_
  change fderiv ℝ (φ i) (q.1 i, q.2) (v i, 0) = fderiv ℝ (φ i) (q.1 i, q.2) (1, 0) * v i
  rw [show ((v i, 0) : ℝ × (Fin (l + 1) → ℝ)) = v i • (1, 0) by simp, map_smul, smul_eq_mul,
    mul_comm]

end Coordinates

section Reading

/-- The first coordinates of a vector extended by zero. -/
theorem headPoint_extendZero (x : Fin r → ℝ) (t : (Fin 3 → ℝ) × ExtSimplex l) :
    headPoint r ((extendZero r x, t) : TotalInf 3 l) = Total.toAmbient (x, t) :=
  Prod.ext (funext fun i => by simp [headPoint, Total.toAmbient, extendZero]) rfl

/-- The first coordinates of a tangent vector extended by zero. -/
theorem headVector_extendZero (x : Fin r → ℝ) (t : Fin 3 → ℝ) :
    headVector l r (extendZero r x, t) = (x, t, 0) :=
  Prod.ext (funext fun i => by simp [headVector, extendZero]) rfl

/-- The point of `ℝ³` read from a place in `ℝ^∞`. -/
def readPoint (g : Ambient r 3 l → Fin 3 → ℝ) (x : TotalInf 3 l) : SpacePoint l :=
  (g (headPoint r x), x.2.2)

/-- The reading is continuous. -/
theorem continuous_readPoint (h : Continuous g) : Continuous (readPoint g) :=
  (h.comp (Total.continuous_toAmbient.comp (continuous_headTotal r))).prodMk continuous_snd.snd

/-- A point of a flat bordism is read from its place. -/
theorem readPoint_flatPlace (hp : IsPositionMap I τ D p g) {q : SpacePoint l}
    (hq : q ∈ timeDomain I τ D) : readPoint g (flatPlace τ p q) = q :=
  Prod.ext ((congrArg g (headPoint_extendZero _ _)).trans (hp.read q hq)) rfl

/-- The points of a flat bordism have different places. -/
theorem injOn_flatPlace (hp : IsPositionMap I τ D p g) :
    Set.InjOn (flatPlace τ p) (timeDomain I τ D) :=
  fun _ hq _ hq' h => (readPoint_flatPlace hp hq).symm.trans
    ((congrArg (readPoint g) h).trans (readPoint_flatPlace hp hq'))

end Reading

namespace IsStraightPicture

variable (h : IsTimeMap I τ D) (hp : IsPositionMap I τ D p g)
  (hφ : IsStraightPicture J θ I τ D φ U)

include hφ

/-- A straight picture is smooth. -/
theorem isSmoothPictureAt {q : SpacePoint l} (hq : q ∈ timeDomain I τ D ∩ U) :
    IsSmoothPictureAt (StrSimplex.flat h hp).graphInf (straightPicture I τ D p φ U)
      (straightPoint τ p φ q) := by
  have hg := continuous_readPoint hp.smooth_read.continuous
  refine ⟨r, fun e => coordinateMap φ (g e, e.2.2), fun x => matrixLine (Matrix.diagonal
    (coordinateSlope φ ((readPoint g x).1, (readPoint g x).2.1))), ?_, ?_, ?_, ?_⟩
  · exact .of_forall fun e => ((contDiff_coordinateMap hφ.smooth).comp
      (hp.smooth_read.prodMk contDiff_snd.snd)).contDiffAt
  · exact (continuous_matrixLine.comp ((continuous_coordinateSlope hφ.smooth).comp (hg.fst.prodMk
      (continuous_subtype_val.comp hg.snd))).matrix_diagonal).continuousAt
  · filter_upwards [hg.continuousAt.eventually (hφ.isOpen.mem_nhds
      ((congrArg (· ∈ U) (readPoint_flatPlace hp hq.1)).mpr hq.2))]
    rintro _ hx ⟨w, hw, rfl⟩ u
    rw [StrSimplex.graphInf_flat] at hw
    obtain ⟨q', hq', v, rfl⟩ := hw
    have e : readPoint g (flatPlace τ p q') = q' := readPoint_flatPlace hp hq'
    change readPoint g (flatPlace τ p q') ∈ U at hx
    change (flatPlace τ p q', u) ∈ _ ↔ u = (coordinateMap φ ((readPoint g (flatPlace τ p q')).1,
      (readPoint g (flatPlace τ p q')).2.1), matrixLine (Matrix.diagonal (coordinateSlope φ
        ((readPoint g (flatPlace τ p q')).1, (readPoint g (flatPlace τ p q')).2.1))))
    rw [e] at hx ⊢
    constructor
    · rintro ⟨q'', hq'', hqq⟩
      obtain rfl := injOn_flatPlace hp hq''.1 hq' (congrArg Prod.fst hqq)
      exact (congrArg Prod.snd hqq).symm
    · rintro rfl
      exact ⟨q', ⟨hq', hx⟩, rfl⟩
  · intro w hw hwz
    rw [StrSimplex.graphInf_flat] at hw
    obtain ⟨q', hq', v, rfl⟩ := hw
    obtain rfl := injOn_flatPlace hp hq' hq.1 hwz
    have h₁ : HasFDerivAt (fun e : Ambient r 3 l => coordinateMap φ (g e, e.2.2)) _
        (p (q'.1, q'.2.1), τ (q'.1, q'.2.1), q'.2.1) :=
      ((contDiff_coordinateMap hφ.smooth).differentiable (by simp) _).hasFDerivAt.comp _
        (((hp.smooth_read.differentiable (by simp)) _).hasFDerivAt.prodMk
          (hasFDerivAt_snd.comp _ hasFDerivAt_snd))
    change fderiv ℝ (fun e : Ambient r 3 l => coordinateMap φ (g e, e.2.2))
      (headPoint r ((extendZero r (p (q'.1, q'.2.1)), flatTime τ q') : TotalInf 3 l))
        (headVector l r (extendZero r (fderiv ℝ p (q'.1, q'.2.1) (v, 0)),
          fderiv ℝ τ (q'.1, q'.2.1) (v, 0))) =
      matrixLine (Matrix.diagonal (coordinateSlope φ (q'.1, q'.2.1))) 0 *ᵥ v
    rw [headPoint_extendZero, headVector_extendZero, matrixLine_zero,
      ← fderiv_coordinateMap hφ.smooth]
    refine (DFunLike.congr_fun h₁.fderiv _).trans ?_
    change fderiv ℝ (coordinateMap φ) (g (p (q'.1, q'.2.1), τ (q'.1, q'.2.1), q'.2.1), q'.2.1)
      (fderiv ℝ g (p (q'.1, q'.2.1), τ (q'.1, q'.2.1), q'.2.1)
        (fderiv ℝ p (q'.1, q'.2.1) (v, 0), fderiv ℝ τ (q'.1, q'.2.1) (v, 0), 0), 0) = _
    rw [hp.fderiv_read h hq', hp.read q' hq']

/-- A straight picture is a picture. -/
theorem isPicture : IsPicture J θ I (StrSimplex.flat h hp).graphInf
    (straightPicture I τ D p φ U) where
  support := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨flatPoint τ p q 0, StrSimplex.graphInf_flat h hp ▸ ⟨q, hq.1, 0, rfl⟩, rfl⟩
  smooth := by
    rintro _ ⟨q, hq, rfl⟩
    exact isSmoothPictureAt h hp hφ hq
  mapsTo := by
    rintro _ ⟨q, hq, rfl⟩
    exact hφ.mapsTo q hq
  det_pos := by
    rintro _ ⟨q, hq, rfl⟩ t ht
    refine (det_matrixLine_diagonal _ t).symm ▸ Finset.prod_pos fun i _ => ?_
    have h0 : 0 ≤ coordinateSlope φ (q.1, q.2.1) i := by
      by_cases hi : i = 2
      · exact hi ▸ hφ.slope_nonneg q hq
      · exact (hφ.slope_pos q hq i hi).le
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) h0) ht
  path_one := by
    rintro _ ⟨q, hq, rfl⟩
    exact matrixLine_one _
  submersion := by
    rintro _ ⟨q, hq, rfl⟩ w
    have h₀ := hφ.slope_pos q hq
    refine ⟨fun i => w i / coordinateSlope φ (q.1, q.2.1) i, ?_, ?_⟩
    · rw [mulVec_straightPoint, mul_div_cancel₀ _ (h₀ 0 (by decide)).ne']
    · rw [mulVec_straightPoint, mul_div_cancel₀ _ (h₀ 1 (by decide)).ne']
  singular := by
    rintro _ ⟨q, hq, rfl⟩ hdet
    have h₀ := hφ.slope_pos q hq
    have h₂ : coordinateSlope φ (q.1, q.2.1) 2 = 0 := by
      have h₁ : (Matrix.diagonal (coordinateSlope φ (q.1, q.2.1))).det = 0 :=
        (congrArg Matrix.det (matrixLine_zero _)).symm.trans hdet
      rw [Matrix.det_diagonal, Fin.prod_univ_three] at h₁
      exact (mul_eq_zero.1 h₁).resolve_left
        (mul_pos (h₀ 0 (by decide)) (h₀ 1 (by decide))).ne'
    refine ⟨hφ.rest q hq h₂, fun v => ?_⟩
    rw [mulVec_straightPoint, h₂, zero_mul]
  avoids := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨fun ⟨j, hj⟩ => hφ.avoids q hq 0 (by decide) j hj,
      fun ⟨j, hj⟩ => hφ.avoids q hq 1 (by decide) j hj⟩
  cut := by
    rintro _ ⟨q, hq, rfl⟩ ⟨j, hj⟩
    have h₀ := hφ.slope_pos q hq
    obtain ⟨h₁, h₂, h₃⟩ := hφ.cut q hq j hj.1 hj.2
    refine ⟨h₁, fun w hw hwz h₄ => ?_, fun u => ?_⟩
    · rw [StrSimplex.graphInf_flat] at hw
      obtain ⟨q', hq', v, rfl⟩ := hw
      obtain rfl := injOn_flatPlace hp hq' hq.1 hwz
      rw [mulVec_straightPoint]
      exact h₂ v h₄
    · obtain ⟨v, hv, hv₀, hv₁⟩ := h₃ fun i => u i / coordinateSlope φ (q.1, q.2.1) i
      refine ⟨flatPoint τ p q v, StrSimplex.graphInf_flat h hp ▸ ⟨q, hq.1, v, rfl⟩, rfl, hv, ?_, ?_⟩
      · rw [mulVec_straightPoint]
        change _ * v 0 = _
        rw [hv₀, mul_div_cancel₀ _ (h₀ 0 (by decide)).ne']
      · rw [mulVec_straightPoint]
        change _ * v 1 = _
        rw [hv₁, mul_div_cancel₀ _ (h₀ 1 (by decide)).ne']
  collapse := by
    rintro _ ⟨w, hw, rfl⟩ hoff O hO hslab
    rw [StrSimplex.graphInf_flat] at hw
    obtain ⟨q, hq, v, rfl⟩ := hw
    have hqU : q ∉ U := fun hqU => hoff _ ⟨q, ⟨hq, hqU⟩, rfl⟩ rfl
    have hV : ∀ᶠ q' in 𝓝 q, q' ∈ U → coordinateTarget θ φ q' ∈ O := by
      by_cases hc : q ∈ closure U
      · obtain ⟨h₁, h₂⟩ := hφ.collapse q ⟨hq, hc⟩ hqU
        exact ((continuous_coordinateTarget hφ.smooth).continuousAt.eventually
          (hO.mem_nhds (hslab _ h₁ h₂))).mono fun _ h _ => h
      · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with q' hq' hU
        exact absurd (subset_closure hU) hq'
    rw [← readPoint_flatPlace hp hq] at hV
    filter_upwards [(continuous_readPoint hp.smooth_read.continuous).continuousAt.eventually hV]
    rintro _ hx _ ⟨q', hq', rfl⟩ rfl
    exact (congrArg (fun q' => q' ∈ U → coordinateTarget θ φ q' ∈ O)
      (readPoint_flatPlace hp hq'.1)).mp hx hq'.2

end IsStraightPicture

end Supplements
