/-
Regular data on the solid torus of a filling.
-/
import Canon.Lemmas.Manifold.Orientation.GlobalFrame
import Canon.Lemmas.SeibergWitten.Cylinder.FrameScale
import Canon.Lemmas.SeibergWitten.SolidTorus.Cigar
import Canon.Lemmas.SeibergWitten.SolidTorus.End.ClosedForm
import Canon.Lemmas.SeibergWitten.SolidTorus.End.NonDegenerate
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SolidTorusPieceCover
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.DatumExists.EndCoord

/-!
# Regular data on a solid torus

For coordinates `A` of the end of the solid torus of a filling and every strength `r` the model
solid torus of strength `r / κ ^ 2`, carried over by the cover and multiplied by the scale `κ`,
is a regular datum whose coordinates of the end are `A`: the frame is `κ` times the end frame,
the field the core field, the form `r + K` along the core, one for all structures, and the
reference the vortex of degree zero.  The period of its class on the core is the inverse of the
turn of `A` about the core.

## Main definitions

* `SeibergWitten.TorsionSide.cigar`: the metric factor.
* `SeibergWitten.TorsionSide.TorusFilling.capPreData`,
  `SeibergWitten.TorsionSide.TorusFilling.capData`: the datum.

## Main results

* `SeibergWitten.TorsionSide.TorusFilling.mfderiv_endMap_capFrame`: the coordinate fields.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Function Module Quaternion Manifold MeasureTheory AlgebraicTopology CircleLattice
open SeibergWitten.SolidTorus SeibergWitten.Cylinder

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] finrank_real_complex_fact'

/-! ### The metric factor -/

/-- A metric factor of a cigar. -/
def cigar : ℝ → ℝ :=
  exists_cigar.choose

theorem contDiff_cigar : ContDiff ℝ ∞ cigar :=
  exists_cigar.choose_spec.1

theorem cigar_pos : ∀ σ, 0 ≤ σ → 0 < cigar σ :=
  exists_cigar.choose_spec.2.1

theorem exists_cigar_le : ∃ L, ∀ σ, 0 ≤ σ → cigar σ ≤ L :=
  exists_cigar.choose_spec.2.2.1

theorem tendsto_integral_cigar :
    Tendsto (fun T => ∫ τ in (0 : ℝ)..T, cigar τ) atTop atTop :=
  exists_cigar.choose_spec.2.2.2.1

theorem cigar_eq_inv : ∀ σ, 2 ≤ σ → cigar σ = σ⁻¹ := fun σ hσ =>
  (exists_cigar.choose_spec.2.2.2.2.1 σ hσ).1

theorem gaussCurvature_cigar_nonneg : ∀ σ, 0 ≤ σ → 0 ≤ gaussCurvature cigar σ :=
  exists_cigar.choose_spec.2.2.2.2.2

namespace TorusFilling

variable {E N : TorusManifold} (f : TorusFilling E N) {A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}

/-! ### The model in the coordinates -/

variable (A) in
/-- The frame of the model. -/
abbrev capModelFrame : Fin 3 → f.solidPiece.Field :=
  pieceFrame (𝓡 3) (f.capCover A) cigar (capTwist A)

variable (A) in
/-- The field of the model. -/
abbrev capField : f.solidPiece.Field :=
  pieceField (𝓡 3) (f.capCover A) cigar (capTwist A)

variable (A) in
/-- The frame: `κ` times that of the model. -/
abbrev capFrame : Fin 3 → f.solidPiece.Field :=
  scaledFrame (capScale A) (f.capModelFrame A)

variable (A) in
/-- The exhaustion: that of the model divided by `κ`. -/
def capExhaustion (x : f.solidPiece.carrier) : ℝ :=
  (capScale A)⁻¹ * pieceExhaustion (f.capCover A) x

section

variable (hA : IsCapCoordinates A)
include hA

theorem isLocalFrameOn_capModelFrame :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f.capModelFrame A) univ :=
  (f.isSolidTorusCover_capCover hA).isLocalFrameOn_pieceFrame contDiff_cigar cigar_pos

theorem isLocalFrameOn_capFrame :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f.capFrame A) univ :=
  isLocalFrameOn_scaledFrame (f.isLocalFrameOn_capModelFrame hA) hA.capScale_pos.ne'

/-- The perturbation: `r + K` along the core in the frame of the model, at the strength
`r / κ ^ 2`. -/
def capForm (r : ℝ) : f.solidPiece.TwoForm :=
  pieceForm contDiff_cigar cigar_pos (capTwist A) (r / capScale A ^ 2)
    (f.isLocalFrameOn_capModelFrame hA)

omit hA in
variable (A) in
/-- The reference: `κ` times the vortex of degree zero. -/
def capReference (r : ℝ) : f.solidPiece.carrier → ℍ[ℝ] × (Fin 3 → ℝ) :=
  capScale A • pieceReference (f.capCover A) contDiff_cigar cigar_pos (capTwist A)
    (r / capScale A ^ 2)

/-- **The coordinates carry the coordinate fields to the turned frame.** -/
theorem mfderiv_endMap_capFrame (i : Fin f.solidPiece.numEnds) {y : Fin 3 → ℝ} (hy : 0 < y 2)
    (k : Fin 3) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (f.solidPiece.endMap i A) y (Pi.single k 1) =
      flatField (f.isLocalFrameOn_capFrame hA) (f.capField A) k
        (f.solidPiece.endMap i A y) := by
  have hκ := hA.capScale_pos
  have hΦ := f.isSolidTorusCover_capCover hA
  set u : (Fin 3 → ℝ) → Fin 3 → ℝ := fun z => capScale A • z + Pi.single 2 (Real.log 2)
  have hu : HasFDerivAt u (capScale A • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) y :=
    ((hasFDerivAt_id y).const_smul (capScale A)).add_const _
  have hev : f.solidPiece.endMap i A =ᶠ[𝓝 y] (f.capCover A ∘ endMap (capTwist A)) ∘ u := by
    filter_upwards [(isOpen_Ioi.preimage (continuous_apply 2)).mem_nhds hy] with z hz
    exact (f.capCover_endMap hA i (le_of_lt hz)).symm
  have hg : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (f.capCover A ∘ endMap (capTwist A)) (u y) :=
    (hΦ.mdifferentiableAt _).comp (u y)
      (contDiff_endMap.differentiable (n := 1) one_ne_zero (u y)).mdifferentiableAt
  refine (DFunLike.congr_fun hev.mfderiv_eq _).trans ((mfderiv_comp_apply y hg
    hu.differentiableAt.mdifferentiableAt _).trans ?_)
  rw [mfderiv_eq_fderiv, hu.fderiv]
  refine (map_smul _ (capScale A) _).trans ((congrArg (capScale A • ·)
    (hΦ.mfderiv_endMap contDiff_cigar cigar_pos (he := f.isLocalFrameOn_capModelFrame hA)
      cigar_eq_inv (by simp [u]; positivity) k)).trans ?_)
  refine Eq.trans ?_ (congrArg (fun x => (flatField (f.isLocalFrameOn_capFrame hA)
    (f.capField A) k x : EuclideanSpace ℝ (Fin 3))) (f.capCover_endMap hA i hy.le))
  exact (congrFun (flatField_scaledFrame (he := f.isLocalFrameOn_capModelFrame hA)
    (he' := f.isLocalFrameOn_capFrame hA) (u := f.capField A) hκ k) _).symm

/-- The exhaustion in the coordinates. -/
theorem capExhaustion_endMap (i : Fin f.solidPiece.numEnds) {y : Fin 3 → ℝ} (hy : 0 ≤ y 2) :
    f.capExhaustion A (f.solidPiece.endMap i A y) = y 2 := by
  have hκ := hA.capScale_pos
  rw [← f.capCover_endMap hA i hy, capExhaustion,
    (f.isSolidTorusCover_capCover hA).pieceExhaustion_endMap (by simp; positivity)]
  simp [inv_mul_cancel_left₀ hκ.ne']

/-- Where it is positive the coordinates cover. -/
theorem exists_endMap_of_capExhaustion_pos (i : Fin f.solidPiece.numEnds)
    {x : f.solidPiece.carrier} (hx : 0 < f.capExhaustion A x) :
    ∃ y : Fin 3 → ℝ, 0 < y 2 ∧ f.solidPiece.endMap i A y = x := by
  have hκ := hA.capScale_pos
  have hx' : 0 < pieceExhaustion (f.capCover A) x :=
    (mul_pos_iff_of_pos_left (inv_pos.2 hκ)).1 hx
  obtain ⟨u, hu, rfl⟩ := (f.isSolidTorusCover_capCover hA).exists_endMap_eq_of_pos
    (s := capTwist A) hx'
  refine ⟨(capScale A)⁻¹ • (u - Pi.single 2 (Real.log 2)), ?_, ?_⟩
  · simp [hκ, hu]
  · rw [← f.capCover_endMap hA i (by simp [hκ, hu.le, mul_nonneg_iff_of_pos_left]), smul_smul,
      mul_inv_cancel₀ hκ.ne', one_smul, sub_add_cancel]

/-- The angular form of a map which turns with the core, on the frame. -/
theorem angularForm_capFrame {F : f.solidPiece.carrier → ℂ}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F)
    (hFw : ∀ w, F (f.capCover A w) = turn (A (Pi.single 0 1) 0 / capScale A * w 0))
    (x : f.solidPiece.carrier) (j : Fin 3) :
    angularForm (𝓡 3) F x (fun _ => f.capFrame A j x) =
      A (Pi.single 0 1) 0 * direction (f.isLocalFrameOn_capFrame hA) (f.capField A) x j := by
  have hκ := hA.capScale_pos
  have hΦ := f.isSolidTorusCover_capCover hA
  obtain ⟨w, rfl⟩ := hΦ.surjective x
  set v : Fin 3 → ℝ := capScale A • (endFrame cigar (capTwist A) j w : Fin 3 → ℝ)
  have hv : f.capFrame A j (f.capCover A w) =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (f.capCover A) w v := by
    rw [map_smul]
    exact congrArg (capScale A • ·) (hΦ.coverField_apply (periodic_endFrame j) w)
  set ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ := (A (Pi.single 0 1) 0 / capScale A) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
  rw [show (fun _ : Fin 1 => f.capFrame A j (f.capCover A w)) =
      ![mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (f.capCover A) w v] from
    funext fun l => by fin_cases l; exact hv]
  refine (angularForm_comp_mfderiv (hF.mdifferentiableAt (by simp))
    (hΦ.mdifferentiableAt w) v).trans ?_
  rw [show F ∘ f.capCover A = fun z => turn (ℓ z) from funext fun z => by
    rw [comp_apply, hFw]
    rfl]
  refine (Manifold.angularForm_exp_apply 𝓘(ℝ, Fin 3 → ℝ)
    ℓ.differentiableAt.mdifferentiableAt _).trans ?_
  show mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) ℓ w v = _
  rw [mfderiv_eq_fderiv, ℓ.fderiv]
  rw [show direction (f.isLocalFrameOn_capFrame hA) (f.capField A) (f.capCover A w) j =
      endFrameMatrix w j 0 by
    rw [congrFun (direction_scaledFrame (he := f.isLocalFrameOn_capModelFrame hA)
      (he' := f.isLocalFrameOn_capFrame hA) (u := f.capField A) hκ) _,
      hΦ.direction_pieceField contDiff_cigar cigar_pos,
      direction_endFrame_eq contDiff_cigar cigar_pos]]
  show A (Pi.single 0 1) 0 / capScale A * (capScale A * (endFrame cigar (capTwist A) j w :
    Fin 3 → ℝ) 0) = _
  rw [show (endFrame cigar (capTwist A) j w : Fin 3 → ℝ) 0 = endFrameMatrix w j 0 by
    show (∑ k, endFrameMatrix w j k • frameField cigar (capTwist A) k w : Fin 3 → ℝ) 0 = _
    rw [sum_smul_frameField]
    rfl]
  field_simp

/-- The angular form of a map which turns with the core, in the coordinates. -/
theorem angularForm_flatField_capFrame {F : f.solidPiece.carrier → ℂ}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F)
    (hFw : ∀ w, F (f.capCover A w) = turn (A (Pi.single 0 1) 0 / capScale A * w 0))
    (i : Fin f.solidPiece.numEnds) {y : Fin 3 → ℝ} (hy : 0 < y 2) (k : Fin 3) :
    angularForm (𝓡 3) F (f.solidPiece.endMap i A y) (fun _ => flatField
      (f.isLocalFrameOn_capFrame hA) (f.capField A) k (f.solidPiece.endMap i A y)) =
      (Pi.single 0 (A (Pi.single 0 1) 0) : Fin 3 → ℝ) k := by
  set ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ := A (Pi.single 0 1) 0 •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
  have hd : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (f.solidPiece.endMap i A) y :=
    ((f.solidPiece.isLocalDiffeomorph_torusEnd i).mdifferentiable (by simp) _).comp y
      (((contMDiff_torusCover.mdifferentiableAt (x := A y) (by simp)).comp y
        A.differentiableAt.mdifferentiableAt))
  rw [← f.mfderiv_endMap_capFrame hA i hy k,
    show (fun _ : Fin 1 => mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (f.solidPiece.endMap i A) y
      (Pi.single k 1)) = ![mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (f.solidPiece.endMap i A) y
      (Pi.single k 1)] from funext fun l => by fin_cases l; rfl]
  refine (angularForm_comp_mfderiv (hF.mdifferentiableAt (by simp)) hd _).trans ?_
  have hev : F ∘ f.solidPiece.endMap i A =ᶠ[𝓝 y] fun z => turn (ℓ z) := by
    filter_upwards [(isOpen_Ioi.preimage (continuous_apply 2)).mem_nhds hy] with z hz
    rw [comp_apply, ← f.capCover_endMap hA i (le_of_lt hz), hFw]
    congr 1
    simp [endMap, ℓ]
    field_simp [hA.capScale_pos.ne']
  rw [show angularForm 𝓘(ℝ, Fin 3 → ℝ) (F ∘ f.solidPiece.endMap i A) y =
      angularForm 𝓘(ℝ, Fin 3 → ℝ) (fun z => turn (ℓ z)) y by
    unfold angularForm
    rw [hev.mfderiv_eq, hev.eq_of_nhds]]
  refine (Manifold.angularForm_exp_apply 𝓘(ℝ, Fin 3 → ℝ)
    ℓ.differentiableAt.mdifferentiableAt _).trans ?_
  show mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) ℓ y (Pi.single k 1) = _
  rw [mfderiv_eq_fderiv, ℓ.fderiv]
  show A (Pi.single 0 1) 0 * (Pi.single k 1 : Fin 3 → ℝ) 0 = _
  fin_cases k <;> simp

end

variable (A) in
/-- The coordinates are positive at some point of the end. -/
def IsPositiveCoordinates : Prop :=
  ∃ (i : Fin f.solidPiece.numEnds) (y : Fin 3 → ℝ)
    (c : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (f.solidPiece.endMap i A y))),
    0 < y 2 ∧ (∀ k, c k =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (f.solidPiece.endMap i A) y (Pi.single k 1)) ∧
    (c.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      f.solidPiece.orientation.toFun (f.solidPiece.endMap i A y)

/-- The turned fields of a frame have its orientation. -/
private theorem orientation_flatField {P : TorusManifold} {e : Fin 3 → P.Field}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (u : P.Field) (x : P.carrier)
    (hn : direction he u x 0 ^ 2 + direction he u x 1 ^ 2 = 1)
    (c : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x)) (hc : ∀ k, c k = flatField he u k x) :
    ((he.toBasisAt (mem_univ x)).reindex (finCongr
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation =
      (c.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation := by
  rw [Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
  have hdet := Basis.det_sum_smul (he.toBasisAt (mem_univ x)) (axisTurn (direction he u x))
  have hd : (axisTurn (direction he u x)).det = 1 := by
    simp [axisTurn, Matrix.det_fin_three]
    linear_combination hn
  rw [hd] at hdet
  refine lt_of_lt_of_eq zero_lt_one (hdet.symm.trans ?_)
  refine congrArg _ (funext fun k => ?_)
  simp only [Function.comp_apply, Basis.reindex_apply, finCongr_symm, finCongr_apply,
    Fin.cast_cast, Fin.cast_eq_self, hc]
  simp [flatField, IsLocalFrameOn.toBasisAt_coe]

/-- The frame is positive. -/
theorem orientation_capFrame (hA : IsCapCoordinates A) (hpos : f.IsPositiveCoordinates A)
    (x : f.solidPiece.carrier) :
    (((f.isLocalFrameOn_capFrame hA).toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        f.solidPiece.orientation.toFun x := by
  have := f.preconnectedSpace_solidPiece
  obtain ⟨i, y, c, hy, hc, ho⟩ := hpos
  refine orientation_toBasisAt_eq_of_exists (f.isLocalFrameOn_capFrame hA)
    finrank_euclideanSpace_fin _ (x₀ := f.solidPiece.endMap i A y) ?_ x
  refine (orientation_flatField (f.isLocalFrameOn_capFrame hA) (f.capField A) _ ?_ c
    fun k => (hc k).trans (f.mfderiv_endMap_capFrame hA i hy k)).trans ho
  have h := ((f.isSolidTorusCover_capCover hA).isRotatedFlatRegion_piece contDiff_cigar
    cigar_pos (he := f.isLocalFrameOn_capModelFrame hA) cigar_eq_inv).scaledFrame
      (he' := f.isLocalFrameOn_capFrame hA) hA.capScale_pos
  have hx : 0 < pieceExhaustion (f.capCover A) (f.solidPiece.endMap i A y) := by
    have hy' := f.capExhaustion_endMap hA i hy.le
    rw [capExhaustion] at hy'
    exact (mul_pos_iff_of_pos_left (inv_pos.2 hA.capScale_pos)).1 (hy'.symm ▸ hy)
  have h1 := h.sum_direction_sq _ hx
  rw [Fin.sum_univ_three, h.direction_two _ hx] at h1
  simpa using h1

/-- **The datum of a solid torus.** -/
def capPreData (hA : IsCapCoordinates A) (hpos : f.IsPositiveCoordinates A) {r : ℝ} (hr : 0 < r)
    (b : Basis (Fin 1) ℤ f.solidPiece.H) (hb : b 0 = f.solidPieceCore) :
    f.solidPiece.PreData b where
  frame := f.capFrame A
  isFrame := f.isLocalFrameOn_capFrame hA
  orientation_eq := f.orientation_capFrame hA hpos
  exhaustion := f.capExhaustion A
  contMDiff_exhaustion :=
    contMDiff_const.mul (f.isSolidTorusCover_capCover hA).contMDiff_pieceExhaustion
  exhaustion_pos_iff x := by
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := f.exists_endMap_of_capExhaustion_pos hA ⟨0, Nat.one_pos⟩ hx
      exact ⟨_, torusCover (A y), by show 0 < A y 2; rwa [hA.apply_two], rfl⟩
    · rintro ⟨i, p, hp, rfl⟩
      obtain ⟨v, rfl⟩ := TorusManifold.surjective_torusCover p
      have hy : 0 < A.symm v 2 := by rwa [← hA.apply_two (A.symm v), A.apply_symm_apply]
      have h := f.capExhaustion_endMap hA i hy.le
      rw [TorusManifold.endMap, A.apply_symm_apply] at h
      exact lt_of_lt_of_eq hy h.symm
  exhaustion_torusEnd i p hp := by
    obtain ⟨v, rfl⟩ := TorusManifold.surjective_torusCover p
    have hy : A.symm v 2 = v 2 := by rw [← hA.apply_two (A.symm v), A.apply_symm_apply]
    have h := f.capExhaustion_endMap hA i (y := A.symm v) (hy.symm ▸ le_of_lt hp)
    rw [TorusManifold.endMap, A.apply_symm_apply, hy] at h
    exact h
  endField := f.capField A
  isEndField := (isEndField_scaledFrame_iff (he := f.isLocalFrameOn_capModelFrame hA)
    hA.capScale_pos).2 ((f.isSolidTorusCover_capCover hA).isEndField_pieceField contDiff_cigar
      cigar_pos)
  isRotatedFlatRegion := by
    have h := ((f.isSolidTorusCover_capCover hA).isRotatedFlatRegion_piece contDiff_cigar
      cigar_pos (he := f.isLocalFrameOn_capModelFrame hA) cigar_eq_inv).scaledFrame
        (he' := f.isLocalFrameOn_capFrame hA) hA.capScale_pos
    rwa [show {x | 0 < f.capExhaustion A x} = {x | 0 < pieceExhaustion (f.capCover A) x} from
      Set.ext fun x => mul_pos_iff_of_pos_left (inv_pos.2 hA.capScale_pos)]
  endCoord _ := A
  endCoord_two _ := hA.apply_two
  mfderiv_endMap i y hy k := f.mfderiv_endMap_capFrame hA i hy k
  dense_periods _ := hA.dense_periods
  circleMap _ := (f.exists_capCircleMap hA b hb).choose
  contMDiff_circleMap _ := (f.exists_capCircleMap hA b hb).choose_spec.1
  isWindingHom_circleMap j := by
    rw [Subsingleton.elim j 0]
    exact (f.exists_capCircleMap hA b hb).choose_spec.2.1
  periods _ := (A (Pi.single 0 1) 0)⁻¹
  angularForm_eq x _ j := by
    rw [Fin.sum_univ_one, f.angularForm_capFrame hA (f.exists_capCircleMap hA b hb).choose_spec.1
      (f.exists_capCircleMap hA b hb).choose_spec.2.2, inv_mul_cancel_left₀ hA.coreTurn_ne_zero]
  exists_angularForm_eq i _ := ⟨Pi.single 0 (A (Pi.single 0 1) 0), by simp, fun _ hy k =>
    f.angularForm_flatField_capFrame hA (f.exists_capCircleMap hA b hb).choose_spec.1
      (f.exists_capCircleMap hA b hb).choose_spec.2.2 i hy k⟩
  strength := r
  strength_pos := hr
  form _ := f.capForm hA r
  form_conjugate _ _ _ := rfl
  form_eq _ _ := rfl
  isSmoothForm_form _ :=
    (f.isSolidTorusCover_capCover hA).isSmoothForm_pieceForm contDiff_cigar cigar_pos
  integral_form _ w hw hcs := by
    have := (f.isSolidTorusCover_capCover hA)
    have hκ := hA.capScale_pos
    have h := this.integral_pieceForm (r := r / capScale A ^ 2) contDiff_cigar cigar_pos
      (he := f.isLocalFrameOn_capModelFrame hA) hw hcs
    have hint : ∀ x, ∑ i : Fin 3, frameDeriv (f.capFrame A) i w x * f.capForm hA r x
        ![f.capFrame A (i + 1) x, f.capFrame A (i + 2) x] = capScale A ^ 3 *
          ∑ i : Fin 3, frameDeriv (f.capModelFrame A) i w x * f.capForm hA r x
            ![f.capModelFrame A (i + 1) x, f.capModelFrame A (i + 2) x] := fun x => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 := (f.capForm hA r x).toContinuousMultilinearMap.map_smul_univ
        (fun _ => capScale A) ![f.capModelFrame A (i + 1) x, f.capModelFrame A (i + 2) x]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
      have h3 : f.capForm hA r x ![f.capFrame A (i + 1) x, f.capFrame A (i + 2) x] =
          capScale A ^ 2 * f.capForm hA r x
            ![f.capModelFrame A (i + 1) x, f.capModelFrame A (i + 2) x] := by
        refine Eq.trans (congrArg (f.capForm hA r x) (funext fun l => ?_)) h2
        fin_cases l <;> rfl
      rw [h3, show frameDeriv (f.capFrame A) i w x = capScale A • frameDeriv (f.capModelFrame A) i
        w x from frameDeriv_scaledFrame i w x, smul_eq_mul]
      ring
    simp only [hint]
    rw [integral_const_mul, show frameVolume (f.capFrame A) = _ from
      frameVolume_scaledFrame (f.isLocalFrameOn_capModelFrame hA) hκ, integral_smul_measure]
    refine mul_eq_zero_of_right _ ?_
    rw [smul_eq_mul, mul_eq_zero]
    exact Or.inr h
  chamber h := absurd h Nat.one_ne_zero
  finite_form _ := (Set.finite_singleton (f.capForm hA r)).subset fun _ ⟨_, _, h⟩ => h.symm
  reference := f.capReference A r
  contMDiff_reference := (contMDiff_const (I := 𝓡 3) (I' := 𝓘(ℝ)) (c := capScale A)).smul
    (contMDiff_pieceReference (f.isSolidTorusCover_capCover hA) contDiff_cigar cigar_pos
      (div_pos hr (pow_pos hA.capScale_pos 2)))
  reference_spinor x hx := by
    obtain ⟨y, hy, rfl⟩ := f.exists_endMap_of_capExhaustion_pos hA ⟨0, Nat.one_pos⟩ hx
    have hκ := hA.capScale_pos
    rw [← f.capCover_endMap hA _ hy.le, capReference, Pi.smul_apply, pieceReference,
      (f.isSolidTorusCover_capCover hA).coverMap_apply
        (endMonopole_add contDiff_cigar cigar_pos
          (isTorusMonopole_zero contDiff_cigar cigar_pos
            (f.isSolidTorusCover_capCover hA).period_pos (div_pos hr (pow_pos hκ 2))).1),
      endMonopole_zero_endMap contDiff_cigar cigar_pos cigar_eq_inv _ (by simp; positivity),
      Prod.smul_fst, Real.sqrt_div hr.le, Real.sqrt_sq hκ.le, ← Quaternion.coe_smul, smul_eq_mul]
    congr 1
    field_simp
  reference_equation x _ := by
    have hΦ := f.isSolidTorusCover_capCover hA
    have hκ := hA.capScale_pos
    simp only [capReference, capFrame, frameDeriv_scaledFrame_smul hκ.ne', Pi.smul_apply]
    rw [seibergWittenAt_scaledFrame (he := f.isLocalFrameOn_capModelFrame hA) hκ _ x
      (pieceReference (f.capCover A) contDiff_cigar cigar_pos (capTwist A) (r / capScale A ^ 2) x,
        fun i => frameDeriv (f.capModelFrame A) i (pieceReference (f.capCover A) contDiff_cigar
          cigar_pos (capTwist A) (r / capScale A ^ 2)) x)]
    obtain ⟨y, rfl⟩ := hΦ.surjective x
    exact (congrArg (capScale A ^ 2 • ·) (seibergWittenAt_pieceReference hΦ contDiff_cigar
      cigar_pos (s := capTwist A) (he := f.isLocalFrameOn_capModelFrame hA)
      (div_pos hr (pow_pos hκ 2)) y)).trans (smul_zero _)

/-- **Every monopole of the datum is non-degenerate.** -/
theorem eq_zero_of_capFrame (hA : IsCapCoordinates A) {r : ℝ} (hr : 0 < r)
    {u : f.solidPiece.Field} {v : f.solidPiece.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hu : IsEndField (f.isLocalFrameOn_capFrame hA) (f.capField A) u)
    (hv : IsEndMonopole (f.isLocalFrameOn_capFrame hA) u (f.capForm hA r) (f.capReference A r) v)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (f.isLocalFrameOn_capFrame hA)))
    (hJ : ∀ᵐ x ∂frameVolume (f.capFrame A),
      linearizationSymbol (f.isLocalFrameOn_capFrame hA) u x (v x).1 (v x).2 (J.1 x) = 0) :
    J = 0 := by
  have hκ := hA.capScale_pos
  have hr₀ : 0 < r / capScale A ^ 2 := div_pos hr (pow_pos hκ 2)
  let z := (endSolutionScale (he := f.isLocalFrameOn_capModelFrame hA)
    (he' := f.isLocalFrameOn_capFrame hA) (u₀ := f.capField A) (η := fun _ => f.capForm hA r)
    (R := pieceReference (f.capCover A) contDiff_cigar cigar_pos (capTwist A)
      (r / capScale A ^ 2)) hκ).symm ⟨(u, v), hu, hv⟩
  have hv' : v = capScale A • z.1.2 := by
    show v = capScale A • ((capScale A)⁻¹ • v)
    rw [smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]
  obtain ⟨L, hL⟩ := exists_cigar_le
  rw [hv'] at hJ
  exact eq_zero_of_scaledFrame (he := f.isLocalFrameOn_capModelFrame hA) hκ
    (fun J₀ hJ₀ => (f.isSolidTorusCover_capCover hA).eq_zero_of_linearizationSymbol_eq_zero
      contDiff_cigar cigar_pos cigar_eq_inv hA.irrational_capTwist hr₀
      (fun σ hσ => by linarith [gaussCurvature_cigar_nonneg σ hσ]) hL tendsto_integral_cigar
      z J₀ hJ₀) J hJ

/-- **Regular data on a solid torus.** -/
def capData (hA : IsCapCoordinates A) (hpos : f.IsPositiveCoordinates A) {r : ℝ} (hr : 0 < r)
    (b : Basis (Fin 1) ℤ f.solidPiece.H) (hb : b 0 = f.solidPieceCore) :
    f.solidPiece.Data b where
  __ := f.capPreData hA hpos hr b hb
  regular _ _ hu hv J hJ := f.eq_zero_of_capFrame hA hr hu hv J hJ

end TorusFilling

end SeibergWitten.TorsionSide

end
