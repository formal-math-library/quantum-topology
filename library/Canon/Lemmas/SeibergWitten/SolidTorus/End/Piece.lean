/-
The solid torus as a framed manifold with one flat end.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.EndForm
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions
import Canon.Lemmas.SeibergWitten.FrameTransport.Pointwise
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Cover
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Monopole
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Region

/-!
# The solid torus as an end piece

On a manifold covered like the solid torus the end frame, the core field, the exhaustion and the
perturbation `r + K` along the core descend.  The exhaustion is proper, where it is positive the
frame is flat up to a rotation about the last field, and the coordinates of the end carry the
coordinate fields to the turned frame.

## Main definitions

* `SeibergWitten.SolidTorus.pieceFrame`, `SeibergWitten.SolidTorus.pieceField`,
  `SeibergWitten.SolidTorus.pieceExhaustion`, `SeibergWitten.SolidTorus.pieceForm`: the data.

## Main results

* `SeibergWitten.SolidTorus.IsSolidTorusCover.isRotatedFlatRegion_piece`: the flat end.
* `SeibergWitten.SolidTorus.IsSolidTorusCover.seibergWittenAt_piece`: the equations, read on
  three-space.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Filter Function Quaternion Manifold Real

noncomputable section

namespace SeibergWitten.SolidTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {q : ℝ → ℝ} {s ℓ r : ℝ} {Φ : (Fin 3 → ℝ) → M}

variable (I) in
/-- The end frame on the manifold. -/
def pieceFrame (Φ : (Fin 3 → ℝ) → M) (q : ℝ → ℝ) (s : ℝ) (i : Fin 3) (x : M) : TangentSpace I x :=
  coverField I Φ (endFrame q s i) x

variable (I) in
/-- The core field on the manifold. -/
def pieceField (Φ : (Fin 3 → ℝ) → M) (q : ℝ → ℝ) (s : ℝ) (x : M) : TangentSpace I x :=
  coverField I Φ (torusFrame q s 0) x

/-- The exhaustion on the manifold. -/
def pieceExhaustion (Φ : (Fin 3 → ℝ) → M) : M → ℝ :=
  coverMap Φ endExhaustion

/-- The perturbation `r + K` along the core on three-space, in the end frame. -/
def endPerturbation (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) (s r : ℝ) :
    (y : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y [⋀^Fin 2]→L[ℝ] ℝ :=
  frameTwoForm (isLocalFrameOn_endFrame (s := s) hqs hq) fun y =>
    (r + gaussCurvature q (coreDistSq y)) •
      direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E]

/-- The perturbation on the manifold. -/
def pieceForm (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) (s r : ℝ)
    (he : IsLocalFrameOn I E ∞ (pieceFrame I Φ q s) univ) :
    (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
  frameTwoForm he (coverMap Φ fun y => (r + gaussCurvature q (coreDistSq y)) •
    direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y)

theorem coreDistSq_add_single (y : Fin 3 → ℝ) (t : ℝ) :
    coreDistSq (y + Pi.single 0 t) = coreDistSq y := by
  simp [coreDistSq]

theorem periodic_torusFrame_zero :
    Periodic (fun y => (torusFrame q s 0 y : Fin 3 → ℝ)) (Pi.single 0 ℓ) := fun y =>
  frameField_add 0 y 1

theorem periodic_endFrame (i : Fin 3) :
    Periodic (fun y => (endFrame q s i y : Fin 3 → ℝ)) (Pi.single 0 ℓ) := fun y =>
  endFrame_add i y 1

theorem periodic_endExhaustion : Periodic endExhaustion (Pi.single 0 ℓ) := fun y =>
  endExhaustion_add y 1

/-- The direction of the core field in the end frame is the first column of the rotation. -/
theorem direction_endFrame_eq (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
    (y : Fin 3 → ℝ) (k : Fin 3) :
    direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y k =
      endFrameMatrix y k 0 := by
  rw [direction_eq_mulVec (isLocalFrameOn_torusFrame hqs hq) _
      (by rw [frameMatrix_endFrame hqs hq]; exact endFrameMatrix_mul_transpose _),
    frameMatrix_endFrame hqs hq, direction_torusFrame hqs hq]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem periodic_direction_endFrame (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) :
    Periodic (direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0))
      (Pi.single 0 ℓ) := fun y => funext fun k => by
  rw [direction_endFrame_eq hqs hq, direction_endFrame_eq hqs hq, endFrameMatrix_add]

/-- **The perturbation is `r + K` along the core.** -/
theorem endPerturbation_apply (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
    (y : Fin 3 → ℝ) (l : Fin 3) :
    endPerturbation hqs hq s r y ![torusFrame q s (l + 1) y, torusFrame q s (l + 2) y] =
      (r + gaussCurvature q (coreDistSq y)) * (Pi.single 0 1 : Fin 3 → ℝ) l := by
  set η := endPerturbation hqs hq s r y
  set A := endFrameMatrix y
  have hsw : ∀ v w : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y, η ![w, v] = -η ![v, w] := fun v w => by
    have h := η.toAlternatingMap.map_swap ![v, w] (show (0 : Fin 2) ≠ 1 by decide)
    rwa [show (![v, w] : Fin 2 → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) ∘ Equiv.swap 0 1 = ![w, v] by
      funext i; fin_cases i <;> simp] at h
  have h := sum_mul_twoForm A (β := fun a b => η ![torusFrame q s a y, torusFrame q s b y])
    (fun a b => hsw _ _) l
  rw [det_endFrameMatrix, one_mul] at h
  rw [← h]
  have he : ∀ k, ∑ a, ∑ b, A (k + 1) a * A (k + 2) b *
      η ![torusFrame q s a y, torusFrame q s b y] =
        (r + gaussCurvature q (coreDistSq y)) * A k 0 := fun k => by
    rw [← alternatingForm_sum_sum η (fun a => torusFrame q s a y)]
    have hs : ∀ k, ∑ a, A k a • torusFrame q s a y = endFrame q s k y := fun k => by
      rw [← sum_frameMatrix_smul (isLocalFrameOn_torusFrame hqs hq) (endFrame q s) k y,
        frameMatrix_endFrame hqs hq]
    rw [hs, hs]
    refine (frameTwoForm_apply_succ _ _ y k).trans ?_
    rw [Pi.smul_apply, direction_endFrame_eq hqs hq, smul_eq_mul]
  have ht : (Aᵀ * A) l 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) l 0 := by
    rw [mul_eq_one_comm.1 (endFrameMatrix_mul_transpose y)]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at ht
  rw [Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => congrArg (A k l * ·) (he k),
    Fin.sum_univ_three]
  rw [show (Pi.single 0 1 : Fin 3 → ℝ) l = (1 : Matrix (Fin 3) (Fin 3) ℝ) l 0 by
    fin_cases l <;> simp [Matrix.one_apply]]
  linear_combination (r + gaussCurvature q (coreDistSq y)) * ht

namespace IsSolidTorusCover

variable (hΦ : IsSolidTorusCover I ℓ Φ)
include hΦ

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- The exhaustion in the coordinates of the end. -/
theorem pieceExhaustion_endMap {u : Fin 3 → ℝ} (hu : log 2 ≤ u 2) :
    pieceExhaustion Φ (Φ (endMap s u)) = u 2 - log 2 := by
  rw [pieceExhaustion, hΦ.coverMap_apply periodic_endExhaustion, endExhaustion_endMap]
  calc (2 : ℝ) ≤ exp (log 2) * exp (log 2) := by norm_num [exp_log]
    _ ≤ exp (2 * u 2) := by rw [← exp_add]; exact exp_le_exp.2 (by linarith)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
theorem contMDiff_pieceExhaustion : ContMDiff I 𝓘(ℝ) ∞ (pieceExhaustion Φ) :=
  hΦ.contMDiff_coverMap periodic_endExhaustion contDiff_endExhaustion

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- The part where the exhaustion is positive is covered by the coordinates of the end. -/
theorem exists_endMap_eq_of_pos {x : M} (hx : 0 < pieceExhaustion Φ x) :
    ∃ u : Fin 3 → ℝ, log 2 < u 2 ∧ Φ (endMap s u) = x := by
  obtain ⟨y, rfl⟩ := hΦ.surjective x
  rw [pieceExhaustion, hΦ.coverMap_apply periodic_endExhaustion] at hx
  have h4 := four_lt_coreDistSq_of_endExhaustion_pos hx
  obtain ⟨u, rfl, hu⟩ := exists_endMap_eq (s := s) (show 0 < coreDistSq y by linarith)
  refine ⟨u, ?_, rfl⟩
  rw [endExhaustion_endMap (by linarith)] at hx
  linarith

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- The exhaustion is proper. -/
theorem isCompact_pieceExhaustion_le (R : ℝ) : IsCompact {x | pieceExhaustion Φ x ≤ R} := by
  obtain ⟨B, hB⟩ := exists_coreDistSq_le_of_endExhaustion_le R
  obtain ⟨K, hK, hKmem⟩ := hΦ.exists_compact_forall_mem B
  refine hK.of_isClosed_subset
    (isClosed_le hΦ.contMDiff_pieceExhaustion.continuous continuous_const) fun x hx => ?_
  obtain ⟨y, rfl⟩ := hΦ.surjective x
  refine hKmem y (hB y ?_)
  rwa [mem_ofPred_eq, pieceExhaustion, hΦ.coverMap_apply periodic_endExhaustion] at hx

omit [FiniteDimensional ℝ E] in
/-- **The frame of the manifold.** -/
theorem isLocalFrameOn_pieceFrame (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) :
    IsLocalFrameOn I E ∞ (pieceFrame I Φ q s) univ :=
  hΦ.isLocalFrameOn_coverField periodic_endFrame (isLocalFrameOn_endFrame hqs hq)

omit [FiniteDimensional ℝ E] in
/-- The core field is smooth without zeros. -/
theorem pieceField_isSmooth (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) :
    ContMDiff I I.tangent ∞ (fun x => (⟨x, pieceField I Φ q s x⟩ : TangentBundle I M)) ∧
      ∀ x, pieceField I Φ q s x ≠ 0 := by
  refine ⟨hΦ.contMDiff_coverField periodic_torusFrame_zero
    (contMDiff_torusFrame_zero hqs hq), fun x h0 => ?_⟩
  obtain ⟨y, rfl⟩ := hΦ.surjective x
  refine torusFrame_zero_ne_zero (q := q) (s := s) y ((hΦ.bijective_mfderiv y).injective ?_)
  exact ((hΦ.coverField_apply periodic_torusFrame_zero y).symm.trans h0).trans (map_zero _).symm

variable (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
  {he : IsLocalFrameOn I E ∞ (pieceFrame I Φ q s) univ}
include hqs hq

omit [FiniteDimensional ℝ E] in
/-- The direction of the core field. -/
theorem direction_pieceField (y : Fin 3 → ℝ) :
    direction he (pieceField I Φ q s) (Φ y) =
      direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y :=
  hΦ.direction_eq periodic_endFrame _ y (hΦ.coverField_apply periodic_torusFrame_zero y)

omit [FiniteDimensional ℝ E] in
/-- The turned fields are descended. -/
theorem flatField_pieceFrame (y : Fin 3 → ℝ) (i : Fin 3) :
    (Cylinder.flatField he (pieceField I Φ q s) i (Φ y) : E) = mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y
      (Cylinder.flatField (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) i y) := by
  simp only [Cylinder.flatField, hΦ.direction_pieceField hqs hq, map_sum, map_smul]
  exact Finset.sum_congr rfl fun k _ =>
    congrArg (_ • ·) (hΦ.coverField_apply (periodic_endFrame k) y)

omit [FiniteDimensional ℝ E] in
/-- **The coordinates of the end carry the coordinate fields to the turned frame.** -/
theorem mfderiv_endMap (hA : ∀ σ, 2 ≤ σ → q σ = σ⁻¹) {u : Fin 3 → ℝ} (hu : log 2 ≤ u 2)
    (i : Fin 3) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (Φ ∘ endMap s) u (Pi.single i 1) =
      Cylinder.flatField he (pieceField I Φ q s) i (Φ (endMap s u)) := by
  have h4 : 2 < coreDistSq (endMap s u) := by
    rw [coreDistSq_endMap]
    calc (2 : ℝ) < exp (log 2) * exp (log 2) := by norm_num [exp_log]
      _ ≤ exp (2 * u 2) := by rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  rw [mfderiv_comp u (hΦ.mdifferentiableAt _)
    (contDiff_endMap.differentiable (n := 1) one_ne_zero u).mdifferentiableAt]
  refine Eq.trans ?_ (hΦ.flatField_pieceFrame hqs hq (endMap s u) i).symm
  rw [flatField_endFrame hqs hq hA h4]
  refine congrArg (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ (endMap s u)) ?_
  rw [mfderiv_eq_fderiv]
  exact fderiv_endMap_eq_endField u i

/-- The perturbation on the frame. -/
theorem pieceForm_apply (y : Fin 3 → ℝ) (k : Fin 3) :
    pieceForm hqs hq s r he (Φ y) ![pieceFrame I Φ q s (k + 1) (Φ y),
        pieceFrame I Φ q s (k + 2) (Φ y)] =
      endPerturbation hqs hq s r y ![endFrame q s (k + 1) y, endFrame q s (k + 2) y] := by
  rw [pieceForm, endPerturbation, frameTwoForm_apply_succ, frameTwoForm_apply_succ,
    hΦ.coverMap_apply]
  intro z
  simp only [coreDistSq_add_single, periodic_direction_endFrame hqs hq z]

/-- **The equations of the manifold are those of three-space.** -/
theorem seibergWittenAt_piece {f : M → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ f) (y : Fin 3 → ℝ) :
    seibergWittenAt he (pieceField I Φ q s) (pieceForm hqs hq s r he) (Φ y)
        (f (Φ y), fun i => frameDeriv (pieceFrame I Φ q s) i f (Φ y)) =
      seibergWittenAt (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0)
        (endPerturbation hqs hq s r) y
        (f (Φ y), fun i => frameDeriv (endFrame q s) i (f ∘ Φ) y) := by
  rw [show (fun i => frameDeriv (endFrame q s) i (f ∘ Φ) y) =
      fun i => frameDeriv (pieceFrame I Φ q s) i f (Φ y) from funext fun i =>
    hΦ.frameDeriv_comp periodic_endFrame (hf.mdifferentiableAt (by simp)) i]
  exact hΦ.seibergWittenAt_cover periodic_endFrame (hΦ.pieceField_isSmooth hqs hq)
    (hΦ.direction_pieceField hqs hq) y (hΦ.pieceForm_apply hqs hq y) _

/-- **The end is flat up to a rotation about the last field.** -/
theorem isRotatedFlatRegion_piece [BoundarylessManifold I M]
    (hA : ∀ σ, 2 ≤ σ → q σ = σ⁻¹) :
    Cylinder.IsRotatedFlatRegion he (pieceField I Φ q s) {x | 0 < pieceExhaustion Φ x} := by
  set he₀ := isLocalFrameOn_endFrame (s := s) hqs hq
  have h0 := isRotatedFlatRegion_endFrame (s := s) hqs hq hA
  have hlift : ∀ y, 0 < pieceExhaustion Φ (Φ y) → 0 < endExhaustion y := fun y hy => by
    rwa [pieceExhaustion, hΦ.coverMap_apply periodic_endExhaustion] at hy
  have hd : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he (pieceField I Φ q s)) :=
    contMDiff_direction he _ (hΦ.pieceField_isSmooth hqs hq).1 (hΦ.pieceField_isSmooth hqs hq).2
  refine ⟨isOpen_lt continuous_const hΦ.contMDiff_pieceExhaustion.continuous, hd.contMDiffOn,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx i j => ?_⟩
  all_goals obtain ⟨y, rfl⟩ := hΦ.surjective x
  · rw [hΦ.direction_pieceField hqs hq]
    exact h0.direction_two y (hlift y hx)
  · simp only [hΦ.direction_pieceField hqs hq]
    exact h0.sum_direction_sq y (hlift y hx)
  · show frameDeriv (fun i => coverField I Φ (endFrame q s i)) 2 _ (Φ y) = 0
    rw [← hΦ.frameDeriv_comp periodic_endFrame (hd.mdifferentiableAt (by simp)) 2,
      show direction he (pieceField I Φ q s) ∘ Φ = direction he₀ (torusFrame q s 0) from
        funext (hΦ.direction_pieceField hqs hq)]
    exact h0.frameDeriv_direction y (hlift y hx)
  · have : CompleteSpace E := FiniteDimensional.complete ℝ E
    have hinv : ∀ z, (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ z).IsInvertible := fun z =>
      ⟨(hΦ.isLocalDiffeomorph z).mfderivToContinuousLinearEquiv (by simp), rfl⟩
    have hpull : ∀ m, VectorField.mpullback 𝓘(ℝ, Fin 3 → ℝ) I Φ
        (Cylinder.flatField he (pieceField I Φ q s) m) =
          Cylinder.flatField he₀ (torusFrame q s 0) m := fun m => funext fun z => by
      rw [VectorField.mpullback_apply]
      exact (congrArg (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ z).inverse
        (hΦ.flatField_pieceFrame hqs hq z m)).trans ((hinv z).inverse_apply_self _)
    have hf : ∀ m, MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (fun x => (⟨x, Cylinder.flatField he (pieceField I Φ q s) m x⟩ : TangentBundle I M))
        (Φ y) := fun m => by
      refine ContMDiffAt.mdifferentiableAt (n := ∞) ?_ (by simp)
      refine ContMDiffAt.sum_section fun k _ => ?_
      refine ContMDiffAt.smul_section ?_ (he.contMDiffAt isOpen_univ (mem_univ _) k)
      have hdk : ∀ l, ContMDiffAt I 𝓘(ℝ) ∞ (fun z => direction he (pieceField I Φ q s) z l) (Φ y) :=
        fun l => contMDiffAt_pi_space.1 (hd (Φ y)) l
      fin_cases m <;> fin_cases k <;>
        first
        | exact contMDiffAt_const
        | exact hdk _
        | exact (hdk 1).neg
    have : IsManifold I (minSmoothness ℝ 2) M := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
    have h := VectorField.mpullback_mlieBracket (hf i) (hf j) hΦ.contMDiff.contMDiffAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
    rw [hpull i, hpull j, h0.mlieBracket_flatField y (hlift y hx) i j,
      VectorField.mpullback_apply] at h
    rw [← (hinv y).self_apply_inverse (VectorField.mlieBracket I _ _ (Φ y)), h]
    exact map_zero _

omit [FiniteDimensional ℝ E] in
/-- The core field is an end field. -/
theorem isEndField_pieceField :
    Cylinder.IsEndField he (pieceField I Φ q s) (pieceField I Φ q s) :=
  ⟨(hΦ.pieceField_isSmooth hqs hq).1, (hΦ.pieceField_isSmooth hqs hq).2,
    ⟨∅, isCompact_empty, fun _ _ => rfl⟩⟩

end IsSolidTorusCover

end SeibergWitten.SolidTorus

end
