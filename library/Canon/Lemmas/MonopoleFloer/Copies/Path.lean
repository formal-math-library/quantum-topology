/-
Paths of isometric copies of a datum of monopole Floer theory.
-/
import Canon.Lemmas.Manifold.FrameDiffeomorph
import Canon.Lemmas.MonopoleFloer.Copies.Isometry
import Canon.Lemmas.MonopoleFloer.Levels.Transfer
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily
import Canon.Lemmas.SeibergWitten.ConjugatingPath
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Phase
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldCopy

/-!
# Paths of isometric copies

An isotopy of a closed three-manifold carries the metric and the one-form at the time zero to those
at all times.  The field of the spin-c structure has the same components in all frames, so it is
homotopic to the one which is carried along, and unit quaternions turn one into the other.  So the
monopoles at all times are copies of those at the time zero.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.IsCopied P Φ`: such paths of data.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.IsCopied.exists_pairIso`: **the copies**.
* `FurtherProofs.MonopoleKnot.DataPath.IsCopied.exists_pairIso_rotation`: the same, with the
  rotations of the frames.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold MonopoleFloer SeibergWitten
open SeibergWitten.LargeField (rotatedField)

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

/-- The isotopy `Φ` carries the metric and the one-form at the time zero to those at all times. -/
structure IsCopied (P : DataPath Y) (Φ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => Φ p.1 p.2
  map_zero : Φ 0 = .refl (𝓡 3) Y ∞
  dotProduct_eq (s : ℝ) (y : Y) (v w : Fin 3 → ℝ)
    (h : mfderiv (𝓡 3) (𝓡 3) (Φ s) y (∑ k, v k • P.frame 0 k y) =
      ∑ k, w k • P.frame s k (Φ s y)) : v ⬝ᵥ v = w ⬝ᵥ w
  mfderiv_form (s : ℝ) (y : Y) :
    mfderiv (𝓡 3) (𝓡 3) (Φ s) y (∑ k, P.form 0 y k • P.frame 0 k y) =
      ∑ k, P.form s (Φ s y) k • P.frame s k (Φ s y)

namespace IsCopied

variable {P : DataPath Y} {Φ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} (h : P.IsCopied Φ)

variable (P Φ) in
/-- The frame at the time `s`, carried back by the isotopy. -/
private def backFrame (s : ℝ) : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y :=
  pushFrame (Φ s).symm (P.frame s)

variable (P Φ) in
/-- The matrix of the frame at the time `s`, carried back by the isotopy. -/
private def backMatrix (p : ℝ × Y) : Matrix (Fin 3) (Fin 3) ℝ :=
  frameMatrix (P.isLocalFrameOn 0) (backFrame P Φ p.1) p.2

omit [ConnectedSpace Y] in
private theorem mfderiv_backFrame (s : ℝ) (i : Fin 3) (y : Y) :
    mfderiv (𝓡 3) (𝓡 3) (Φ s) y (backFrame P Φ s i y) = P.frame s i (Φ s y) := by
  have h1 := mfderiv_comp (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3) (Φ s y)
    ((Φ s).contMDiff.mdifferentiableAt (by simp)) ((Φ s).symm.contMDiff.mdifferentiableAt (by simp))
  have h2 : Φ s ∘ (Φ s).symm = id := funext (Φ s).apply_symm_apply
  rw [h2, mfderiv_id] at h1
  have h3 (z : Y) (hz : z = y) (v : EuclideanSpace ℝ (Fin 3)) :
      (mfderiv (𝓡 3) (𝓡 3) (Φ s) z v : EuclideanSpace ℝ (Fin 3)) =
        mfderiv (𝓡 3) (𝓡 3) (Φ s) y v := by rw [hz]
  refine (h3 _ ((Φ s).symm_apply_apply y) _).symm.trans ?_
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
    L (P.frame s i (Φ s y))) h1).symm

omit [ConnectedSpace Y] in
private theorem isLocalFrameOn_backFrame (s : ℝ) :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (backFrame P Φ s) univ :=
  isLocalFrameOn_pushFrame (Φ s).symm (P.isLocalFrameOn s)

include h in
omit [ConnectedSpace Y] in
private theorem contMDiff_symm :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => (Φ p.1).symm p.2 := fun _ =>
  contMDiffAt_symm_family h.contMDiff BoundarylessManifold.isInteriorPoint

include h in
omit [ConnectedSpace Y] in
private theorem contMDiff_backMatrix (i j : Fin 3) :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => backMatrix P Φ p i j := by
  have he := P.isLocalFrameOn 0
  let η : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ :=
    ofFrame he fun k _ => (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k
  have hη (y : Y) (v : TangentSpace (𝓡 3) y) : η y (fun _ => v) = he.coeff j y v :=
    (ofFrame_apply he _ _ v).trans (by simp [Pi.single_apply])
  have h1 (k : Fin 3) := HeegaardPlug.contMDiff_pullback_family
    (isSmoothForm_ofFrame he (a := fun k _ => (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k)
      fun _ => contMDiff_const) (θ := fun s => (Φ s).symm) h.contMDiff_symm
        (contMDiffOn_univ.1 (he.contMDiffOn k))
  have h2 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) ∞ fun p : ℝ × Y => (p.1, Φ p.1 p.2) :=
    contMDiff_fst.prodMk h.contMDiff
  refine (contMDiff_finsetSum (t := Finset.univ) fun k _ =>
    ((P.contMDiff_frame i k).comp h2).mul ((h1 k).comp h2)).congr fun p => ?_
  let L (v : EuclideanSpace ℝ (Fin 3)) : ℝ := he.coeff j ((Φ p.1).symm (Φ p.1 p.2))
    (mfderiv (𝓡 3) (𝓡 3) (Φ p.1).symm (Φ p.1 p.2) v)
  have h3 (z : Y) (hz : z = p.2) (v : EuclideanSpace ℝ (Fin 3)) :
      he.coeff j p.2 v = he.coeff j z v := by rw [hz]
  have h4 (c : Fin 3 → ℝ) (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
      L (∑ k, c k • v k) = ∑ k, c k * L (v k) := by
    refine (congrArg (he.coeff j _) (map_sum (mfderiv (𝓡 3) (𝓡 3) (Φ p.1).symm (Φ p.1 p.2)) _
      _)).trans ((map_sum (he.coeff j _) _ _).trans (Finset.sum_congr rfl fun k _ => ?_))
    exact (congrArg (he.coeff j _) (map_smul _ _ _)).trans (map_smul _ _ _)
  refine (h3 _ ((Φ p.1).symm_apply_apply p.2) _).trans ?_
  refine (congrArg L (sum_frameMatrix_smul he (P.frame p.1) i (Φ p.1 p.2)).symm).trans
    ((h4 _ _).trans (Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (hη _ _).symm))

include h in
omit [ConnectedSpace Y] in
private theorem backMatrix_mul_transpose (p : ℝ × Y) :
    backMatrix P Φ p * (backMatrix P Φ p)ᵀ = 1 := by
  have he := P.isLocalFrameOn 0
  have h1 : HeegaardPlug.HasSameLengths (P.frame 0) (backFrame P Φ p.1) p.2 := fun v w hvw => by
    refine h.dotProduct_eq p.1 p.2 v w ((congrArg (mfderiv (𝓡 3) (𝓡 3) (Φ p.1) p.2) hvw).trans ?_)
    refine (map_sum (mfderiv (𝓡 3) (𝓡 3) (Φ p.1) p.2) _ _).trans
      (Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans ?_)
    rw [mfderiv_backFrame]
  rw [HeegaardPlug.hasSameLengths_iff he (by simp [frameMatrix_self])
    (isUnit_det_frameMatrix he (isLocalFrameOn_backFrame p.1) p.2).ne_zero, frameMatrix_self] at h1
  refine mul_eq_one_comm.1 (h1.symm.trans (by simp))

omit [ConnectedSpace Y] in
include h in
private theorem backMatrix_zero (y : Y) : backMatrix P Φ (0, y) = 1 := by
  have h1 : backFrame P Φ 0 = P.frame 0 := by
    funext i y
    have h2 := mfderiv_backFrame (P := P) (Φ := Φ) 0 i y
    rw [h.map_zero] at h2
    have h3 : mfderiv (𝓡 3) (𝓡 3) (Diffeomorph.refl (𝓡 3) Y ∞) y (backFrame P Φ 0 i y) =
      backFrame P Φ 0 i y := DFunLike.congr_fun mfderiv_id _
    exact h3.symm.trans h2
  show frameMatrix (P.isLocalFrameOn 0) (backFrame P Φ 0) y = 1
  rw [h1, frameMatrix_self]

omit [ConnectedSpace Y] in
include h in
private theorem det_backMatrix (p : ℝ × Y) : (backMatrix P Φ p).det = 1 := by
  have h1 (p : ℝ × Y) : (backMatrix P Φ p).det * (backMatrix P Φ p).det = 1 := by
    have := congrArg Matrix.det (h.backMatrix_mul_transpose p)
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have h2 : Continuous fun s => (backMatrix P Φ (s, p.2)).det := Continuous.matrix_det
    (continuous_matrix fun i j => (h.contMDiff_backMatrix i j).continuous.comp (by fun_prop))
  refine (mul_self_eq_one_iff.1 (h1 p)).resolve_right fun h3 => ?_
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge h2 (c := 0)
    ⟨p.1, by rw [h3]; norm_num⟩ ⟨0, by simp [h.backMatrix_zero]⟩
  have h4 := h1 (t, p.2)
  simp only at ht
  rw [ht] at h4
  norm_num at h4

variable (P Φ) in
/-- The field of the spin-c structure at the time `s`, carried back by the isotopy. -/
private def backField (s : ℝ) (y : Y) : TangentSpace (𝓡 3) y :=
  ∑ k, P.direction (Φ s y) k • backFrame P Φ s k y

omit [ConnectedSpace Y] in
private theorem contMDiff_backField (s : ℝ) :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun y => (⟨y, backField P Φ s y⟩ : TangentBundle (𝓡 3) Y) :=
  .sum_section fun k _ => ((contMDiff_pi_space.1 P.contMDiff_direction k).comp
    (Φ s).contMDiff).smul_section (contMDiffOn_univ.1 ((isLocalFrameOn_backFrame s).contMDiffOn k))

omit [ConnectedSpace Y] in
private theorem backField_ne_zero (s : ℝ) (y : Y) : backField P Φ s y ≠ 0 := fun h =>
  P.direction_ne_zero (Φ s y) <| funext <| Fintype.linearIndependent_iff.1
    ((isLocalFrameOn_backFrame s).linearIndependent (mem_univ y)) _ h

omit [ConnectedSpace Y] in
private theorem direction_backField (s : ℝ) (y : Y) :
    SeibergWitten.direction (isLocalFrameOn_backFrame (P := P) (Φ := Φ) s) (backField P Φ s) y =
      (√(∑ j, P.direction (Φ s y) j ^ 2))⁻¹ • P.direction (Φ s y) :=
  congrArg (fun v : Fin 3 → ℝ => (√(∑ j, v j ^ 2))⁻¹ • v) (funext fun j =>
    (isLocalFrameOn_backFrame s).coeff_sum_smul (mem_univ y) (P.direction (Φ s y)) j)

include h in
private theorem direction_backField_zero (p : ℝ × Y) :
    SeibergWitten.direction (P.isLocalFrameOn 0) (backField P Φ p.1) p.2 =
      (backMatrix P Φ p)ᵀ *ᵥ SeibergWitten.direction (P.isLocalFrameOn 0) (P.datum 0).field
        (Φ p.1 p.2) := by
  have h1 := direction_eq_mulVec (P.isLocalFrameOn 0) (isLocalFrameOn_backFrame p.1)
    (h.backMatrix_mul_transpose p) (backField P Φ p.1)
  rw [direction_datum, ← direction_backField, h1, Matrix.mulVec_mulVec]
  have h3 := mul_eq_one_comm.1 (h.backMatrix_mul_transpose p)
  exact ((congrArg (· *ᵥ _) h3).trans (Matrix.one_mulVec _)).symm

include h in
private theorem contMDiff_direction_backField :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y =>
      SeibergWitten.direction (P.isLocalFrameOn 0) (backField P Φ p.1) p.2 :=
  (contMDiff_pi_space.2 fun i => contMDiff_finsetSum (t := Finset.univ) fun j _ =>
    (h.contMDiff_backMatrix j i).mul ((contMDiff_pi_space.1 (SeibergWitten.contMDiff_direction
      (P.isLocalFrameOn 0) (P.datum 0).field (P.datum 0).contMDiff_field
        (P.datum 0).field_ne_zero) j).comp h.contMDiff)).congr h.direction_backField_zero

/-- Unit quaternions which turn about the unit vector `n`. -/
private theorem star_mul_phase {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    let q : ℍ[ℝ] := Real.cos θ + Real.sin θ * imQ n
    Quaternion.normSq q = 1 ∧ star q * imQ n * q = imQ n := by
  have h0 : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hn
  have h1 := Real.cos_sq_add_sin_sq θ
  constructor
  · rw [Quaternion.normSq_def']
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    linear_combination h1 + Real.sin θ ^ 2 * h0
  · ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    · ring
    · linear_combination n 0 * h1 + n 0 * Real.sin θ ^ 2 * h0
    · linear_combination n 1 * h1 + n 1 * Real.sin θ ^ 2 * h0
    · linear_combination n 2 * h1 + n 2 * Real.sin θ ^ 2 * h0

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
private theorem contMDiff_phase {ξ : ℝ → Y → ℝ}
    (hξ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × Y => ξ p.1 p.2) {u : Y → Fin 3 → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ u) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => Real.cos (ξ p.1 p.2) + Real.sin (ξ p.1 p.2) * imQ (u p.2) := by
  have h1 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => ((f (ξ p.1 p.2) : ℝ) : ℍ[ℝ]) :=
    ((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℍ[ℝ])).contMDiff.comp
      (hf.comp_contMDiff hξ)).congr fun p => by ext <;> simp
  exact (h1 Real.contDiff_cos).add (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    (h1 Real.contDiff_sin) (imQCLM.contMDiff.comp (hu.comp contMDiff_snd)))

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
/-- Parallel transport, up to a phase. -/
private theorem exists_turn {n : ℝ × Y → Fin 3 → ℝ}
    (hn : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (h1 : ∀ p, n p ⬝ᵥ n p = 1)
    {ξ : ℝ → Y → ℝ} (hξ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × Y => ξ p.1 p.2)
    (hξ0 : ∀ y, ξ 0 y = 0) :
    ∃ g : ℝ × Y → ℍ[ℝ], ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧ (∀ y, g (0, y) = 1) ∧
      (∀ s y, g (s, y) = (Real.cos (ξ s y) + Real.sin (ξ s y) * imQ (n (0, y))) *
        turnAlong (fun r => n (r, y)) s) ∧ (∀ p, Quaternion.normSq (g p) = 1) ∧
      ∀ s y, imQ (n (s, y)) = star (g (s, y)) * imQ (n (0, y)) * g (s, y) := by
  have h2 (y : Y) : ContDiff ℝ ∞ fun r => n (r, y) :=
    (hn.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  have h3 (s : ℝ) (y : Y) := star_mul_phase (h1 (0, y)) (ξ s y)
  have h4 (y : Y) (s : ℝ) := normSq_turnAlong (h2 y) (fun r => h1 (r, y)) s
  refine ⟨fun p => (Real.cos (ξ p.1 p.2) + Real.sin (ξ p.1 p.2) * imQ (n (0, p.2))) *
    turnAlong (fun r => n (r, p.2)) p.1, contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (contMDiff_phase hξ (u := fun y => n (0, y)) (hn.comp (contMDiff_const.prodMk contMDiff_id)))
        (contMDiff_turnAlong hn), fun y => ?_, fun s y => rfl, fun p => ?_, fun s y => ?_⟩
  · simp [hξ0, turnAlong_zero (h2 y)]
  · rw [map_mul, (h3 p.1 p.2).1, h4, one_mul]
  · refine (imQ_eq_turnAlong (h2 y) (fun r => h1 (r, y)) s).trans ?_
    conv_lhs => rw [← (h3 s y).2]
    simp only [star_mul, mul_assoc]

include h in
/-- The fields which are carried back are turned by parallel transport, up to a phase. -/
private theorem exists_areConjugate {ξ : ℝ → Y → ℝ}
    (hξ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × Y => ξ p.1 p.2) (hξ0 : ∀ y, ξ 0 y = 0) :
    let u := SeibergWitten.direction (P.isLocalFrameOn 0) (P.datum 0).field
    ∃ g : ℝ × Y → ℍ[ℝ], ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧ (∀ y, g (0, y) = 1) ∧
      (∀ s y, g (s, y) = (Real.cos (ξ s y) + Real.sin (ξ s y) * imQ (u y)) *
        turnAlong (fun r => (backMatrix P Φ (r, y))ᵀ *ᵥ u (Φ r y)) s) ∧
      ∀ s, AreConjugate (P.isLocalFrameOn 0) (fun y => g (s, y)) (P.datum 0).field
        (backField P Φ s) (P.datum 0).perturbation (P.datum 0).perturbation := by
  intro u
  obtain ⟨g, hg, hg0, hg1, hg2, hg3⟩ := exists_turn (n := fun p : ℝ × Y =>
    SeibergWitten.direction (P.isLocalFrameOn 0) (backField P Φ p.1) p.2)
      h.contMDiff_direction_backField (fun p => dotProduct_direction_self (P.isLocalFrameOn 0) _
        (backField_ne_zero p.1 p.2)) hξ hξ0
  have h1 (y : Y) :
      SeibergWitten.direction (P.isLocalFrameOn 0) (backField P Φ 0) y = u y := by
    have h1 := h.direction_backField_zero (0, y)
    rwa [h.backMatrix_zero, Matrix.transpose_one, Matrix.one_mulVec, h.map_zero] at h1
  refine ⟨g, hg, hg0, fun s y => ?_, fun s => ⟨SeibergWitten.contMDiff_direction
    (P.isLocalFrameOn 0) (P.datum 0).field (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero,
      (P.datum 0).field_ne_zero, hg.comp (contMDiff_const.prodMk contMDiff_id), fun y => hg2 _,
        fun y => ?_, fun x => Prod.ext rfl (funext fun y => (zero_mul _).symm)⟩⟩
  · refine (hg1 s y).trans (congrArg₂ (fun n v => (Real.cos (ξ s y) + Real.sin (ξ s y) * imQ n) *
      turnAlong v s) (h1 y) (funext fun r => h.direction_backField_zero (r, y)))
  · exact (hg3 s y).trans (congrArg (fun n => star (g (s, y)) * imQ n * g (s, y)) (h1 y))

omit [ConnectedSpace Y] in
include h in
private theorem backMatrix_mulVec_form (s : ℝ) (y : Y) :
    backMatrix P Φ (s, y) *ᵥ P.form 0 y = P.form s (Φ s y) := by
  have h1 : ∑ i, (backMatrix P Φ (s, y) *ᵥ P.form 0 y) i • backFrame P Φ s i y =
      ∑ j, P.form 0 y j • P.frame 0 j y := by
    rw [HeegaardPlug.sum_smul_eq (P.isLocalFrameOn 0) (f := backFrame P Φ s)]
    refine Finset.sum_congr rfl fun j _ => congrArg (· • _) (congrFun ?_ j)
    refine (Matrix.mulVec_mulVec _ _ _).trans ?_
    exact (congrArg (· *ᵥ _) (mul_eq_one_comm.1 (h.backMatrix_mul_transpose (s, y)))).trans
      (Matrix.one_mulVec _)
  have h2 := (congrArg (mfderiv (𝓡 3) (𝓡 3) (Φ s) y) h1).trans (h.mfderiv_form s y)
  have h3 : ∑ i, (backMatrix P Φ (s, y) *ᵥ P.form 0 y) i • P.frame s i (Φ s y) =
      ∑ k, P.form s (Φ s y) k • P.frame s k (Φ s y) := by
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
      ((map_sum (mfderiv (𝓡 3) (𝓡 3) (Φ s) y) _ _).symm.trans h2)
    exact ((map_smul (mfderiv (𝓡 3) (𝓡 3) (Φ s) y) _ _).trans
      (congrArg (_ • ·) (mfderiv_backFrame s k y))).symm
  funext k
  have h4 := congrArg ((P.isLocalFrameOn s).coeff k (Φ s y)) h3
  rwa [(P.isLocalFrameOn s).coeff_sum_smul (mem_univ _),
    (P.isLocalFrameOn s).coeff_sum_smul (mem_univ _)] at h4

omit [ConnectedSpace Y] in
include h in
/-- At the time zero the frame is not rotated. -/
private theorem rotatedField_zero (x : MonopoleFloer.Field Y) :
    rotatedField (P.isLocalFrameOn 0) (backFrame P Φ 0) (backField P Φ 0) x = x := by
  have h1 (y : Y) : frameMatrix (P.isLocalFrameOn 0) (backFrame P Φ 0) y = 1 := h.backMatrix_zero y
  have h2 (n : Fin 3) (y : Y) :
      frameRotationForm (P.isLocalFrameOn 0) (backFrame P Φ 0) (backField P Φ 0) n y = 0 := by
    have h3 (i j : Fin 3) : frameDeriv (P.frame 0) j
        (fun z => frameMatrix (P.isLocalFrameOn 0) (backFrame P Φ 0) z i) y = 0 := by
      simp only [h1]
      exact DFunLike.congr_fun mfderiv_const _
    simp [frameRotationForm, angularVelocity, h3]
  refine Prod.ext (funext fun y => funext fun m => ?_) (funext fun y => ?_)
  · show ∑ n, frameMatrix (P.isLocalFrameOn 0) (backFrame P Φ 0) y m n * (x.1 y n -
      frameRotationForm (P.isLocalFrameOn 0) (backFrame P Φ 0) (backField P Φ 0) n y) = _
    simp [h1, h2, Matrix.one_apply]
  · exact (congrArg (rotQ · (x.2 y)) (h1 y)).trans (rotQ_one _)

include h in
/-- The rotated pairs depend smoothly on the time. -/
private theorem isSmoothFamily_rotatedField {x : ℝ → MonopoleFloer.Field Y}
    (hx : IsSmoothFamily x) : IsSmoothFamily fun s =>
      rotatedField (P.isLocalFrameOn 0) (backFrame P Φ s) (backField P Φ s) (x s) := by
  have hA (j : Fin 3) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p => backMatrix P Φ p j := contMDiff_pi_space.2 fun k => h.contMDiff_backMatrix j k
  have hω (n : Fin 3) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y =>
      angularVelocity (P.frame 0) (fun i z => backMatrix P Φ (p.1, z) i) n p.2 :=
    (contMDiff_const : ContMDiff _ 𝓘(ℝ) ∞ fun _ : ℝ × Y => (1 / 2 : ℝ)).smul
      (contMDiff_finsetSum fun j _ => contMDiff_cross (contMDiff_frameDeriv_family
        (P.isLocalFrameOn 0) n (F := fun s z => backMatrix P Φ (s, z) j) (hA j)) (hA j))
  refine ⟨contMDiff_pi_space.2 fun m => (contMDiff_finsetSum (t := Finset.univ) fun n _ =>
    (h.contMDiff_backMatrix m n).mul ((contMDiff_pi_space.1 hx.1 n).sub (contMDiff_dotProduct
      h.contMDiff_direction_backField (hω n)))).congr fun p => rfl, ?_⟩
  refine ((reQL.contMDiff.comp hx.2).add (contMDiff_bilin rotImL (contMDiff_pi_space.2 hA)
    hx.2)).congr fun p => rotQ_eq_reQL_add_rotImL _ _

include h in
/-- **The copies**: the pairs at the time zero correspond to those at all times, smoothly in the
time.  The matrices `R` rotate the frames, and the spinors follow them by parallel transport of the
direction, up to the phase `ξ`. -/
theorem exists_pairIso_rotation {ξ : ℝ → Y → ℝ}
    (hξ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × Y => ξ p.1 p.2) (hξ0 : ∀ y, ξ 0 y = 0) :
    let u := SeibergWitten.direction (P.isLocalFrameOn 0) (P.datum 0).field
    ∃ (F : ℝ → PairIso Y Y) (R : ℝ → Y → Matrix (Fin 3) (Fin 3) ℝ),
    ((∀ s, (F s).map = (Φ s).symm.toEquiv) ∧
      (∀ s, (F s).CarriesGradient (P.isLocalFrameOn 0) (P.datum 0).field (P.datum 0).perturbation
        (P.isLocalFrameOn s) (P.datum s).field (P.datum s).perturbation) ∧
      (∀ x, (F 0).pair x = x) ∧ (∀ s y p, ‖(F s).spinor y p‖ = ‖p‖) ∧
        ∀ x, IsSmoothField x → IsSmoothFamily fun s => (F s).pair x) ∧
      (∀ s y, R s y * (R s y)ᵀ = 1 ∧ (R s y).det = 1) ∧
      (∀ s y i, mfderiv (𝓡 3) (𝓡 3) (Φ s).symm y (P.frame s i y) =
        ∑ k, R s y i k • P.frame 0 k ((Φ s).symm y)) ∧
      (∀ s y a, (F s).form y a = R s y *ᵥ a) ∧
      ∀ s y p, (F s).spinor (Φ s y) p = rotQ (R s (Φ s y))
        (p * ((Real.cos (ξ s y) + Real.sin (ξ s y) * imQ (u y)) *
          turnAlong (fun r => (R r (Φ r y))ᵀ *ᵥ u (Φ r y)) s)) := by
  obtain ⟨g, hg, hg0, hg1, hgs⟩ := h.exists_areConjugate hξ hξ0
  let F₁ (s : ℝ) := PairIso.conjugate (P.isLocalFrameOn 0) (P.datum 0).field (hgs s).normSq_eq_one
  let F₂ (s : ℝ) := PairIso.rotate (P.isLocalFrameOn 0) (backFrame P Φ s) (backField P Φ s)
    fun y => h.backMatrix_mul_transpose (s, y)
  have hF (s : ℝ) (x : MonopoleFloer.Field Y) :
      (((F₁ s).trans (F₂ s)).trans (PairIso.carry (Φ s))).pair x = (PairIso.carry (Φ s)).pair
        (rotatedField (P.isLocalFrameOn 0) (backFrame P Φ s) (backField P Φ s)
          (conjugateField (P.isLocalFrameOn 0) (P.datum 0).field (fun y => g (s, y)) x)) := by
    refine (PairIso.pair_trans _ _ _).trans (congrArg _ ((PairIso.pair_trans _ _ _).trans
      ((PairIso.pair_rotate _ _ _).trans (congrArg _ (PairIso.pair_conjugate _ _ _)))))
  refine ⟨fun s => ((F₁ s).trans (F₂ s)).trans (PairIso.carry (Φ s)),
    fun s y => backMatrix P Φ (s, (Φ s).symm y), ⟨fun s => rfl, fun s =>
    ((PairIso.carriesGradient_conjugate (hgs s)).trans (PairIso.carriesGradient_rotate
      (isLocalFrameOn_backFrame s) _ (fun y => h.det_backMatrix (s, y)) (contMDiff_backField s)
      (backField_ne_zero s) (q' := fun _ => (fun y => backMatrix P Φ (s, y) *ᵥ P.form 0 y, 0))
      fun x _ => ?_)).trans (PairIso.carriesGradient_carry (fun i y => mfderiv_backFrame s i y)
        (contMDiff_backField s) (backField_ne_zero s) (fun y => ?_) fun x _ => ?_), fun x => ?_,
        fun s y p => ?_, fun x hx => ?_⟩, fun s y => ⟨h.backMatrix_mul_transpose _,
        h.det_backMatrix _⟩, fun s y i => ?_, fun s y a => rfl, fun s y p => ?_⟩
  · exact Prod.ext rfl (funext fun y => (rotQ_zero _).symm)
  · rw [direction_datum, direction_backField]
  · refine Prod.ext (funext fun y => ?_) rfl
    exact (congrArg (P.form s) ((Φ s).apply_symm_apply y).symm).trans
      (h.backMatrix_mulVec_form s ((Φ s).symm y)).symm
  · rw [hF, h.rotatedField_zero, PairIso.pair_carry, h.map_zero, show (fun y => g (0, y)) =
      fun _ => 1 from funext hg0]
    refine Prod.ext (funext fun y => ?_) (funext fun y => mul_one _)
    exact (congrArg (x.1 y + ·) (Cylinder.conjugationForm_one y)).trans (add_zero _)
  · have h1 (y : Y) : ‖g (s, y)‖ = 1 := by
      have := (hgs s).normSq_eq_one y
      rwa [Quaternion.normSq_eq_norm_mul_self, mul_self_eq_one_iff, or_iff_left] at this
      linarith [norm_nonneg (g (s, y))]
    refine (norm_rotQ (h.backMatrix_mul_transpose (s, (Φ s).symm y)) _).trans ?_
    exact (norm_mul p (g (s, (Φ s).symm y))).trans (by rw [h1, mul_one])
  · have h1 : IsSmoothFamily fun s =>
        conjugateField (P.isLocalFrameOn 0) (P.datum 0).field (fun y => g (s, y)) x := by
      have h5 (i : Fin 3) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
          fun p : ℝ × Y => mulFrameVec (P.frame 0) (fun y => g (p.1, y)) i p.2 :=
        imVecCLM.contMDiff.comp (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
          (contMDiff_frameDeriv_family (P.isLocalFrameOn 0) i (F := fun s y => g (s, y)) hg)
            (contMDiff_star_quaternion hg))
      refine ⟨(hx.1.comp contMDiff_snd).add (contMDiff_pi_space.2 fun i => contMDiff_const.mul
        (contMDiff_dotProduct (h5 i) ((SeibergWitten.contMDiff_direction (P.isLocalFrameOn 0)
          (P.datum 0).field (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero).comp
            contMDiff_snd))), contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
              (hx.2.comp contMDiff_snd) hg⟩
    have h2 := h.isSmoothFamily_rotatedField h1
    have h3 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) ∞
        fun p : ℝ × Y => (p.1, (Φ p.1).symm p.2) := contMDiff_fst.prodMk h.contMDiff_symm
    have h4 (s : ℝ) := (hF s x).trans (PairIso.pair_carry (Φ s) _)
    exact ⟨(h2.1.comp h3).congr fun p => congrArg (fun z => z.1 p.2) (h4 p.1),
      (h2.2.comp h3).congr fun p => congrArg (fun z => z.2 p.2) (h4 p.1)⟩
  · exact (pushFrame_apply (Φ s).symm (P.frame s) i y).symm.trans
      (sum_frameMatrix_smul (P.isLocalFrameOn 0) (backFrame P Φ s) i ((Φ s).symm y)).symm
  · refine congrArg (fun q => rotQ _ (p * q)) ((congrArg (fun z => g (s, z))
      ((Φ s).symm_apply_apply y)).trans ?_)
    simp only [(Φ _).symm_apply_apply, hg1]

include h in
/-- **The copies**: the pairs at the time zero correspond to those at all times, smoothly in the
time. -/
theorem exists_pairIso : ∃ F : ℝ → PairIso Y Y, (∀ s, (F s).map = (Φ s).symm.toEquiv) ∧
    (∀ s, (F s).CarriesGradient (P.isLocalFrameOn 0) (P.datum 0).field (P.datum 0).perturbation
      (P.isLocalFrameOn s) (P.datum s).field (P.datum s).perturbation) ∧
      (∀ x, (F 0).pair x = x) ∧ (∀ s y p, ‖(F s).spinor y p‖ = ‖p‖) ∧
        ∀ x, IsSmoothField x → IsSmoothFamily fun s => (F s).pair x :=
  let ⟨F, _, hF, _⟩ := h.exists_pairIso_rotation (ξ := fun _ _ => 0) contMDiff_const fun _ => rfl
  ⟨F, hF⟩

end IsCopied

end FurtherProofs.MonopoleKnot.DataPath
