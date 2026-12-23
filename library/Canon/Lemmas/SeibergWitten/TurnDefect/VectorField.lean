/-
The parity of a vector field does not depend on the frame.
-/
import Canon.Lemmas.SeibergWitten.DirectionHomotopy
import Canon.Lemmas.SeibergWitten.Reduction.PolarFrame
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsRotation
import Canon.Lemmas.SeibergWitten.TurnDefect.FramePath
import Canon.Lemmas.SeibergWitten.TurnDefect.Rotation

/-!
# The parity of a vector field

The parity of the direction of a vector field without zeros is the same in all frames of one
orientation, and for fields joined by a path of fields without zeros: a second frame is a rotation
of a frame with a positive definite matrix in the first, which is joined to it by a segment.

## Main results

* `SeibergWitten.turnParity_eq_of_vectorField`: one parity.
-/

open MeasureTheory Set Module Manifold Matrix
open scoped Manifold ContDiff Matrix

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x} {u u' : (x : M) → TangentSpace I x}

/-- The directions of a smooth path of fields in a smooth path of frames form a smooth family. -/
private theorem contMDiff_direction_family [FiniteDimensional ℝ E]
    {e' : ℝ → Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
    (he' : ∀ t, IsLocalFrameOn I E ∞ (e' t) univ)
    (hA : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      fun p : ℝ × M => frameMatrix he (e' p.1) p.2 i j)
    {Q : ℝ → (x : M) → TangentSpace I x}
    (hQ : ContMDiff (𝓘(ℝ).prod I) I.tangent ∞
      fun p : ℝ × M => (⟨p.2, Q p.1 p.2⟩ : TangentBundle I M)) (hQ0 : ∀ t x, Q t x ≠ 0) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : ℝ × M => direction (he' p.1) (Q p.1) p.2 := by
  have hc : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : ℝ × M => fun j => he.coeff j p.2 (Q p.1 p.2) :=
    ContMDiff.comp (g := fun p : TangentBundle I M => fun j => he.coeff j p.1 p.2)
      (f := fun p : ℝ × M => (⟨p.2, Q p.1 p.2⟩ : TangentBundle I M))
      (contMDiff_frame_coeff_totalSpace he) hQ
  have hinv : ∀ p : ℝ × M, ∀ i j,
      frameMatrix (he' p.1) e p.2 i j = (frameMatrix he (e' p.1) p.2)⁻¹ i j := fun p i j => by
    rw [Matrix.inv_eq_left_inv (B := frameMatrix (he' p.1) e p.2) ?_]
    ext m l
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact frameMatrix_mul_frameMatrix he (he' p.1) p.2 m l
  have hv : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : ℝ × M => fun i => (he' p.1).coeff i p.2 (Q p.1 p.2) := by
    refine contMDiff_pi_space.2 fun i => ?_
    simp only [fun p : ℝ × M => coeff_eq_sum_coeff_mul_frameMatrix he (he' p.1) p.2 (Q p.1 p.2) i,
      hinv]
    exact ContMDiff.sum fun j _ =>
      (contMDiff_pi_space.1 hc j).mul (contMDiff_inv_frameMatrix_family he he' hA j i)
  intro p
  exact (contDiffAt_inv_sqrt_smul
    (y := fun i => (he' p.1).coeff i p.2 (Q p.1 p.2))
    (sum_sq_coeff_ne_zero (he' p.1) (hQ0 p.1 p.2))).comp_contMDiffAt (hv p)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- Equal frames and fields have one parity. -/
private theorem turnParity_congr (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (h : e = e')
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {q q' : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q)
    (hq' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q') (h' : q = q') :
    turnParity hE he hu hq = turnParity hE he' hu hq' := by
  subst h h'
  rfl

/-- **The parity of a vector field**: it does not depend on the frame within an orientation, on
the field of the spinor bundle, or on the field within a path of fields without zeros. -/
theorem turnParity_eq_of_vectorField (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hdet : ∀ x, 0 < (frameMatrix he e' x).det)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    {Q : ℝ → (x : M) → TangentSpace I x}
    (hQ : ContMDiff (𝓘(ℝ).prod I) I.tangent ∞
      fun p : ℝ × M => (⟨p.2, Q p.1 p.2⟩ : TangentBundle I M)) (hQ0 : ∀ t x, Q t x ≠ 0)
    (h₀ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he (Q 0)))
    (h₁ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he' (Q 1))) :
    turnParity hE he hu h₀ = turnParity hE he' hu' h₁ := by
  obtain ⟨e'', he'', hpd, horth, hrot⟩ := exists_posDef_rotated_frame he he' hdet
  -- the segment of frames to the positive one
  let σ : ℝ → ℝ := Real.smoothTransition
  obtain ⟨P, hP⟩ : ∃ P : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ, ∀ t x, P t x =
      (1 - σ t) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + σ t • frameMatrix he e'' x :=
    ⟨_, fun _ _ => rfl⟩
  have hPpd : ∀ t x, (P t x).PosDef := fun t x => by
    rw [hP]
    rcases (Real.smoothTransition.le_one t).eq_or_lt with h | h
    · simpa [σ, h] using hpd x
    · exact (Matrix.PosDef.one.smul (sub_pos.2 h)).add_posSemidef
        ((hpd x).posSemidef.smul (Real.smoothTransition.nonneg t))
  have hPs : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × M => P p.1 p.2 i j := fun i j => by
    simp only [hP, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hσ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × M => σ p.1 :=
      Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
    exact ((contMDiff_const.sub hσ).mul contMDiff_const).add
      (hσ.mul (contMDiff_family_of_point (contMDiff_frameMatrix he he'' i j)))
  obtain ⟨f, hf⟩ : ∃ f : ℝ → Fin 3 → (x : M) → TangentSpace I x,
      f = fun t i x => ∑ j, P t x i j • e j x := ⟨_, rfl⟩
  have hfr : ∀ t, IsLocalFrameOn I E ∞ (f t) univ := fun t => by
    rw [hf]
    exact isLocalFrameOn_sum_smul he
      (fun i j => (hPs i j).comp (contMDiff_const.prodMk contMDiff_id))
      fun x => (hPpd t x).det_pos.ne'.isUnit
  have hM : ∀ t x, frameMatrix he (f t) x = P t x := fun t x =>
    frameMatrix_eq_of_forall_eq_sum_smul he fun i => by rw [hf]
  have hf0 : f 0 = e := by
    funext i x
    simp [hf, hP, σ, Matrix.one_apply]
  have hf1 : f 1 = e'' := by
    funext i x
    simp [hf, hP, σ, sum_frameMatrix_smul]
  have hfA : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      fun p : ℝ × M => frameMatrix he (f p.1) p.2 i j := fun i j => by
    simpa only [hM] using hPs i j
  have hd := contMDiff_direction_family he hfr hfA hQ hQ0
  have hslice : ∀ t, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (hfr t) (Q t)) := fun t =>
    (ContMDiff.comp (g := fun p : ℝ × M => direction (hfr p.1) (Q p.1) p.2)
      (f := fun x : M => (t, x)) hd (contMDiff_const.prodMk contMDiff_id)).congr fun x => rfl
  have hpath := turnParity_eq_of_framePath hE he hfr
    (fun t x => by rw [hM]; exact (hPpd t x).det_pos) hfA hu hu
    (Q := fun t => direction (hfr t) (Q t)) hd
    (fun t x => dotProduct_direction_self (hfr t) (Q t) (hQ0 t x)) (hslice 0) (hslice 1)
  have hd0 : direction (hfr 0) (Q 0) = direction he (Q 0) := by
    have : ∀ {g : Fin 3 → (x : M) → TangentSpace I x} (hg : IsLocalFrameOn I E ∞ g univ),
        g = e → direction hg (Q 0) = direction he (Q 0) := fun hg h => by subst h; rfl
    exact this (hfr 0) hf0
  have hd1 : direction (hfr 1) (Q 1) = direction he'' (Q 1) := by
    have : ∀ {g : Fin 3 → (x : M) → TangentSpace I x} (hg : IsLocalFrameOn I E ∞ g univ),
        g = e'' → direction hg (Q 1) = direction he'' (Q 1) := fun hg h => by subst h; rfl
    exact this (hfr 1) hf1
  rw [turnParity_congr hE he (hfr 0) hf0.symm hu h₀ (hslice 0) hd0.symm, hpath,
    turnParity_congr hE (hfr 1) he'' hf1 hu (hslice 1) (hd1 ▸ hslice 1) hd1]
  exact (turnParity_eq_of_rotation hE he' he'' horth hrot hu' hu h₁ _
    (fun x => dotProduct_direction_self he' (Q 1) (hQ0 1 x))
    fun x => direction_eq_mulVec he' he'' (horth x) (Q 1)).symm

end SeibergWitten

end
