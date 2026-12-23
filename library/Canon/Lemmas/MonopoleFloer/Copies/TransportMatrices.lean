/-
The matrices of an isotopy, and the pairs along it.
-/
import Canon.Lemmas.MonopoleFloer.Copies.PhasedFamilies
import Canon.Lemmas.SeibergWitten.TransportPhase

/-!
# The matrices of an isotopy

An isotopy carries frames to each other. The matrices are smooth, and they determine the pairs along
the isotopy.

## Main result

* `FurtherProofs.MonopoleKnot.exists_matrix_transport`
-/

open scoped ContDiff Manifold Matrix Quaternion
open Set Manifold MonopoleFloer SeibergWitten

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- Matrices in a frame are unique. -/
private theorem matrix_eq {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {y : Y}
    {v : Fin 3 → TangentSpace (𝓡 3) y} {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i, v i = ∑ k, A i k • e k y) (hB : ∀ i, v i = ∑ k, B i k • e k y) : A = B := by
  ext i k
  exact (he.coeff_sum_smul (mem_univ y) (A i) k).symm.trans
    ((congrArg (he.coeff k y) ((hA i).symm.trans (hB i))).trans
      (he.coeff_sum_smul (mem_univ y) (B i) k))

variable [CompactSpace Y] [T2Space Y] {Ψ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  (hΨ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => Ψ p.1 p.2)
include hΨ

/-- The matrices of an isotopy in the frames of data are smooth. -/
private theorem exists_contMDiff_matrix (P : DataPath Y) :
    ∃ A : ℝ → Y → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × Y => A p.1 p.2 i j) ∧
      ∀ u y i, mfderiv (𝓡 3) (𝓡 3) (Ψ u).symm y (P.frame u i y) =
        ∑ k, A u y i k • P.frame 0 k ((Ψ u).symm y) := by
  have he := P.isLocalFrameOn 0
  have hΨ' : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => (Ψ p.1).symm p.2 := fun _ =>
    contMDiffAt_symm_family hΨ BoundarylessManifold.isInteriorPoint
  refine ⟨fun u y => .of fun i j => he.coeff j ((Ψ u).symm y)
    (mfderiv (𝓡 3) (𝓡 3) (Ψ u).symm y (P.frame u i y)), fun i j => ?_, fun u y i => ?_⟩
  · let η : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ :=
      ofFrame he fun k _ => (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k
    have hη (y : Y) (v : TangentSpace (𝓡 3) y) : η y (fun _ => v) = he.coeff j y v :=
      (ofFrame_apply he _ _ v).trans (by simp [Pi.single_apply])
    have h1 (k : Fin 3) := HeegaardPlug.contMDiff_pullback_family
      (isSmoothForm_ofFrame he (a := fun k _ => (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k)
        fun _ => contMDiff_const) (θ := fun s => (Ψ s).symm) hΨ'
          (contMDiffOn_univ.1 (he.contMDiffOn k))
    refine (contMDiff_finsetSum (t := Finset.univ) fun k _ =>
      (P.contMDiff_frame i k).mul (h1 k)).congr fun p => ?_
    let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (he.coeff j ((Ψ p.1).symm p.2)).comp
      (mfderiv (𝓡 3) (𝓡 3) (Ψ p.1).symm p.2).toLinearMap
    refine (congrArg L (sum_frameMatrix_smul he (P.frame p.1) i p.2)).symm.trans
      ((map_sum L _ _).trans (Finset.sum_congr rfl fun k _ => (map_smul L _ _).trans ?_))
    exact congrArg (_ * ·) (hη _ _).symm
  · exact he.coeff_sum_eq (fun _ => mfderiv (𝓡 3) (𝓡 3) (Ψ u).symm y (P.frame u i y))
      (mem_univ ((Ψ u).symm y))

/-- **The matrices `A` of an isotopy** in the frames of data, and the directions `n` which they
carry back. They determine the pairs along the isotopy, whatever the time `ψ` is. -/
theorem exists_matrix_transport (P : DataPath Y) : ∃ A : ℝ → Y → Matrix (Fin 3) (Fin 3) ℝ,
    (∀ u y i, mfderiv (𝓡 3) (𝓡 3) (Ψ u).symm y (P.frame u i y) =
      ∑ k, A u y i k • P.frame 0 k ((Ψ u).symm y)) ∧
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y =>
      (A p.1 (Ψ p.1 p.2))ᵀ *ᵥ P.direction (Ψ p.1 p.2)) ∧
    ∀ {ψ : ℝ → ℝ} (_ : ψ 0 = 0) {ξ : ℝ → Y → ℝ} {I : ℝ → PairIso Y Y}
      (_ : IsPhasedFamily P.direction (fun v => P.frame (ψ v)) (fun v => Ψ (ψ v)) ξ I) (v : ℝ)
      (y : Y), A (ψ v) y * (A (ψ v) y)ᵀ = 1 ∧ (∀ a, (I v).form y a = A (ψ v) y *ᵥ a) ∧
        ∀ p, (I v).spinor (Ψ (ψ v) y) p = rotQ (A (ψ v) (Ψ (ψ v) y))
          (p * ((Real.cos (ξ v y) + Real.sin (ξ v y) * imQ (P.direction y)) *
            turnAlong (fun r => (A (ψ r) (Ψ (ψ r) y))ᵀ *ᵥ P.direction (Ψ (ψ r) y)) v)) := by
  obtain ⟨A, hA, hd⟩ := exists_contMDiff_matrix hΨ P
  have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) ∞ fun p : ℝ × Y => (p.1, Ψ p.1 p.2) :=
    contMDiff_fst.prodMk hΨ
  refine ⟨A, hd, contMDiff_pi_space.2 fun i => (contMDiff_finsetSum (t := Finset.univ) fun j _ =>
    ((hA j i).comp h1).mul ((contMDiff_pi_space.1 P.contMDiff_direction j).comp hΨ)).congr
      fun p => rfl, fun {ψ} h0 {ξ I} hI v y => ?_⟩
  obtain ⟨R, hR, hd', hf, hs⟩ := hI.exists_rotation
  have h2 (v : ℝ) (y : Y) : R v y = A (ψ v) y :=
    matrix_eq (P.isLocalFrameOn 0) (fun i => by simpa only [h0] using hd' v y i) (hd _ _)
  simp only [← h2]
  exact ⟨(hR v y).1, hf v y, hs v y⟩

end FurtherProofs.MonopoleKnot
