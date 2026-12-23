/-
The full face for data that are the solid angle of a direction.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.FaceSum

/-!
# The full face for constant data

Where the edges of the one finite block of all vertices see only a direction that is linear in
the difference of the offsets, with coefficients moving with the place of the block, all forms
factor through too few dimensions and the flux vanishes.

## Main results

* `Manifold3.KKT.BlockMap.fluxDensity_eq_zero_of_linearDirection`
* `Manifold3.KKT.BlockMap.graphFace_eq_zero_of_linearDirection`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Jacobi Jacobi.PointClusters

noncomputable section

namespace Manifold3.KKT

namespace BlockMap

variable {m : ℕ} {ι : Type*} [DecidableEq ι] {cl : Option (Fin m) → ι} (f : BlockMap cl)
  {γ : Fin m → Fin m → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {I : Set ℝ} {U : Set (Fin m → R3)} {t : ℝ}

/-- At the offsets `q` the edges see a direction linear in the difference of the offsets. -/
def HasLinearDirection (γ : Fin m → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ) (t : ℝ) (v : Fin m)
    (q : Fin m → R3) : Prop :=
  ∃ (A : R3 →ₗ[ℝ] R3) (A' : R3 →ₗ[ℝ] R3 →ₗ[ℝ] R3), ∀ a b, a ≠ b → ∀ w,
    A' (position (some v) w.2) (f.offsetVector (some a, some b) q) +
      A (f.offsetVector (some a, some b) w.2) = 0 → γ a b (t, q) w = 0

/-- **With a linear direction the flux on the full face vanishes.** -/
theorem fluxDensity_eq_zero_of_linearDirection {p : Fin m × Fin 3 → Fin m × Fin 3}
    {T : Finset (Fin m × Fin 3)} (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (hloop : ∀ h, (p h).1 ≠ h.1) (hγ : f.HasFaceShape γ I U) (ht : t ∈ I) {q : Fin m → R3}
    (hq : q ∈ f.genericSet U) {v : Fin m} (hfull : ∀ u, f.first (some u) = some v)
    (hlin : f.HasLinearDirection γ t v q) (ℓ : (Fin m → R3) →L[ℝ] ℝ) :
    fluxDensity hp hT (pairForms p γ) (t, q) ℓ = 0 := by
  classical
  obtain ⟨A, A', hA⟩ := hlin
  let S := {u : Fin m // u ≠ v}
  let Λ : ℝ × (Fin m → R3) →ₗ[ℝ] S → R3 := LinearMap.pi fun u =>
    ((A'.flip (q u.1)).comp (LinearMap.proj v) + A.comp (LinearMap.proj u.1)).comp
      (LinearMap.snd ℝ ℝ (Fin m → R3))
  refine DFunLike.congr_fun (fluxForm_eq_zero_of_rank hp hT _ _ (Q := fun _ => True)
    (fun _ _ => trivial) Λ ?_ fun h _ _ x y hx => ?_) _
  · have hS : Fintype.card S < m := by
      simpa [S] using Fintype.card_subtype_lt (p := fun u : Fin m => u ≠ v) (x := v) (by simp)
    rw [Module.finrank_pi_fintype, Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)]
    simp only [finrank_euclideanSpace_fin, Finset.sum_const, smul_eq_mul, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
    omega
  · have hz : ∀ u : Fin m,
        A' (position (some v) x.2) (f.offset (some u) q) + A (f.offset (some u) x.2) = 0 := by
      intro u
      rcases eq_or_ne u v with rfl | hu
      · simp [offset, hfull u]
      · have hne : f.first (some u) ≠ some u := by simp [hfull u, Ne.symm hu]
        have := congrFun hx ⟨u, hu⟩
        simpa [Λ, offset, hne, position_apply] using this
    have hkill : ∀ a b, A' (position (some v) x.2) (f.offsetVector (some a, some b) q) +
        A (f.offsetVector (some a, some b) x.2) = 0 := fun a b => by
      simp only [offsetVector, sub_apply, map_sub]
      linear_combination (norm := abel) hz a - hz b
    simp only [formsAt_apply, pairForms]
    refine ⟨by rw [hA _ _ (hloop h).symm _ (hkill _ _)]; rfl, ?_⟩
    rw [← hγ.symm t ht q hq h.1 (p h).1 (hloop h).symm, hA _ _ (hloop h) _ (hkill _ _)]
    rfl

/-- **With linear directions the full face is zero.** -/
theorem graphFace_eq_zero_of_linearDirection {W : (Fin m → R3) → ℝ} (hWU : tsupport W ⊆ U)
    {D : Diagram (Fin m) Empty} (hD : D.IsLoopFree) (hγ : f.HasFaceShape γ I U) (ht : t ∈ I)
    {v : Fin m} (hfull : ∀ u, f.first (some u) = some v)
    (hlin : ∀ q ∈ f.genericSet U, f.HasLinearDirection γ t v q) :
    f.graphFace W γ t D = 0 := by
  rw [graphFace, f.faceDensity_eq_zero_ae _ _ hWU fun q hq ℓ =>
    f.fluxDensity_eq_zero_of_linearDirection _ _ ((Vacuum.isLoopFree_iff D).1 hD) hγ ht hq hfull
      (hlin q hq) ℓ, mul_zero]

end BlockMap

end Manifold3.KKT

end
