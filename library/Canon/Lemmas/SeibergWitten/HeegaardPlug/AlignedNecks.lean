/-
The lines of an aligned field in the necks of its handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BentNecks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledCurve

/-!
# The necks of an aligned field

Fields with bent necks differ from the aligned field in the necks of the handles, where their lines
may have a slope. The aligned field is the one with the slope zero.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.hasBentNecks`
-/

open Manifold Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- **An aligned field has bent necks**, with the slope zero. -/
theorem AlignedField.hasBentNecks (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B) :
    N.HasBentNecks N.toExactField where
  frame_eq := rfl
  form_eq _ _ := rfl
  exists_vector_eq j z t hz ht := by
    intro y
    have h1 : neckPoint w H.radius (z, t) ∈ ball 0 B := mem_ball_zero_iff.2
      (hB _ (by linarith) ⟨by linarith [ht.1], ht.2⟩)
    refine ⟨0, 1 / μ, by simp, by simp, by simp, by positivity, ?_⟩
    have h2 := (H.isLineMap z t (by linarith [ht.1]) (by
      rw [H.stretch_eq_one _ ht.2]
      linarith)).mfderiv_apply
    rw [one_smul, mfderiv_eq_fderiv] at h2
    have h3 : N.vector (N.field y) y =
        zeroSign j • N.vector (H.field (neckPoint w H.radius (z, t))) y := by
      rw [(N.isScaled j).field_apply _ h1, ← N.coord_symm_apply, ← N.coord_symm_apply, map_smul]
    let Φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) (N.handle j) (neckPoint w H.radius (z, t))
    have h4 := (congrArg Φ h2).trans
      ((N.isScaled j).mfderiv_vector h1 (H.field (neckPoint w H.radius (z, t))))
    refine Eq.trans ?_ (congrArg ((zeroSign j * (1 / μ)) • ·) h4).symm
    change N.vector (N.field y) y = (zeroSign j * (1 / μ)) • μ • N.vector _ y
    rw [h3, smul_smul]
    congr 1
    field_simp
  abs_form_sub_le j z t _ _ u := by
    intro _ _
    rw [sub_self, abs_zero]
    positivity

end SeibergWitten.HeegaardPlug
