/-
Adapted tubes: smaller radii, and the quarter turn of the ball.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossModel
import Canon.Lemmas.Skein.OrientedBall

/-!
# Adapted tubes: smaller radii and the quarter turn of the ball

Two formal properties of the tubes adapted to a ball (`Skein.KCF.IsAdaptedTube`).

## Main results

* `Skein.KCF.IsAdaptedTube.mono`: a tube adapted with one radius is adapted with every smaller
  radius.
* `Skein.KCF.IsAdaptedTube.alongSecond_of_comp_quarterTurn`: a tube adapted along the first axis
  to the ball turned by a quarter turn about the third axis is a tube adapted along the second
  axis to the ball.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A tube adapted with the radius `r` is adapted with every smaller radius. -/
theorem IsAdaptedTube.mono {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
    {F : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {c : ℝ × ℝ → M} {S : ℝ → ℝ} {e r r' : ℝ}
    {π : EuclideanSpace ℝ (Fin 3) → M} (h : IsAdaptedTube o φ F c S e r π) (hr' : 0 < r')
    (hle : r' ≤ r) : IsAdaptedTube o φ F c S e r' π :=
  { h with
    radius_pos := hr'
    radius_le := (mul_le_mul_of_nonneg_left hle (abs_nonneg e)).trans h.radius_le
    flat := fun x u hu => h.flat x u (hu.trans hle)
    adapted := fun x u z hx hu hz => h.adapted x u z hx (hu.trans hle) (hz.trans hle) }

/-- The image of the inner cube under a map is contained in its image under the map composed with
the quarter turn. -/
theorem image_innerCube_subset_image_comp_quarterTurn {M : Type*}
    (φ : EuclideanSpace ℝ (Fin 3) → M) : φ '' innerCube ⊆ (φ ∘ quarterTurn) '' innerCube := by
  rintro - ⟨p, hp, rfl⟩
  refine ⟨quarterTurn.symm p, fun k => ?_, by simp⟩
  rw [quarterTurn_symm_apply]
  fin_cases k
  · simpa using hp 1
  · simpa using hp 0
  · simpa using hp 2

/-- A tube adapted along the first axis to the ball turned by a quarter turn is a tube adapted
along the second axis to the ball, with the opposite direction across the band. -/
theorem IsAdaptedTube.alongSecond_of_comp_quarterTurn {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {h : ℝ → ℝ} {c : ℝ × ℝ → M} {S : ℝ → ℝ} {e r : ℝ}
    {π : EuclideanSpace ℝ (Fin 3) → M}
    (hT : IsAdaptedTube o (φ ∘ quarterTurn) (alongFirst h) c S (32 * -e) r π) :
    IsAdaptedTube o φ (alongSecond h) c S (-(32 * e)) r π := by
  have he : 32 * -e = -(32 * e) := by ring
  rw [he] at hT
  refine { hT with adapted := ?_, notMem_innerCube := ?_ }
  · intro x u z hx hu hz
    rw [hT.adapted x u z hx hu hz, Function.comp_apply, alongFirst, quarterTurn_apply, alongSecond]
    rfl
  · intro x u z hx hx' hmem
    exact hT.notMem_innerCube x u z hx hx' (image_innerCube_subset_image_comp_quarterTurn φ hmem)

end Skein.KCF
