/-
The tube around the new core of a surgery: surgery along it is surgery along the old tube.
-/
import Canon.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold3.OrientedSurgeryCompose

/-!
# The tube around the new cores

Let `M` be obtained from `Y` by surgery along a tube `T` with coefficients `p i / q i`, and let
`r i`, `s i` complete these to integral matrices of determinant one.  The cores of the new solid
tori form a link of `M` with a tube `T'`, the complements of the two links are homeomorphic, and
in this identification the torus coordinates are changed by the matrices.  Surgery along `T'`
with coefficients `a i / b i` is therefore surgery along `T` with coefficients
`(p i a i + r i b i) / (q i a i + s i b i)`.

## Main results

* `Manifold3.IsOrientedDehnSurgery.exists_coreTube`: the tube `T'`, with the identification of
  the complements and of the surgeries.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {oY : Manifold.Orientation (𝓡 3) Y} {oM : Manifold.Orientation (𝓡 3) M}
  {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L} {p q : Fin n → ℤ}

/-- **The tube around the new cores.**  If `(M, oM)` is the surgery of `(Y, oY)` along `T` with
coefficients `p i / q i`, there are a positively oriented tube `T'` of a link `K` of `M`, integers
`r i`, `s i` with `s i p i - q i r i = 1` and a homeomorphism of the complements which carries
`T i (q i θ + s i t, exp (u + (p i θ + r i t) I))` to `T' i (t, exp (u + θ I))`; and an oriented
manifold is the surgery along `T'` with coefficients `a i / b i` exactly when it is the surgery
along `T` with coefficients `(p i a i + r i b i) / (q i a i + s i b i)`. -/
theorem IsOrientedDehnSurgery.exists_coreTube (hs : IsOrientedDehnSurgery oY T p q oM) :
    ∃ (K : Knot.Link (𝓡 3) M n) (T' : Knot.Tube K) (r s : Fin n → ℤ)
      (Φ : L.complement ≃ₜ K.complement),
      (∀ i, s i * p i - q i * r i = 1) ∧ T'.PreservesOrientation oM ∧
      (∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
        (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
          Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
        (Φ y : M) = T' i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) ∧
      ∀ (a b : Fin n → ℤ) {P : Type} [TopologicalSpace P]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
        (oP : Manifold.Orientation (𝓡 3) P),
        IsOrientedDehnSurgery oM T' a b oP ↔
          IsOrientedDehnSurgery oY T (fun i => p i * a i + r i * b i)
            (fun i => q i * a i + s i * b i) oP := by
  obtain ⟨-, hTo, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := hs
  obtain ⟨K, T', e', hT', he', hes', heo', hcov', hinv, hglue'⟩ :=
    SurgeryData.exists_dual he hes heo hhs
      (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue
  have hK : ∀ i t, K i t = h i (t, 0) := fun i t => by rw [← T'.core, hT']
  have hr := SurgeryData.range_eq_complement he.isInducing (fun i => (hhs i).continuous) hcov
    hglue hK
  have hr' : range e' = (L.complement : Set Y) := by
    ext x
    refine ⟨?_, fun hx => ⟨SurgeryData.complementHomeomorph he.isEmbedding hr ⟨x, hx⟩,
      hinv _ ⟨x, hx⟩ rfl⟩⟩
    rintro ⟨m, rfl⟩
    obtain ⟨y, rfl⟩ := (SurgeryData.complementHomeomorph he.isEmbedding hr).surjective m
    rw [hinv _ y rfl]
    exact y.2
  have hT'o : T'.PreservesOrientation oM := fun i => by
    rw [show T' i = h i from funext (hT' i)]
    exact hho i
  refine ⟨K, T', r, s, SurgeryData.complementHomeomorph he.isEmbedding hr, hdet, hT'o,
    fun i y t u θ hy => ?_, fun a b P _ _ _ oP => ⟨?_, ?_⟩⟩
  · rw [SurgeryData.coe_complementHomeomorph, hT']
    exact hglue i y t u θ hy
  · rintro ⟨hP, -, e₂, g, r₂, s₂, he₂, hes₂, heo₂, hgs, hgo, hcov₂, hdet₂, hglue₂⟩
    obtain ⟨E, hE, hEs, hEo, hEcov, hEglue⟩ :=
      SurgeryData.exists_compose he hes heo hglue hr hT' he₂ hes₂ heo₂ hcov₂ hglue₂
    refine ⟨hP, hTo, E, g, fun i => p i * r₂ i + r i * s₂ i, fun i => q i * r₂ i + s i * s₂ i,
      hE, hEs, hEo, hgs, hgo, hEcov, fun i => ?_, hEglue⟩
    linear_combination (s₂ i * a i - r₂ i * b i) * hdet i + hdet₂ i
  · rintro ⟨hP, -, e₂, g, r₂, s₂, he₂, hes₂, heo₂, hgs, hgo, hcov₂, hdet₂, hglue₂⟩
    obtain ⟨E, hE, hEs, hEo, hEcov, hEglue⟩ :=
      SurgeryData.exists_compose he' hes' heo' hglue' hr' (fun _ _ => rfl) he₂ hes₂ heo₂ hcov₂
        hglue₂
    refine ⟨hP, hT'o, E, g, fun i => s i * r₂ i - r i * s₂ i, fun i => p i * s₂ i - q i * r₂ i,
      hE, hEs, hEo, hgs, hgo, hEcov, fun i => ?_, fun i m t u θ hm => hEglue i m t u θ ?_⟩
    · linear_combination hdet₂ i
    · have hd : (s i : ℝ) * p i - q i * r i = 1 := by exact_mod_cast hdet i
      rw [hm]
      congr 2
      · push_cast [Pi.neg_apply]
        linear_combination -(θ * b i) * hd
      · congr 4
        push_cast [Pi.neg_apply]
        linear_combination -(θ * a i) * hd

end Manifold3
