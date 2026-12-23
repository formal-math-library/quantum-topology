/-
Shorter edges of the pages of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidSurface

/-!
# Shorter edges

The surface of a holomorphic disc in a plug is described in coordinates near the edges of the disc.
The edges may be made shorter, and the bounds larger.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.shrink`
-/

open Manifold Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ} {H : Handle w d} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ : ℝ} {q : ℂ → SymmetricProductSpace S g}

/-- A rigid surface with larger bounds and shorter edges. -/
def AlignedField.RigidSurface.shrink [MeasurableSpace M] [BorelSpace M]
    {A : Set M} {μ B η δ₁ η₁ : ℝ} {N : AlignedField F A H P ν ε δ μ B} {C : ℕ → ℝ}
    {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {x : SymmetricProductSpace S g}
    {k m n : ℕ} {σ₀ : Option ℂ} (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀)
    {K' ℓ' : ℝ} (hμ : 0 < μ) (hK : K ≤ K') (hη : 2 * K' * μ < η) (hℓ : ℓ' ≤ ℓ) :
    N.RigidSurface K' κ ℓ' C η q u G₁ G₂ x k m n δ₁ η₁ σ₀ :=
  have hI : Ioo (-(2 * ℓ')) (2 * ℓ') ⊆ Ioo (-(2 * ℓ)) (2 * ℓ) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  { R with
    isGuided := R.isGuided.mono hμ hK hℓ hη
    norm_deriv_le := fun t y => (R.norm_deriv_le t y).trans (by gcongr)
    isEdge := fun j =>
      { contDiffOn := (R.isEdge j).contDiffOn.mono (prod_mono_right hI)
        im_eq_zero := (R.isEdge j).im_eq_zero
        fderiv_apply := fun s r hr => (R.isEdge j).fderiv_apply s r ⟨hr.1, by linarith [hr.2]⟩
        norm_le := fun s r hr => (R.isEdge j).norm_le s r (hI hr)
        norm_iteratedFDeriv_le := fun k s r hr =>
          (R.isEdge j).norm_iteratedFDeriv_le k s r (hI hr) } }

end SeibergWitten.HeegaardPlug
