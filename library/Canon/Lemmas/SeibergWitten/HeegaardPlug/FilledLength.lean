/-
The length of a field with a global unit field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OutsideSet

/-!
# The length of a field with a global unit field

Off a closed set an exact field is a positive multiple of a global unit field. We compare the factor
with the length of the field.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsFilled.sqrt_field`: the factor is the length.
* `SeibergWitten.HeegaardPlug.ExactField.IsFilled.length_eq_one`: where a moving field has length
  one, to second order, so has the factor.
-/

open Manifold Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {V : Set M}

/-- The length of a field with a global unit field. -/
theorem ExactField.IsFilled.sqrt_field {G : ExactField o} {n : M → Fin 3 → ℝ} {m : M → ℝ}
    (h : G.IsFilled V n m) {x : M} (hx : x ∉ V) : √(G.field x ⬝ᵥ G.field x) = m x := by
  rw [h.field_eq x hx, smul_dotProduct, dotProduct_smul, h.dotProduct_self, smul_eq_mul,
    smul_eq_mul, mul_one, Real.sqrt_mul_self (h.pos x).le]

/-- Where a moving field has the length one up to the second order, so has the length function. -/
theorem ExactField.IsFilled.length_eq_one {G : ℝ → ExactField o} {v : ℝ → M → Fin 3 → ℝ}
    {l : ℝ → M → ℝ} (h : ∀ t, (G t).IsFilled V (v t) (l t))
    (hl : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => l q.1 q.2) {p : ℝ × M}
    (hp : p.2 ∉ V) (h1 : (G p.1).field p.2 ⬝ᵥ (G p.1).field p.2 = 1)
    (h2 : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun q : ℝ × M => (G q.1).field q.2 ⬝ᵥ (G q.1).field q.2) p = 0) :
    l p.1 p.2 = 1 ∧
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun q : ℝ × M => l q.1 q.2) p = 0 := by
  have h3 : ∀ᶠ q in 𝓝 p, √((G q.1).field q.2 ⬝ᵥ (G q.1).field q.2) = l q.1 q.2 := by
    filter_upwards [(continuous_snd.tendsto p).eventually ((h 0).isClosed.isOpen_compl.mem_nhds hp)]
      with q hq using (h q.1).sqrt_field hq
  have h4 : l p.1 p.2 = 1 := by rw [← h3.self_of_nhds, h1, Real.sqrt_one]
  refine ⟨h4, ?_⟩
  let D : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun q : ℝ × M => l q.1 q.2) p
  have h5 := (hl.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
  have h6 : (fun q : ℝ × M => l q.1 q.2) * (fun q : ℝ × M => l q.1 q.2) =ᶠ[𝓝 p]
      fun q => (G q.1).field q.2 ⬝ᵥ (G q.1).field q.2 := by
    filter_upwards [h3] with q hq
    rw [Pi.mul_apply, ← hq]
    exact Real.mul_self_sqrt (Finset.sum_nonneg fun k _ => mul_self_nonneg _)
  have h7 : l p.1 p.2 • D + l p.1 p.2 • D = 0 :=
    (h5.mul h5).mfderiv.symm.trans (h6.mfderiv_eq.trans h2)
  rw [h4, one_smul, ← two_smul ℝ] at h7
  exact (smul_eq_zero.1 h7).resolve_left two_ne_zero

end SeibergWitten.HeegaardPlug
