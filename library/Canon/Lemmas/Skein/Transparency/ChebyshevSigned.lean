/-
The signed transparency of a Chebyshev-threaded link.
-/
import Canon.Lemmas.Skein.Transparency.EventRule
import Canon.Lemmas.Skein.Transparency.SignedAdapter

/-!
# A framed knot moved through a Chebyshev-threaded link

Let `ξ ^ 4` be an `N`-th root of unity.  Then `ξ ^ (2 N)` is a square root of `1`, and a
framed knot moved through a link threaded by `T_N`, avoiding the other components, changes the element of
the skein module by `ξ ^ (2 N)` to the parity of the number of transverse hits.

## Main results

* `Skein.Transparency.threadFamily_chebyshev_append_snoc`
-/

open Set Function Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Transparency

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {l m : ℕ}

/-- **Signed transparency of a Chebyshev-threaded link.**  The bands `b`, threaded by `T_N`, and
the bands `c` with the moving band are band families at both ends; the core of the moving band
avoids those of `c` and is transverse to those of `b`.  Then the hits are finitely many and the
elements at the two ends differ by `ξ ^ (2 N)` to the parity of their number. -/
theorem threadFamily_chebyshev_append_snoc (hE : Module.finrank ℝ E = 3)
    (o : Manifold.Orientation I M) (ξ : ℂˣ) {N : ℕ} (hN : 0 < N)
    (hξ : ((ξ : ℂ) ^ 4) ^ N = 1)
    {b : Fin l → ℝ × ℝ → M} {c : Fin m → ℝ × ℝ → M} {F : ℝ → ℝ × ℝ → M}
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => F q.1 q.2)
    (hFband : ∀ t ∈ Icc (1 : ℝ) 2, IsBandFamily I fun _ : Fin 1 => F t)
    (h₁ : IsBandFamily I (Fin.append b (Fin.snoc c (F 1))))
    (h₂ : IsBandFamily I (Fin.append b (Fin.snoc c (F 2))))
    (havoid : ∀ x, ∀ t ∈ Icc (1 : ℝ) 2, ∀ i y, F t (x, 0) ≠ c i (y, 0))
    (htr : ∀ i, Manifold.IsTransverseOn 𝓘(ℝ, ℝ × ℝ) I 𝓘(ℝ, ℝ)
      (fun q : ℝ × ℝ => F q.2 (q.1, 0)) (fun y : ℝ => b i (y, 0)) (univ ×ˢ Icc 1 2)) :
    {p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ p.2 ∈ Icc (1 : ℝ) 2 ∧
        ∃ i y, F p.2 (p.1, 0) = b i (y, 0)}.Finite ∧
      threadFamily o ξ (Fin.append (fun _ => Chebyshev.C ℂ N) fun _ => X)
          (Fin.append b (Fin.snoc c (F 1))) =
        ((ξ : ℂ) ^ (2 * N)) ^ (({p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ p.2 ∈ Icc (1 : ℝ) 2 ∧
            ∃ i y, F p.2 (p.1, 0) = b i (y, 0)}.ncard : ℕ) : ZMod 2).val •
          threadFamily o ξ (Fin.append (fun _ => Chebyshev.C ℂ N) fun _ => X)
            (Fin.append b (Fin.snoc c (F 2))) := by
  refine threadFamily_append_snoc_eq_pow_smul hE o ξ
    (Fin.append (fun _ : Fin l => Chebyshev.C ℂ N) fun _ : Fin (m + 1) => X)
    (pow_two_mul_mul_self hξ) ?_ hF hFband h₁ h₂ havoid htr
  rintro B i₁ s₁ s₂ δ hev ⟨j, rfl⟩
  exact hev.exists_pos_germThread_chebyshev hE o ξ hN hξ _
    (Fin.append_left _ (fun _ : Fin (m + 1) => (X : ℂ[X])) j)
    (Fin.append_right (fun _ : Fin l => Chebyshev.C ℂ N) _ (Fin.last m))

end Skein.Transparency
