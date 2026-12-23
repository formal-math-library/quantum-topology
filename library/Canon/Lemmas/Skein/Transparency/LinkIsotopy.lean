/-
A link isotopy through Chebyshev-threaded components.
-/
import Canon.Lemmas.Skein.Transparency.EventRule
import Canon.Lemmas.Skein.Transparency.SignedAdapter
import Canon.Lemmas.Skein.Transparency.Staircase

/-!
# Plain transparency

If `ξ ^ (2N) = 1`, then components threaded by the Chebyshev polynomial `T_N` are transparent:
an arbitrary isotopy of a framed link, which may cross these components, does not change the
threading of the union.

## Main results

* `Skein.threadFamily_chebyshev_append_eq_of_linkIsotopy`: plain transparency.
-/

open Set Function Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n k : ℕ}

/-- **Plain transparency.**  If `ξ⁴` is an `N`-th root of unity and `ξ ^ (2N) = 1`, then
an isotopy `G t`, `1 ≤ t ≤ 2`, of bands may cross bands threaded by `T_N`: when both ends are
disjoint from those, the threadings at the two ends are equal. -/
theorem threadFamily_chebyshev_append_eq_of_linkIsotopy (hE : Module.finrank ℝ E = 3)
    (o : Manifold.Orientation I M) (ξ : ℂˣ) {N : ℕ} (hN : 0 < N)
    (hξ : ((ξ : ℂ) ^ 4) ^ N = 1) (hμ : (ξ : ℂ) ^ (2 * N) = 1)
    {b : Fin n → ℝ × ℝ → M} {G : ℝ → Fin k → ℝ × ℝ → M}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 j q.2)
    (hband : ∀ t ∈ Icc (1 : ℝ) 2, IsBandFamily I (G t)) (hb : IsBandFamily I b)
    (h₁ : IsBandFamily I (Fin.append b (G 1))) (h₂ : IsBandFamily I (Fin.append b (G 2))) :
    threadFamily o ξ (Fin.append (fun _ => Chebyshev.C ℂ N) (fun _ => X)) (Fin.append b (G 1)) =
      threadFamily o ξ (Fin.append (fun _ => Chebyshev.C ℂ N) (fun _ => X))
        (Fin.append b (G 2)) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  set P : Fin (n + k) → ℂ[X] := Fin.append (fun _ => Chebyshev.C ℂ N) fun _ => X with hP
  have hwin : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ =>
      G (Transparency.windowTime q.1) j q.2 := fun j => by
    have h : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (Transparency.windowTime q.1, q.2) :=
      (Transparency.contDiff_windowTime.comp contDiff_fst).prodMk contDiff_snd
    exact (hG j).comp (contMDiff_iff_contDiff.2 h)
  have key := threadFamily_append_eq_of_family (o := o) (A := ξ) (P := P) hE
    (fun c j F S hS hcard => ?_) hb (G := fun u => G (Transparency.windowTime u)) hwin
    (fun u j s t => (hband _ (Transparency.windowTime_mem u)).2.1 j s t)
    (fun u _ => hband _ (Transparency.windowTime_mem u))
    (by rw [Transparency.windowTime_zero]; exact h₁) (by rw [Transparency.windowTime_one]; exact h₂)
  · simpa only [Transparency.windowTime_zero, Transparency.windowTime_one] using key
  · have h := hS.germThread_eq_smul_of_isEvent (o := o) (A := ξ) (P := P) (σ := (1 : ℂ)) (one_mul 1)
      (fun B i₁ s₁ s₂ δ hB hQ => ?_) hcard
    · rwa [one_smul] at h
    · obtain ⟨i', rfl⟩ := hQ
      have := hB.exists_pos_germThread_chebyshev hE o ξ hN hξ P (Fin.append_left ..)
        (Fin.append_right ..)
      rwa [hμ] at this

end Skein
