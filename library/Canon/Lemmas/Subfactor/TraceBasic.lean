import Canon.Subfactor.Index
import Canon.Lemmas.VonNeumann.Trace

/-!
# The Jones index from a single dual basis

The Hattori–Stallings rank `∑ i, τ (f i (b i))` of a finite dual basis does not depend on the
dual basis (`VonNeumannAlgebra.IsDualBasis.sum_trace_eq`); this gives a rule for computing
`VonNeumannAlgebra.jonesIndex` from a single dual basis
(`VonNeumannAlgebra.jonesIndex_eq_of_isDualBasis`). The basic properties of traces used here are
in `Canon.Lemmas.VonNeumann.Trace`.
-/

open scoped InnerProductSpace ComplexConjugate ENNReal

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

/-- A coordinate map of a dual basis commutes with finite sums of elements of the algebra. -/
theorem IsDualBasis.map_sum {N : VonNeumannAlgebra H} {m : ℕ} {b : Fin m → H →L[ℂ] H}
    {f : Fin m → (H →L[ℂ] H) → H →L[ℂ] H} (h : IsDualBasis N M b f) (i : Fin m)
    {ι : Type*} (s : Finset ι) (x : ι → H →L[ℂ] H) (hx : ∀ j ∈ s, x j ∈ M) :
    f i (∑ j ∈ s, x j) = ∑ j ∈ s, f i (x j) := by
  classical
  have hadd := h.2.2.1 i
  have h0 : f i 0 = 0 := by
    have := hadd 0 (zero_mem M) 0 (zero_mem M)
    rw [add_zero] at this
    exact left_eq_add.mp this
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hadd _ (hx a (Finset.mem_insert_self a s))
        _ (sum_mem (fun j hj => hx j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))]

/-- **Invariance of the Hattori–Stallings rank.** For von Neumann algebras `N ≤ M`, a trace `τ`
of `N` and two finite dual bases `(b, f)` and `(c, g)` of the left `N`-module `M`, the traces
`∑ i, τ (f i (b i))` and `∑ j, τ (g j (c j))` of the two attached idempotents agree. -/
theorem IsDualBasis.sum_trace_eq {N : VonNeumannAlgebra H} (hNM : N ≤ M) {m m' : ℕ}
    {b : Fin m → H →L[ℂ] H} {f : Fin m → (H →L[ℂ] H) → H →L[ℂ] H}
    {c : Fin m' → H →L[ℂ] H} {g : Fin m' → (H →L[ℂ] H) → H →L[ℂ] H}
    (hbf : IsDualBasis N M b f) (hcg : IsDualBasis N M c g) (hτ : N.IsTrace τ) :
    ∑ i, τ (f i (b i)) = ∑ j, τ (g j (c j)) := by
  have hb : ∀ i, b i ∈ M := hbf.1
  have hc : ∀ j, c j ∈ M := hcg.1
  have hfN : ∀ i, ∀ x ∈ M, f i x ∈ N := hbf.2.1
  have hgN : ∀ j, ∀ x ∈ M, g j x ∈ N := hcg.2.1
  have key1 : ∀ i, f i (b i) = ∑ j, g j (b i) * f i (c j) := by
    intro i
    have h1 : f i (b i) = f i (∑ j, g j (b i) * c j) := by rw [hcg.2.2.2.2 (b i) (hb i)]
    rw [h1, hbf.map_sum i Finset.univ _
      (fun j _ => mul_mem (hNM (hgN j _ (hb i))) (hc j))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact hbf.2.2.2.1 i _ (hgN j _ (hb i)) _ (hc j)
  have key2 : ∀ j, g j (c j) = ∑ i, f i (c j) * g j (b i) := by
    intro j
    have h1 : g j (c j) = g j (∑ i, f i (c j) * b i) := by rw [hbf.2.2.2.2 (c j) (hc j)]
    rw [h1, hcg.map_sum j Finset.univ _
      (fun i _ => mul_mem (hNM (hfN i _ (hc j))) (hb i))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact hcg.2.2.2.1 j _ (hfN i _ (hc j)) _ (hb i)
  calc ∑ i, τ (f i (b i)) = ∑ i, ∑ j, τ (g j (b i) * f i (c j)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [key1 i, hτ.map_sum Finset.univ _
          (fun j _ => mul_mem (hgN j _ (hb i)) (hfN i _ (hc j)))]
    _ = ∑ i, ∑ j, τ (f i (c j) * g j (b i)) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        exact hτ.mul_comm (hgN j _ (hb i)) (hfN i _ (hc j))
    _ = ∑ j, ∑ i, τ (f i (c j) * g j (b i)) := Finset.sum_comm
    _ = ∑ j, τ (g j (c j)) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [key2 j, hτ.map_sum Finset.univ _
          (fun i _ => mul_mem (hfN i _ (hc j)) (hgN j _ (hb i)))]

/-- **Computing the Jones index from one dual basis.** If `N ≤ M`, the algebra `N` has a trace,
and some finite dual basis `(b, f)` of the left `N`-module `M` has Hattori–Stallings rank
`∑ i, τ (f i (b i)) = r` for every trace `τ` of `N`, then the Jones index of `N` in `M` is `r`. -/
theorem jonesIndex_eq_of_isDualBasis {N : VonNeumannAlgebra H} (hNM : N ≤ M)
    (hN : ∃ τ, N.IsTrace τ) {m : ℕ} {b : Fin m → H →L[ℂ] H}
    {f : Fin m → (H →L[ℂ] H) → H →L[ℂ] H} (hbf : IsDualBasis N M b f) (r : ℝ)
    (hr : ∀ τ, N.IsTrace τ → ∑ i, τ (f i (b i)) = (r : ℂ)) :
    jonesIndex N M = ENNReal.ofReal r := by
  obtain ⟨τ₀, hτ₀⟩ := hN
  unfold jonesIndex
  refine le_antisymm ?_ ?_
  · refine iInf_le_of_le m (iInf_le_of_le b (iInf_le_of_le f (iInf_le_of_le τ₀
      (iInf_le_of_le hbf (iInf_le_of_le hτ₀ ?_)))))
    rw [hr τ₀ hτ₀, Complex.ofReal_re]
  · refine le_iInf (fun m' => le_iInf (fun c => le_iInf (fun g => le_iInf (fun τ =>
      le_iInf (fun hcg => le_iInf (fun hτ => ?_))))))
    rw [IsDualBasis.sum_trace_eq hNM hcg hbf hτ, hr τ hτ, Complex.ofReal_re]

end VonNeumannAlgebra
