import Canon.Lemmas.Hecke.Bead.Trace

/-!
# The weighted trace of the path model and the Ocneanu trace

The proof of positivity of the Markov trace at a root of unity works with the normalised weighted
trace `HeckeAlgebraB.Bead.pathTrace` of the path representation. The official notion is the
condition `HeckeAlgebraB.IsOcneanuTrace` on families of functionals on the tower of Hecke algebras.
The weighted traces are the families with this property at `q = exp (2πi / l)`, for the parameters
`z = q ^ k (q - 1) / (q ^ k - 1)` with `1 ≤ k < l`.

## Main results

* `SharedLemmas.isOcneanuTrace_iff_eq_pathTrace`: for these parameters the weighted traces are the
  only Ocneanu trace.
* `SharedLemmas.isOcneanuTrace_pathTrace_iff`: for all other numbers `k` of beads and parameters the
  weighted traces are no Ocneanu trace.
-/

open HeckeAlgebraB HeckeAlgebraB.Bead

namespace SharedLemmas

variable {l k : ℕ} [NeZero l]

/-- A family of functionals is an Ocneanu trace with parameter `q ^ k (q - 1) / (q ^ k - 1)`
exactly when it consists of the weighted traces of the path representations. -/
theorem isOcneanuTrace_iff_eq_pathTrace (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l)
    {tr : ∀ n : ℕ, HeckeAlgebraB ℂ (root l - 1) (root l) n →ₗ[ℂ] ℂ} :
    IsOcneanuTrace (root l - 1) (root l) (markovParam l k) tr ↔ tr = pathTrace hl k :=
  ⟨fun h => h.eq (isOcneanuTrace_trace hl hk hkl), fun h => h ▸ isOcneanuTrace_trace hl hk hkl⟩

/-- The weighted traces of the paths of `k` beads are an Ocneanu trace with parameter `z` exactly
when the circle is neither empty nor full and `z` is `q ^ k (q - 1) / (q ^ k - 1)`. -/
theorem isOcneanuTrace_pathTrace_iff (hl : 3 ≤ l) {z : ℂ} :
    IsOcneanuTrace (root l - 1) (root l) z (pathTrace hl k) ↔
      (1 ≤ k ∧ k < l) ∧ z = markovParam l k := by
  refine ⟨fun h => ?_, fun ⟨⟨hk, hkl⟩, hz⟩ => hz ▸ isOcneanuTrace_trace hl hk hkl⟩
  obtain ⟨p⟩ : Nonempty (Path l k 1) := by
    by_contra hp
    rw [not_nonempty_iff] at hp
    simpa [trace_apply] using h.map_one 1
  obtain ⟨hB, hB'⟩ : Movable (start l k) (p.1 0) := p.2 0
  have hk : 1 ≤ k ∧ k < l := by
    constructor
    · by_contra hk
      obtain rfl : k = 0 := by omega
      simp [start] at hB
    · by_contra hkl
      refine hB' (Finset.mem_image.2 ⟨(p.1 0 + 1).val, Finset.mem_range.2 ?_, ?_⟩)
      · exact (ZMod.val_lt _).trans_le (by omega)
      · exact ZMod.natCast_zmod_val _
  exact ⟨hk, h.parameter_eq (isOcneanuTrace_trace hl hk.1 hk.2)⟩

end SharedLemmas
