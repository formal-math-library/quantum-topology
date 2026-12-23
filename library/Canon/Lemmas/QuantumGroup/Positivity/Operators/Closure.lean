import Canon.Lemmas.QuantumGroup.Positivity.Operators.SingleVertex
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Words

/-!
# The graded operators compose

Composition adds the degrees in `q`, the identity has degree `0`, a homogeneous polynomial of
degree `d` adds `2 d`, and every operator is a sum of homogeneous ones.

* `QuantumGroup.PositivityRoute.mul_mem_gradedOperators`: composites.
* `QuantumGroup.PositivityRoute.operators_le_iSup_gradedOperators`: the decomposition.
-/

open MvPolynomial

namespace QuantumGroup

namespace PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I) {ν : I → ℕ}

/-- The degrees in `q` of composable operators add. -/
theorem operatorDegree_add (u v w : Word ν) (a b : ℤ) :
    operatorDegree C ν u v a + operatorDegree C ν v w b = operatorDegree C ν u w (a + b) := by
  simp only [operatorDegree]
  ring

/-- The identity has degree `0`. -/
theorem one_mem_gradedOperators (w : Word ν) :
    (1 : Module.End ℝ (Pol ν)) ∈ gradedOperators C ν w w 0 := by
  refine ⟨one_mem_operators C w, ?_⟩
  have h := mem_shiftMaps_of_shiftsDegree C w w (ShiftsDegree.one (R := ℝ) (σ := Var ν))
  simpa [operatorDegree] using h

/-- Composition adds the degrees. -/
theorem mul_mem_gradedOperators (hC : ∀ i, C.pairing i i = 2) {u v w : Word ν} {M N : ℤ}
    {f g : Module.End ℝ (Pol ν)} (hf : f ∈ gradedOperators C ν u v M)
    (hg : g ∈ gradedOperators C ν v w N) : g * f ∈ gradedOperators C ν u w (M + N) := by
  refine ⟨mul_mem_operators C hC hf.1 hg.1, fun n p hp => ?_⟩
  have hle : ∀ (n' : ℕ), operatorDegree C ν u v ((n' : ℤ) - n) = M →
      MvPolynomial.homogeneousSubmodule (Var ν) ℝ n' ≤
        (⨆ (l : ℕ) (_ : operatorDegree C ν u w ((l : ℤ) - n) = M + N),
          MvPolynomial.homogeneousSubmodule (Var ν) ℝ l).comap g := by
    intro n' hn' q hq
    rw [Submodule.mem_comap]
    refine (iSup₂_le fun l hl => ?_ : (⨆ (l : ℕ) (_ : operatorDegree C ν v w ((l : ℤ) - n') = N),
      MvPolynomial.homogeneousSubmodule (Var ν) ℝ l) ≤
      ⨆ (l : ℕ) (_ : operatorDegree C ν u w ((l : ℤ) - n) = M + N),
        MvPolynomial.homogeneousSubmodule (Var ν) ℝ l) (hg.2 n' q hq)
    refine le_iSup₂_of_le l ?_ le_rfl
    rw [← hn', ← hl, operatorDegree_add]
    congr 1
    ring
  exact (iSup₂_le hle) (hf.2 n p hp)

/-- A homogeneous polynomial multiple adds twice its degree. -/
theorem smul_mem_gradedOperators (hC : ∀ i, C.pairing i i = 2) {u v : Word ν} {M : ℤ}
    {f : Module.End ℝ (Pol ν)} (hf : f ∈ gradedOperators C ν u v M) {p : Pol ν} {d : ℕ}
    (hp : p.IsHomogeneous d) : p • f ∈ gradedOperators C ν u v (M + 2 * d) := by
  have hd : (p • (1 : Module.End ℝ (Pol ν))) ∈ gradedOperators C ν v v (2 * d) :=
    ⟨smul_mem_operators C hC p (one_mem_operators C v), by
      have h := mem_shiftMaps_of_shiftsDegree C v v
        ((ShiftsDegree.one (R := ℝ) (σ := Var ν)).smul hp)
      simpa [operatorDegree] using h⟩
  exact mul_mem_gradedOperators C hC hf hd

/-- Every operator is a sum of homogeneous operators. -/
theorem operators_le_iSup_gradedOperators (hC : ∀ i, C.pairing i i = 2) (u v : Word ν) :
    operators C ν u v ≤ ⨆ N, gradedOperators C ν u v N := by
  classical
  intro f hf
  obtain ⟨hlin, hdvd⟩ := (mem_operators_iff C hC).1 hf
  obtain ⟨ψ, hψ, hspan, -⟩ := exists_operatorBasis C hC u v
  obtain ⟨P, rfl⟩ := hspan f hlin hdvd
  refine Submodule.sum_mem _ fun x _ => ?_
  obtain ⟨hx, -, m, hm, -⟩ := hψ x
  rw [← MvPolynomial.sum_homogeneousComponent (P x), Finset.sum_smul]
  refine Submodule.sum_mem _ fun d _ => Submodule.mem_iSup_of_mem
    (operatorDegree C ν u v m + 2 * d) ?_
  exact smul_mem_gradedOperators C hC ⟨hx, mem_shiftMaps_of_shiftsDegree C u v hm⟩
    (MvPolynomial.homogeneousComponent_isHomogeneous d (P x))

end PositivityRoute

end QuantumGroup
