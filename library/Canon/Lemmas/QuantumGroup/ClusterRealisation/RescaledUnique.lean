/-
Uniqueness of the Schrader–Shapiro embedding.
-/
import Canon.Lemmas.FurtherTheory.ClusterRealisation.RescaledValues
import Canon.Lemmas.QuantumGroup.BorelDouble.Triangular

/-!
# The Schrader–Shapiro embedding is unique

* `QuantumGroup.BorelDouble.algHom_ext_of_EFK`: an algebra map on `D_q(𝔟)` is determined by the
  images of the `E i`, `F i`, `K i` and `K' i`.
* `QuantumGroup.ClusterRealisation.existsUnique_isRescaledEmbedding`: for each factor `c` there is
  exactly one rescaled Schrader–Shapiro embedding.
-/

namespace QuantumGroup

variable {k : Type*} [Field k] {n : ℕ}

open FurtherTheory.ClusterRealisation

/-- Two algebra maps on the double of a quantum Borel subalgebra that agree on the `E i`, `F i`,
`K i` and `K' i` are equal. -/
theorem BorelDouble.algHom_ext_of_EFK {q : kˣ} {A : Type*} [Ring A] [Algebra k A]
    {ι ι' : BorelDouble k q n →ₐ[k] A}
    (h : ∀ i, ι (E k q n i) = ι' (E k q n i) ∧ ι (F k q n i) = ι' (F k q n i) ∧
      ι (K k q n i) = ι' (K k q n i) ∧ ι (K' k q n i) = ι' (K' k q n i)) : ι = ι' := by
  have hinv (u : (BorelDouble k q n)ˣ) (hu : ι u = ι' u) : ι (u⁻¹ : (BorelDouble k q n)ˣ) =
      ι' (u⁻¹ : (BorelDouble k q n)ˣ) :=
    congrArg (fun w : Aˣ => ((w⁻¹ : Aˣ) : A))
      (Units.ext hu : Units.map (ι : _ →* A) u = Units.map (ι' : _ →* A) u)
  refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun g => ?_))
  cases g with
  | E i => exact (h i).1
  | F i => exact (h i).2.1
  | K i => exact (h i).2.2.1
  | Kinv i => exact hinv (unitK q i) (h i).2.2.1
  | K' i => exact (h i).2.2.2
  | K'inv i => exact hinv (unitK' q i) (h i).2.2.2

/-- **The Schrader–Shapiro embedding is unique**: for `q ^ 4 ≠ 1` and every unit `c` there is
exactly one embedding of the double in the quantum torus of the punctured disc with the factor
`c`. -/
theorem ClusterRealisation.existsUnique_isRescaledEmbedding (v c : kˣ)
    (hv : ((v ^ 2 : kˣ) : k) ^ 4 ≠ 1) : ∃! ι, IsRescaledEmbedding (n := n) v c ι := by
  refine ⟨_, ⟨(rescaledEmbedding v c).2 hv, rescaledEmbedding_values v c⟩, fun ι hι => ?_⟩
  refine BorelDouble.algHom_ext_of_EFK fun i => ?_
  have hF := (hι.2 i.rev).2.1.trans (rescaledEmbedding_values v c i.rev).2.1.symm
  rw [Fin.rev_rev] at hF
  have h := hι.2 i
  have h' := rescaledEmbedding_values v c i
  exact ⟨h.1.trans h'.1.symm, hF, h.2.2.1.trans h'.2.2.1.symm, h.2.2.2.trans h'.2.2.2.symm⟩

end QuantumGroup
