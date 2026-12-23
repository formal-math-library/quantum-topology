/-
The Poincaré–Birkhoff–Witt basis of the double of a quantum Borel subalgebra of type A.
-/
import Canon.Lemmas.QuantumGroup.ClusterRealisation.EmbeddingAssembly

/-!
# The Poincaré–Birkhoff–Witt basis of `D_q(𝔟)`

For `q = v ^ 2` with `q ^ 2 ≠ ±1` the double embeds in the quantum torus of the punctured disc,
and the monomials in root vectors of the `E`s, in the `K i`, `K' i` and in root vectors of the
`F`s form a basis of it.

* `QuantumGroup.ClusterRealisation.exists_injective_algHom_discTorus`: the embedding.
* `QuantumGroup.ClusterRealisation.linearIndependent_triangularMonomial_double`: independence of
  these monomials; their spanning is `IsTriangular.span_eq_top` at `BorelDouble.isTriangular`.
* `QuantumGroup.ClusterRealisation.linearIndependent_double_one`: the case of `sl₂`.
-/

namespace QuantumGroup.ClusterRealisation

open TypeAStraightening

variable {k : Type*} [Field k] {v : kˣ} {n : ℕ} [NeZero n]
  (hv : ((v ^ 2 : kˣ) : k) ^ 2 ≠ 1)

include hv

/-- The double of the quantum Borel subalgebra embeds in the quantum torus of the punctured
disc. -/
theorem exists_injective_algHom_discTorus (hv' : ((v ^ 2 : kˣ) : k) ^ 2 ≠ -1) :
    ∃ ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n, Function.Injective ι :=
  let ⟨ι, hι⟩ := exists_algHom_image v
  ⟨ι, (embedding_of_hom hv hv' ι hι).1⟩

/-- The triangular monomials of the double are linearly independent. -/
theorem linearIndependent_triangularMonomial_double
    (hq2 : ((v ^ 2 : kˣ) : k) + ((v ^ 2 : kˣ) : k)⁻¹ ≠ 0) :
    LinearIndependent k (triangularMonomial ((v ^ 2 : kˣ) : k) ((v ^ 2 : kˣ) : k)
      (extendZero fun i => BorelDouble.E k (v ^ 2) n i)
      (extendZero fun i => BorelDouble.F k (v ^ 2) n i.rev)
      (fun a => (unitMonomial (BorelDouble.unitFamily (v ^ 2) n) a : BorelDouble k (v ^ 2) n))
      n) := by
  obtain ⟨ι, hι⟩ := exists_algHom_image v (n := n)
  exact LinearIndependent.of_comp ι.toLinearMap
    (linearIndependent_map_of_values (hasPathFormValues n) hv hq2 one_ne_zero
      (neg_ne_zero.2 one_ne_zero) ι fun i => ⟨(hι i).1.trans (one_smul k _).symm,
        (hι i).2.1.trans (neg_one_smul k _).symm, (hι i).2.2⟩)

omit [NeZero n] in
/-- In the double for `sl₂` the monomials `E ^ a K ^ i K' ^ j F ^ b` are linearly independent. -/
theorem linearIndependent_double_one
    (hq2 : ((v ^ 2 : kˣ) : k) + ((v ^ 2 : kˣ) : k)⁻¹ ≠ 0) :
    LinearIndependent k fun x : ℕ × (ℕ × ℕ) × ℕ =>
      BorelDouble.E k (v ^ 2) 1 0 ^ x.1 *
        (BorelDouble.K k (v ^ 2) 1 0 ^ x.2.1.1 * BorelDouble.K' k (v ^ 2) 1 0 ^ x.2.1.2) *
        BorelDouble.F k (v ^ 2) 1 0 ^ x.2.2 := by
  let e (x : ℕ × (ℕ × ℕ) × ℕ) : (Fin (rootIndices 1 1).length → ℕ) × (Fin (1 + 1) → ℤ) ×
      (Fin (rootIndices 1 1).length → ℕ) :=
    (fun _ => x.1, ![(x.2.1.1 : ℤ), (x.2.1.2 : ℤ)], fun _ => x.2.2)
  have he : Function.Injective e := fun x y h => by
    refine Prod.ext (congrFun (congrArg Prod.fst h) ⟨0, Nat.one_pos⟩)
      (Prod.ext (Prod.ext ?_ ?_) (congrFun (congrArg (·.2.2) h) ⟨0, Nat.one_pos⟩))
    · exact Int.ofNat_inj.1 (congrFun (congrArg (·.2.1) h) 0)
    · exact Int.ofNat_inj.1 (congrFun (congrArg (·.2.1) h) 1)
  have hr : ∀ (E : ℕ → BorelDouble k (v ^ 2) 1) (a : ℕ),
      rootMonomial ((v ^ 2 : kˣ) : k) E 1 (fun _ => a) = E 0 ^ a := fun E a =>
    mul_one (E 0 ^ a)
  have hu : ∀ i j : ℕ, (unitMonomial (BorelDouble.unitFamily (k := k) (v ^ 2) 1)
        ![(i : ℤ), (j : ℤ)] : BorelDouble k (v ^ 2) 1) =
      BorelDouble.K k (v ^ 2) 1 0 ^ i * BorelDouble.K' k (v ^ 2) 1 0 ^ j := fun i j => by
    simp [unitMonomial, List.ofFn_succ, ← BorelDouble.unitFamily_castAdd,
      ← BorelDouble.unitFamily_natAdd]
  convert (linearIndependent_triangularMonomial_double hv hq2).comp e he using 1
  funext x
  simp only [Function.comp_apply, e, triangularMonomial, hr, hu]
  rfl

end QuantumGroup.ClusterRealisation
