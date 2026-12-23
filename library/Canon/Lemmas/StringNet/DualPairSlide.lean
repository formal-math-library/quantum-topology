/-
Sliding adjoint linear maps through the canonical element of a pairing.
-/
import Canon.Lemmas.TensorNetwork.DualBases

/-!
# Sliding adjoint maps through dual pairs of families

Let `p` be a pairing of `X` with `Y` and `q` a pairing of `X'` with `Y'`, each with a dual pair of
families (`TensorNetwork.IsDualPair`), and let `Φ : X → X'` and `Ψ : Y' → Y` be adjoint linear
maps: `q (Φ x) y = p x (Ψ y)`.  Then for every bilinear map `B` on `X' × Y`

`∑ i, B (Φ (b i)) (b' i) = ∑ j, B (c j) (Ψ (c' j))`.

In words: the canonical element `∑ b i ⊗ b' i` of a pairing does not depend on the dual pair,
and adjoint maps slide through it.  For the spaces of morphisms `S ⟶ V`, `V ⟶ S` of a linear
category with the pairing given by a trace of the composite, and for `Φ`, `Ψ` the composition
with a morphism `V ⟶ W`, this is Lemma 3.6 of Kirillov's *String-net model of Turaev–Viro
invariants*.

## Main results

* `TensorNetwork.sum_dualPair_adjoint`: the identity above for a finite family of pairings at
  once and a map that is multilinear in the vectors and in the covectors, with values in any
  module.
-/

open scoped BigOperators

namespace TensorNetwork

variable {k : Type*} [CommRing k]

section Family

variable {T : Type*} [Fintype T] [DecidableEq T] {X Y X' Y' : T → Type*} {M : Type*}
  [∀ t, AddCommGroup (X t)] [∀ t, Module k (X t)] [∀ t, AddCommGroup (Y t)] [∀ t, Module k (Y t)]
  [∀ t, AddCommGroup (X' t)] [∀ t, Module k (X' t)] [∀ t, AddCommGroup (Y' t)]
  [∀ t, Module k (Y' t)] [AddCommGroup M] [Module k M]

/-- Adjoint linear maps slide through dual pairs of families, for finitely many pairings at
once: if `F` is multilinear in one vector and in one covector for every `t`, and
`Φ t : X t → X' t`, `Ψ t : Y' t → Y t` are adjoint for the pairings `p t` and `q t`, then the sum
of `F` over the choices of a member of a dual pair of `p t` for every `t`, with `Φ` applied to
the vectors, is the sum over the choices of a member of a dual pair of `q t`, with `Ψ` applied to
the covectors. -/
theorem sum_dualPair_adjoint (p : ∀ t, X t →ₗ[k] Y t →ₗ[k] k)
    (q : ∀ t, X' t →ₗ[k] Y' t →ₗ[k] k) (F : MultilinearMap k X' (MultilinearMap k Y M))
    {ι κ : T → Type*} [∀ t, Fintype (ι t)] [∀ t, Fintype (κ t)]
    (b : ∀ t, ι t → X t) (b' : ∀ t, ι t → Y t) (c : ∀ t, κ t → X' t) (c' : ∀ t, κ t → Y' t)
    (hb : ∀ t, IsDualPair (p t) (b t) (b' t)) (hc : ∀ t, IsDualPair (q t) (c t) (c' t))
    (Φ : ∀ t, X t →ₗ[k] X' t) (Ψ : ∀ t, Y' t →ₗ[k] Y t)
    (hadj : ∀ t x y, q t (Φ t x) y = p t x (Ψ t y)) :
    ∑ s : ∀ t, ι t, F (fun t => Φ t (b t (s t))) (fun t => b' t (s t)) =
      ∑ m : ∀ t, κ t, F (fun t => c t (m t)) (fun t => Ψ t (c' t (m t))) := by
  have h1 : ∀ s : ∀ t, ι t, F (fun t => Φ t (b t (s t))) =
      ∑ m : ∀ t, κ t, (∏ t, p t (b t (s t)) (Ψ t (c' t (m t)))) • F (fun t => c t (m t)) := by
    intro s
    have : (fun t => Φ t (b t (s t))) =
        fun t => ∑ j, p t (b t (s t)) (Ψ t (c' t j)) • c t j :=
      funext fun t => by rw [← (hc t).1 (Φ t (b t (s t)))]; simp only [hadj]
    rw [this, MultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun m _ => MultilinearMap.map_smul_univ _ _ _
  have h2 : ∀ m : ∀ t, κ t, (fun t => Ψ t (c' t (m t))) =
      fun t => ∑ j, p t (b t j) (Ψ t (c' t (m t))) • b' t j :=
    fun m => funext fun t => ((hb t).2 (Ψ t (c' t (m t)))).symm
  calc ∑ s : ∀ t, ι t, F (fun t => Φ t (b t (s t))) (fun t => b' t (s t))
      = ∑ s : ∀ t, ι t, ∑ m : ∀ t, κ t, (∏ t, p t (b t (s t)) (Ψ t (c' t (m t)))) •
          F (fun t => c t (m t)) (fun t => b' t (s t)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [h1 s, _root_.sum_apply]
        exact Finset.sum_congr rfl fun m _ => by rw [_root_.smul_apply]
    _ = ∑ m : ∀ t, κ t, ∑ s : ∀ t, ι t, (∏ t, p t (b t (s t)) (Ψ t (c' t (m t)))) •
          F (fun t => c t (m t)) (fun t => b' t (s t)) := Finset.sum_comm
    _ = ∑ m : ∀ t, κ t, F (fun t => c t (m t)) (fun t => Ψ t (c' t (m t))) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [h2 m, MultilinearMap.map_sum]
        exact Finset.sum_congr rfl fun s _ => (MultilinearMap.map_smul_univ _ _ _).symm

end Family

end TensorNetwork
