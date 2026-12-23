import Canon.Other.Proofs.Braid.Closure
import Canon.Other.Proofs.KnotPolynomial.Kauffman
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.BMW.TraceOfValues
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanBraid.Value
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# Markov traces of the BMW algebras from Kauffman's invariant

The values of Kauffman's regular isotopy invariant on closed-up braid diagrams give a Markov trace
on the tower of BMW algebras.
-/

noncomputable section

namespace Canon

open BraidGroup BMWAlgebra

/-- Every `Λ` gives a Markov trace with the values of the closed-up words. -/
theorem IsKauffmanLambda.exists_isBMWMarkovTrace {R : Type*} [CommRing R] {p : BMWParameters R}
    {Φ : UnorientedDiagram → R} (hΦ : IsKauffmanLambda p.a p.z Φ) (hδ : IsUnit p.δ)
    (hz : IsUnit p.z)
    (haz : IsUnit ((p.a : R) * p.z - 1)) :
    ∃ tr, IsBMWMarkovTrace p tr ∧ ∀ n (w : BraidWord (n + 1)),
      (p.δ : R) ^ n * tr n (braidHom p (n + 1) (ofWord w)) =
        Φ w.closureDiagram.toUnorientedDiagram := by
  have hr := hΦ.toIsRegularInvariant
  choose T hT using fun n => hr.exists_braidValue (n := n + 1)
  let φ := fun n => (MonoidAlgebra.basis (BraidGroup (n + 1)) R).constr R (T n)
  have hφ : ∀ n β, φ n (MonoidAlgebra.of R _ β) = T n β := fun n β => by
    have := (MonoidAlgebra.basis (BraidGroup (n + 1)) R).constr_basis R (T n) β
    simpa using this
  have hinv : ∀ (n : ℕ) (i : Fin (n + 1 - 1)),
      (↑((MonoidAlgebra.of R _).toHomUnits (σ i))⁻¹ : MonoidAlgebra R (BraidGroup (n + 1))) =
        MonoidAlgebra.of R _ (σ i)⁻¹ := fun n i => by
    rw [← map_inv]; rfl
  -- the value with a cup-cap, times `z`
  have hhook : ∀ n (i : Fin (n + 1 - 1)) β,
      φ n (hookOf p.z ((MonoidAlgebra.of R _).toHomUnits (σ i)) * MonoidAlgebra.of R _ β) =
        Ring.inverse p.z * (T n (σ i * β) + T n ((σ i)⁻¹ * β) - p.z * T n β) := fun n i β => by
    rw [hookOf, hinv, sub_mul, one_mul, smul_mul_assoc, add_mul, MonoidHom.coe_toHomUnits,
      ← map_mul, ← map_mul, map_sub, map_smul, map_add, hφ, hφ, hφ, smul_eq_mul, mul_sub,
      Ring.inverse_mul_cancel_left _ _ hz]
  obtain ⟨tr, htr, hval⟩ := BMWAlgebra.exists_isBMWMarkovTrace hδ hz haz φ
    (by rw [hφ, ← ofWord_nil, hT]; exact hr.apply_circle hΦ.circle)
    (fun n β γ => by
      obtain ⟨u, rfl⟩ := ofWord_surjective β
      obtain ⟨v, rfl⟩ := ofWord_surjective γ
      rw [hφ, hφ, ← ofWord_append, ← ofWord_append, hT, hT, hr.apply_closureDiagram_append_comm])
    (fun n β => by
      obtain ⟨w, rfl⟩ := ofWord_surjective β
      rw [hφ, hφ, ← BraidWord.ofWord_addStrand, hT, hT]
      have h := hΦ.add_inv_mul_apply_addStrand w
      rw [p.a_add_inv] at h
      refine hz.mul_left_cancel ?_
      linear_combination -h)
    (fun n β => by
      obtain ⟨w, rfl⟩ := ofWord_surjective β
      rw [hφ, hφ, ← BraidWord.ofWord_addStrand,
        show σ (⟨n, by omega⟩ : Fin (n + 1 + 1 - 1)) = ofWord [(Fin.last n, true)] from
          (mul_one _).symm,
        ← ofWord_append, hT, hT, hr.apply_closureDiagram_append_comm]
      exact hr.apply_closureDiagram_stabilisation w true)
    (fun n β => by
      obtain ⟨w, rfl⟩ := ofWord_surjective β
      rw [hφ, hφ, ← BraidWord.ofWord_addStrand,
        show (σ (⟨n, by omega⟩ : Fin (n + 1 + 1 - 1)))⁻¹ = ofWord [(Fin.last n, false)] from
          (mul_one _).symm,
        ← ofWord_append, hT, hT, hr.apply_closureDiagram_append_comm]
      exact hr.apply_closureDiagram_stabilisation w false)
    (fun n i β => by
      rw [(show MonoidAlgebra.of R _ (σ i) *
        hookOf p.z ((MonoidAlgebra.of R _).toHomUnits (σ i)) =
          hookOf p.z ((MonoidAlgebra.of R _).toHomUnits (σ i)) * MonoidAlgebra.of R _ (σ i) from
        (commute_self_hookOf _).eq), mul_assoc, ← map_mul, hhook, hhook]
      linear_combination Ring.inverse p.z * (hΦ.braidValue_kink_hook (T n) (hT n) i β).1)
    (fun n i j hij β => by
      have h := (hΦ.braidValue_kink_hook (T n) (hT n) i β).2 j hij
      have hlin : MonoidAlgebra.of R _ (σ j) *
          hookOf p.z ((MonoidAlgebra.of R _).toHomUnits (σ i)) * MonoidAlgebra.of R _ β =
          Ring.inverse p.z • (MonoidAlgebra.of R _ (σ j * σ i * β) +
            MonoidAlgebra.of R _ (σ j * (σ i)⁻¹ * β)) - MonoidAlgebra.of R _ (σ j * β) := by
        rw [hookOf, hinv, MonoidHom.coe_toHomUnits]
        simp only [map_mul, mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, mul_add,
          add_mul]
      rw [mul_assoc (hookOf _ _) (MonoidAlgebra.of R _ (σ j)), mul_assoc, hlin, mul_sub,
        mul_smul_comm, mul_add, map_sub, map_smul, map_add, hhook, hhook, hhook, hhook,
        smul_eq_mul]
      linear_combination (Ring.inverse p.z * Ring.inverse p.z) * h +
        ((p.a : R) * Ring.inverse p.z * (T n (σ i * β) + T n ((σ i)⁻¹ * β) - p.z * T n β) +
          Ring.inverse p.z * (T n (σ i * (σ j * β)) + T n ((σ i)⁻¹ * (σ j * β)) -
            p.z * T n (σ j * β))) * Ring.inverse_mul_cancel _ hz)
  exact ⟨tr, htr, fun n w => by rw [hval, hφ, hT]⟩

end Canon
