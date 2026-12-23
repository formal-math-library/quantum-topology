import Canon.Other.Proofs.Lemmas.CharacterVariety.RepresentationFunctions
import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.Irreducible
import Mathlib.RingTheory.Nullstellensatz

/-!
# Irreducibility of the representations of surface groups over algebraically closed fields

Over an algebraically closed field, of any characteristic, the polynomial functions on the `SL₂`
representations of the group of a closed orientable surface of genus at least two have no zero
divisors: their kernel in the ring of matrix entries is the radical of the ideal of the relator,
which is prime.
-/

open Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety.Relator

open Canon.SurfaceWord (orientableWord)

universe u w

variable {k : Type w} [Field k] {σ : Type u}

/-- A polynomial in the matrix entries of the generators as a function on the representations. -/
noncomputable def entryFunction (r : FreeGroup σ) :
    EntryRing k σ →ₐ[k] ((PresentedGroup {r} →* SL(2, k)) → k) :=
  AlgHom.pi fun ρ => evalTuple k fun i => ρ (PresentedGroup.of i)

theorem entryFunction_apply (r : FreeGroup σ) (p : EntryRing k σ)
    (ρ : PresentedGroup {r} →* SL(2, k)) :
    entryFunction r p ρ = evalTuple k (fun i => ρ (PresentedGroup.of i)) p :=
  rfl

/-- Every polynomial function on the representations is a polynomial in the entries of the
generators. -/
theorem representationFunctions_le_range (r : FreeGroup σ) :
    representationFunctions k (PresentedGroup {r}) ≤ (entryFunction (k := k) r).range := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨⟨g, a, b⟩, rfl⟩
  obtain ⟨u, rfl⟩ := PresentedGroup.mk_surjective {r} g
  refine ⟨wordLift k u a b, funext fun ρ => ?_⟩
  change evalTuple k (fun i => ρ (PresentedGroup.of i)) (wordLift k u a b) = _
  rw [evalTuple_wordLift]
  have h : FreeGroup.lift (fun i => ρ (PresentedGroup.of i)) =
      ρ.comp (PresentedGroup.mk {r}) := by
    ext i : 1
    simp [PresentedGroup.of]
  rw [h]
  rfl

/-- A polynomial vanishes on all representations over an algebraically closed field exactly if it
lies in the radical of the ideal of the relator. -/
theorem ker_entryFunction [IsAlgClosed k] [Finite σ] (r : FreeGroup σ) :
    RingHom.ker (entryFunction (k := k) r) = (relatorIdeal k r).radical := by
  refine le_antisymm (fun p hp => ?_) fun p hp => ?_
  · rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k)]
    intro x hx
    have hker : relatorIdeal k r ≤ RingHom.ker (MvPolynomial.aeval (R := k) x) :=
      fun q hq => hx q hq
    let t := pointTuple _ ((detIdeal_le_relatorIdeal r).trans hker)
    let ρ : PresentedGroup {r} →* SL(2, k) := PresentedGroup.toGroup (f := t)
      (by simp [t, lift_pointTuple_eq_one _ hker])
    have h := congrFun (RingHom.mem_ker.1 hp) ρ
    rw [entryFunction_apply, show (fun i => ρ (PresentedGroup.of i)) = t from
      funext fun i => PresentedGroup.toGroup.of _, evalTuple_pointTuple] at h
    exact h
  · obtain ⟨n, hn⟩ := hp
    refine RingHom.mem_ker.2 (funext fun ρ => ?_)
    have h := relatorIdeal_le_ker (k := k) (ρ := fun i => ρ (PresentedGroup.of i)) (r := r) (by
      rw [show FreeGroup.lift (fun i => ρ (PresentedGroup.of i)) = ρ.comp (PresentedGroup.mk {r})
          from FreeGroup.ext_hom _ _ fun i => by simp [PresentedGroup.of],
        MonoidHom.comp_apply, PresentedGroup.one_of_mem (Set.mem_singleton r), map_one]) hn
    rw [RingHom.mem_ker, map_pow] at h
    exact pow_eq_zero_iff'.1 h |>.1

/-- If the radical of the ideal of a relator is prime, the polynomial functions on the
representations of its group have no zero divisors. -/
theorem noZeroDivisors_representationFunctions_of_isPrime [IsAlgClosed k] [Finite σ]
    (r : FreeGroup σ) (h : (relatorIdeal k r).radical.IsPrime) :
    NoZeroDivisors (representationFunctions k (PresentedGroup {r})) := by
  refine ⟨fun {f f'} hff => ?_⟩
  obtain ⟨p, hp : entryFunction r p = f.1⟩ := representationFunctions_le_range r f.2
  obtain ⟨p', hp' : entryFunction r p' = f'.1⟩ := representationFunctions_le_range r f'.2
  have hmem : p * p' ∈ RingHom.ker (entryFunction (k := k) r) := by
    rw [RingHom.mem_ker, map_mul, hp, hp']
    exact congrArg Subtype.val hff
  rw [ker_entryFunction] at hmem
  refine (h.mem_or_mem hmem).imp (fun h' => ?_) fun h' => ?_ <;> rw [← ker_entryFunction] at h'
  · exact Subtype.ext (hp.symm.trans h')
  · exact Subtype.ext (hp'.symm.trans h')

/-- The representations of the group of a closed orientable surface of genus at least two form an
irreducible variety over every algebraically closed field: their polynomial functions have no zero
divisors. -/
theorem noZeroDivisors_representationFunctions_orientableWord [IsAlgClosed k] {g : ℕ}
    (hg : 2 ≤ g) :
    NoZeroDivisors (representationFunctions k (PresentedGroup {orientableWord g})) := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 + 1 := ⟨g - 2, by omega⟩
  obtain ⟨ρ₀, h00, htr⟩ := exists_trace_orientableWord_ne_two (k := k) n
  have := noZeroDivisors_representationFunctions_of_isPrime _
    (isPrime_radical_relatorIdeal_handle (hasParameterBound_orientableWord (n + 1))
      (by simp only [Fintype.card_prod, Fintype.card_fin]; omega) h00 htr)
  exact noZeroDivisors_representationFunctions_of_mulEquiv
    ((mapHandleGroupEquiv (orientableWord (n + 1)) (firstHandleEquiv (n + 1))).trans
      (QuotientGroup.quotientMulEquivOfEq (by rw [map_firstHandleEquiv])))

end Canon.CharacterVariety.Relator
