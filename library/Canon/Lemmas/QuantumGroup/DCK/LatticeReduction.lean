/-
Reduction of the exponents of the monomials in the `F_i`.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeMonomials

/-!
# The monomials in the `F_i`

The monomials `F^a` of a longest word span the subalgebra of the `F_i`.  On a module where the
monomials with exponents divisible by `l` are scalars, those with exponents below `l` suffice.

## Main results

* `QuantumGroup.Uq.latticeSpecialization.adjoin_F_eq_span_monomial`
* `QuantumGroup.Uq.latticeSpecialization.exists_apply_eq_sum`
-/

open Module

noncomputable section

namespace QuantumGroup.Uq.latticeSpecialization

variable {I Λ k : Type*} [Fintype I] [DecidableEq I] [AddCommGroup Λ] [Field k] {C : CartanDatum I}
  (R : LatticeDatum C Λ) {ζ : kˣ} (hC : C.IsFiniteType) (hg : IsGoodValue C ζ) {w : List I}
  (hw : C.IsLongestWord w)

/-- The monomials in the `F_i` come from the form of the root lattice. -/
private theorem monomial_eq_ofRootLattice (a : Fin w.length → ℕ) :
    monomial R hC hg hw (a, 0, 0) = ofRootLattice R (specMonomial hC hg hw (a, 0, 0)) := by
  rw [ofRootLattice_specMonomial, map_zero]

/-- **The monomials `F^a` span the subalgebra of the `F_i`.** -/
theorem adjoin_F_eq_span_monomial :
    Subalgebra.toSubmodule (Algebra.adjoin k (Set.range (F k R ζ))) =
      Submodule.span k (Set.range fun a : Fin w.length → ℕ => monomial R hC hg hw (a, 0, 0)) := by
  have h0 : deConciniKacSpecialization.K k C ζ 0 = 1 := by
    rw [← specHom_K hg, Uq.K_zero, map_one]
  have h1 (a : Fin w.length → ℕ) : monomial R hC hg hw (a, 0, 0) =
      ofRootLattice R (chevalleySpec k C ζ (specMonomial hC hg hw (0, 0, a))) := by
    rw [monomial_eq_ofRootLattice, specMonomial_eq_mul hC hg hw, specMonomial_eq_mul hC hg hw]
    simp [h0, List.prod_eq_one]
  have h2 : F k R ζ = (ofRootLattice R).comp (chevalleySpec k C ζ) ∘
      deConciniKacSpecialization.E k C ζ := by
    funext i
    simp [chevalleySpec_E]
  have h3 := congrArg (Submodule.map ((ofRootLattice R).comp (chevalleySpec k C ζ)).toLinearMap)
    (adjoin_E_eq_span_specMonomial (k := k) hC hg hw)
  rw [← Subalgebra.map_toSubmodule, AlgHom.map_adjoin, Submodule.map_span, ← Set.range_comp,
    ← Set.range_comp, ← h2] at h3
  simp only [h1]
  exact h3

/-- **The exponents can be reduced** on a module where the monomials with exponents divisible by `l`
are scalars. -/
theorem exists_apply_eq_sum {A M : Type*} [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M]
    [Module k M] [IsScalarTower k A M] {δ : latticeSpecialization k R ζ →ₐ[k] End A M} {l : ℕ}
    (hl : Nonempty (Fin w.length → Fin l))
    (hδ : ∀ a, ∃ s : A, δ (monomial R hC hg hw (l • a, 0, 0)) = algebraMap A _ s)
    {y : latticeSpecialization k R ζ} (hy : y ∈ Algebra.adjoin k (Set.range (F k R ζ))) :
    ∃ a : (Fin w.length → Fin l) → A, ∀ m, δ y m =
      ∑ j, a j • δ (monomial R hC hg hw (fun r => j r, 0, 0)) m := by
  obtain ⟨f, x, -, h⟩ := exists_specMonomial_eq_prod hC hg hw
  have h0 : deConciniKacSpecialization.K k C ζ 0 = 1 := by
    rw [← specHom_K hg, Uq.K_zero, map_one]
  have hF (a : Fin w.length → ℕ) : δ (monomial R hC hg hw (a, 0, 0)) =
      (List.ofFn fun r => δ (ofRootLattice R (f r)) ^ a r).prod := by
    rw [monomial_eq_ofRootLattice, h, h0]
    simp [map_list_prod, List.map_ofFn, Function.comp_def, List.prod_eq_one]
  have hf (r) : δ (ofRootLattice R (f r)) ^ l ∈ (⊥ : Subalgebra A (End A M)) := by
    obtain ⟨s, hs⟩ := hδ (Pi.single r 1)
    rw [hF, List.ofFn_eq_map, List.prod_map_eq_pow_single r _ fun r' h _ => by simp [h],
      List.count_finRange, pow_one] at hs
    exact ⟨s, by simpa using hs.symm⟩
  rw [← Subalgebra.mem_toSubmodule, adjoin_F_eq_span_monomial R hC hg hw] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨_, ⟨s, rfl⟩, h⟩ := exists_prod_pow_eq_mul_prod_mod _ bot_le l _ hf a
    let j (r) : Fin l := ⟨a r % l, Nat.mod_lt _ (hl.some r).pos⟩
    refine ⟨Pi.single j s, fun m => ?_⟩
    rw [Finset.sum_eq_single j (fun j' _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul]) (by simp),
      Pi.single_eq_same, hF, h, hF]
    rfl
  | zero => exact ⟨0, by simp⟩
  | add y y' _ _ hy hy' =>
    obtain ⟨a, ha⟩ := hy
    obtain ⟨a', ha'⟩ := hy'
    exact ⟨a + a', fun m => by simp [ha, ha', add_smul, Finset.sum_add_distrib]⟩
  | smul c y _ hy =>
    obtain ⟨a, ha⟩ := hy
    exact ⟨c • a, fun m => by simp [ha, Finset.smul_sum]⟩

end QuantumGroup.Uq.latticeSpecialization

end
