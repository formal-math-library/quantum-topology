/-
The highest weight of an indecomposable tilting module over the restricted quantum group of a
Cartan datum of finite type is dominant.
-/
import Canon.Lemmas.Tilting.General.MaximalWeight
import Canon.Tilting.Category

/-!
# The highest weight of an indecomposable tilting module is dominant

Let `U` be the restricted quantum group of a Cartan datum of finite type at a unit `ζ` of a
field of characteristic zero, and write `y ≤ x` for two weights when `x - y` is a sum of simple
roots.

* `Tilting.E_apply_eq_zero_of_forall_sub_mem_closure`: a vector of weight `x` of a
  representation all of whose weights lie below `x` is killed by the divided powers `E_i^(r)`,
  `r ≠ 0`.
* `Tilting.isDominant_of_isIndecomposableTilting_of_isFiniteType`: the highest weight of an
  indecomposable tilting module is dominant.

A vector of the highest weight `x` is killed by the divided powers of the `E_i`, since
`x + r α_i` is not below `x`; a nonzero vector of a finite-dimensional representation killed by
them has a dominant weight (`Tilting.isDominant_and_exists_isRepHom_weylModule`).
-/

universe u

namespace Tilting

open QuantumGroup CategoryTheory

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] (ζ : kˣ)

variable {C ζ} in
/-- In finite type, a vector of weight `x` of a representation all of whose weights are `x`
minus a sum of simple roots is killed by the divided powers `E_i^(r)`, `r ≠ 0`. -/
theorem E_apply_eq_zero_of_forall_sub_mem_closure (hC : C.IsFiniteType) {X : Type*}
    [AddCommGroup X] [Module k X]
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X} {x : I → ℤ} {v : X}
    (hv : v ∈ RestrictedUq.weightSpace ρ x)
    (hmax : ∀ y : I → ℤ, RestrictedUq.weightSpace ρ y ≠ ⊥ →
      x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot))
    (i : I) {r : ℕ} (hr : r ≠ 0) :
    ρ (RestrictedUq.E (RootDatum.rootLattice C) k ζ i r) v = 0 := by
  by_contra hne
  have hw := RestrictedUq.E_apply_mem_weightSpace_add hv i r
  have hsub : (fun l => x l + C.cartan l i * (r : ℤ)) - x = r • C.simpleRoot i := by
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, CartanDatum.simpleRoot, nsmul_eq_mul]
    ring
  have hz := hC.eq_of_sub_mem_closure (hmax _ ((Submodule.ne_bot_iff _).2 ⟨_, hw, hne⟩)) (by
    rw [hsub]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) r)
  have hi := congrFun hz i
  simp only [C.cartan_diag] at hi
  have : (r : ℤ) ≠ 0 := by exact_mod_cast hr
  omega

/-- In finite type the highest weight of an indecomposable tilting module is dominant. -/
theorem isDominant_of_isIndecomposableTilting_of_isFiniteType [Algebra ℚ k]
    (hC : C.IsFiniteType) {x : I → ℤ}
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (h : IsIndecomposableTilting C ζ x M) : C.IsDominant x := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h.2.2.1
  exact (isDominant_and_exists_isRepHom_weylModule C ζ hC hv hv0 fun i _ hr =>
    E_apply_eq_zero_of_forall_sub_mem_closure hC hv h.2.2.2 i hr).1

end Tilting
