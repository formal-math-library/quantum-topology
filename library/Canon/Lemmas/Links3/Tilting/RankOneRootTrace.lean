/-
The trace of the generator `K_i` on the Weyl modules of rank one.
-/
import Canon.Lemmas.Tilting.RankOneDual
import Canon.Lemmas.Tilting.RankOneTilting

/-!
# The trace of `K_i` in rank one

* `Published3.trace_K_root_weylModule`: over every commutative ring the trace of `K_i` on the Weyl
  module of highest weight `n` is the quantum integer `[n + 1]` at `ζ_i`.
-/

namespace Published3

open QuantumGroup Tilting

variable {I : Type*} [Unique I] (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)
  (x : I → ℤ) (n : ℕ) (hx : x default = n)

include hx in
/-- In rank one the trace of `K_i` on the Weyl module of highest weight `n` is the quantum integer
`[n + 1]` at `ζ_i`. -/
theorem trace_K_root_weylModule (i : I) :
    LinearMap.trace B (WeylModule C B ζ x)
        (WeylModule.action C B ζ x (RestrictedUq.K (RootDatum.rootLattice C) B ζ
          ((RootDatum.rootLattice C).root i))) =
      qInt (ζ ^ C.d default) ((n : ℤ) + 1) := by
  rw [LinearMap.trace_eq_matrix_trace B
    (Module.Basis.ofEquivFun (WeylModule.rankOneCoord C B ζ x n hx)), Matrix.trace,
    show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, qInt_natCast,
    Finset.sum_congr rfl (g := fun j : Fin (n + 1) =>
      (((ζ ^ C.d default) ^ ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) : Bˣ) : B)) fun j _ => ?_,
    Fin.sum_univ_eq_sum_range
      (fun j => (((ζ ^ C.d default) ^ ((n : ℤ) - 2 * (j : ℤ)) : Bˣ) : B)) (n + 1)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    push_cast
    ring
  · rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply,
      Module.Basis.coe_ofEquivFun, ← WeylModule.smul_eq_action,
      K_root_smul_rankOneCoord_symm_single, map_smul, LinearEquiv.apply_symm_apply,
      Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]

end Published3
