import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.RootTangent
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Basic
import Canon.Lemmas.SatakeTheory.Parabolic.LeviPinning

/-!
# The root subgroups of a Borel subgroup

On the root subgroup of `α` the functions of weight `x` are multiples of the monomial of degree `n`
with `n α = x`. So the root subgroups of the positive roots lie in the unipotent radical of the
Borel subgroup.

## Main results

* `HopfAlgebra.CellDatum.root_eq_zero_of_mem_radical`
-/

noncomputable section

universe u

open PositiveGradedBialgebra SatakeTheory.Parabolic Polynomial
open Multiplicative (ofAdd)

/-- The coefficients of a polynomial at a multiple of the variable. -/
theorem Polynomial.coeff_aeval_C_mul_X {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (s : A)
    (p : k[X]) (n : ℕ) :
    (aeval (C s * X : A[X]) p).coeff n = algebraMap k A (p.coeff n) * s ^ n := by
  rw [← coeff_map, ← comp_C_mul_X_coeff, ← aeval_map_algebraMap A, comp, aeval_def]
  rfl

namespace HopfAlgebra.CellDatum

variable {k H Λ ι Y : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [AddCommGroup Y] (D : CellDatum k H ι Λ Y)

/-- The functions on root elements. -/
theorem pointHom_x {R : Type u} [CommRing R] [Algebra k R] (i : ι) (r : R) (b : H) :
    pointHom (D.x i r) b = aeval r (D.root i b) := rfl

/-- A function of weight `x` has on the root subgroup of `α` monomials of degrees `n` with
`n α = x`. -/
theorem nsmul_root_eq_of_coeff_ne_zero {x : Λ} {b : H} (hb : b ∈ (innerAction D.torus).grading x)
    {i : ι} {n : ℕ} (hn : (D.root i b).coeff n ≠ 0) : n • D.P.root i = x := by
  have h := (innerAction D.torus).pointHom_act_apply (universalTorusPoint k Λ)
    (D.x i (X : (AddMonoidAlgebra k Λ)[X])) b
  rw [(CharacterAction.mem_grading _).1 hb, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp), show (innerAction D.torus).act _ _ = _ from D.tor_x _ i _,
    D.pointHom_x, D.pointHom_x] at h
  replace h := congrArg (fun p : (AddMonoidAlgebra k Λ)[X] ↦ p.coeff n) h
  simp only [universalTorusPoint, MonoidHom.comp_apply, AddMonoidAlgebra.of_apply, toAdd_ofAdd,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, coeff_aeval_C_mul_X, aeval_X_left_eq_map,
    coeff_mul_C, coeff_map, AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.coe_algebraMap,
    Function.comp_apply, AddMonoidAlgebra.single_mul_single, zero_add, mul_one,
    Algebra.algebraMap_self, RingHom.id_apply] at h
  exact (AddMonoidAlgebra.single_left_inj hn).1 h

/-- The functions that vanish on the points with limit `1` vanish on the root subgroups of positive
weight. -/
theorem root_eq_zero_of_mem_unipotentIdeal {l : Λ →+ ℤ} {i : ι} (hi : 0 < l (D.P.root i)) {b : H}
    (hb : b ∈ unipotentIdeal (innerAction D.torus) l) : D.root i b = 0 := by
  suffices unipotentIdeal (innerAction D.torus) l ≤ RingHom.ker (D.root i) from this hb
  refine sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro b ⟨x, hx, hb⟩
    refine Polynomial.ext fun n ↦ not_not.1 fun hn ↦ hx.not_ge ?_
    rw [← D.nsmul_root_eq_of_coeff_ne_zero hb hn, map_nsmul]
    exact nsmul_nonneg hi.le n
  · rintro b ⟨x, hx, hb, h0⟩
    refine Polynomial.ext fun n ↦ not_not.1 fun hn ↦ ?_
    rw [← D.nsmul_root_eq_of_coeff_ne_zero hb hn, map_nsmul, smul_eq_zero] at hx
    obtain rfl := hx.resolve_right hi.ne'
    exact hn ((IsRootHom.coeff_zero (D.isRootHom i) b).trans h0)

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- **The root subgroups of the positive roots** lie in the unipotent radical of the Borel
subgroup. -/
theorem root_eq_zero_of_mem_radical (hG : IsReductive k H) {P : BorelTorus k H Λ}
    (hD : D.torus = P.torus) {i : ι} (hi : D.P.root i ∈ P.positiveRoots) {b : H}
    (hb : b ∈ P.radical) : D.root i b = 0 := by
  obtain ⟨κ, _, R, -, _, ⟨F⟩⟩ := hG.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hG hξ
  obtain ⟨b', hb'⟩ := F.exists_base_borel_eq
  have hrad : P.radical = F.radicalIdeal b' :=
    P.isUnipotentRadical.unique (by rw [hb']; exact F.isUnipotentRadical b')
  obtain ⟨m, hm⟩ := exists_regular b'
  rw [hrad, ← unipotentIdeal_eq_radicalIdeal F fun i => (hm i).1, ← hD] at hb
  obtain ⟨j, hj, hji⟩ := F.positiveRoots_eq hb' ▸ hi
  exact D.root_eq_zero_of_mem_unipotentIdeal (hji ▸ (hm j).1.1 hj) hb

end HopfAlgebra.CellDatum
