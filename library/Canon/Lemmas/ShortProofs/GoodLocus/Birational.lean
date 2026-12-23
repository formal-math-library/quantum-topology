/-
An element separated by the points of a subalgebra is a fraction of elements of the subalgebra.
-/
import Canon.Lemmas.CharacterVariety.CoordinateRings
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Functions that factor set-theoretically through a dominant map

Let `H` be an affine domain over an algebraically closed field of characteristic zero, `R` a
subalgebra and `m ∈ H` such that two points of `H` which agree on `R` agree at `m`.  Then `m` is a
quotient of elements of `R`.

The element `m ⊗ 1 - 1 ⊗ m` of `H ⊗[R] H` vanishes at all points, so it is nilpotent; hence all
embeddings of `K(m)`, `K` the fraction field of `R`, in an algebraically closed field agree at
`m`, and in characteristic zero this forces `m ∈ K`.

## Main results

* `ShortProofs.GoodLocus.exists_fraction_of_forall_eq`.
-/

noncomputable section

open TensorProduct Polynomial

namespace ShortProofs.GoodLocus

section Field

variable {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]

/-- In characteristic zero an element whose two copies differ by a nilpotent element of `L ⊗ L`
lies in the base field. -/
theorem mem_range_of_isNilpotent_tmul_sub {m : L}
    (h : IsNilpotent (m ⊗ₜ[K] (1 : L) - (1 : L) ⊗ₜ[K] m)) : m ∈ (algebraMap K L).range := by
  classical
  let S := Algebra.adjoin K ({m} : Set L)
  let Ω := AlgebraicClosure L
  let a : S := ⟨m, Algebra.self_mem_adjoin_singleton K m⟩
  have hinj : Function.Injective (Algebra.TensorProduct.map S.val S.val) :=
    TensorProduct.map_injective_of_flat_flat S.val.toLinearMap S.val.toLinearMap
      Subtype.val_injective Subtype.val_injective
  obtain ⟨n, hn⟩ := h
  have hS : IsNilpotent (a ⊗ₜ[K] (1 : S) - (1 : S) ⊗ₜ[K] a) :=
    ⟨n, hinj (by rw [map_pow, map_sub, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_zero, map_one]; exact hn)⟩
  have key : ∀ φ ψ : S →ₐ[K] Ω, φ a = ψ a := fun φ ψ => sub_eq_zero.1 <| by
    have := (hS.map (Algebra.TensorProduct.lift φ ψ fun _ _ => Commute.all _ _)).eq_zero
    rwa [map_sub, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_one,
      map_one, mul_one, one_mul] at this
  by_cases ht : IsAlgebraic K m
  · have hm : IsIntegral K m := ht.isIntegral
    let pb := Algebra.adjoin.powerBasis hm
    have hgen : pb.gen = a := Subtype.ext (by simp [pb, a])
    have hmin : minpoly K pb.gen = minpoly K m := by
      rw [hgen]
      exact (minpoly.algHom_eq S.val Subtype.val_injective a).symm
    have hroots : ∀ z ∈ (minpoly K m).aroots Ω, z = algebraMap L Ω m := fun z hz => by
      have hz' : aeval z (minpoly K pb.gen) = 0 := by
        rw [hmin]
        exact (mem_aroots.1 hz).2
      have e := key (pb.lift z hz') ((IsScalarTower.toAlgHom K L Ω).comp S.val)
      rw [← hgen, PowerBasis.lift_gen] at e
      rw [e, hgen]
      rfl
    have hsep : (minpoly K m).Separable := (minpoly.irreducible hm).separable
    have hcard : Fintype.card ((minpoly K m).rootSet Ω) ≤ 1 :=
      Fintype.card_le_one_iff.2 fun z w => Subtype.ext <| by
        rw [hroots z (Multiset.mem_toFinset.1 (by simpa [rootSet] using z.2)),
          hroots w (Multiset.mem_toFinset.1 (by simpa [rootSet] using w.2))]
    rw [card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)] at hcard
    exact minpoly.natDegree_eq_one_iff.1 (le_antisymm hcard (minpoly.natDegree_pos hm))
  · exfalso
    let e := Polynomial.algEquivOfTranscendental K m ht
    have h0 := key ((aeval (0 : Ω)).comp e.symm.toAlgHom) ((aeval (1 : Ω)).comp e.symm.toAlgHom)
    have he : e.symm a = X := by
      rw [AlgEquiv.symm_apply_eq]
      exact Subtype.ext (show m = _ by simp [e, algEquivOfTranscendental])
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, he, aeval_X] at h0
    exact zero_ne_one h0

end Field

section Domain

variable {k H : Type*} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [IsDomain H]
  [Algebra k H] [Algebra.FiniteType k H]

/-- An element at which any two points agree that agree on the subalgebra `R` is a fraction of
elements of `R`. -/
theorem exists_fraction_of_forall_eq (R : Subalgebra k H) (m : H)
    (h : ∀ g g' : H →ₐ[k] k, (∀ r ∈ R, g r = g' r) → g m = g' m) :
    ∃ r ∈ R, r ≠ 0 ∧ r * m ∈ R := by
  let L := FractionRing H
  have : IsDomain R := inferInstance
  let K := FractionRing R
  let j : R →+* L := (algebraMap H L).comp R.val.toRingHom
  have hj : Function.Injective j := (IsFractionRing.injective H L).comp Subtype.val_injective
  let _ : Algebra K L := (IsFractionRing.lift hj).toAlgebra
  have hKL : ∀ r : R, algebraMap K L (algebraMap R K r) = algebraMap H L r := fun r =>
    IsFractionRing.lift_algebraMap hj r
  have : CharZero H := charZero_of_injective_ringHom (algebraMap k H).injective
  have : CharZero K := charZero_of_injective_ringHom
    ((algebraMap R K).comp (algebraMap k R)).injective
  -- the difference of the two copies vanishes at all points of `H ⊗[R] H`
  let e : H ⊗[R] H := m ⊗ₜ[R] (1 : H) - (1 : H) ⊗ₜ[R] m
  have : Algebra.FiniteType k (H ⊗[k] H) :=
    Algebra.FiniteType.trans (S := H) inferInstance inferInstance
  have : Algebra.FiniteType k (H ⊗[R] H) := by
    refine Algebra.FiniteType.of_surjective
      (Algebra.TensorProduct.mapOfCompatibleSMul R k k H H) ?_
    exact Algebra.TensorProduct.mapOfCompatibleSMul_surjective R k k H H

  have he : IsNilpotent e := Algebra.FiniteType.isNilpotent_of_forall_algHom_eq_zero (k := k)
    fun f => by
      have hm := h (f.comp (Algebra.TensorProduct.includeLeft (R := R) (S := k)))
        (f.comp ((Algebra.TensorProduct.includeRight (R := R)).restrictScalars k)) fun r hr => by
          show f (r ⊗ₜ[R] (1 : H)) = f ((1 : H) ⊗ₜ[R] r)
          have := TensorProduct.smul_tmul (R := R) (R' := R) (⟨r, hr⟩ : R) (1 : H) (1 : H)
          rw [Algebra.smul_def, mul_one] at this
          exact congrArg f this
      rw [map_sub, sub_eq_zero]
      exact hm
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun r =>
    (IsScalarTower.algebraMap_apply R H L r).trans (hKL r).symm
  have : IsScalarTower R K (L ⊗[K] L) :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := K) (A := L ⊗[K] L) fun r => by
    rw [Algebra.TensorProduct.algebraMap_apply, ← IsScalarTower.algebraMap_apply R K L]
    rfl
  let i : H →ₐ[R] L := IsScalarTower.toAlgHom R H L
  let Φ : H ⊗[R] H →ₐ[R] L ⊗[K] L := Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeLeft (R := K) (S := K)).restrictScalars R).comp i)
    (((Algebra.TensorProduct.includeRight (R := K)).restrictScalars R).comp i)
    fun _ _ => Commute.all _ _
  have hΦ : Φ e = algebraMap H L m ⊗ₜ[K] (1 : L) - (1 : L) ⊗ₜ[K] algebraMap H L m := by
    refine ((map_sub Φ (m ⊗ₜ[R] (1 : H)) ((1 : H) ⊗ₜ[R] m) :).trans ?_)
    refine congrArg₂ (fun x y => x - y) ?_ ?_
    · exact (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, mul_one]; rfl)
    · exact (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, one_mul]; rfl)
  obtain ⟨z, hz⟩ := mem_range_of_isNilpotent_tmul_sub (hΦ ▸ he.map Φ)
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
  refine ⟨b, b.2, fun hb' => nonZeroDivisors.ne_zero hb (Subtype.ext hb'), ?_⟩
  have hb0 : algebraMap H L b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective H L)).2
      fun hb' => nonZeroDivisors.ne_zero hb (Subtype.ext hb')
  rw [map_div₀, hKL, hKL, div_eq_iff hb0, ← map_mul] at hz
  rw [mul_comm, ← IsFractionRing.injective H L hz]
  exact a.2

end Domain

end ShortProofs.GoodLocus

end
