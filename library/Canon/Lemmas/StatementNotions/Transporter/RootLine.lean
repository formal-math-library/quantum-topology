/-
Eigenvectors of a general element of the Lie algebra of a torus.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.RootSpanned
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Wall.FunctionRing
import Mathlib.Algebra.CharZero.Infinite

/-!
# Eigenvectors of a general element of a torus

Let a torus have a root decomposition.  At a general element of its Lie algebra no two roots agree
and no root vanishes; the eigenvectors for the value of a root are then the multiples of the vector
of that root.

## Main results

* `StatementNotions.exists_smul_rootVec_eq`: the eigenvectors.
* `StatementNotions.exists_forall_ne_zero`: the general elements.
-/

noncomputable section

open HopfAlgebra LieAlgebra Module RootPairing

universe u

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*}
  [AddCommGroup Y] [Finite ι] {R : RootDatum ι X Y}

/-- The eigenvectors of an element for a value that only one root takes are the multiples of the
root vector. -/
theorem exists_smul_rootVec_eq (F : RootDecomposition φ R)
    {x : PointDerivation k (AddMonoidAlgebra k X)} {i : ι}
    (h0 : characterDifferential (R.root i) x ≠ 0)
    (h : ∀ j, j ≠ i → characterDifferential (R.root j) x ≠ characterDifferential (R.root i) x)
    {w : PointDerivation k H}
    (hw : ⁅PointDerivation.map φ x, w⁆ = characterDifferential (R.root i) x • w) :
    ∃ c : k, c • F.rootVec i = w := by
  have := Fintype.ofFinite ι
  classical
  obtain ⟨l, c, rfl⟩ := F.exists_eq_add_sum w
  have hl : ⁅PointDerivation.map φ x, torusLie φ l⁆ = 0 := by
    obtain ⟨l', rfl⟩ := exists_torusVector_eq x
    rw [map_torusVector, lie_torusLie_torusLie]
  have hsum : torusLie φ (characterDifferential (R.root i) x • l) + ∑ j,
      ((characterDifferential (R.root i) x - characterDifferential (R.root j) x) * c j) •
        F.rootVec j = 0 := by
    rw [lie_add, hl, zero_add, lie_sum, smul_add, Finset.smul_sum, ← sub_eq_zero] at hw
    rw [← neg_eq_zero, ← hw]
    simp only [lie_smul, F.lie_map_rootVec, sub_mul, sub_smul, Finset.sum_sub_distrib, smul_smul]
    rw [show torusLie φ (characterDifferential (R.root i) x • l) =
      characterDifferential (R.root i) x • torusLie φ l from map_smul (torusLieHom φ) _ _]
    simp only [mul_comm]
    abel
  obtain ⟨h1, h2⟩ := F.eq_zero_of_torusLie_add_sum_eq_zero hsum
  refine ⟨c i, ?_⟩
  have h3 : torusLie φ l = 0 := by
    rw [show torusLie φ (characterDifferential (R.root i) x • l) =
      characterDifferential (R.root i) x • torusLie φ l from map_smul (torusLieHom φ) _ _] at h1
    exact (smul_eq_zero.1 h1).resolve_left h0
  rw [h3, zero_add, Finset.sum_eq_single i (fun j _ hj ↦ ?_) fun hi ↦ absurd (Finset.mem_univ i) hi]
  have h4 := congrFun h2 j
  rw [(mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 (h j hj).symm), zero_smul]

variable [Module.Finite ℤ X]

/-- A product of linear forms that vanishes at the elements that are not general. -/
theorem exists_forall_ne_zero (k : Type u) [Field k] [CharZero k] (R : RootDatum ι X Y) :
    ∃ D : FunctionRing k (PointDerivation k (AddMonoidAlgebra k X)), D ≠ 0 ∧ ∀ x, D x ≠ 0 →
      (∀ i, characterDifferential (R.root i) x ≠ 0) ∧
        ∀ i j, j ≠ i → characterDifferential (R.root j) x ≠ characterDifferential (R.root i) x := by
  have := Fintype.ofFinite ι
  classical
  have : FiniteDimensional k (PointDerivation k (AddMonoidAlgebra k X)) :=
    Module.Finite.equiv (torusLieEquiv (Module.Free.chooseBasis ℤ X)).symm
  have hne {m m' : X} (h : m ≠ m') :
      FunctionRing.linear k _ (characterDifferential m - characterDifferential m') ≠ 0 := fun h0 ↦ by
    obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) h
    have h1 := congrArg (fun p : FunctionRing k _ ↦ p (torusVector k X l)) h0
    rw [FunctionRing.linear_apply, LinearMap.sub_apply, characterDifferential_torusVector,
      characterDifferential_torusVector, map_zero, Pi.zero_apply, sub_eq_zero] at h1
    exact hl h1
  let A (i : Option ι) : X := i.elim 0 R.root
  have hA : Function.Injective A := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd h.symm (R.ne_zero j)
    · exact absurd h (R.ne_zero i)
    · exact congrArg some (R.root.injective h)
  refine ⟨∏ p : Option ι × Option ι with p.1 ≠ p.2, FunctionRing.linear k _
    (characterDifferential (A p.1) - characterDifferential (A p.2)),
    Finset.prod_ne_zero_iff.2 fun p hp ↦ hne (hA.ne (Finset.mem_filter.1 hp).2), fun x hx ↦ ?_⟩
  have hx' {i j : Option ι} (hij : i ≠ j) :
      characterDifferential (A i) x ≠ characterDifferential (A j) x := by
    rw [map_prod, Finset.prod_apply, Finset.prod_ne_zero_iff] at hx
    exact sub_ne_zero.1 (hx (i, j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩))
  refine ⟨fun i ↦ ?_, fun i j hij ↦ hx' fun h ↦ hij (Option.some.inj h)⟩
  have h0 := hx' (Option.some_ne_none i)
  rwa [show characterDifferential (k := k) (A none) x = 0 by
    obtain ⟨l, rfl⟩ := exists_torusVector_eq x
    rw [characterDifferential_torusVector]
    exact map_zero l] at h0

end StatementNotions
