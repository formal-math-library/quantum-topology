import Canon.Other.Proofs.Lemmas.Braid.Plat.Absorption
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Braiding

/-!
# Values of commutators of pure braids

A subring of a completed tensor power of `U_√ℏ` that is stable under the conjugations of the
generators of the braid group and contains the value of the commutator of the squares of the
first two generators, and its inverse, contains the values of all commutators of pure braids.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Lemma 7.15.

## Main results

* `Canon.FormalQuantumGroup.braidValue_mem_of_mem_commutator`
-/

noncomputable section

namespace Canon.FormalQuantumGroup

open scoped commutatorElement
open BraidGroup (natGen)

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w) {n : ℕ}

omit [Fintype I] [DecidableEq I] in
/-- Conjugation by a braid letter of an element without permutation. -/
theorem mul_inl_mul_inv (l : (RootPower D.a d n)ˣ) (τ : Equiv.Perm (Fin n))
    (u : (RootPower D.a d n)ˣ) :
    (⟨l⁻¹, τ⟩ : (RootPower D.a d n)ˣ ⋊[legPermute D.a d] Equiv.Perm (Fin n)) *
        SemidirectProduct.inl u * (⟨l⁻¹, τ⟩)⁻¹ =
      SemidirectProduct.inl (l⁻¹ * legPermute D.a d τ u * l) := by
  refine SemidirectProduct.ext ?_ (by simp)
  simp [← mul_assoc]

omit [Fintype I] [DecidableEq I] in
/-- Conjugation by the inverse of a braid letter of an element without permutation. -/
theorem inv_mul_inl_mul (l : (RootPower D.a d n)ˣ) (τ : Equiv.Perm (Fin n))
    (u : (RootPower D.a d n)ˣ) :
    (⟨l⁻¹, τ⟩ : (RootPower D.a d n)ˣ ⋊[legPermute D.a d] Equiv.Perm (Fin n))⁻¹ *
        SemidirectProduct.inl u * ⟨l⁻¹, τ⟩ =
      SemidirectProduct.inl (legPermute D.a d τ⁻¹ (l * u * l⁻¹)) := by
  refine SemidirectProduct.ext ?_ (by simp)
  simp [map_mul, mul_assoc]

/-- A subring stable under the conjugations of the generators that contains the value of the
commutator of the squares of the first two generators, and its inverse, contains the values of
all commutators of pure braids. -/
theorem braidValue_mem_of_mem_commutator (S : Subring (RootPower D.a d n))
    (hconj : ∀ (i : Fin (n - 1)), ∀ x ∈ S,
      ((legBead h (BraidGroup.left i) (BraidGroup.right i))⁻¹ : (RootPower D.a d n)ˣ) *
          rootPlace D.a d (Equiv.swap (BraidGroup.left i) (BraidGroup.right i)).toEmbedding x *
        legBead h (BraidGroup.left i) (BraidGroup.right i) ∈ S)
    (hconj' : ∀ (i : Fin (n - 1)), ∀ x ∈ S,
      rootPlace D.a d (Equiv.swap (BraidGroup.left i) (BraidGroup.right i)).toEmbedding
        (legBead h (BraidGroup.left i) (BraidGroup.right i) * x *
          ((legBead h (BraidGroup.left i) (BraidGroup.right i))⁻¹ : (RootPower D.a d n)ˣ)) ∈ S)
    (hbase : (braidValue h ⁅natGen n 0 ^ 2, natGen n 1 ^ 2⁆ : RootPower D.a d n) ∈ S)
    (hbase' : (((braidValue h ⁅natGen n 0 ^ 2, natGen n 1 ^ 2⁆)⁻¹ : (RootPower D.a d n)ˣ) :
      RootPower D.a d n) ∈ S)
    {c : BraidGroup n} (hc : c ∈ ⁅BraidGroup.pureBraidGroup n, BraidGroup.pureBraidGroup n⁆) :
    (braidValue h c : RootPower D.a d n) ∈ S := by
  let U : Subgroup (RootPower D.a d n)ˣ :=
    { carrier := {u | (u : RootPower D.a d n) ∈ S ∧
        ((u⁻¹ : (RootPower D.a d n)ˣ) : RootPower D.a d n) ∈ S}
      one_mem' := ⟨S.one_mem, by simp⟩
      mul_mem' := fun hu hv ↦ ⟨S.mul_mem hu.1 hv.1, by
        rw [mul_inv_rev]; exact S.mul_mem hv.2 hu.2⟩
      inv_mem' := fun hu ↦ ⟨hu.2, by simpa using hu.1⟩ }
  let K : Subgroup ((RootPower D.a d n)ˣ ⋊[legPermute D.a d] Equiv.Perm (Fin n)) :=
    U.map SemidirectProduct.inl
  have hmem : ∀ {g : BraidGroup n}, BraidGroup.toPerm g = 1 → (braidLegs h g).left ∈ U →
      braidLegs h g ∈ K := fun {g} hg hu ↦ ⟨_, hu, SemidirectProduct.ext rfl (by
        rw [braidLegs_right, hg]; rfl)⟩
  have hσ : ∀ (i : Fin (n - 1)), ∀ u ∈ U,
      (legBead h (BraidGroup.left i) (BraidGroup.right i))⁻¹ *
          legPermute D.a d (Equiv.swap (BraidGroup.left i) (BraidGroup.right i)) u *
        legBead h (BraidGroup.left i) (BraidGroup.right i) ∈ U := fun i u hu ↦
    ⟨by
      simpa [coe_legPermute, mul_assoc, -map_inv, ← map_inv (legPermute D.a d _)] using
        hconj i _ hu.1, by
      rw [mul_inv_rev, mul_inv_rev, inv_inv, ← map_inv]
      simpa [coe_legPermute, mul_assoc, -map_inv, ← map_inv (legPermute D.a d _)] using
        hconj i _ hu.2⟩
  have hσ' : ∀ (i : Fin (n - 1)), ∀ u ∈ U,
      legPermute D.a d (Equiv.swap (BraidGroup.left i) (BraidGroup.right i))⁻¹
        (legBead h (BraidGroup.left i) (BraidGroup.right i) * u *
          (legBead h (BraidGroup.left i) (BraidGroup.right i))⁻¹) ∈ U := fun i u hu ↦ by
    rw [Equiv.swap_inv]
    refine ⟨by
      simpa [coe_legPermute, mul_assoc, -map_inv, ← map_inv (legPermute D.a d _)] using
        hconj' i _ hu.1, ?_⟩
    rw [← map_inv, mul_inv_rev, mul_inv_rev, inv_inv]
    simpa [coe_legPermute, mul_assoc, -map_inv, ← map_inv (legPermute D.a d _)] using
      hconj' i _ hu.2
  have hperm : BraidGroup.toPerm ⁅natGen n 0 ^ 2, natGen n 1 ^ 2⁆ = 1 := by
    rw [map_commutatorElement, map_pow, map_pow, commutatorElement_eq_one_iff_mul_comm]
    unfold natGen
    split_ifs <;> simp [BraidGroup.toPerm_σ, sq, Equiv.swap_mul_self]
  have hle := BraidGroup.map_commutator_pureBraidGroup_le (braidLegs h) K
    (fun i x hx ↦ by
      obtain ⟨u, hu, rfl⟩ := hx
      rw [braidLegs_σ, braidLetter, mul_inl_mul_inv]
      exact ⟨_, hσ i u hu, rfl⟩)
    (fun i x hx ↦ by
      obtain ⟨u, hu, rfl⟩ := hx
      rw [braidLegs_σ, braidLetter, inv_mul_inl_mul]
      exact ⟨_, hσ' i u hu, rfl⟩)
    (hmem hperm (by
      have e : (braidLegs h ⁅natGen n 0 ^ 2, natGen n 1 ^ 2⁆).left =
          (braidValue h ⁅natGen n 0 ^ 2, natGen n 1 ^ 2⁆)⁻¹ := by
        rw [braidValue, map_inv, SemidirectProduct.inv_left, braidLegs_right, hperm, inv_one,
          map_one, MulAut.one_apply, inv_inv]
      rw [e]
      exact U.inv_mem ⟨hbase, hbase'⟩))
  obtain ⟨u, hu, e⟩ := hle ⟨c, hc, rfl⟩
  rw [braidValue, map_inv, ← e, ← map_inv, SemidirectProduct.left_inl]
  exact (U.inv_mem hu).1

end Canon.FormalQuantumGroup

end
