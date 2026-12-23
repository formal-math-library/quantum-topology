/-
The canonical basis of the idempotented quantum group modulo `q` in `f ⊗ f`.
-/
import Canon.Lemmas.QuantumGroup.LowestHighest.Lattice
import Canon.Lemmas.QuantumGroup.IdempotentedCanonicalFamily
import Canon.Lemmas.QuantumGroup.IdempotentedFormExists

/-!
# The canonical basis of `U̇` modulo `q`

The map `u ↦ u (1 ⊗ 1)` from `U̇ 1_ζ` to `f ⊗ f` sends an element of the canonical basis of `U̇` to
a tensor `b ⊗ b''` of two elements of the canonical basis of `f`, modulo `q` times the lattice
spanned by these tensors over the functions regular at `q = 0`.

## Main definitions and results

* `QuantumGroup.LowestHighest.limitLattice`: the lattice.
* `QuantumGroup.LowestHighest.toSpace_mem_X_smul_lattice`: the maps to the tensor products of a
  lowest and a highest weight module preserve the congruences modulo `q`.
* `QuantumGroup.LowestHighest.exists_toTensor_sub_mem`: the congruence.
-/

open scoped TensorProduct Pointwise

namespace QuantumGroup

namespace LowestHighest

open Crystal (regularAtZero evalZero IsOrthonormalAtZero)
open LusztigAlgebraB Udot.TensorRep

variable {I : Type*} (C : CartanDatum I)

/-- The pairs of members of the canonical basis of `f`. -/
abbrev BasisPair : Type _ := LusztigAlgebraB.canonicalBasis C × LusztigAlgebraB.canonicalBasis C

/-- The tensors `b ⊗ b'` of two members of the canonical basis of `f`. -/
noncomputable def pairTensor (p : BasisPair C) :
    LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C :=
  (p.1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] (p.2 : LusztigAlgebraB C)

/-- The tensors `b ⊗ b'` of two members of the canonical basis of `f` are orthonormal at `q = 0`. -/
theorem orthonormalAtZero_tensorForm : IsOrthonormalAtZero (tensorForm C) (pairTensor C) := by
  rw [tensorForm]
  exact (orthonormalAtZero_canonicalBasis C).tmul (orthonormalAtZero_canonicalBasis C)

/-- The lattice spanned by the tensors `b ⊗ b'` of two members of the canonical basis of `f` over
the functions regular at `q = 0`. -/
noncomputable def limitLattice :
    Submodule regularAtZero (LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :=
  Submodule.span regularAtZero (Set.range (pairTensor C))

/-- The tensors `b ⊗ b'` of two members of the canonical basis of `f` span `f ⊗ f`. -/
theorem span_range_canonicalBasis_tmul :
    Submodule.span (RatFunc ℚ) (Set.range (pairTensor C)) = ⊤ :=
  span_range_tmul (G := fun b : LusztigAlgebraB.canonicalBasis C => (b : LusztigAlgebraB C))
    (G' := fun b : LusztigAlgebraB.canonicalBasis C => (b : LusztigAlgebraB C))
    (span_range_canonicalBasis C) (span_range_canonicalBasis C)

/-- A tensor whose square length is `1` at `q = 0` and that has a tensor `b ⊗ b'` as its leading
term is congruent to it modulo `q`. -/
theorem sub_mem_X_smul_limitLattice {b b' : LusztigAlgebraB C}
    (hb : b ∈ LusztigAlgebraB.canonicalBasis C) (hb' : b' ∈ LusztigAlgebraB.canonicalBasis C)
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C} (ht : tensorForm C t t ∈ regularAtZero)
    (ht1 : evalZero (tensorForm C t t) = 1)
    (hlow : tensorForm C (b ⊗ₜ[RatFunc ℚ] b') (t - b ⊗ₜ[RatFunc ℚ] b') = 0) :
    t - b ⊗ₜ[RatFunc ℚ] b' ∈ (RatFunc.X : RatFunc ℚ) • limitLattice C := by
  have hG := orthonormalAtZero_tensorForm C
  have hp := hG.regular (⟨b, hb⟩, ⟨b', hb'⟩) (⟨b, hb⟩, ⟨b', hb'⟩)
  have hp1 := hG.diag (⟨b, hb⟩, ⟨b', hb'⟩)
  rw [pairTensor] at hp hp1
  have h1 : t ∈ limitLattice C := hG.mem_span (span_range_canonicalBasis_tmul C) ht
  have h2 : b ⊗ₜ[RatFunc ℚ] b' ∈ limitLattice C :=
    Submodule.subset_span ⟨(⟨b, hb⟩, ⟨b', hb'⟩), rfl⟩
  refine hG.mem_X_smul_span (sub_mem h1 h2) ?_
  have h3 : tensorForm C (t - b ⊗ₜ[RatFunc ℚ] b') (t - b ⊗ₜ[RatFunc ℚ] b') =
      tensorForm C t t - tensorForm C (b ⊗ₜ[RatFunc ℚ] b') (b ⊗ₜ[RatFunc ℚ] b') := by
    have h4 : tensorForm C (b ⊗ₜ[RatFunc ℚ] b') t =
        tensorForm C (b ⊗ₜ[RatFunc ℚ] b') (b ⊗ₜ[RatFunc ℚ] b') := by
      rwa [map_sub, sub_eq_zero] at hlow
    rw [map_sub, tensorForm_symm C (t - b ⊗ₜ[RatFunc ℚ] b') (b ⊗ₜ[RatFunc ℚ] b'), hlow, sub_zero,
      tensorForm_symm C (t - b ⊗ₜ[RatFunc ℚ] b') t, map_sub,
      tensorForm_symm C t (b ⊗ₜ[RatFunc ℚ] b'), h4]
  rw [h3, Crystal.evalZero_sub ht hp, ht1, hp1, sub_self]

variable (n n' : I → ℕ)

/-- The map from `f ⊗ f` to the tensor product of a lowest and a highest weight module maps the
lattice of `f ⊗ f` to the lattice of the tensor product. -/
theorem toSpace_mem_lattice {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : t ∈ limitLattice C) : toSpace C n n' t ∈ lattice C n n' := by
  unfold limitLattice at ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p, rfl⟩ := ht
    have h1 := Crystal.X_smul_le (lattice C n n') (toSpace_tmul_sub_mem C n n' p.1.2 p.2.2)
    have h2 : ((p.1 : LusztigAlgebraB C) • IntegrableModule.RootForm.vector C n) ⊗ₜ[RatFunc ℚ]
        ((p.2 : LusztigAlgebraB C) • IntegrableModule.RootForm.vector C n') ∈ lattice C n n' :=
      Submodule.subset_span ⟨_, p.1.2, _, p.2.2, rfl⟩
    have h3 := add_mem h1 h2
    rwa [sub_add_cancel] at h3
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx =>
    have e : c • x = (c : RatFunc ℚ) • x := rfl
    rw [e, map_smul]
    exact Submodule.smul_mem _ c hx

/-- The map from `f ⊗ f` to the tensor product of a lowest and a highest weight module preserves
congruences modulo `q`. -/
theorem toSpace_mem_X_smul_lattice {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : t ∈ (RatFunc.X : RatFunc ℚ) • limitLattice C) :
    toSpace C n n' t ∈ (RatFunc.X : RatFunc ℚ) • lattice C n n' := by
  rw [Crystal.mem_X_smul_iff] at ht ⊢
  rw [← map_smul]
  exact toSpace_mem_lattice C n n' ht

/-- If a tensor of `f ⊗ f` is congruent to `b ⊗ b'` modulo `q`, its image is congruent to
`b ξ ⊗ b' η`. -/
theorem toSpace_sub_mem {b b' : LusztigAlgebraB C} (hb : b ∈ LusztigAlgebraB.canonicalBasis C)
    (hb' : b' ∈ LusztigAlgebraB.canonicalBasis C)
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : t - b ⊗ₜ[RatFunc ℚ] b' ∈ (RatFunc.X : RatFunc ℚ) • limitLattice C) :
    toSpace C n n' t - (b • IntegrableModule.RootForm.vector C n) ⊗ₜ[RatFunc ℚ]
        (b' • IntegrableModule.RootForm.vector C n') ∈
      (RatFunc.X : RatFunc ℚ) • lattice C n n' := by
  have h1 := add_mem (toSpace_mem_X_smul_lattice C n n' ht) (toSpace_tmul_sub_mem C n n' hb hb')
  rwa [map_sub, sub_add_sub_cancel] at h1

variable {X : Type*} [AddCommGroup X] (α : I → X) (h : I → X →+ ℤ)

/-- **The canonical basis of `U̇` modulo `q`**: for an element `β` of the canonical basis,
`β (1 ⊗ 1)` is congruent modulo `q` to a tensor `b ⊗ b'` of two members of the canonical basis of
`f`. -/
theorem exists_toTensor_sub_mem (hα : ∀ i j, h i (α j) = C.cartan i j) {lam mu : X}
    {β : AUdot.Hom C α h lam mu} (hβ : β ∈ AUdot.canonicalBasis C α h lam mu) :
    ∃ b ∈ LusztigAlgebraB.canonicalBasis C, ∃ b' ∈ LusztigAlgebraB.canonicalBasis C,
      toTensor C α h hα lam β.1.1 - b ⊗ₜ[RatFunc ℚ] b' ∈
        (RatFunc.X : RatFunc ℚ) • limitLattice C := by
  obtain ⟨-, -, ⟨p, hp⟩, m, m', x, y, -, hy, hbx, hby, hlow⟩ := hβ
  have h1 : Udot.form C α h lam mu β.1 β.1 =
      tensorForm C (toTensor C α h hα lam β.1.1) (toTensor C α h hα lam β.1.1) := by
    rw [Udot.form_eq_lusztigForm hα]
    rfl
  obtain ⟨h2, h3⟩ := mem_regularAtZero_and_evalZero_of_expansion True (p := p)
    (a := Udot.form C α h lam mu β.1 β.1) (by simpa using hp)
  rw [h1] at h2 h3
  exact ⟨_, hbx, _, hby, sub_mem_X_smul_limitLattice C hbx hby h2 (by simpa using h3)
    (tensorForm_eq_zero_of_mem_lowSpan C _ hy (toTensor_sub_tmul_mem_lowSpan C α h hα lam hy hlow))⟩

end LowestHighest

end QuantumGroup
