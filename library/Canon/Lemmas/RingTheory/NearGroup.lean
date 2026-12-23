/-
The group ring of a finite group, extended by one element.
-/
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# The near-group ring

The group ring of a finite group `G` can be extended by one element `X` with `gX = Xg = X` and
`X² = ∑ g + nX`. The extension has the basis `G ∪ {X}`, and so has every ring with generators and
these relations.

## Main definitions and results

* `NearGroupSum G n`: the extension, as the sum of the group ring and of `ℤX`.
* `NearGroupSum.basis`: its basis.
* `NearGroupSum.bijective_of_relations`: a ring with generators that satisfy the relations and go to
  this basis is isomorphic to it.
-/

/-- The group ring of `G`, extended by one element `X` with `gX = Xg = X` and `X² = ∑ g + nX`. -/
@[ext]
structure NearGroupSum (G : Type*) (n : ℕ) where
  /-- The component in the group ring. -/
  grp : MonoidAlgebra ℤ G
  /-- The coefficient of `X`. -/
  x : ℤ

noncomputable section

namespace NearGroupSum

variable {G : Type*} {n : ℕ}

/-- The components of an element. -/
def equivProd : NearGroupSum G n ≃ MonoidAlgebra ℤ G × ℤ where
  toFun p := (p.grp, p.x)
  invFun p := ⟨p.1, p.2⟩

instance : AddCommGroup (NearGroupSum G n) := equivProd.addCommGroup

@[simp] theorem add_grp (p q : NearGroupSum G n) : (p + q).grp = p.grp + q.grp := rfl
@[simp] theorem add_x (p q : NearGroupSum G n) : (p + q).x = p.x + q.x := rfl
@[simp] theorem zero_grp : (0 : NearGroupSum G n).grp = 0 := rfl
@[simp] theorem zero_x : (0 : NearGroupSum G n).x = 0 := rfl
@[simp] theorem smul_grp (k : ℤ) (p : NearGroupSum G n) : (k • p).grp = k • p.grp := rfl
@[simp] theorem smul_x (k : ℤ) (p : NearGroupSum G n) : (k • p).x = k • p.x := rfl

variable [Group G] [Fintype G]

instance : One (NearGroupSum G n) := ⟨⟨1, 0⟩⟩

/-- The product `ab + st ∑ g + (ε(a)t + sε(b) + nst)X` of `a + sX` and `b + tX`. -/
instance : Mul (NearGroupSum G n) :=
  ⟨fun p q => ⟨p.grp * q.grp + (p.x * q.x) • ∑ g, .single g 1,
    MonoidAlgebra.lift ℤ ℤ G 1 p.grp * q.x + p.x * MonoidAlgebra.lift ℤ ℤ G 1 q.grp +
      n * p.x * q.x⟩⟩

omit [Fintype G] in
@[simp] theorem one_grp : (1 : NearGroupSum G n).grp = 1 := rfl
omit [Fintype G] in
@[simp] theorem one_x : (1 : NearGroupSum G n).x = 0 := rfl
@[simp] theorem mul_grp (p q : NearGroupSum G n) :
    (p * q).grp = p.grp * q.grp + (p.x * q.x) • ∑ g, .single g 1 := rfl
@[simp] theorem mul_x (p q : NearGroupSum G n) : (p * q).x =
    MonoidAlgebra.lift ℤ ℤ G 1 p.grp * q.x + p.x * MonoidAlgebra.lift ℤ ℤ G 1 q.grp +
      n * p.x * q.x := rfl

/-- The sum of the group elements absorbs the group ring from the left. -/
theorem mul_sum_single (a : MonoidAlgebra ℤ G) : a * ∑ g, .single g 1 =
    MonoidAlgebra.lift ℤ ℤ G 1 a • ∑ g : G, MonoidAlgebra.single g (1 : ℤ) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [add_mul, ha, hb, map_add, add_smul]
  | single g r =>
    simp only [Finset.mul_sum, Finset.smul_sum, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.lift_single, MonoidAlgebra.smul_single', MonoidHom.one_apply, mul_one,
      smul_eq_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl

/-- The sum of the group elements absorbs the group ring from the right. -/
theorem sum_single_mul (a : MonoidAlgebra ℤ G) : (∑ g, .single g 1) * a =
    MonoidAlgebra.lift ℤ ℤ G 1 a • ∑ g : G, MonoidAlgebra.single g (1 : ℤ) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mul_add, ha, hb, map_add, add_smul]
  | single g r =>
    simp only [Finset.sum_mul, Finset.smul_sum, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.lift_single, MonoidAlgebra.smul_single', MonoidHom.one_apply, mul_one,
      one_mul, smul_eq_mul]
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ => rfl

instance : Ring (NearGroupSum G n) where
  __ := (inferInstance : AddCommGroup (NearGroupSum G n))
  left_distrib p q r := by ext1 <;> simp only [mul_grp, mul_x, add_grp, add_x, map_add] <;>
    first | ring1 | (simp only [mul_add, add_smul]; abel)
  right_distrib p q r := by ext1 <;> simp only [mul_grp, mul_x, add_grp, add_x, map_add] <;>
    first | ring1 | (simp only [add_mul, add_smul]; abel)
  zero_mul p := by ext1 <;> simp
  mul_zero p := by ext1 <;> simp
  one_mul p := by ext1 <;> simp
  mul_one p := by ext1 <;> simp
  mul_assoc p q r := by
    ext1
    · simp only [mul_grp, mul_x, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_sum_single,
        sum_single_mul, mul_assoc, smul_smul]
      module
    · simp only [mul_x, mul_grp, map_add, map_mul, map_zsmul, map_sum, MonoidAlgebra.lift_single,
        MonoidHom.one_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ]
      ring

variable (G n) in
/-- The basis `G ∪ {X}`, with `X` at `none`. -/
def basis : Module.Basis (Option G) ℤ (NearGroupSum G n) := .ofEquivFun
  { toFun p o := o.elim p.x p.grp.coeff
    invFun f := ⟨.ofCoeff (Finsupp.equivFunOnFinite.symm (f ∘ some)), f none⟩
    map_add' p q := by funext o; cases o <;> simp
    map_smul' k p := by
      funext o; cases o <;> simp only [Option.elim, smul_x, smul_grp, MonoidAlgebra.coeff_smul,
        Finsupp.smul_apply, Pi.smul_apply, RingHom.id_apply]
    left_inv p := NearGroupSum.ext (MonoidAlgebra.coeff_injective (by simp [Function.comp_def]))
      rfl
    right_inv f := by funext o; cases o <;> simp }

theorem basis_repr (p : NearGroupSum G n) (o : Option G) :
    (basis G n).repr p o = o.elim p.x p.grp.coeff := rfl

/-- The element of the basis at a group element. -/
theorem basis_some (g : G) : basis G n (some g) = ⟨.single g 1, 0⟩ := by
  classical
  refine (basis G n).repr.injective (Finsupp.ext fun o => ?_)
  cases o <;> simp [basis_repr, Finsupp.single_apply]

/-- The element of the basis outside the group. -/
theorem basis_none : basis G n none = ⟨0, 1⟩ := by
  classical
  refine (basis G n).repr.injective (Finsupp.ext fun o => ?_)
  cases o <;> simp [basis_repr]

/-- The unit of the group is the unit of the ring. -/
theorem basis_some_one : basis G n (some 1) = 1 := by
  rw [basis_some]
  rfl

/-- The product of two group elements. -/
theorem basis_some_mul_some (g h : G) :
    basis G n (some g) * basis G n (some h) = basis G n (some (g * h)) := by
  ext1 <;> simp [basis_some]

/-- The relation `gX = X`. -/
theorem basis_some_mul_none (g : G) :
    basis G n (some g) * basis G n none = basis G n none := by
  ext1 <;> simp [basis_some, basis_none]

/-- The relation `Xg = X`. -/
theorem basis_none_mul_some (g : G) :
    basis G n none * basis G n (some g) = basis G n none := by
  ext1 <;> simp [basis_some, basis_none]

/-- The relation `X² = ∑ g + nX`. -/
theorem basis_none_mul_none :
    basis G n none * basis G n none = ∑ g, basis G n (some g) + n • basis G n none := by
  classical
  refine (basis G n).repr.injective (Finsupp.ext fun o => ?_)
  rw [map_add, map_sum, map_nsmul]
  cases o <;> simp [basis_none, basis_repr, Finsupp.single_apply]

variable {R : Type*} [Ring R] {b : Option G → R}

/-- **A ring with the relations of the near-group ring.** If the generators satisfy the relations
and a homomorphism takes them to the basis `G ∪ {X}`, it is an isomorphism. -/
theorem bijective_of_relations (h₁ : b (some 1) = 1)
    (hmul : ∀ g h, b (some g) * b (some h) = b (some (g * h)))
    (hl : ∀ g, b (some g) * b none = b none) (hr : ∀ g, b none * b (some g) = b none)
    (hX : b none * b none = ∑ g, b (some g) + n • b none)
    (hb : Subring.closure (Set.range b) = ⊤) (φ : R →+* NearGroupSum G n)
    (hφ : ∀ o, φ (b o) = basis G n o) : Function.Bijective φ := by
  have hmem (o : Option G) : b o ∈ Submodule.span ℤ (Set.range b) :=
    Submodule.subset_span (Set.mem_range_self o)
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range b) := fun x _ => by
    have hx : x ∈ Subring.closure (Set.range b) := hb ▸ Subring.mem_top x
    induction hx using Subring.closure_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | one => exact h₁ ▸ hmem _
    | add _ _ _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
    | neg _ _ hx => exact neg_mem (hx trivial)
    | mul _ _ _ _ hx hy =>
      have h := Submodule.mul_mem_mul (hx trivial) (hy trivial)
      rw [Submodule.span_mul_span] at h
      refine Submodule.span_le.2 ?_ h
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      change b i * b j ∈ Submodule.span ℤ (Set.range b)
      rcases i with _ | g <;> rcases j with _ | h
      · rw [hX]
        exact add_mem (sum_mem fun g _ => hmem _) (nsmul_mem (hmem _) n)
      · rw [hr]
        exact hmem _
      · rw [hl]
        exact hmem _
      · rw [hmul]
        exact hmem _
  let f : R →ₗ[ℤ] NearGroupSum G n := φ.toAddMonoidHom.toIntLinearMap
  have hli : LinearIndependent ℤ b := by
    refine LinearIndependent.of_comp f ?_
    rw [show f ∘ b = basis G n from funext hφ]
    exact (basis G n).linearIndependent
  let B := Module.Basis.mk hli hspan
  have hf : f = (B.equiv (basis G n) (Equiv.refl _)).toLinearMap := B.ext fun o =>
    (congrArg f (Module.Basis.mk_apply hli hspan o)).trans
      ((hφ o).trans (B.equiv_apply o (basis G n) (Equiv.refl _)).symm)
  have h := (B.equiv (basis G n) (Equiv.refl _)).bijective
  rwa [← LinearEquiv.coe_coe, ← hf] at h

end NearGroupSum
