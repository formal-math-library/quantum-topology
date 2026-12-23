import Canon.Lemmas.QuantumAffine.Lowering
import Canon.Lemmas.QuantumAffine.QCharacter
import Canon.QuantumGroup.QuantumAffineQCharacter
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Support

/-!
# The cone of inverse root monomials and q-characters modulo lower monomials

The exponents of the products of factors `A_{i,c}⁻¹` form a cone of right-negative vectors.
Elements of `ℤ[Y^{±1}]` of the form `M + (monomials in a given set below M)` multiply.
-/

open AddMonoidAlgebra

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- The exponents of the products of factors `A_{i,c}⁻¹`. -/
noncomputable def lowerCone : AddSubmonoid (I × ℂˣ →₀ ℤ) :=
  AddSubmonoid.closure (Set.range fun x : I × ℂˣ => -aExponent C q x.1 x.2)

/-- A factor `A_{i,c}⁻¹` is in the cone. -/
theorem neg_aExponent_mem_lowerCone (i : I) (c : ℂˣ) : -aExponent C q i c ∈ lowerCone C q :=
  AddSubmonoid.subset_closure ⟨(i, c), rfl⟩

/-- Sums of negated root exponents are in the cone. -/
theorem rootSums_subset_lowerCone :
    ∀ k, ∀ x ∈ LoopAction.rootSums (fun i j => C.cartan i j) C.d q k, x ∈ lowerCone C q := by
  intro k
  induction k with
  | zero => rintro x rfl; exact zero_mem _
  | succ k ih =>
    rintro _ ⟨x, hx, i, c, rfl⟩
    rw [sub_eq_add_neg]
    exact add_mem (ih x hx) (neg_aExponent_mem_lowerCone C q i c)

variable {C q}

/-- The cone is right-negative. -/
theorem rightNegative_of_mem_lowerCone (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {x : I × ℂˣ →₀ ℤ} (h : x ∈ lowerCone C q) : RightNegative q x := by
  induction h using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    exact rightNegative_neg_rootExponent hq C.d_pos hC.shortStrings y.1 y.2
  | zero => exact RightNegative.zero
  | add x y _ _ hx hy => exact hx.add hy

omit [Fintype I] [DecidableEq I] in
/-- A right-negative exponent vector other than zero. -/
def IsStrictlyRightNegative (q : ℂˣ) (m : I × ℂˣ →₀ ℤ) : Prop :=
  RightNegative q m ∧ m ≠ 0

/-- Adding the cone keeps strict right-negativity. -/
theorem IsStrictlyRightNegative.add_cone (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {m x : I × ℂˣ →₀ ℤ} (hm : IsStrictlyRightNegative q m) (hx : x ∈ lowerCone C q) :
    IsStrictlyRightNegative q (m + x) :=
  ⟨hm.1.add (rightNegative_of_mem_lowerCone hC hq hx),
    hm.1.add_ne_zero (rightNegative_of_mem_lowerCone hC hq hx) hm.2⟩

omit [Fintype I] [DecidableEq I] in
/-- A strictly right-negative monomial is not dominant. -/
theorem IsStrictlyRightNegative.exists_neg {m : I × ℂˣ →₀ ℤ}
    (hm : IsStrictlyRightNegative q m) : ∃ x, m x < 0 :=
  hm.1.exists_neg hm.2

variable (C q) in
/-- The exponents below `M` by one of the first steps in `X` and then any factors `A⁻¹`. -/
def belowSet (M : I × ℂˣ →₀ ℤ) (X : Set (I × ℂˣ →₀ ℤ)) : Set (I × ℂˣ →₀ ℤ) :=
  {m | ∃ x ∈ X, ∃ y ∈ lowerCone C q, m = M - x + y}

omit [Fintype I] [DecidableEq I] in
/-- An element that is a monomial plus a rest supported on a set has its coefficients there. -/
theorem coeff_sub_single_mem {P : QCharacterRing I} {M : I × ℂˣ →₀ ℤ}
    {S : Set (I × ℂˣ →₀ ℤ)} (h : P - single M 1 ∈ supported ℤ ℤ S) {m : I × ℂˣ →₀ ℤ}
    (hm : P.coeff m ≠ 0) : m = M ∨ m ∈ S := by
  classical
  by_contra hne
  push Not at hne
  have h0 := (mem_supported'.mp h) m hne.2
  rw [coeff_sub, Finsupp.sub_apply, coeff_single, Finsupp.single_eq_of_ne hne.1, sub_zero] at h0
  exact hm h0

omit [Fintype I] [DecidableEq I] in
/-- A product is supported on the sums of the supports. -/
theorem mul_mem_supported {P Q : QCharacterRing I} {S T U : Set (I × ℂˣ →₀ ℤ)}
    (hP : P ∈ supported ℤ ℤ S) (hQ : Q ∈ supported ℤ ℤ T)
    (h : ∀ x ∈ S, ∀ y ∈ T, x + y ∈ U) : P * Q ∈ supported ℤ ℤ U := by
  classical
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset P Q hx)
  exact h a (hP ha) b (hQ hb)

/-- Products of monomials with lower rests are monomials with lower rests. -/
theorem mul_sub_single_mem {P P' : QCharacterRing I} {M M' : I × ℂˣ →₀ ℤ}
    {X X' : Set (I × ℂˣ →₀ ℤ)} (hX : ∀ x ∈ X', -x ∈ lowerCone C q)
    (h : P - single M 1 ∈ supported ℤ ℤ (belowSet C q M X))
    (h' : P' - single M' 1 ∈ supported ℤ ℤ (belowSet C q M' X')) :
    P * P' - single (M + M') 1 ∈ supported ℤ ℤ (belowSet C q (M + M') (X ∪ X')) := by
  rw [show P * P' - single (M + M') 1 =
      single M 1 * (P' - single M' 1) + (P - single M 1) * single M' 1 +
        (P - single M 1) * (P' - single M' 1) by
    rw [show (single (M + M') 1 : QCharacterRing I) = single M 1 * single M' 1 by
      rw [single_mul_single, one_mul]]
    ring]
  have hone : ∀ {m : I × ℂˣ →₀ ℤ}, (single m 1 : QCharacterRing I) ∈ supported ℤ ℤ {m} :=
    fun hx => Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
  refine add_mem (add_mem ?_ ?_) ?_
  · refine mul_mem_supported hone h' ?_
    rintro m rfl _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, Or.inr hx, y, hy, by abel⟩
  · refine mul_mem_supported h hone ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩ m rfl
    exact ⟨x, Or.inl hx, y, hy, by abel⟩
  · refine mul_mem_supported h h' ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩ _ ⟨x', hx', y', hy', rfl⟩
    exact ⟨x, Or.inl hx, -x' + y' + y, add_mem (add_mem (hX x' hx') hy') hy, by abel⟩

/-- A product over a list of monomials with lower rests. -/
theorem list_prod_sub_single_mem {α : Type*} (l : List α) (P : α → QCharacterRing I)
    (M : α → I × ℂˣ →₀ ℤ) (X : α → Set (I × ℂˣ →₀ ℤ))
    (hX : ∀ a, ∀ x ∈ X a, -x ∈ lowerCone C q)
    (h : ∀ a ∈ l, P a - single (M a) 1 ∈ supported ℤ ℤ (belowSet C q (M a) (X a))) :
    (l.map P).prod - single (l.map M).sum 1 ∈
      supported ℤ ℤ (belowSet C q (l.map M).sum {x | ∃ a ∈ l, x ∈ X a}) := by
  induction l with
  | nil => simp [one_def]
  | cons a l ih =>
    have hsub : X a ∪ {x | ∃ b ∈ l, x ∈ X b} ⊆ {x | ∃ b ∈ a :: l, x ∈ X b} := by
      rintro x (hx | ⟨b, hb, hx⟩)
      · exact ⟨a, List.mem_cons_self, hx⟩
      · exact ⟨b, List.mem_cons_of_mem _ hb, hx⟩
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine supported_mono ?_ (mul_sub_single_mem
      (X' := {x | ∃ b ∈ l, x ∈ X b}) (fun x ⟨b, _, hb⟩ => hX b x hb)
      (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb)))
    rintro m ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hsub hx, y, hy, rfl⟩

end QuantumGroup.QuantumAffine
