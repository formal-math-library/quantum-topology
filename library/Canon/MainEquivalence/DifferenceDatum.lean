import Mathlib.LinearAlgebra.RootSystem.Reduced

/-!
# Root data of type `A`

Let `r` and `h` be families of vectors in two lattices in perfect pairing, with the same index set,
such that `r a` takes the value `δ a b - δ a c` at `h b - h c`. The differences `r a - r b` and
`h a - h b` are the roots and coroots of a root datum, whose reflections exchange two indices.

## Main definitions

* `MainEquivalence.DistinctPair`: the ordered pairs of different elements.
* `MainEquivalence.ofDifferences`: the root datum.
-/

noncomputable section

open Function RootPairing

namespace MainEquivalence

variable {I X Y : Type*}

variable (I) in
/-- The ordered pairs of different elements. -/
abbrev DistinctPair := {a : I × I // a.1 ≠ a.2}

variable [DecidableEq I] [AddCommGroup X] [AddCommGroup Y]

/-- The permutation of the pairs that exchanges two elements. -/
def DistinctPair.swap (a : DistinctPair I) : Equiv.Perm (DistinctPair I) :=
  ((Equiv.swap a.1.1 a.1.2).prodCongr (Equiv.swap a.1.1 a.1.2)).subtypeEquiv fun c => by simp

/-- A family of vectors under a transposition of the indices. -/
theorem apply_swap_eq (v : I → X) (a b x : I) :
    v (Equiv.swap a b x) =
      v x - ((if a = x then 1 else 0) - if b = x then 1 else 0 : ℤ) • (v a - v b) := by
  rcases eq_or_ne a x with rfl | h1
  · rcases eq_or_ne b a with rfl | h2 <;> simp [*]
  · rcases eq_or_ne b x with rfl | h2
    · simp [h1]
    · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1.symm h2.symm]

variable {B : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ} {r : I → X} {h : I → Y}

/-- The values of the differences at each other. -/
theorem apply_difference
    (hB : ∀ a b c, B (r a) (h b - h c) = (if a = b then 1 else 0) - if a = c then 1 else 0)
    (a c : DistinctPair I) : B (r a.1.1 - r a.1.2) (h c.1.1 - h c.1.2) =
      (if a.1.1 = c.1.1 then 1 else 0) - (if a.1.1 = c.1.2 then 1 else 0) -
        ((if a.1.2 = c.1.1 then 1 else 0) - if a.1.2 = c.1.2 then 1 else 0) := by
  rw [LinearMap.map_sub₂, hB, hB]

variable (B r h) in
/-- The root datum whose roots and coroots are the differences of two families of vectors. -/
def ofDifferences [B.IsPerfPair]
    (hB : ∀ a b c, B (r a) (h b - h c) = (if a = b then 1 else 0) - if a = c then 1 else 0) :
    RootDatum (DistinctPair I) X Y :=
  have h1 (a c : DistinctPair I) (e : B (r a.1.1 - r a.1.2) (h c.1.1 - h c.1.2) = 2) : a = c := by
    have h1 := a.2
    have h2 := c.2
    rw [apply_difference hB] at e
    refine Subtype.ext (Prod.ext ?_ ?_) <;> grind
  have h2 (a : DistinctPair I) : B (r a.1.1 - r a.1.2) (h a.1.1 - h a.1.2) = 2 := by
    rw [apply_difference hB]
    simp [a.2, a.2.symm]
  { toLinearMap := B
    root := ⟨fun a => r a.1.1 - r a.1.2, fun a c (e : r a.1.1 - r a.1.2 = r c.1.1 - r c.1.2) =>
      h1 a c (by rw [e, h2])⟩
    coroot := ⟨fun a => h a.1.1 - h a.1.2, fun a c (e : h a.1.1 - h a.1.2 = h c.1.1 - h c.1.2) =>
      h1 a c (by rw [← e, h2])⟩
    root_coroot_two := h2
    reflectionPerm := DistinctPair.swap
    reflectionPerm_root a c := by
      change r c.1.1 - r c.1.2 - B (r c.1.1 - r c.1.2) (h a.1.1 - h a.1.2) • (r a.1.1 - r a.1.2) =
        r (Equiv.swap a.1.1 a.1.2 c.1.1) - r (Equiv.swap a.1.1 a.1.2 c.1.2)
      rw [apply_swap_eq r, apply_swap_eq r, apply_difference hB]
      simp only [eq_comm (a := c.1.1), eq_comm (a := c.1.2)]
      module
    reflectionPerm_coroot a c := by
      change h c.1.1 - h c.1.2 - B (r a.1.1 - r a.1.2) (h c.1.1 - h c.1.2) • (h a.1.1 - h a.1.2) =
        h (Equiv.swap a.1.1 a.1.2 c.1.1) - h (Equiv.swap a.1.1 a.1.2 c.1.2)
      rw [apply_swap_eq h, apply_swap_eq h, apply_difference hB]
      module }

/-- Dependent differences agree up to a sign. -/
theorem isReduced_ofDifferences [B.IsPerfPair]
    (hB : ∀ a b c, B (r a) (h b - h c) = (if a = b then 1 else 0) - if a = c then 1 else 0) :
    (ofDifferences B r h hB).IsReduced where
  eq_or_eq_neg a c hac := by
    change r a.1.1 - r a.1.2 = r c.1.1 - r c.1.2 ∨ r a.1.1 - r a.1.2 = -(r c.1.1 - r c.1.2)
    change ¬ LinearIndependent ℤ ![r a.1.1 - r a.1.2, r c.1.1 - r c.1.2] at hac
    simp only [LinearIndependent.pair_iff, not_forall] at hac
    obtain ⟨s, t, e, hst⟩ := hac
    have e1 := congrArg (B · (h a.1.1 - h a.1.2)) e
    have e2 := congrArg (B · (h c.1.1 - h c.1.2)) e
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_zero,
      LinearMap.zero_apply, apply_difference hB, smul_eq_mul] at e1 e2
    have h1 := a.2
    have h2 := c.2
    by_cases h3 : a.1.1 = c.1.1 ∧ a.1.2 = c.1.2
    · exact Or.inl (by rw [h3.1, h3.2])
    by_cases h4 : a.1.1 = c.1.2 ∧ a.1.2 = c.1.1
    · exact Or.inr (by rw [h4.1, h4.2, neg_sub])
    exfalso
    grind

end MainEquivalence

end
