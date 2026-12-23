/-
The family of associator elements of non-associative monomials, built from the coherence of the
Knizhnik–Zamolodchikov associator.
-/
import Canon.Lemmas.StrandChord.HorizontalKZ
import Canon.Lemmas.StrandChord.MonomialCoherence

/-!
# The family of associator elements of non-associative monomials

For two non-associative monomials `u`, `v` of degree `n` in one variable, the element
`MonomialCoherence.family n u v` of the completed algebra of horizontal chord diagrams on `n`
strands is the product of the cabled Knizhnik–Zamolodchikov associators along the steps
`a (b c) → (a b) c` from `u` to the left-normed monomial, times the inverse of the same product
for `v`.  In the completed algebra of all chord diagrams these products are the elements
`MonomialCoherence.comb`, so that the coherence of the associator gives the properties of the
family, and these properties fix it.

## Main definitions

* `StrandChord.CompletedHorizontalAlgebra.cabling R n k p q`: the cabling operation `Δ_{k,p,q}`
  from three strands to `n` strands.
* `StrandChord.CompletedHorizontalAlgebra.placeFirst R n m`,
  `StrandChord.CompletedHorizontalAlgebra.placeLast R m n`: the operations `a ↦ a ⊗ 1_m` and
  `a ↦ 1_m ⊗ a`.
* `StrandChord.MonomialCoherence.family n u v`: the element `Φ(u, v)`.

## Main results

* `StrandChord.MonomialCoherence.family_mul_mul`:
  `Φ(w₁ (w₂ w₃), (w₁ w₂) w₃) = Δ_{n₁,n₂,n₃}(Φ_KZ)`;
* `StrandChord.MonomialCoherence.family_mul_left`, `family_mul_right`:
  `Φ(w u, w v) = 1 ⊗ Φ(u, v)` and `Φ(u w, v w) = Φ(u, v) ⊗ 1`;
* `StrandChord.MonomialCoherence.family_trans`: `Φ(u, v) = Φ(u, w) * Φ(w, v)`;
* `StrandChord.MonomialCoherence.family_of_lt_three`: `Φ(u, v) = 1` in the degrees below `3`;
* `StrandChord.MonomialCoherence.eq_family`: a family with these properties is this one.
-/

namespace StrandChord

namespace CompletedHorizontalAlgebra

variable (R : Type*) [CommRing R]

/-- The cabling operation `Δ_{k,p,q}` from the completed algebra of horizontal chord diagrams on
three strands to that on `n` strands: the first strand is replaced by the first `k` of the `n`
strands, the second strand by the next `p` strands and the third strand by the `q` strands after
these, and a chord with an end on a strand goes to the sum of the chords with this end on the
strands that replace it.  Strands from the place `k + p + q` on, if any, get no chords. -/
noncomputable def cabling (n k p q : ℕ) :
    CompletedHorizontalAlgebra R (Fin 3) →ₐ[R] CompletedHorizontalAlgebra R (Fin n) :=
  pull R fun c : Fin n =>
    if c.val < k then some 0 else if c.val < k + p then some 1
    else if c.val < k + p + q then some 2 else none

/-- The operation `a ↦ a ⊗ 1_m` from the completed algebra of horizontal chord diagrams on `n`
strands to that on `n + m` strands: the diagrams are placed on the first `n` strands, and the
last `m` strands get no chords. -/
noncomputable def placeFirst (n m : ℕ) :
    CompletedHorizontalAlgebra R (Fin n) →ₐ[R] CompletedHorizontalAlgebra R (Fin (n + m)) :=
  pull R (Fin.addCases (fun j : Fin n => some j) fun _ : Fin m => none)

/-- The operation `a ↦ 1_m ⊗ a` from the completed algebra of horizontal chord diagrams on `n`
strands to that on `m + n` strands: the diagrams are placed on the last `n` strands, and the
first `m` strands get no chords. -/
noncomputable def placeLast (m n : ℕ) :
    CompletedHorizontalAlgebra R (Fin n) →ₐ[R] CompletedHorizontalAlgebra R (Fin (m + n)) :=
  pull R (Fin.addCases (fun _ : Fin m => none) fun j : Fin n => some j)

/-- The cabling operation `Δ_{1,1,1}` on three strands is the identity. -/
theorem cabling_one_one_one (x : CompletedHorizontalAlgebra R (Fin 3)) :
    cabling R 3 1 1 1 x = x := by
  have hf : (fun c : Fin 3 => if c.val < 1 then some (0 : Fin 3) else if c.val < 1 + 1 then
      some 1 else if c.val < 1 + 1 + 1 then some 2 else none) = some := by
    funext c
    fin_cases c <;> rfl
  unfold cabling
  rw [hf, pull_some]

end CompletedHorizontalAlgebra

open CompletedChordAlgebra CompletedHorizontalAlgebra

namespace MonomialCoherence

/-- The element `Φ(L_k w, L_{k+m})` on `n` strands, for a monomial `w` of degree `m`, where
`L_j = (⋯((x x) x)⋯) x` is the left-normed monomial of degree `j`; for `k = 0` read `w` for
`L_k w`.  It is defined by recursion on `w`: it is `1` for the variable, and for a product
`w = a b` it is the product of `Δ_{k,|a|,|b|}(Φ_KZ)`, for the step from `L_k (a b)` to
`(L_k a) b`, of `Φ(L_k a, L_{k+|a|})` and of `Φ(L_{k+|a|} b, L_{k+|a|+|b|})`. -/
noncomputable def toLeft (n : ℕ) : FreeMagma Unit → ℕ → CompletedHorizontalAlgebra ℂ (Fin n)
  | .of _, _ => 1
  | .mul a b, k =>
    cabling ℂ n k a.length b.length horizontalKZAssociator * toLeft n a k *
      toLeft n b (k + a.length)

/-- The element `Φ(u, v)` of two monomials `u`, `v` of degree `n`: the product of `Φ(u, L)` and
the inverse of `Φ(v, L)`, for the left-normed monomial `L` of degree `n`.  When `u` or `v` is
not of degree `n` the value is `1`. -/
noncomputable def family (n : ℕ) (u v : FreeMagma Unit) : CompletedHorizontalAlgebra ℂ (Fin n) :=
  if u.length = n ∧ v.length = n then toLeft n u 0 * Ring.inverse (toLeft n v 0) else 1

/-- For the variable the element `Φ(L_k x, L_{k+1})` is `1`. -/
theorem toLeft_of (n k : ℕ) (x : Unit) : toLeft n (FreeMagma.of x) k = 1 := rfl

/-- The recursion for the element `Φ(L_k (a b), L_{k+|a|+|b|})`. -/
theorem toLeft_mul (n k : ℕ) (a b : FreeMagma Unit) :
    toLeft n (a * b) k =
      cabling ℂ n k a.length b.length horizontalKZAssociator * toLeft n a k *
        toLeft n b (k + a.length) := rfl

/-- In the completed algebra of all chord diagrams, the cabled associator `Δ_{k,p,q}(Φ_KZ)` is
the Knizhnik–Zamolodchikov associator on the first `k` strands, the next `p` strands and the
`q` strands after these. -/
theorem toCompleted_cabling (n k p q : ℕ) :
    CompletedHorizontalAlgebra.toCompleted ℂ (Fin n) (cabling ℂ n k p q horizontalKZAssociator) =
      (assocAt kzAssociator_isAssociator n 0 k p q).val := by
  unfold cabling assocAt
  rw [CompletedHorizontalAlgebra.toCompleted_pull, toCompleted_horizontalKZAssociator, val_pullU,
    IsAssociator.val_unit]
  refine congrArg (fun f => CompletedChordAlgebra.pull ℂ f kzAssociator) (funext fun c => ?_)
  unfold cable
  rw [if_neg (Nat.not_lt_zero _), zero_add]

/-- In the completed algebra of all chord diagrams, `toLeft n w k` is the product of cabled
associators that re-brackets `L_k w` into the left-normed monomial. -/
theorem toCompleted_toLeft (n : ℕ) (w : FreeMagma Unit) (k : ℕ) :
    CompletedHorizontalAlgebra.toCompleted ℂ (Fin n) (toLeft n w k) =
      (comb kzAssociator_isAssociator n 0 w k).val := by
  induction w generalizing k with
  | ih1 x => rw [toLeft_of, comb_of, map_one, Units.val_one]
  | ih2 a b iha ihb =>
    rw [toLeft_mul, comb_mul, map_mul, map_mul, toCompleted_cabling, iha, ihb, Units.val_mul,
      Units.val_mul]

/-- The element `toLeft n w k` begins with `1`. -/
theorem component_zero_toLeft (n : ℕ) (w : FreeMagma Unit) (k : ℕ) :
    GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin n)) 0 (toLeft n w k) = 1 := by
  induction w generalizing k with
  | ih1 x => rw [toLeft_of, GradedCompletion.component_one, if_pos rfl]
  | ih2 a b iha ihb =>
    rw [toLeft_mul, GradedCompletion.component_zero_mul, GradedCompletion.component_zero_mul,
      iha, ihb, mul_one, mul_one]
    unfold cabling
    rw [CompletedHorizontalAlgebra.component_pull, component_zero_horizontalKZAssociator,
      map_one]

/-- In the completed algebra of all chord diagrams, the inverse of `toLeft n w k` is the inverse
of the product of cabled associators. -/
theorem toCompleted_inverse_toLeft (n : ℕ) (w : FreeMagma Unit) (k : ℕ) :
    CompletedHorizontalAlgebra.toCompleted ℂ (Fin n) (Ring.inverse (toLeft n w k)) =
      ((comb kzAssociator_isAssociator n 0 w k)⁻¹).val := by
  unfold CompletedHorizontalAlgebra.toCompleted
  rw [KZAssociator.map_inverse _ _ (component_zero_toLeft n w k)]
  show Ring.inverse (CompletedHorizontalAlgebra.toCompleted ℂ (Fin n) (toLeft n w k)) = _
  rw [toCompleted_toLeft, Ring.inverse_unit]

/-- The map of strands that places `n` strands first among `n + m` strands sends a strand over
itself. -/
theorem addCases_some_none_eq_some {n m : ℕ} (c : Fin (n + m)) (j : Fin n)
    (hc : Fin.addCases (fun j : Fin n => some j) (fun _ : Fin m => (none : Option (Fin n))) c =
      some j) : c.val = j.val + 0 := by
  revert hc
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c
  · rw [Fin.addCases_left]
    intro hc
    rw [Option.some.inj hc, Fin.val_castAdd, add_zero]
  · rw [Fin.addCases_right]
    exact fun hc => absurd hc (by simp)

/-- The map of strands that places `n` strands first among `n + m` strands is not defined on
the last `m` strands only. -/
theorem addCases_some_none_eq_none {n m : ℕ} (c : Fin (n + m))
    (hc : Fin.addCases (fun j : Fin n => some j) (fun _ : Fin m => (none : Option (Fin n))) c =
      none) : c.val < 0 ∨ 0 + n ≤ c.val := by
  revert hc
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c
  · rw [Fin.addCases_left]
    exact fun hc => absurd hc (by simp)
  · intro _
    right
    rw [Fin.val_natAdd]
    omega

/-- The element `toLeft n w k` placed on the first `n` of `n + m` strands is `toLeft (n + m) w k`,
when the monomial `L_k w` has degree at most `n`. -/
theorem pull_toLeft {n : ℕ} (m : ℕ) (w : FreeMagma Unit) (k : ℕ) (hfit : k + w.length ≤ n) :
    placeFirst ℂ n m (toLeft n w k) = toLeft (n + m) w k := by
  apply CompletedHorizontalAlgebra.toCompleted_injective
  unfold placeFirst
  rw [CompletedHorizontalAlgebra.toCompleted_pull, toCompleted_toLeft, toCompleted_toLeft,
    ← val_pullU, pullU_comb kzAssociator_isAssociator _ 0 addCases_some_none_eq_some
      addCases_some_none_eq_none 0 w k (by omega)]

/-- A cabled associator is invertible. -/
theorem isUnit_cabling (n k p q : ℕ) : IsUnit (cabling ℂ n k p q horizontalKZAssociator) := by
  refine GradedCompletion.isUnit_of_component_zero_eq_one _ ?_
  unfold cabling
  rw [CompletedHorizontalAlgebra.component_pull, component_zero_horizontalKZAssociator, map_one]

/-- A cabled associator whose first place gets no strand is `1`. -/
theorem cabling_zero (n p q : ℕ) : cabling ℂ n 0 p q horizontalKZAssociator = 1 := by
  refine pull_horizontalKZAssociator_eq_one _ 0 fun c hc => ?_
  rw [if_neg (Nat.not_lt_zero _)] at hc
  split_ifs at hc <;> exact absurd hc (by decide)

/-- The map of strands that places `n` strands last among `m + n` strands sends the strand
`j + m` over the strand `j`. -/
theorem addCases_none_some_eq_some {n m : ℕ} (c : Fin (m + n)) (j : Fin n)
    (hc : Fin.addCases (fun _ : Fin m => (none : Option (Fin n))) (fun j : Fin n => some j) c =
      some j) : c.val = j.val + m := by
  revert hc
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c
  · rw [Fin.addCases_left]
    exact fun hc => absurd hc (by simp)
  · rw [Fin.addCases_right]
    intro hc
    rw [Option.some.inj hc, Fin.val_natAdd, add_comm]

/-- The map of strands that places `n` strands last among `m + n` strands is not defined on
the first `m` strands only. -/
theorem addCases_none_some_eq_none {n m : ℕ} (c : Fin (m + n))
    (hc : Fin.addCases (fun _ : Fin m => (none : Option (Fin n))) (fun j : Fin n => some j) c =
      none) : c.val < m ∨ m + n ≤ c.val := by
  revert hc
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c
  · exact fun _ => Or.inl i.isLt
  · rw [Fin.addCases_right]
    exact fun hc => absurd hc (by simp)

/-- In the completed algebra of all chord diagrams, `Φ(u, v)` is the quotient of the products of
cabled associators that re-bracket `u` and `v` into the left-normed monomial. -/
theorem toCompleted_family {n : ℕ} {u v : FreeMagma Unit} (hu : u.length = n)
    (hv : v.length = n) :
    CompletedHorizontalAlgebra.toCompleted ℂ (Fin n) (family n u v) =
      (comb kzAssociator_isAssociator n 0 u 0 *
        (comb kzAssociator_isAssociator n 0 v 0)⁻¹).val := by
  unfold family
  rw [if_pos ⟨hu, hv⟩, map_mul, toCompleted_toLeft, toCompleted_inverse_toLeft, Units.val_mul]

/-- When one of the two monomials is not of degree `n` the value is `1`. -/
theorem family_of_not {n : ℕ} {u v : FreeMagma Unit} (h : ¬(u.length = n ∧ v.length = n)) :
    family n u v = 1 :=
  if_neg h

/-- For monomials of degree `n` the element is `Φ(u, L) * Φ(v, L)⁻¹`. -/
theorem family_eq {n : ℕ} {u v : FreeMagma Unit} (hu : u.length = n) (hv : v.length = n) :
    family n u v = toLeft n u 0 * Ring.inverse (toLeft n v 0) :=
  if_pos ⟨hu, hv⟩

/-- The associator element of a monomial and itself is `1`. -/
theorem family_self {n : ℕ} {u : FreeMagma Unit} (hu : u.length = n) :
    family n u u = 1 := by
  apply CompletedHorizontalAlgebra.toCompleted_injective
  rw [toCompleted_family hu hu, mul_inv_cancel, Units.val_one, map_one]

/-- `Φ(u, v) = Φ(u, w) * Φ(w, v)` for monomials of one degree. -/
theorem family_trans {n : ℕ} {u v w : FreeMagma Unit} (hu : u.length = n)
    (hv : v.length = n) (hw : w.length = n) :
    family n u v = family n u w * family n w v := by
  apply CompletedHorizontalAlgebra.toCompleted_injective
  rw [map_mul, toCompleted_family hu hv, toCompleted_family hu hw,
    toCompleted_family hw hv, ← Units.val_mul]
  congr 1
  group

/-- `Φ(w₁ (w₂ w₃), (w₁ w₂) w₃) = Δ_{n₁,n₂,n₃}(Φ_KZ)`. -/
theorem family_mul_mul {n : ℕ} (w₁ w₂ w₃ : FreeMagma Unit)
    (hn : w₁.length + w₂.length + w₃.length = n) :
    family n (w₁ * (w₂ * w₃)) (w₁ * w₂ * w₃) =
      cabling ℂ n w₁.length w₂.length w₃.length horizontalKZAssociator := by
  apply CompletedHorizontalAlgebra.toCompleted_injective
  have h1 : (w₁ * (w₂ * w₃)).length = n := by
    show w₁.length + (w₂.length + w₃.length) = n
    omega
  have h2 : (w₁ * w₂ * w₃).length = n := hn
  rw [toCompleted_family h1 h2, comb_mul_mul, toCompleted_cabling,
    mul_inv_cancel_right]

/-- A monomial of degree one is the variable. -/
theorem eq_of_length_eq_one {u : FreeMagma Unit} (hu : u.length = 1) :
    u = FreeMagma.of () := by
  induction u with
  | ih1 x => rfl
  | ih2 a b _ _ =>
    have ha := FreeMagma.length_pos a
    have hb := FreeMagma.length_pos b
    have hl : a.length + b.length = 1 := hu
    omega

/-- Two monomials of the same degree, below `3`, are equal. -/
theorem eq_of_length_lt_three {u v : FreeMagma Unit} (h : u.length = v.length)
    (h3 : u.length < 3) : u = v := by
  induction u with
  | ih1 x => exact (eq_of_length_eq_one h.symm).symm
  | ih2 a b _ _ =>
    have ha := FreeMagma.length_pos a
    have hb := FreeMagma.length_pos b
    have hl : a.length + b.length < 3 := h3
    induction v with
    | ih1 y =>
      have hl' : a.length + b.length = 1 := h
      omega
    | ih2 a' b' _ _ =>
      have ha' := FreeMagma.length_pos a'
      have hb' := FreeMagma.length_pos b'
      have hl' : a.length + b.length = a'.length + b'.length := h
      rw [eq_of_length_eq_one (show a.length = 1 by omega),
        eq_of_length_eq_one (show b.length = 1 by omega),
        eq_of_length_eq_one (show a'.length = 1 by omega),
        eq_of_length_eq_one (show b'.length = 1 by omega)]

/-- In the degrees below `3` the associator elements are `1`. -/
theorem family_of_lt_three {n : ℕ} (hn : n < 3) {u v : FreeMagma Unit}
    (hu : u.length = n) (hv : v.length = n) : family n u v = 1 := by
  rw [eq_of_length_lt_three (hu.trans hv.symm) (hu ▸ hn)]
  exact family_self hv

/-- `Φ(w u, w v) = 1 ⊗ Φ(u, v)`: the element `Φ(u, v)` on the last strands. -/
theorem family_mul_left {n : ℕ} (w u v : FreeMagma Unit) (hu : u.length = n)
    (hv : v.length = n) :
    family (w.length + n) (w * u) (w * v) =
      placeLast ℂ w.length n (family n u v) := by
  apply CompletedHorizontalAlgebra.toCompleted_injective
  unfold placeLast
  have h1 : (w * u).length = w.length + n := by
    show w.length + u.length = _
    rw [hu]
  have h2 : (w * v).length = w.length + n := by
    show w.length + v.length = _
    rw [hv]
  rw [toCompleted_family h1 h2, CompletedHorizontalAlgebra.toCompleted_pull,
    toCompleted_family hu hv, comb_mul_left _ 0 w u v (hu.trans hv.symm),
    ← val_pullU, map_mul, map_inv,
    pullU_comb kzAssociator_isAssociator _ w.length addCases_none_some_eq_some
      addCases_none_some_eq_none 0 u 0 (by omega),
    pullU_comb kzAssociator_isAssociator _ w.length addCases_none_some_eq_some
      addCases_none_some_eq_none 0 v 0 (by omega)]

/-- `Φ(u w, v w) = Φ(u, v) ⊗ 1`: the element `Φ(u, v)` on the first strands. -/
theorem family_mul_right {n : ℕ} (u v w : FreeMagma Unit) (hu : u.length = n)
    (hv : v.length = n) :
    family (n + w.length) (u * w) (v * w) =
      placeFirst ℂ n w.length (family n u v) := by
  apply CompletedHorizontalAlgebra.toCompleted_injective
  unfold placeFirst
  have h1 : (u * w).length = n + w.length := by
    show u.length + w.length = _
    rw [hu]
  have h2 : (v * w).length = n + w.length := by
    show v.length + w.length = _
    rw [hv]
  rw [toCompleted_family h1 h2, CompletedHorizontalAlgebra.toCompleted_pull,
    toCompleted_family hu hv, comb_mul_right _ 0 u v w (hu.trans hv.symm),
    ← val_pullU, map_mul, map_inv,
    pullU_comb kzAssociator_isAssociator _ 0 addCases_some_none_eq_some
      addCases_some_none_eq_none 0 u 0 (by omega),
    pullU_comb kzAssociator_isAssociator _ 0 addCases_some_none_eq_some
      addCases_some_none_eq_none 0 v 0 (by omega)]

section Unique

variable (Ψ : (n : ℕ) → FreeMagma Unit → FreeMagma Unit → CompletedHorizontalAlgebra ℂ (Fin n))
  (h0 : ∀ n < 3, ∀ u v : FreeMagma Unit, u.length = n → v.length = n → Ψ n u v = 1)
  (h1 : ∀ (n : ℕ) (w₁ w₂ w₃ : FreeMagma Unit), w₁.length + w₂.length + w₃.length = n →
    Ψ n (w₁ * (w₂ * w₃)) (w₁ * w₂ * w₃) =
      cabling ℂ n w₁.length w₂.length w₃.length horizontalKZAssociator)
  (h2 : ∀ (n : ℕ) (u v w : FreeMagma Unit), u.length = n → v.length = n →
    Ψ (n + w.length) (u * w) (v * w) =
      placeFirst ℂ n w.length (Ψ n u v))
  (h3 : ∀ (n : ℕ) (u v w : FreeMagma Unit), u.length = n → v.length = n → w.length = n →
    Ψ n u v = Ψ n u w * Ψ n w v)

include h0 h1 h3 in
/-- In a family with the properties of the associator elements, the element of a monomial and
itself is `1`. -/
theorem self_of_properties {n : ℕ} {u : FreeMagma Unit} (hu : u.length = n) : Ψ n u u = 1 := by
  by_cases hn : n < 3
  · exact h0 n hn u u hu hu
  induction u with
  | ih1 x =>
    have hl : (1 : ℕ) = n := hu
    omega
  | ih2 a b _ _ =>
    have hl : a.length + b.length = n := hu
    induction b with
    | ih2 b₁ b₂ _ _ =>
      have hl' : a.length + (b₁.length + b₂.length) = n := hl
      have e1 := h1 n a b₁ b₂ (by omega)
      have e3 := h3 n (a * (b₁ * b₂)) (a * b₁ * b₂) (a * (b₁ * b₂)) hu (by
        show a.length + b₁.length + b₂.length = n
        omega) hu
      rw [e1] at e3
      exact (isUnit_cabling n _ _ _).mul_eq_right.mp e3.symm
    | ih1 y =>
      have hl' : a.length + 1 = n := hl
      induction a with
      | ih1 z =>
        have hl'' : 1 + 1 = n := hl'
        omega
      | ih2 a₁ a₂ _ _ =>
        have hl'' : a₁.length + a₂.length + 1 = n := hl'
        have e1 := h1 n a₁ a₂ (FreeMagma.of y) hl''
        have e3 := h3 n (a₁ * (a₂ * FreeMagma.of y)) (a₁ * a₂ * FreeMagma.of y)
          (a₁ * a₂ * FreeMagma.of y) (by
            show a₁.length + (a₂.length + 1) = n
            omega) hu hu
        rw [e1] at e3
        exact (isUnit_cabling n _ _ _).mul_eq_left.mp e3.symm

include h0 h1 h2 h3 in
/-- In a family with the properties of the associator elements, the element of `L_{j+1} w` and
the left-normed monomial is `toLeft n w (j + 1)`. -/
theorem leftComb_mul_of_properties (w : FreeMagma Unit) (j n : ℕ)
    (hn : j + 1 + w.length = n) :
    Ψ n (leftComb j * w) (leftComb (j + w.length)) = toLeft n w (j + 1) := by
  induction w generalizing j n with
  | ih1 x =>
    rw [toLeft_of]
    refine self_of_properties Ψ h0 h1 h3 ?_
    rw [← hn]
    exact length_leftComb (j + 1)
  | ih2 a b iha ihb =>
    have hl : j + 1 + (a.length + b.length) = n := hn
    obtain rfl : n = j + 1 + a.length + b.length := by omega
    have hLa : (leftComb j * a).length = j + 1 + a.length := by
      show (leftComb j).length + a.length = _
      rw [length_leftComb]
    have hL : (leftComb (j + a.length)).length = j + 1 + a.length := by
      rw [length_leftComb]
      omega
    have e1 := h1 (j + 1 + a.length + b.length) (leftComb j) a b (by rw [length_leftComb])
    rw [length_leftComb] at e1
    have e2 := h2 (j + 1 + a.length) (leftComb j * a) (leftComb (j + a.length)) b hLa hL
    rw [iha j (j + 1 + a.length) rfl, pull_toLeft _ _ _ (by omega)] at e2
    have e3 := ihb (j + a.length) (j + 1 + a.length + b.length) (by omega)
    have hlen1 : (leftComb j * (a * b)).length = j + 1 + a.length + b.length := by
      show (leftComb j).length + (a.length + b.length) = _
      rw [length_leftComb]
      omega
    have hlen2 : (leftComb j * a * b).length = j + 1 + a.length + b.length := by
      show (leftComb j).length + a.length + b.length = _
      rw [length_leftComb]
    have hlen3 : (leftComb (j + a.length) * b).length = j + 1 + a.length + b.length := by
      show (leftComb (j + a.length)).length + b.length = _
      rw [length_leftComb]
      omega
    have hlen4 : (leftComb (j + (a * b).length)).length = j + 1 + a.length + b.length := by
      rw [length_leftComb]
      show j + (a.length + b.length) + 1 = _
      omega
    rw [h3 _ _ _ (leftComb j * a * b) hlen1 hlen4 hlen2,
      h3 _ (leftComb j * a * b) _ (leftComb (j + a.length) * b) hlen2 hlen4 hlen3, e1, e2,
      show leftComb (j + (a * b).length) = leftComb (j + a.length + b.length) from
        congrArg leftComb (add_assoc j a.length b.length).symm, e3, toLeft_mul, ← mul_assoc,
      show j + a.length + 1 = j + 1 + a.length from by omega]

include h0 h1 h2 h3 in
/-- In a family with the properties of the associator elements, the element of a monomial `w`
and the left-normed monomial is `toLeft n w 0`. -/
theorem leftComb_of_properties (w : FreeMagma Unit) (n : ℕ) (hn : w.length = n) :
    Ψ n w (leftComb (w.length - 1)) = toLeft n w 0 := by
  induction w generalizing n with
  | ih1 x =>
    rw [toLeft_of]
    exact self_of_properties Ψ h0 h1 h3 hn
  | ih2 a b iha ihb =>
    obtain ⟨p, hp⟩ : ∃ p, a.length = p + 1 :=
      Nat.exists_eq_succ_of_ne_zero (FreeMagma.length_pos a).ne'
    have hl : a.length + b.length = n := hn
    obtain rfl : n = a.length + b.length := hl.symm
    have hL : (leftComb (a.length - 1)).length = a.length := by
      rw [length_leftComb, hp]
      rfl
    have e2 := h2 a.length a (leftComb (a.length - 1)) b rfl hL
    rw [iha a.length rfl, pull_toLeft _ _ _ (by omega)] at e2
    have e3 := leftComb_mul_of_properties Ψ h0 h1 h2 h3 b p (a.length + b.length) (by omega)
    have hlen3 : (leftComb (a.length - 1) * b).length = a.length + b.length := by
      show (leftComb (a.length - 1)).length + b.length = _
      rw [hL]
    have hlen4 : (leftComb ((a * b).length - 1)).length = a.length + b.length := by
      rw [length_leftComb]
      show a.length + b.length - 1 + 1 = _
      omega
    rw [h3 (a.length + b.length) (a * b) _ (leftComb (a.length - 1) * b) rfl hlen4 hlen3, e2,
      show leftComb ((a * b).length - 1) = leftComb (p + b.length) from
        congrArg leftComb (by show a.length + b.length - 1 = _; omega),
      show leftComb (a.length - 1) = leftComb p from congrArg leftComb (by omega), e3,
      toLeft_mul, cabling_zero, one_mul, zero_add, hp]

end Unique

/-- The associator elements are the only family of elements `Ψ(u, v)` of the completed algebras
of horizontal chord diagrams, for the pairs of monomials of one degree, that is `1` in the
degrees below `3` and has the three properties `Ψ(w₁ (w₂ w₃), (w₁ w₂) w₃) = Δ(Φ_KZ)`,
`Ψ(u w, v w) = Ψ(u, v) ⊗ 1` and `Ψ(u, v) = Ψ(u, w) * Ψ(w, v)`. -/
theorem eq_family
    (Ψ : (n : ℕ) → FreeMagma Unit → FreeMagma Unit → CompletedHorizontalAlgebra ℂ (Fin n))
    (h0 : ∀ n < 3, ∀ u v : FreeMagma Unit, u.length = n → v.length = n → Ψ n u v = 1)
    (h1 : ∀ (n : ℕ) (w₁ w₂ w₃ : FreeMagma Unit), w₁.length + w₂.length + w₃.length = n →
      Ψ n (w₁ * (w₂ * w₃)) (w₁ * w₂ * w₃) =
        cabling ℂ n w₁.length w₂.length w₃.length horizontalKZAssociator)
    (h2 : ∀ (n : ℕ) (u v w : FreeMagma Unit), u.length = n → v.length = n →
      Ψ (n + w.length) (u * w) (v * w) =
        placeFirst ℂ n w.length (Ψ n u v))
    (h3 : ∀ (n : ℕ) (u v w : FreeMagma Unit), u.length = n → v.length = n → w.length = n →
      Ψ n u v = Ψ n u w * Ψ n w v)
    {n : ℕ} {u v : FreeMagma Unit} (hu : u.length = n) (hv : v.length = n) :
    Ψ n u v = family n u v := by
  have hL : (leftComb (n - 1)).length = n := by
    rw [length_leftComb]
    have := FreeMagma.length_pos u
    omega
  have eu := leftComb_of_properties Ψ h0 h1 h2 h3 u n hu
  have ev := leftComb_of_properties Ψ h0 h1 h2 h3 v n hv
  rw [hu] at eu
  rw [hv] at ev
  have e1 : Ψ n v (leftComb (n - 1)) * Ψ n (leftComb (n - 1)) v = 1 := by
    rw [← h3 n v v _ hv hv hL]
    exact self_of_properties Ψ h0 h1 h3 hv
  have e2 : Ψ n (leftComb (n - 1)) v * Ψ n v (leftComb (n - 1)) = 1 := by
    rw [← h3 n _ _ v hL hL hv]
    exact self_of_properties Ψ h0 h1 h3 hL
  have e3 : Ring.inverse (toLeft n v 0) = Ψ n (leftComb (n - 1)) v := by
    rw [← ev]
    exact Ring.inverse_unit ⟨_, _, e1, e2⟩
  unfold family
  rw [if_pos ⟨hu, hv⟩, e3, ← eu]
  exact h3 n u v _ hu hv hL

end MonomialCoherence

end StrandChord
