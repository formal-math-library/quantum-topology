/-
The differential of the relator of a surface group at a representation of the free group whose
image is not commutative is surjective.
-/
import Canon.Lemmas.SU2Rep.Goldman
import Canon.Lemmas.SU2Rep.QuaternionConj
import Canon.Lemmas.SU2Rep.SymplecticVolume
import Canon.Lemmas.SU2Rep.TraceFrame

/-!
# The relator of a surface group is a submersion at irreducible representations

Let `ρ` be a representation in `SU(2)` of the free group on letters `a i`, `b i`, and let
`R = ⁅a 0, b 0⁆ * ⋯ * ⁅a (g - 1), b (g - 1)⁆` be the relator of the surface group of genus `g`.
A crossed homomorphism `v` of the free group is given by its values `ξ` on the letters, and the
map `ξ ↦ v R`, with values in `su(2)`, is the differential at `ρ` of the map that sends a
representation to the image of `R`.

For a matrix `X`, the number `Re tr (X * v R)` is the value on the Fox chain of `R` of the
coboundary of `z ↦ Re tr (X * v z)`; written out, it is a sum over the letters of the traces of
the values `ξ` against differences of conjugates of `X`.  If it vanishes for every `ξ`, all these
differences vanish, and an induction along the commutators shows that `X` commutes with the image
of every letter.  Hence, when two letters have images that do not commute, only `X = 0` is
orthogonal to the image of the differential: the differential is surjective.

## Main results

* `SU2Rep.re_trace_mul_freeCocycle_commutatorProd`: the formula for `Re tr (X * v R)`.
* `SU2Rep.mem_invariants_of_re_trace_freeCocycle_eq_zero`: a matrix of `su(2)` orthogonal to all
  values `v R` is invariant.
* `SU2Rep.relatorDiff`, `SU2Rep.relatorDiff_surjective`: the differential in coordinates is
  surjective when two letters have images that do not commute.
-/

open Matrix

namespace SU2Rep

section Commuting

variable {Γ : Type*} [Group Γ] (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)

/-- The elements of the group whose images under `ρ` commute with a matrix `X`. -/
def commutingSubgroup (X : Matrix (Fin 2) (Fin 2) ℂ) : Subgroup Γ where
  carrier := {w | (ρ w).1 * X = X * (ρ w).1}
  mul_mem' := by
    intro v w hv hw
    change (ρ v).1 * X = X * (ρ v).1 at hv
    change (ρ w).1 * X = X * (ρ w).1 at hw
    change (ρ (v * w)).1 * X = X * (ρ (v * w)).1
    rw [map_mul, Submonoid.coe_mul, mul_assoc, hw, ← mul_assoc, hv, mul_assoc]
  one_mem' := by
    change (ρ 1).1 * X = X * (ρ 1).1
    simp
  inv_mem' := by
    intro w hw
    change (ρ w).1 * X = X * (ρ w).1 at hw
    change (ρ w⁻¹).1 * X = X * (ρ w⁻¹).1
    rw [map_inv]
    have h1 : ((ρ w)⁻¹).1 * (ρ w).1 = 1 := coe_inv_mul_self _
    have h2 : (ρ w).1 * ((ρ w)⁻¹).1 = 1 := by
      rw [← Submonoid.coe_mul, mul_inv_cancel]
      rfl
    calc ((ρ w)⁻¹).1 * X = ((ρ w)⁻¹).1 * X * ((ρ w).1 * ((ρ w)⁻¹).1) := by rw [h2, mul_one]
      _ = ((ρ w)⁻¹).1 * (X * (ρ w).1) * ((ρ w)⁻¹).1 := by simp only [mul_assoc]
      _ = ((ρ w)⁻¹).1 * ((ρ w).1 * X) * ((ρ w)⁻¹).1 := by rw [hw]
      _ = (((ρ w)⁻¹).1 * (ρ w).1) * X * ((ρ w)⁻¹).1 := by simp only [mul_assoc]
      _ = X * ((ρ w)⁻¹).1 := by rw [h1, one_mul]

/-- An element `w` lies in the commuting subgroup of `X` exactly when `ρ w` commutes with `X`. -/
theorem mem_commutingSubgroup_iff {X : Matrix (Fin 2) (Fin 2) ℂ} {w : Γ} :
    w ∈ commutingSubgroup ρ X ↔ (ρ w).1 * X = X * (ρ w).1 := Iff.rfl

/-- If the conjugates of `X` by the inverses of `ρ x` and `ρ y` agree, then `ρ (y * x⁻¹)`
commutes with `X`. -/
theorem mul_inv_mem_commutingSubgroup {X : Matrix (Fin 2) (Fin 2) ℂ} {x y : Γ}
    (h : (ρ x)⁻¹.1 * X * (ρ x).1 = (ρ y)⁻¹.1 * X * (ρ y).1) :
    y * x⁻¹ ∈ commutingSubgroup ρ X := by
  rw [mem_commutingSubgroup_iff, map_mul, map_inv, Submonoid.coe_mul]
  have hx : (ρ x).1 * ((ρ x)⁻¹).1 = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel]
    rfl
  have hy : (ρ y).1 * ((ρ y)⁻¹).1 = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel]
    rfl
  calc (ρ y).1 * ((ρ x)⁻¹).1 * X
      = (ρ y).1 * (((ρ x)⁻¹).1 * X * (ρ x).1) * ((ρ x)⁻¹).1 := by
        simp only [mul_assoc, hx, mul_one]
    _ = (ρ y).1 * (((ρ y)⁻¹).1 * X * (ρ y).1) * ((ρ x)⁻¹).1 := by rw [h]
    _ = ((ρ y).1 * ((ρ y)⁻¹).1) * X * ((ρ y).1 * ((ρ x)⁻¹).1) := by simp only [mul_assoc]
    _ = X * ((ρ y).1 * ((ρ x)⁻¹).1) := by rw [hy, one_mul]

end Commuting

variable {g : ℕ} (ρ : FreeGroup (Fin g ⊕ Fin g) →* specialUnitaryGroup (Fin 2) ℂ)

/-- The pairing of a matrix `X` with the value on the relator of the crossed homomorphism with
values `ξ` on the letters: it is the value, on the Fox chain of the relator, of the function
`(x, y) ↦ Re tr ((ρ(x)⁻¹ X ρ(x) - X) * v y)`. -/
theorem re_trace_mul_freeCocycle_commutatorProd (X : Matrix (Fin 2) (Fin 2) ℂ)
    (ξ : Fin g ⊕ Fin g → Matrix (Fin 2) (Fin 2) ℂ) :
    ((X * freeCocycle ρ ξ (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
        (fun j : Fin g => FreeGroup.of (Sum.inr j)) g)).trace).re =
      foxSum (fun j : Fin g => (FreeGroup.of (Sum.inl j) : FreeGroup (Fin g ⊕ Fin g)))
        (fun j : Fin g => FreeGroup.of (Sum.inr j))
        (fun x y => ((((ρ x)⁻¹.1 * X * (ρ x).1 - X) * freeCocycle ρ ξ y).trace).re) := by
  have h := foxSum_coboundary
    (fun j : Fin g => (FreeGroup.of (Sum.inl j) : FreeGroup (Fin g ⊕ Fin g)))
    (fun j : Fin g => FreeGroup.of (Sum.inr j))
    (fun z => ((X * freeCocycle ρ ξ z).trace).re)
  simp only [freeCocycle_one, mul_zero, trace_zero, Complex.zero_re, sub_zero] at h
  rw [commutatorProd, prod_take_ofFn_self, ← h]
  refine foxSum_congr _ _ fun x y => ?_
  rw [freeCocycle_mul, mul_add, trace_add, Complex.add_re, sub_mul, trace_sub, Complex.sub_re]
  have e : (X * ((ρ x).1 * freeCocycle ρ ξ y * (ρ x)⁻¹.1)).trace =
      ((ρ x)⁻¹.1 * X * (ρ x).1 * freeCocycle ρ ξ y).trace := by
    calc (X * ((ρ x).1 * freeCocycle ρ ξ y * (ρ x)⁻¹.1)).trace
        = ((X * (ρ x).1 * freeCocycle ρ ξ y) * (ρ x)⁻¹.1).trace := by simp only [mul_assoc]
      _ = ((ρ x)⁻¹.1 * (X * (ρ x).1 * freeCocycle ρ ξ y)).trace := Matrix.trace_mul_comm _ _
      _ = ((ρ x)⁻¹.1 * X * (ρ x).1 * freeCocycle ρ ξ y).trace := by simp only [mul_assoc]
  rw [e]
  ring

/-- The pairing of `X` with the value on the relator, as a sum over the letters: the value `ξ` on
each letter is paired with a difference of two conjugates of `X`. -/
theorem re_trace_mul_freeCocycle_commutatorProd_eq_sum (X : Matrix (Fin 2) (Fin 2) ℂ)
    (ξ : Fin g ⊕ Fin g → Matrix (Fin 2) (Fin 2) ℂ) :
    ((X * freeCocycle ρ ξ (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
        (fun j : Fin g => FreeGroup.of (Sum.inr j)) g)).trace).re =
      ∑ i : Fin g,
        (((((ρ (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
              (fun j : Fin g => FreeGroup.of (Sum.inr j)) i))⁻¹.1 * X *
            (ρ (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
              (fun j : Fin g => FreeGroup.of (Sum.inr j)) i)).1 -
          (ρ (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
              (fun j : Fin g => FreeGroup.of (Sum.inr j)) i * FreeGroup.of (Sum.inl i) *
                FreeGroup.of (Sum.inr i) * (FreeGroup.of (Sum.inl i))⁻¹))⁻¹.1 * X *
            (ρ (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
              (fun j : Fin g => FreeGroup.of (Sum.inr j)) i * FreeGroup.of (Sum.inl i) *
                FreeGroup.of (Sum.inr i) * (FreeGroup.of (Sum.inl i))⁻¹)).1) *
            ξ (Sum.inl i)).trace).re +
         ((((ρ (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
              (fun j : Fin g => FreeGroup.of (Sum.inr j)) i * FreeGroup.of (Sum.inl i)))⁻¹.1 *
              X *
            (ρ (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
              (fun j : Fin g => FreeGroup.of (Sum.inr j)) i * FreeGroup.of (Sum.inl i))).1 -
          (ρ (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
              (fun j : Fin g => FreeGroup.of (Sum.inr j)) i * (FreeGroup.of (Sum.inl i) *
                FreeGroup.of (Sum.inr i) * (FreeGroup.of (Sum.inl i))⁻¹ *
                (FreeGroup.of (Sum.inr i))⁻¹)))⁻¹.1 * X *
            (ρ (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
              (fun j : Fin g => FreeGroup.of (Sum.inr j)) i * (FreeGroup.of (Sum.inl i) *
                FreeGroup.of (Sum.inr i) * (FreeGroup.of (Sum.inl i))⁻¹ *
                (FreeGroup.of (Sum.inr i))⁻¹))).1) *
            ξ (Sum.inr i)).trace).re) := by
  rw [re_trace_mul_freeCocycle_commutatorProd]
  unfold foxSum
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [freeCocycle_of, sub_mul, trace_sub, Complex.sub_re, commutatorProd]
  ring

/-- A matrix `X` of `su(2)` that is orthogonal, for the trace form, to the values on the relator
of all crossed homomorphisms of the free group commutes with the image of `ρ`. -/
theorem mem_invariants_of_re_trace_freeCocycle_eq_zero {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ su2)
    (h : ∀ ξ : Fin g ⊕ Fin g → Matrix (Fin 2) (Fin 2) ℂ, (∀ k, ξ k ∈ su2) →
      ((X * freeCocycle ρ ξ (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
        (fun j : Fin g => FreeGroup.of (Sum.inr j)) g)).trace).re = 0) :
    X ∈ invariants ρ := by
  classical
  set a : Fin g → FreeGroup (Fin g ⊕ Fin g) := fun j => FreeGroup.of (Sum.inl j) with ha
  set b : Fin g → FreeGroup (Fin g ⊕ Fin g) := fun j => FreeGroup.of (Sum.inr j) with hb
  have hP : ∀ x : FreeGroup (Fin g ⊕ Fin g), (ρ x)⁻¹.1 * X * (ρ x).1 ∈ su2 := by
    intro x
    have := conj_mem_su2 (ρ x)⁻¹ hX
    simpa using this
  -- the two differences attached to each handle vanish
  have hA : ∀ i : Fin g, (ρ (commutatorProd a b i))⁻¹.1 * X * (ρ (commutatorProd a b i)).1 =
      (ρ (commutatorProd a b i * a i * b i * (a i)⁻¹))⁻¹.1 * X *
        (ρ (commutatorProd a b i * a i * b i * (a i)⁻¹)).1 := by
    intro i
    by_contra hne
    have hW := su2.sub_mem (hP (commutatorProd a b i))
      (hP (commutatorProd a b i * a i * b i * (a i)⁻¹))
    have h1 := h (Pi.single (Sum.inl i) ((ρ (commutatorProd a b i))⁻¹.1 * X *
        (ρ (commutatorProd a b i)).1 -
      (ρ (commutatorProd a b i * a i * b i * (a i)⁻¹))⁻¹.1 * X *
        (ρ (commutatorProd a b i * a i * b i * (a i)⁻¹)).1)) (by
      intro k
      by_cases hk : k = Sum.inl i
      · subst hk
        rw [Pi.single_eq_same]
        exact hW
      · rw [Pi.single_eq_of_ne hk]
        exact su2.zero_mem)
    rw [re_trace_mul_freeCocycle_commutatorProd_eq_sum, Finset.sum_eq_single i] at h1
    · simp only [Pi.single_eq_same, ne_eq, reduceCtorEq, not_false_eq_true, Pi.single_eq_of_ne,
        mul_zero, trace_zero, Complex.zero_re, add_zero] at h1
      exact re_trace_mul_self_ne_zero hW (sub_ne_zero.2 hne) h1
    · intro j _ hji
      have h2 : (Sum.inl j : Fin g ⊕ Fin g) ≠ Sum.inl i := fun e => hji (Sum.inl.inj e)
      simp [Pi.single_eq_of_ne h2]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hB : ∀ i : Fin g, (ρ (commutatorProd a b i * a i))⁻¹.1 * X *
        (ρ (commutatorProd a b i * a i)).1 =
      (ρ (commutatorProd a b i * (a i * b i * (a i)⁻¹ * (b i)⁻¹)))⁻¹.1 * X *
        (ρ (commutatorProd a b i * (a i * b i * (a i)⁻¹ * (b i)⁻¹))).1 := by
    intro i
    by_contra hne
    have hW := su2.sub_mem (hP (commutatorProd a b i * a i))
      (hP (commutatorProd a b i * (a i * b i * (a i)⁻¹ * (b i)⁻¹)))
    have h1 := h (Pi.single (Sum.inr i) ((ρ (commutatorProd a b i * a i))⁻¹.1 * X *
        (ρ (commutatorProd a b i * a i)).1 -
      (ρ (commutatorProd a b i * (a i * b i * (a i)⁻¹ * (b i)⁻¹)))⁻¹.1 * X *
        (ρ (commutatorProd a b i * (a i * b i * (a i)⁻¹ * (b i)⁻¹))).1)) (by
      intro k
      by_cases hk : k = Sum.inr i
      · subst hk
        rw [Pi.single_eq_same]
        exact hW
      · rw [Pi.single_eq_of_ne hk]
        exact su2.zero_mem)
    rw [re_trace_mul_freeCocycle_commutatorProd_eq_sum, Finset.sum_eq_single i] at h1
    · simp only [Pi.single_eq_same, ne_eq, reduceCtorEq, not_false_eq_true, Pi.single_eq_of_ne,
        mul_zero, trace_zero, Complex.zero_re, zero_add] at h1
      exact re_trace_mul_self_ne_zero hW (sub_ne_zero.2 hne) h1
    · intro j _ hji
      have h2 : (Sum.inr j : Fin g ⊕ Fin g) ≠ Sum.inr i := fun e => hji (Sum.inr.inj e)
      simp [Pi.single_eq_of_ne h2]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  -- the letters of a handle commute with `X` as soon as the partial product before it does
  have step : ∀ i : Fin g, commutatorProd a b i ∈ commutingSubgroup ρ X →
      a i ∈ commutingSubgroup ρ X ∧ b i ∈ commutingSubgroup ρ X := by
    intro i hC
    have h1 := mul_inv_mem_commutingSubgroup ρ (hA i)
    have h2 := mul_inv_mem_commutingSubgroup ρ (hB i)
    -- `a b a⁻¹` commutes with `X`
    have h3 : a i * b i * (a i)⁻¹ ∈ commutingSubgroup ρ X := by
      have e : a i * b i * (a i)⁻¹ = (commutatorProd a b i)⁻¹ *
          (commutatorProd a b i * a i * b i * (a i)⁻¹ * (commutatorProd a b i)⁻¹) *
          commutatorProd a b i := by group
      rw [e]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hC) h1) hC
    -- `a b a⁻¹ b⁻¹ a⁻¹` commutes with `X`
    have h4 : a i * b i * (a i)⁻¹ * (b i)⁻¹ * (a i)⁻¹ ∈ commutingSubgroup ρ X := by
      have e : a i * b i * (a i)⁻¹ * (b i)⁻¹ * (a i)⁻¹ = (commutatorProd a b i)⁻¹ *
          (commutatorProd a b i * (a i * b i * (a i)⁻¹ * (b i)⁻¹) *
            (commutatorProd a b i * a i)⁻¹) * commutatorProd a b i := by group
      rw [e]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hC) h2) hC
    -- hence `a b` does
    have h5 : a i * b i ∈ commutingSubgroup ρ X := by
      have e : a i * b i = ((a i * b i * (a i)⁻¹)⁻¹ *
          (a i * b i * (a i)⁻¹ * (b i)⁻¹ * (a i)⁻¹))⁻¹ := by group
      rw [e]
      exact Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ h3) h4)
    have h6 : a i ∈ commutingSubgroup ρ X := by
      have e : a i = (a i * b i * (a i)⁻¹)⁻¹ * (a i * b i) := by group
      rw [e]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ h3) h5
    have h7 : b i ∈ commutingSubgroup ρ X := by
      have e : b i = (a i)⁻¹ * (a i * b i) := by group
      rw [e]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ h6) h5
    exact ⟨h6, h7⟩
  have hC : ∀ k : ℕ, k ≤ g → commutatorProd a b k ∈ commutingSubgroup ρ X := by
    intro k
    induction k with
    | zero =>
      intro _
      have : commutatorProd a b 0 = 1 := prod_take_ofFn_zero _
      rw [this]
      exact Subgroup.one_mem _
    | succ k ih =>
      intro hk
      have hk' : k < g := hk
      have e := commutatorProd_succ a b ⟨k, hk'⟩
      simp only at e
      rw [e]
      obtain ⟨h6, h7⟩ := step ⟨k, hk'⟩ (ih hk'.le)
      exact Subgroup.mul_mem _ (ih hk'.le) (Subgroup.mul_mem _ (Subgroup.mul_mem _
        (Subgroup.mul_mem _ h6 h7) (Subgroup.inv_mem _ h6)) (Subgroup.inv_mem _ h7))
  have hall : ∀ w : FreeGroup (Fin g ⊕ Fin g), w ∈ commutingSubgroup ρ X := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => exact Subgroup.one_mem _
    | of k =>
      rcases k with i | i
      · exact (step i (hC i i.2.le)).1
      · exact (step i (hC i i.2.le)).2
    | inv_of k ih => exact Subgroup.inv_mem _ ih
    | mul x y hx hy => exact Subgroup.mul_mem _ hx hy
  exact (mem_invariants_iff ρ).2 ⟨hX, fun w => hall w⟩

/-- The differential of the relator at `ρ`, in coordinates: a family `ξ` of `2g` vectors of `ℝ³`,
the coordinates of the values on the letters of a crossed homomorphism, is sent to the
coordinates of its value on the relator. -/
noncomputable def relatorDiff : (((Fin g ⊕ Fin g) × Fin 3) → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  (LinearMap.pi su2CoordLin) ∘ₗ
    (freeCocycleLin ρ (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
      (fun j : Fin g => FreeGroup.of (Sum.inr j)) g)) ∘ₗ (su2Family (Fin g ⊕ Fin g))

/-- The differential of the relator map in coordinates: the coordinates of the value on the relator
of the crossed homomorphism with the given values on the letters. -/
theorem relatorDiff_apply (ξ : ((Fin g ⊕ Fin g) × Fin 3) → ℝ) (t : Fin 3) :
    relatorDiff ρ ξ t = su2CoordLin t (freeCocycle ρ (su2Family (Fin g ⊕ Fin g) ξ)
      (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
        (fun j : Fin g => FreeGroup.of (Sum.inr j)) g)) := rfl

/-- The differential of the relator is surjective at a representation for which the images of
two letters do not commute. -/
theorem relatorDiff_surjective {k l : Fin g ⊕ Fin g}
    (hkl : ρ (FreeGroup.of k) * ρ (FreeGroup.of l) ≠ ρ (FreeGroup.of l) * ρ (FreeGroup.of k)) :
    Function.Surjective (relatorDiff ρ) := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  set c : Fin 3 → ℝ := fun t => f fun j => if t = j then 1 else 0 with hc
  have hfc : ∀ z : Fin 3 → ℝ, f z = z 0 * c 0 + z 1 * c 1 + z 2 * c 2 := by
    intro z
    rw [LinearMap.pi_apply_eq_sum_univ f z, Fin.sum_univ_three]
    simp [hc]
  have hinv : invariants ρ = ⊥ := by
    apply invariants_eq_bot_of_not_commute ρ (g := FreeGroup.of k) (h := FreeGroup.of l)
    intro e
    apply hkl
    apply Subtype.ext
    rw [Submonoid.coe_mul, Submonoid.coe_mul]
    exact e
  have hX : su2Mat (c 0) (c 1) (c 2) ∈ invariants ρ := by
    apply mem_invariants_of_re_trace_freeCocycle_eq_zero ρ (su2Mat_mem _ _ _)
    intro ξ hξ
    set ξ' : ((Fin g ⊕ Fin g) × Fin 3) → ℝ := fun p => su2CoordLin p.2 (ξ p.1) with hξ'
    have e1 : su2Family (Fin g ⊕ Fin g) ξ' = ξ := by
      funext i
      rw [su2Family_apply]
      exact su2Mat_su2CoordLin (hξ i)
    have h1 : relatorDiff ρ ξ' ∈ LinearMap.ker f := hf (LinearMap.mem_range_self _ _)
    rw [LinearMap.mem_ker, hfc] at h1
    simp only [relatorDiff_apply, e1] at h1
    have hZ := freeCocycle_mem_su2 ρ hξ (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
        (fun j : Fin g => FreeGroup.of (Sum.inr j)) g)
    rw [← su2Mat_su2CoordLin hZ, re_trace_su2Mat_mul]
    linarith
  rw [hinv, Submodule.mem_bot, su2Mat_eq_zero_iff] at hX
  apply hf0
  apply LinearMap.ext
  intro z
  rw [hfc, hX.1, hX.2.1, hX.2.2]
  simp

end SU2Rep
