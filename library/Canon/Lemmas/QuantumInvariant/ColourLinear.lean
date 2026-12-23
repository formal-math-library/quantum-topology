/-
The state sum of a closed braid is linear in the colour of each component.
-/
import Canon.QuantumInvariant.LinkValue

/-!
# Linearity of the state sum in the colours

The state sum `QuantumInvariant.IsLinkValue.braidValue` of a braid word gives each component of
the closure the weight of its colour at one slot, the first slot of the component.  So it is
additive and homogeneous in the colour of each component, the colours of the other components
being fixed: the quantum invariant of a link is multilinear in the colours.

## Main results

* `QuantumInvariant.exists_first_slot`: every component of the closure has exactly one first
  slot.
* `QuantumInvariant.braidValue_update_add`, `QuantumInvariant.braidValue_update_smul`: the state
  sum is additive and homogeneous in the colour of a component.
* `QuantumInvariant.braidValue_sum_update_add_smul`: the same when the components are named by
  an injective map.
-/

namespace QuantumInvariant

open QuantumGroup IsLinkValue

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (col : ι → I → ℤ)
  (c : Matrix (ι × ι) (ι × ι) K) {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- Every component of the closure of a braid word has exactly one first slot: a position on
the component such that no earlier position lies on it. -/
theorem exists_first_slot (k : ReshetikhinTuraev.Component w) :
    ∃ j₀ : Fin n, ReshetikhinTuraev.Component.mk w j₀ = k ∧
      (∀ i : Fin j₀.val, ReshetikhinTuraev.Component.mk w (Fin.castLE j₀.isLt.le i) ≠
        ReshetikhinTuraev.Component.mk w j₀) ∧
      ∀ j : Fin n, ReshetikhinTuraev.Component.mk w j = k →
        (∀ i : Fin j.val, ReshetikhinTuraev.Component.mk w (Fin.castLE j.isLt.le i) ≠
          ReshetikhinTuraev.Component.mk w j) → j = j₀ := by
  classical
  obtain ⟨a, ha⟩ := Quotient.exists_rep k
  have hne : (Finset.univ.filter fun j : Fin n =>
      ReshetikhinTuraev.Component.mk w j = k).Nonempty :=
    ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩⟩
  set j₀ := (Finset.univ.filter fun j : Fin n => ReshetikhinTuraev.Component.mk w j = k).min' hne
    with hj₀
  have hmem := Finset.min'_mem _ hne
  rw [← hj₀, Finset.mem_filter] at hmem
  have hmin : ∀ j : Fin n, ReshetikhinTuraev.Component.mk w j = k → j₀ ≤ j := fun j hj =>
    Finset.min'_le _ j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
  refine ⟨j₀, hmem.2, fun i hi => ?_, fun j hj hfirst => ?_⟩
  · have h1 := hmin _ (hi.trans hmem.2)
    have h2 : (Fin.castLE j₀.isLt.le i : Fin n).val = i.val := rfl
    have h3 := i.isLt
    have h4 : j₀.val ≤ (Fin.castLE j₀.isLt.le i : Fin n).val := h1
    omega
  · by_contra hne'
    have hlt : j₀.val < j.val := lt_of_le_of_ne (hmin j hj) fun h => hne' (Fin.ext h).symm
    have h1 := hfirst ⟨j₀.val, hlt⟩
    have h2 : (Fin.castLE j.isLt.le (⟨j₀.val, hlt⟩ : Fin j.val) : Fin n) = j₀ := Fin.ext rfl
    rw [h2, hmem.2, hj] at h1
    exact h1 rfl

/-- The state sum of a braid word, as a function of the colour `z` of the component `k`: a sum
over the states of the value of `z` at the colour of the state at the first slot of `k`, times a
factor that does not depend on `z`. -/
theorem exists_braidValue_update_eq_sum (ω : ReshetikhinTuraev.Component w → (I → ℤ) → K)
    (k : ReshetikhinTuraev.Component w) :
    ∃ (j₀ : Fin n) (A : (Fin n → ι) → K), ∀ z : (I → ℤ) → K,
      braidValue C s ρ col c w (Function.update ω k z) = ∑ f, z (col (f j₀)) * A f := by
  classical
  obtain ⟨j₀, hj₀, hfirst, huniq⟩ := exists_first_slot w k
  refine ⟨j₀, fun f => (∏ j ∈ Finset.univ.erase j₀,
      if ∀ i : Fin j.val, ReshetikhinTuraev.Component.mk w (Fin.castLE j.isLt.le i) ≠
          ReshetikhinTuraev.Component.mk w j then
        ω (ReshetikhinTuraev.Component.mk w j) (col (f j))
      else 1) *
    (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) * wordOp c w :
      Matrix (Fin n → ι) (Fin n → ι) K) f f, fun z => ?_⟩
  unfold braidValue
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), if_pos hfirst, hj₀,
    Function.update_self, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  by_cases hf : ∀ i : Fin j.val, ReshetikhinTuraev.Component.mk w (Fin.castLE j.isLt.le i) ≠
      ReshetikhinTuraev.Component.mk w j
  · rw [if_pos hf, if_pos hf, Function.update_of_ne fun h =>
      (Finset.ne_of_mem_erase hj) (huniq j h hf)]
  · rw [if_neg hf, if_neg hf]

/-- The state sum of a braid word is additive in the colour of each component of the closure. -/
theorem braidValue_update_add (ω : ReshetikhinTuraev.Component w → (I → ℤ) → K)
    (k : ReshetikhinTuraev.Component w) (x y : (I → ℤ) → K) :
    braidValue C s ρ col c w (Function.update ω k (x + y)) =
      braidValue C s ρ col c w (Function.update ω k x) +
        braidValue C s ρ col c w (Function.update ω k y) := by
  obtain ⟨j₀, A, hA⟩ := exists_braidValue_update_eq_sum C s ρ col c w ω k
  rw [hA, hA, hA, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun f _ => by rw [Pi.add_apply, add_mul]

/-- The state sum of a braid word is homogeneous in the colour of each component of the
closure. -/
theorem braidValue_update_smul (ω : ReshetikhinTuraev.Component w → (I → ℤ) → K)
    (k : ReshetikhinTuraev.Component w) (a : K) (x : (I → ℤ) → K) :
    braidValue C s ρ col c w (Function.update ω k (a • x)) =
      a * braidValue C s ρ col c w (Function.update ω k x) := by
  obtain ⟨j₀, A, hA⟩ := exists_braidValue_update_eq_sum C s ρ col c w ω k
  rw [hA, hA, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- When the components of the closure are named by an injective map `e` and the component
`e a` carries the colour `κ a`, the state sum is linear in the colour of each named
component. -/
theorem braidValue_sum_update_add_smul {m : ℕ} {e : Fin m → ReshetikhinTuraev.Component w}
    (he : Function.Injective e) (κ : Fin m → (I → ℤ) → K) (a₀ : Fin m) (t : K)
    (x y : (I → ℤ) → K) :
    braidValue C s ρ col c w
        (fun k μ => ∑ a, if e a = k then Function.update κ a₀ (t • x + y) a μ else 0) =
      t * braidValue C s ρ col c w
          (fun k μ => ∑ a, if e a = k then Function.update κ a₀ x a μ else 0) +
        braidValue C s ρ col c w
          (fun k μ => ∑ a, if e a = k then Function.update κ a₀ y a μ else 0) := by
  classical
  have key : ∀ z : (I → ℤ) → K,
      (fun (k : ReshetikhinTuraev.Component w) (μ : I → ℤ) =>
        ∑ a, if e a = k then Function.update κ a₀ z a μ else 0) =
      Function.update (fun (k : ReshetikhinTuraev.Component w) (μ : I → ℤ) =>
        ∑ a, if e a = k then κ a μ else 0) (e a₀) z := by
    intro z
    funext k μ
    by_cases hk : k = e a₀
    · subst hk
      rw [Function.update_self, Finset.sum_eq_single a₀]
      · rw [if_pos rfl, Function.update_self]
      · intro a _ ha
        rw [if_neg fun h => ha (he h)]
      · intro h
        exact absurd (Finset.mem_univ a₀) h
    · rw [Function.update_of_ne hk]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hea : e a = k
      · have ha : a ≠ a₀ := fun h => hk (by rw [← hea, h])
        rw [if_pos hea, if_pos hea, Function.update_of_ne ha]
      · rw [if_neg hea, if_neg hea]
  rw [key, key, key, braidValue_update_add, braidValue_update_smul]

end QuantumInvariant
