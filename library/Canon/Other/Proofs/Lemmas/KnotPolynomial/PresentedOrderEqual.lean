import Canon.Other.Proofs.Lemmas.KnotPolynomial.PresentedOrder

/-!
# The Alexander polynomial when all generators go to one place

If the generators of a presentation with one relation fewer all go to one non-trivial element of
the lattice, the Alexander polynomial is any maximal minor of the relations.
-/

noncomputable section

open Matrix Submodule

namespace Canon

variable {R : Type} [CommRing R] {m : ℕ}

/-- A module presented on the vectors orthogonal to a constant vector has as order every maximal
minor. -/
theorem isModuleOrder_det_of_presentation_const [IsDomain R] [IsNoetherianRing R]
    (A : Matrix (Fin m) (Fin (m + 1)) R) {w₀ : R} (hw : w₀ ≠ 0)
    (hA : A *ᵥ (fun _ => w₀) = 0) {H : Type} [AddCommGroup H] [Module R H]
    (Φ : LinearMap.ker (Fintype.linearCombination R fun _ : Fin (m + 1) => w₀) →ₗ[R] H)
    (hΦ : Function.Surjective Φ) (hker : ∀ c, Φ c = 0 ↔ c.1 ∈ span R (Set.range A))
    (a : Fin (m + 1)) : IsModuleOrder R H (A.submatrix id a.succAbove).det := by
  set A' : Matrix (Fin m) (Fin m) R := A.submatrix id a.succAbove
  have hmem : ∀ c : Fin (m + 1) → R,
      c ∈ LinearMap.ker (Fintype.linearCombination R fun _ : Fin (m + 1) => w₀) ↔
        c a + ∑ i, c (a.succAbove i) = 0 := fun c => by
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply, ← Fin.sum_univ_succAbove c a]
    simp only [smul_eq_mul, ← Finset.sum_mul, mul_eq_zero, hw, or_false]
  let ext : (Fin m → R) →ₗ[R] (Fin (m + 1) → R) :=
    { toFun := fun x => a.insertNth (-∑ i, x i) x
      map_add' := fun x y => by
        funext j
        cases j using a.succAboveCases <;> simp [Finset.sum_add_distrib, add_comm]
      map_smul' := fun r x => by
        funext j
        cases j using a.succAboveCases <;> simp [Finset.mul_sum] }
  let ext' := LinearMap.codRestrict
    (LinearMap.ker (Fintype.linearCombination R fun _ : Fin (m + 1) => w₀)) ext
    fun x => (hmem _).2 (by simp [ext])
  have hext : ∀ c : LinearMap.ker (Fintype.linearCombination R fun _ : Fin (m + 1) => w₀),
      ext (c.1 ∘ a.succAbove) = c.1 := fun c => funext fun j => by
    have h := (hmem c.1).1 c.2
    cases j using a.succAboveCases with
    | x => simp [ext]; linear_combination -h
    | p i => simp [ext]
  have hrow : ∀ r, A r ∈ LinearMap.ker (Fintype.linearCombination R fun _ : Fin (m + 1) => w₀) :=
    fun r => LinearMap.mem_ker.2 (by
      simpa [Fintype.linearCombination_apply, mulVec, dotProduct] using congrFun hA r)
  have hspan : ∀ x, ext x ∈ span R (Set.range A) ↔ x ∈ span R (Set.range A') := by
    intro x
    have himage : (span R (Set.range A')).map ext = span R (Set.range A) := by
      rw [map_span]
      exact congrArg _ ((Set.range_comp ext fun r => A' r).symm.trans
        (congrArg Set.range (funext fun r => hext ⟨A r, hrow r⟩)))
    rw [← himage]
    refine ⟨fun h => ?_, fun h => mem_map_of_mem h⟩
    obtain ⟨y, hy, e⟩ := h
    obtain rfl : y = x := funext fun i => by simpa [ext] using congrFun e (a.succAbove i)
    exact hy
  let y : Fin m → H := fun i => Φ (ext' (Pi.single i 1))
  have hy : ∀ c : Fin m → R, ∑ i, c i • y i = Φ (ext' c) := fun c => by
    simp only [y, ← map_smul, ← map_sum]
    exact congrArg (fun v => Φ (ext' v)) (pi_eq_sum_univ' c).symm
  have htop : span R (Set.range y) = ⊤ := eq_top_iff.2 fun z _ => by
    obtain ⟨c, rfl⟩ := hΦ z
    refine (mem_span_range_iff_exists_fun R).2 ⟨c.1 ∘ a.succAbove, ?_⟩
    rw [hy, show ext' (c.1 ∘ a.succAbove) = c from Subtype.ext (hext c)]
  refine isModuleOrder_of_fittingIdeal_eq ?_
  rw [fittingIdeal_eq_relationDetIdeal y htop, relationDetIdeal_eq_span_det A' fun c => ?_]
  rw [hy, hker]
  exact hspan c

/-- If all generators go to one non-trivial element, every maximal minor of the relations is a
multivariable Alexander polynomial. -/
theorem isMultivariableAlexanderPolynomial_det_of_relations {π ι : Type} [Group π] [Finite ι]
    (φ : π →* Multiplicative (ι → ℤ)) (μ : Fin (m + 1) → π)
    (hμ : Subgroup.closure (Set.range μ) = ⊤)
    (A : Matrix (Fin m) (Fin (m + 1)) (AddMonoidAlgebra ℤ (ι → ℤ)))
    (hrel : ∀ (Q : Type) [AddCommGroup Q] [Module (AddMonoidAlgebra ℤ (ι → ℤ)) Q] (f : π → Q),
      (∀ g h, f (g * h) =
        f g + (AddMonoidAlgebra.single (-(φ g).toAdd) (1 : ℤ) : AddMonoidAlgebra ℤ (ι → ℤ)) • f h) →
        ∀ r, ∑ j, A r j • f (μ j) = 0)
    (hext : ∀ (Q : Type) [AddCommGroup Q] [Module (AddMonoidAlgebra ℤ (ι → ℤ)) Q]
      (g : Fin (m + 1) → Q), (∀ r, ∑ j, A r j • g j = 0) → ∃ f : π → Q,
        (∀ g h, f (g * h) = f g +
          (AddMonoidAlgebra.single (-(φ g).toAdd) (1 : ℤ) : AddMonoidAlgebra ℤ (ι → ℤ)) • f h) ∧
          ∀ j, f (μ j) = g j)
    {v : ι → ℤ} (hv : v ≠ 0) (hall : ∀ j, (φ (μ j)).toAdd = v) (j : Fin (m + 1)) :
    IsMultivariableAlexanderPolynomial φ (A.submatrix id j.succAbove).det := by
  have : IsNoetherianRing (AddMonoidAlgebra ℤ (ι → ℤ)) :=
    Algebra.FiniteType.isNoetherianRing ℤ _
  have : IsDomain (AddMonoidAlgebra ℤ (ι → ℤ)) := NoZeroDivisors.to_isDomain _
  obtain ⟨Φ, hΦ, hker⟩ := exists_presentation_H1 φ μ hμ A hrel hext
  have hA : A *ᵥ (fun j => AddMonoidAlgebra.single (-(φ (μ j)).toAdd) (1 : ℤ) - 1) = 0 :=
    funext fun r => hrel _ (fun g => AddMonoidAlgebra.single (-(φ g).toAdd) 1 - 1) (fun g h => by
      simp only [smul_eq_mul, map_mul, toAdd_mul, neg_add, mul_sub, mul_one,
        AddMonoidAlgebra.single_mul_single]
      ring) r
  have hw : AddMonoidAlgebra.single (-v) (1 : ℤ) - 1 ≠ 0 := fun e => by
    rw [sub_eq_zero, AddMonoidAlgebra.one_def] at e
    exact hv (neg_eq_zero.1 (AddMonoidAlgebra.single_left_injective one_ne_zero e))
  have hconst : (fun j => AddMonoidAlgebra.single (-(φ (μ j)).toAdd) (1 : ℤ) - 1) =
      fun _ => AddMonoidAlgebra.single (-v) (1 : ℤ) - 1 := funext fun j => by rw [hall]
  revert Φ
  rw [hconst] at hA ⊢
  intro Φ hΦ hker
  exact isModuleOrder_det_of_presentation_const A hw hA Φ hΦ hker j

end Canon
