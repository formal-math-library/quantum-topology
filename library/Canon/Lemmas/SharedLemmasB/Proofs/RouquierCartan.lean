import Canon.Lemmas.Checks.Soergel.ReflectionWords
import Canon.Models.SoergelDC1A2

/-!
# The two Rouquier complexes of a braid word

The Rouquier complex of a word of simple reflections is defined for any realization of a Coxeter
system, and that of a braid word by the exchanges of neighbouring variables. For the permutation
representation of the symmetric group over a field of characteristic zero they are isomorphic:
the simple reflections exchange neighbouring variables, and a map of graded bimodules between
`B_i` and a shift of `R` is unique up to a factor.

## Main results

* `SharedLemmasB.RouquierCartan.nonempty_rouquierCartan_iso`: the two complexes are isomorphic.
-/

open CategoryTheory MvPolynomial Soergel TensorProduct Checks.SoergelComplexes

noncomputable section

namespace SharedLemmasB.RouquierCartan

section Letter

variable {k : Type} [Field k] {n : ℕ} {W : CoxeterMatrix (Fin (n - 1))}
  {P : W.Realization k (Fin n → k)}

/-- The two strands of a crossing are different. -/
theorem lo_ne_hi (i : Fin (n - 1)) : lo n i ≠ hi n i := by
  simp [lo, hi, Fin.ext_iff]

variable (hc : ∀ i, P.coroot i = Pi.single (lo n i) 1 - Pi.single (hi n i) 1)
  (hr : ∀ i v, P.root i v = v (lo n i) - v (hi n i))

include hr in
/-- The root of `s_i` in the permutation representation is `x_i - x_(i+1)`. -/
theorem rootPoly_eq (i : Fin (n - 1)) : rootPoly k P i = X (lo n i) - X (hi n i) := by
  simp [rootPoly, hr, Pi.single_apply, sub_smul, Finset.sum_sub_distrib]

include hc hr in
/-- In the permutation representation the simple reflections exchange neighbouring variables. -/
theorem rootReflection_eq (i : Fin (n - 1)) : rootReflection k P i = swapVar k n i := by
  refine algHom_ext fun j => ?_
  rw [rootReflection, aeval_X, rootPoly_eq hr, hc, swapVar, rename_X]
  rcases eq_or_ne j (lo n i) with rfl | h1
  · simp [lo_ne_hi]
  rcases eq_or_ne j (hi n i) with rfl | h2
  · simp [h1]
  · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne]

/-- The multiplication `B_s → R(1)` is not zero. -/
theorem reflectionMul_ne_zero (s : Fin (n - 1)) : reflectionMul k P s ≠ 0 := fun h => by
  have h1 : reflectionMul k P s (1 ⊗ₜ 1) = 1 := by
    change Algebra.TensorProduct.lmul' (fixedPoly (rootReflection k P s)) (1 ⊗ₜ 1) = 1
    rw [Algebra.TensorProduct.lmul'_apply_tmul, mul_one]
  exact one_ne_zero (h1.symm.trans (LinearMap.congr_fun h _))

/-- A map `B_i → R(1)` over the polynomials fixed by the exchange of two neighbours gives the
complex of the crossing. -/
theorem nonempty_cone_iso_positive {σ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k}
    {i : Fin (n - 1)} (h : σ = swapVar k n i) (hσ : IsDegreePreserving σ)
    {φ : (fixedTensor σ hσ).carrier →ₗ[k] ((regular k n).shift (-1) 1).carrier}
    (hφ : (fixedTensor σ hσ).IsHom ((regular k n).shift (-1) 1) 1 φ)
    (hd : ((regular k n).shift (-1) 1).d ∘ₗ φ + φ ∘ₗ (fixedTensor σ hσ).d = 0) (h0 : φ ≠ 0) :
    Nonempty ((⟨BimoduleComplex.cone _ _ φ hφ hd⟩ : BigradedComplex k n) ≅ ⟨positiveEH k n i⟩) := by
  subst h
  exact nonempty_cone_iso_positiveEH i hφ hd h0

/-- A map `R(-1) → B_i` over the polynomials fixed by the exchange of two neighbours gives the
complex of the inverse crossing. -/
theorem nonempty_cone_iso_negative {σ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k}
    {i : Fin (n - 1)} (h : σ = swapVar k n i) (hσ : IsDegreePreserving σ)
    {φ : ((regular k n).shift 1 (-1)).carrier →ₗ[k] (fixedTensor σ hσ).carrier}
    (hφ : ((regular k n).shift 1 (-1)).IsHom (fixedTensor σ hσ) 1 φ)
    (hd : (fixedTensor σ hσ).d ∘ₗ φ + φ ∘ₗ ((regular k n).shift 1 (-1)).d = 0) (h0 : φ ≠ 0) :
    Nonempty ((⟨BimoduleComplex.cone _ _ φ hφ hd⟩ : BigradedComplex k n) ≅ ⟨negativeEH k n i⟩) := by
  subst h
  exact nonempty_cone_iso_negativeEH i hφ hd h0

variable [CharZero k]

include hr in
/-- The map `R(-1) → B_s` is not zero: followed by the multiplication it is `2 α_s`. -/
theorem reflectionUnit_ne_zero (s : Fin (n - 1)) : reflectionUnit k P s ≠ 0 := fun h0 => by
  have h1 : reflectionMul k P s (reflectionUnit k P s 1) = 2 * rootPoly k P s := by
    change Algebra.TensorProduct.lmul' (fixedPoly (rootReflection k P s))
      ((1 ⊗ₜ 1) * (rootPoly k P s ⊗ₜ 1 + 1 ⊗ₜ rootPoly k P s)) = _
    simp [map_add, two_mul]
  rw [h0, LinearMap.zero_apply, map_zero, rootPoly_eq hr] at h1
  have h2 := congrArg (aeval (Pi.single (lo n s) (1 : k))) h1
  simp [lo_ne_hi] at h2

include hc hr in
/-- For a realization with the coroots `e_i - e_(i+1)` and the roots `x_i - x_(i+1)` over a field
of characteristic zero, the Rouquier complex of a word of simple reflections is isomorphic to the
Rouquier complex of the braid word. -/
theorem nonempty_rouquierCartan_iso (w : List (Fin (n - 1) × Bool)) :
    Nonempty ((⟨rouquierCartan k P w⟩ : BigradedComplex k n) ≅ ⟨rouquierEH k n w⟩) := by
  induction w with
  | nil => exact ⟨Iso.refl _⟩
  | cons x w ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨i, b⟩ := x
    have key : Nonempty ((⟨if b then cartanPositive k P i else cartanNegative k P i⟩ :
        BigradedComplex k n) ≅ ⟨if b then positiveEH k n i else negativeEH k n i⟩) := by
      cases b
      · exact nonempty_cone_iso_negative (rootReflection_eq hc hr i) _ (reflectionUnit_isHom k P i)
          (BimoduleComplex.comp_add_comp_eq_zero _ _ _
            (BimoduleComplex.shift_d_eq_zero _ _ _ rfl) rfl) (reflectionUnit_ne_zero hr i)
      · exact nonempty_cone_iso_positive (rootReflection_eq hc hr i) _ (reflectionMul_isHom k P i)
          (BimoduleComplex.comp_add_comp_eq_zero _ _ _ rfl
            (BimoduleComplex.shift_d_eq_zero _ _ _ rfl)) (reflectionMul_ne_zero i)
    obtain ⟨f⟩ := key
    exact ⟨tensorIso f e⟩

end Letter

/-- The Rouquier complexes of the permutation realization of type `A_m` are those of the braids
on `m + 1` strands. -/
theorem nonempty_rouquierCartan_dcRealization_iso (k : Type) [Field k] [CharZero k] {m : ℕ}
    (w : List (Fin m × Bool)) :
    Nonempty ((⟨rouquierCartan k (SoergelDC1A2.dcRealization k m) w⟩ :
      BigradedComplex k (m + 1)) ≅ ⟨rouquierEH k (m + 1) w⟩) :=
  nonempty_rouquierCartan_iso (n := m + 1) (P := SoergelDC1A2.dcRealization k m) (fun _ => rfl)
    (fun _ _ => rfl) w

end SharedLemmasB.RouquierCartan
