/-
Matrix coefficients of the Weyl modules of the generic quantum group of `sl₂`.
-/
import Canon.QuantumGroup.QuantumSlTwo.BarInvolution
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.WeylRep
import Canon.Lemmas.QuantumGroup.Integrality
import Canon.Lemmas.QuantumGroup.IntegrableForm
import Canon.Lemmas.Crystal.Global.Triangular
import Canon.Lemmas.Crystal.Loop.Lattice

/-!
# Matrix coefficients of the Weyl modules of generic `U_q(sl₂)`

Let `U` be the quantum group of `sl₂` over `ℚ(q)` at the indeterminate `q`, and let
`genericWeylRep n` be its Weyl module of highest weight `n` in the basis of divided powers
`e_j = F^(j) e_0`.  The matrix coefficients `weylCoeff ⟨n, k, l⟩ : x ↦ (x e_l)_k` are linear forms
on `U`.  This file proves the facts about them behind Kashiwara's upper global basis of the
quantum coordinate ring of `SL₂`.

## Main results

* `ratFuncBar_genericWeylRep_bar`: every matrix coefficient is fixed by the bar involution
  `φ ↦ (x ↦ bar (φ (bar x)))`.
* `genericWeylRep_conj_apply_mem`, `genericWeylRep_apply_mem`: integrality of the matrix
  coefficients on subalgebras over `ℤ[q, q⁻¹]`.
* `exists_sum_weylCoeff_fef`: a nonzero combination of matrix coefficients is detected by an
  element `F^(a) E^(b) F^(c)`, on which it takes the value of one coefficient times a Gaussian
  binomial coefficient.
* `linearIndependent_weylCoeff`: the matrix coefficients are linearly independent.
* `eq_zero_of_mem_X_smul_weylLattice`: a bar-invariant form in `q L`, for `L` the lattice spanned
  over the rational functions regular at `0` by the `q ^ (l (n - l)) • weylCoeff ⟨n, k, l⟩`, that
  takes values in `ℤ[q, q⁻¹]` on the elements `F^(a) E^(b) F^(c)` is zero.
-/

namespace QuantumGroup

namespace QuantumSlTwo

open Matrix Crystal

open scoped Pointwise

/-- The indeterminate of `ℚ(q)` is not a root of unity. -/
theorem genericParameter_rat_zpow_eq_one (m : ℤ) (h : genericParameter ℚ ^ m = 1) : m = 0 :=
  ratFuncX_zpow_eq_one m h

/-- For the indeterminate `q` of `ℚ(q)`, the scalar `q - q⁻¹` is not zero. -/
theorem genericParameter_sub_inv_ne_zero :
    ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ)⁻¹ ≠ 0 :=
  sub_inv_ne_zero genericParameter_rat_ne_one genericParameter_rat_ne_neg_one

/-- The Weyl module of highest weight `n` of the quantum group of `sl₂` over `ℚ(q)` at the
indeterminate, as an algebra map to matrices of size `n + 1`. -/
noncomputable abbrev genericWeylRep (n : ℕ) :
    QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ]
      Matrix (Fin (n + 1)) (Fin (n + 1)) (RatFunc ℚ) :=
  weylRep (genericParameter ℚ) n genericParameter_sub_inv_ne_zero

/-- The generic Weyl representation sends the divided power `E^(r)` to `Sl2Weyl.EDiv`. -/
theorem genericWeylRep_dividedPower_E (n r : ℕ) :
    genericWeylRep n (dividedPowerB (genericParameter ℚ) (E (genericParameter ℚ)) r) =
      Sl2Weyl.EDiv (genericParameter ℚ) n r :=
  weylRep_dividedPower_E _ n _ genericParameter_rat_zpow_eq_one r

/-- The generic Weyl representation sends the divided power `F^(r)` to `Sl2Weyl.FDiv`. -/
theorem genericWeylRep_dividedPower_F (n r : ℕ) :
    genericWeylRep n (dividedPowerB (genericParameter ℚ) (F (genericParameter ℚ)) r) =
      Sl2Weyl.FDiv (genericParameter ℚ) n r :=
  weylRep_dividedPower_F _ n _ genericParameter_rat_zpow_eq_one r

/-!
## The bar involution
-/

/-- The bar involution of `ℚ(q)` sends the indeterminate, as a unit, to its inverse. -/
theorem units_map_ratFuncBar_genericParameter :
    Units.map (ratFuncBar : RatFunc ℚ →* RatFunc ℚ) (genericParameter ℚ) =
      (genericParameter ℚ)⁻¹ := by
  ext
  simp [ratFuncBar_X]

/-- The bar involution of `ℚ(q)` fixes the quantum integers at the indeterminate. -/
theorem ratFuncBar_qInt_generic (m : ℤ) :
    ratFuncBar (qInt (genericParameter ℚ) m) = qInt (genericParameter ℚ) m := by
  rw [map_qInt, units_map_ratFuncBar_genericParameter, qInt_inv]

/-- The bar involution of `ℚ(q)` fixes the Gaussian binomial coefficients at the
indeterminate. -/
theorem ratFuncBar_qBinomial_generic (m r : ℕ) :
    ratFuncBar (qBinomial (genericParameter ℚ) m r) = qBinomial (genericParameter ℚ) m r := by
  rw [map_qBinomial, units_map_ratFuncBar_genericParameter, qBinomial_inv]

/-- The bar involution of `ℚ(q)`, applied to the entries, fixes the matrix of `E`. -/
theorem map_ratFuncBar_E (n : ℕ) :
    (Sl2Weyl.E (genericParameter ℚ) n).map ratFuncBar = Sl2Weyl.E (genericParameter ℚ) n := by
  ext i j
  rw [Matrix.map_apply, Sl2Weyl.E_apply]
  split_ifs
  · exact ratFuncBar_qInt_generic _
  · exact map_zero _

/-- The bar involution of `ℚ(q)`, applied to the entries, fixes the matrix of `F`. -/
theorem map_ratFuncBar_F (n : ℕ) :
    (Sl2Weyl.F (genericParameter ℚ) n).map ratFuncBar = Sl2Weyl.F (genericParameter ℚ) n := by
  ext i j
  rw [Matrix.map_apply, Sl2Weyl.F_apply]
  split_ifs
  · exact ratFuncBar_qInt_generic _
  · exact map_zero _

/-- The bar involution of `ℚ(q)`, applied to the entries, carries the matrix of `K⁻¹` to that
of `K`. -/
theorem map_ratFuncBar_Kinv (n : ℕ) :
    (Sl2Weyl.Kinv (genericParameter ℚ) n).map ratFuncBar = Sl2Weyl.K (genericParameter ℚ) n := by
  rw [Sl2Weyl.map_Kinv]
  have h : Units.map ((ratFuncBar : RatFunc ℚ →+* RatFunc ℚ) : RatFunc ℚ →* RatFunc ℚ)
      (genericParameter ℚ) = (genericParameter ℚ)⁻¹ := units_map_ratFuncBar_genericParameter
  rw [h, Sl2Weyl.Kinv, Sl2Weyl.K]
  congr 1
  funext i
  rw [inv_zpow', neg_sub]

/-- The Weyl representation conjugated by the bar involutions of `U` and of `ℚ(q)`. -/
noncomputable def genericWeylRepBar (n : ℕ) :
    QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ]
      Matrix (Fin (n + 1)) (Fin (n + 1)) (RatFunc ℚ) :=
  AlgHom.mk' ((ratFuncBar.mapMatrix).comp (((genericWeylRep n : QuantumSlTwo (genericParameter ℚ)
    →ₐ[RatFunc ℚ] Matrix (Fin (n + 1)) (Fin (n + 1)) (RatFunc ℚ)) :
      QuantumSlTwo (genericParameter ℚ) →+* _).comp barHom)) (fun c x => by
    ext i j
    simp [barHom, semilinearLift_smul, ratFuncBar_ratFuncBar])

/-- The conjugate of the Weyl representation by the bar involutions is the Weyl
representation. -/
theorem genericWeylRepBar_eq (n : ℕ) : genericWeylRepBar n = genericWeylRep n := by
  refine algHom_ext ?_ ?_ ?_
  · change (genericWeylRep n (barHom (E _))).map ratFuncBar = _
    rw [barHom, semilinearLift_E, weylRep_E, map_ratFuncBar_E]
  · change (genericWeylRep n (barHom (F _))).map ratFuncBar = _
    rw [barHom, semilinearLift_F, weylRep_F, map_ratFuncBar_F]
  · change (genericWeylRep n (barHom (K _))).map ratFuncBar = _
    rw [barHom, semilinearLift_K, weylRep_Kinv, weylRep_K, map_ratFuncBar_Kinv]

/-- Every matrix coefficient of a Weyl module is fixed by the bar involution of the linear forms
on `U`: evaluating at `bar x` and applying the bar involution of `ℚ(q)` gives the value at
`x`. -/
theorem ratFuncBar_genericWeylRep_bar (n : ℕ) (x : QuantumSlTwo (genericParameter ℚ))
    (i j : Fin (n + 1)) :
    ratFuncBar (genericWeylRep n (barInvolution x) i j) = genericWeylRep n x i j :=
  congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) (RatFunc ℚ) => M i j)
    (congrArg (fun f : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ] _ => f x)
      (genericWeylRepBar_eq n))

/-!
## Integrality
-/

/-- Let `d` be a family of nonzero scalars.  If for every `y` in a set `s` the entries
`(d i)⁻¹ * ρ y i j * d j` of the conjugate of the Weyl representation by the diagonal matrix `d`
lie in `ℤ[q, q⁻¹]`, then the same holds for every `x` in the subalgebra over `ℤ[q, q⁻¹]`
generated by `s`. -/
theorem genericWeylRep_conj_apply_mem (n : ℕ) (d : Fin (n + 1) → RatFunc ℚ) (hd : ∀ i, d i ≠ 0)
    {s : Set (QuantumSlTwo (genericParameter ℚ))}
    (hs : ∀ y ∈ s, ∀ i j, (d i)⁻¹ * genericWeylRep n y i j * d j ∈ laurentSubalgebra ℤ ℚ)
    {x : QuantumSlTwo (genericParameter ℚ)} (hx : x ∈ Algebra.adjoin (laurentSubalgebra ℤ ℚ) s)
    (i j : Fin (n + 1)) : (d i)⁻¹ * genericWeylRep n x i j * d j ∈ laurentSubalgebra ℤ ℚ := by
  have h := conj_apply_mem_of_mem_adjoin (A := laurentSubalgebra ℤ ℚ) (genericWeylRep n)
    (⊥ : Subalgebra (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) d hd
    (fun y hy i j => (mem_bot_subalgebra_iff (laurentSubalgebra ℤ ℚ) _).mpr (hs y hy i j)) hx i j
  exact (mem_bot_subalgebra_iff (laurentSubalgebra ℤ ℚ) _).mp h

/-- The divided powers `E^(r)`, `F^(r)` and the elements `K`, `K⁻¹`: the generators of the
integral form of the quantum group of `sl₂` over `ℚ(q)`. -/
def lusztigGenerators : Set (QuantumSlTwo (genericParameter ℚ)) :=
  {x | ∃ r : ℕ, x = dividedPowerB (genericParameter ℚ) (E (genericParameter ℚ)) r} ∪
    {x | ∃ r : ℕ, x = dividedPowerB (genericParameter ℚ) (F (genericParameter ℚ)) r} ∪
    {K (genericParameter ℚ), Kinv (genericParameter ℚ)}

/-- The indeterminate of `ℚ(q)` is a Laurent polynomial with integer coefficients. -/
theorem genericParameter_mem_laurentSubalgebra :
    ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ laurentSubalgebra ℤ ℚ :=
  Algebra.subset_adjoin (Or.inl rfl)

/-- The inverse of the indeterminate of `ℚ(q)` is a Laurent polynomial with integer
coefficients. -/
theorem genericParameter_inv_mem_laurentSubalgebra :
    (((genericParameter ℚ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ laurentSubalgebra ℤ ℚ :=
  Algebra.subset_adjoin (Or.inr rfl)

/-- The Weyl representations send the generators of the integral form to matrices with entries
in `ℤ[q, q⁻¹]`. -/
theorem genericWeylRep_apply_mem_of_mem_lusztigGenerators (n : ℕ)
    {y : QuantumSlTwo (genericParameter ℚ)} (hy : y ∈ lusztigGenerators) (i j : Fin (n + 1)) :
    genericWeylRep n y i j ∈ laurentSubalgebra ℤ ℚ := by
  rcases hy with (⟨r, rfl⟩ | ⟨r, rfl⟩) | (rfl | rfl)
  · rw [genericWeylRep_dividedPower_E]
    exact Sl2Weyl.EDiv_apply_mem _ _ _ genericParameter_mem_laurentSubalgebra
      genericParameter_inv_mem_laurentSubalgebra r i j
  · rw [genericWeylRep_dividedPower_F]
    exact Sl2Weyl.FDiv_apply_mem _ _ _ genericParameter_mem_laurentSubalgebra
      genericParameter_inv_mem_laurentSubalgebra r i j
  · rw [weylRep_K, Sl2Weyl.K, Matrix.diagonal_apply]
    split_ifs
    · exact val_zpow_mem _ _ genericParameter_mem_laurentSubalgebra
        genericParameter_inv_mem_laurentSubalgebra _
    · exact zero_mem _
  · rw [weylRep_Kinv, Sl2Weyl.Kinv, Matrix.diagonal_apply]
    split_ifs
    · exact val_zpow_mem _ _ genericParameter_mem_laurentSubalgebra
        genericParameter_inv_mem_laurentSubalgebra _
    · exact zero_mem _

/-- The Weyl representations send the integral form, the subalgebra over `ℤ[q, q⁻¹]` generated
by the divided powers and `K`, `K⁻¹`, to matrices with entries in `ℤ[q, q⁻¹]`. -/
theorem genericWeylRep_apply_mem (n : ℕ) {x : QuantumSlTwo (genericParameter ℚ)}
    (hx : x ∈ Algebra.adjoin (laurentSubalgebra ℤ ℚ) lusztigGenerators) (i j : Fin (n + 1)) :
    genericWeylRep n x i j ∈ laurentSubalgebra ℤ ℚ := by
  have h := genericWeylRep_conj_apply_mem n (fun _ => 1) (fun _ => one_ne_zero)
    (fun y hy i j => by
      simpa using genericWeylRep_apply_mem_of_mem_lusztigGenerators n hy i j) hx i j
  simpa using h

/-!
## The elements `F^(a) E^(b) F^(c)`
-/

/-- The element `F^(a) E^(b) F^(c)` of the quantum group of `sl₂` over `ℚ(q)`. -/
noncomputable def fef (a b c : ℕ) : QuantumSlTwo (genericParameter ℚ) :=
  dividedPowerB (genericParameter ℚ) (F (genericParameter ℚ)) a *
    dividedPowerB (genericParameter ℚ) (E (genericParameter ℚ)) b *
      dividedPowerB (genericParameter ℚ) (F (genericParameter ℚ)) c

/-- The elements `F^(a) E^(b) F^(c)` lie in the integral form. -/
theorem fef_mem_adjoin (a b c : ℕ) :
    fef a b c ∈ Algebra.adjoin (laurentSubalgebra ℤ ℚ) lusztigGenerators :=
  mul_mem (mul_mem (Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩)))
    (Algebra.subset_adjoin (Or.inl (Or.inl ⟨b, rfl⟩))))
    (Algebra.subset_adjoin (Or.inl (Or.inr ⟨c, rfl⟩)))

/-- The matrix of `F^(a) E^(b) F^(c)` on the Weyl module of highest weight `n`. -/
theorem genericWeylRep_fef (n a b c : ℕ) :
    genericWeylRep n (fef a b c) =
      Sl2Weyl.FDiv (genericParameter ℚ) n a * Sl2Weyl.EDiv (genericParameter ℚ) n b *
        Sl2Weyl.FDiv (genericParameter ℚ) n c := by
  rw [fef, map_mul, map_mul, genericWeylRep_dividedPower_F, genericWeylRep_dividedPower_E,
    genericWeylRep_dividedPower_F]

/-!
## The matrix coefficients
-/

/-- The index set of the matrix coefficients of the Weyl modules: a highest weight `n`, a row
`k` and a column `l`, both in `0, …, n`. -/
abbrev WeylIndex : Type := Σ n : ℕ, Fin (n + 1) × Fin (n + 1)

/-- Two indices with the same highest weight, row and column are equal. -/
theorem weylIndex_ext {s t : WeylIndex} (h₁ : s.1 = t.1) (h₂ : (s.2.1 : ℕ) = t.2.1)
    (h₃ : (s.2.2 : ℕ) = t.2.2) : s = t := by
  obtain ⟨n, k, l⟩ := s
  obtain ⟨m, k', l'⟩ := t
  simp only at h₁ h₂ h₃
  subst h₁
  rw [Fin.ext h₂, Fin.ext h₃]

/-- The matrix coefficient `x ↦ (x e_l)_k` of the Weyl module of highest weight `n` of the
quantum group of `sl₂` over `ℚ(q)`, for the index `⟨n, k, l⟩`: a linear form on the quantum
group. -/
noncomputable def weylCoeff (t : WeylIndex) :
    Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ)) :=
  (Matrix.entryLinearMap (RatFunc ℚ) (RatFunc ℚ) t.2.1 t.2.2).comp
    (genericWeylRep t.1).toLinearMap

/-- The value of a matrix coefficient. -/
theorem weylCoeff_apply (t : WeylIndex) (x : QuantumSlTwo (genericParameter ℚ)) :
    weylCoeff t x = genericWeylRep t.1 x t.2.1 t.2.2 :=
  rfl

/-- The Gaussian binomial coefficients `[n choose c]` with `c ≤ n` at the indeterminate of
`ℚ(q)` do not vanish. -/
theorem qBinomial_generic_ne_zero {n c : ℕ} (h : c ≤ n) :
    qBinomial (genericParameter ℚ) n c ≠ 0 := by
  intro h0
  have h1 := qBinomial_mul_qFactorial (genericParameter ℚ) h
  rw [h0, zero_mul] at h1
  exact qFactorial_ne_zero _ genericParameter_rat_zpow_eq_one n h1.symm

/-- A nonzero finite combination of matrix coefficients of Weyl modules is detected by an
element `F^(a) E^(b) F^(c)`: on a suitable one it takes the value `g t * [n choose n - l]` for
an index `t = ⟨n, k, l⟩` with `g t ≠ 0`. -/
theorem exists_sum_weylCoeff_fef (g : WeylIndex →₀ RatFunc ℚ) (hg : g ≠ 0) :
    ∃ t : WeylIndex, g t ≠ 0 ∧ ∃ a b c : ℕ,
      ∑ s ∈ g.support, g s * weylCoeff s (fef a b c) =
        g t * qBinomial (genericParameter ℚ) t.1 (t.1 - (t.2.2 : ℕ)) := by
  have hne : g.support.Nonempty := Finsupp.support_nonempty_iff.mpr hg
  obtain ⟨t₁, ht₁, hmax₁⟩ := Finset.exists_max_image g.support
    (fun s : WeylIndex => s.1 - (s.2.2 : ℕ)) hne
  have hne' : (g.support.filter fun s : WeylIndex =>
      s.1 - (s.2.2 : ℕ) = t₁.1 - (t₁.2.2 : ℕ)).Nonempty :=
    ⟨t₁, Finset.mem_filter.mpr ⟨ht₁, rfl⟩⟩
  obtain ⟨t, ht, hmax₂⟩ := Finset.exists_max_image _ (fun s : WeylIndex => s.1) hne'
  obtain ⟨ht0, htc⟩ := Finset.mem_filter.mp ht
  refine ⟨t, Finsupp.mem_support_iff.mp ht0, (t.2.1 : ℕ), t.1, t.1 - (t.2.2 : ℕ), ?_⟩
  have hterm : ∀ s ∈ g.support, g s * weylCoeff s (fef (t.2.1 : ℕ) t.1 (t.1 - (t.2.2 : ℕ))) =
      if s = t then g t * qBinomial (genericParameter ℚ) t.1 (t.1 - (t.2.2 : ℕ)) else 0 := by
    intro s hs
    have h1 : s.1 - (s.2.2 : ℕ) ≤ t.1 - (t.2.2 : ℕ) := by
      rw [htc]
      exact hmax₁ s hs
    have h2 : s.1 - (s.2.2 : ℕ) = t.1 - (t.2.2 : ℕ) → s.1 ≤ t.1 := fun e =>
      hmax₂ s (Finset.mem_filter.mpr ⟨hs, e.trans htc⟩)
    rw [weylCoeff_apply, genericWeylRep_fef, FDiv_mul_EDiv_mul_FDiv_apply _ _ _ _ _ _ _ h1 h2]
    by_cases hst : s = t
    · subst hst
      rw [if_pos ⟨rfl, rfl, rfl⟩, if_pos rfl]
    · rw [if_neg hst, if_neg, mul_zero]
      rintro ⟨e1, e2, e3⟩
      have hl := s.2.2.isLt
      have hl' := t.2.2.isLt
      exact hst (weylIndex_ext e1 e3 (by omega))
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' g.support t, if_pos ht0]

/-- The matrix coefficients of the Weyl modules of the quantum group of `sl₂` over `ℚ(q)` are
linearly independent. -/
theorem linearIndependent_weylCoeff : LinearIndependent (RatFunc ℚ) weylCoeff := by
  rw [linearIndependent_iff]
  intro g hg
  by_contra hne
  obtain ⟨t, ht, a, b, c, h⟩ := exists_sum_weylCoeff_fef g hne
  have h0 : ∑ s ∈ g.support, g s * weylCoeff s (fef a b c) = 0 := by
    have h1 := congrArg
      (fun φ : Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ)) => φ (fef a b c)) hg
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply] using h1
  rw [h0] at h
  rcases mul_eq_zero.mp h.symm with h2 | h2
  · exact ht h2
  · exact qBinomial_generic_ne_zero (Nat.sub_le _ _) h2

/-!
## The lattice of the matrix coefficients and the uniqueness of bar-invariant lifts
-/

/-- The bar involution of `U` is semilinear for the bar involution of `ℚ(q)`. -/
theorem barInvolution_smul (c : RatFunc ℚ) (x : QuantumSlTwo (genericParameter ℚ)) :
    barInvolution (c • x) = ratFuncBar c • barInvolution x := by
  simp [barInvolution, barHom, semilinearLift_smul]

/-- The bar involution of `U` fixes the divided powers of `E`. -/
theorem barInvolution_dividedPower_E (r : ℕ) :
    barInvolution (dividedPowerB (genericParameter ℚ) (E (genericParameter ℚ)) r) =
      dividedPowerB (genericParameter ℚ) (E (genericParameter ℚ)) r := by
  have hE : barInvolution (E (genericParameter ℚ)) = E (genericParameter ℚ) := by
    simp [barInvolution, barHom]
  rw [dividedPower_eq_inv_smul, barInvolution_smul, map_pow, hE, map_inv₀, map_qFactorial,
    units_map_ratFuncBar_genericParameter, qFactorial_inv]

/-- The bar involution of `U` fixes the divided powers of `F`. -/
theorem barInvolution_dividedPower_F (r : ℕ) :
    barInvolution (dividedPowerB (genericParameter ℚ) (F (genericParameter ℚ)) r) =
      dividedPowerB (genericParameter ℚ) (F (genericParameter ℚ)) r := by
  have hF : barInvolution (F (genericParameter ℚ)) = F (genericParameter ℚ) := by
    simp [barInvolution, barHom]
  rw [dividedPower_eq_inv_smul, barInvolution_smul, map_pow, hF, map_inv₀, map_qFactorial,
    units_map_ratFuncBar_genericParameter, qFactorial_inv]

/-- The bar involution of `U` fixes the elements `F^(a) E^(b) F^(c)`. -/
theorem barInvolution_fef (a b c : ℕ) : barInvolution (fef a b c) = fef a b c := by
  rw [fef, map_mul, map_mul, barInvolution_dividedPower_F, barInvolution_dividedPower_E,
    barInvolution_dividedPower_F]

/-- The lattice spanned, over the ring of rational functions regular at `q = 0`, by the rescaled
matrix coefficients `q ^ (l (n - l)) • weylCoeff ⟨n, k, l⟩`. -/
noncomputable def weylLattice :
    Submodule regularAtZero (Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))) :=
  Submodule.span regularAtZero (Set.range fun t : WeylIndex =>
    (RatFunc.X : RatFunc ℚ) ^ ((t.2.2 : ℕ) * (t.1 - (t.2.2 : ℕ))) • weylCoeff t)

/-- An element of the lattice of the matrix coefficients is a finite combination of the
`weylCoeff ⟨n, k, l⟩` with coefficients in `q ^ (l (n - l)) A₀`. -/
theorem exists_finsupp_of_mem_weylLattice
    {ψ : Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))} (h : ψ ∈ weylLattice) :
    ∃ g : WeylIndex →₀ RatFunc ℚ,
      (∀ t : WeylIndex, ∃ y ∈ regularAtZero,
        g t = RatFunc.X ^ ((t.2.2 : ℕ) * (t.1 - (t.2.2 : ℕ))) * y) ∧
      Finsupp.linearCombination (RatFunc ℚ) weylCoeff g = ψ := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, rfl⟩ := hx
    refine ⟨Finsupp.single t (RatFunc.X ^ ((t.2.2 : ℕ) * (t.1 - (t.2.2 : ℕ)))), fun s => ?_,
      by rw [Finsupp.linearCombination_single]⟩
    by_cases hs : t = s
    · subst hs
      exact ⟨1, one_mem _, by rw [Finsupp.single_eq_same, mul_one]⟩
    · exact ⟨0, zero_mem _, by rw [Finsupp.single_eq_of_ne (Ne.symm hs), mul_zero]⟩
  | zero => exact ⟨0, fun t => ⟨0, zero_mem _, by rw [Finsupp.zero_apply, mul_zero]⟩, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨g₁, h₁, rfl⟩ := hx
    obtain ⟨g₂, h₂, rfl⟩ := hy
    refine ⟨g₁ + g₂, fun t => ?_, map_add _ _ _⟩
    obtain ⟨y₁, hy₁, e₁⟩ := h₁ t
    obtain ⟨y₂, hy₂, e₂⟩ := h₂ t
    exact ⟨y₁ + y₂, add_mem hy₁ hy₂, by rw [Finsupp.add_apply, e₁, e₂, mul_add]⟩
  | smul a x _ hx =>
    obtain ⟨g, h, rfl⟩ := hx
    refine ⟨(a : RatFunc ℚ) • g, fun t => ?_, map_smul _ _ _⟩
    obtain ⟨y, hy, e⟩ := h t
    exact ⟨a * y, mul_mem a.2 hy, by rw [Finsupp.smul_apply, e, smul_eq_mul, mul_left_comm]⟩

/-- For `l ≤ n` the product `q ^ (l (n - l)) [n choose n - l]` is regular at `q = 0`. -/
theorem X_pow_mul_qBinomial_mem_regularAtZero {n l : ℕ} (h : l ≤ n) :
    (RatFunc.X : RatFunc ℚ) ^ (l * (n - l)) * qBinomial (genericParameter ℚ) n (n - l) ∈
      regularAtZero := by
  have h1 := evalZero_pow_mul_qBinomial (v := genericParameter ℚ) X_mem_regularAtZero evalZero_X
    (Nat.sub_le n l)
  rw [Nat.sub_sub_self h, mul_comm (n - l) l] at h1
  exact mem_regularAtZero_of_evalZero_eq_one h1

/-- A linear form on `U` that lies in `q L`, for `L` the lattice of the matrix coefficients, is
fixed by the bar involution and takes values in `ℤ[q, q⁻¹]` on the elements `F^(a) E^(b) F^(c)`
is zero. -/
theorem eq_zero_of_mem_X_smul_weylLattice
    {ψ : Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))}
    (h : ψ ∈ (RatFunc.X : RatFunc ℚ) • weylLattice)
    (hbar : ∀ x, ratFuncBar (ψ (barInvolution x)) = ψ x)
    (hint : ∀ a b c : ℕ, ψ (fef a b c) ∈ laurentSubalgebra ℤ ℚ) : ψ = 0 := by
  obtain ⟨ψ', hψ', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h
  obtain ⟨g, hg, rfl⟩ := exists_finsupp_of_mem_weylLattice hψ'
  by_contra hne
  have hg0 : (RatFunc.X : RatFunc ℚ) • g ≠ 0 := fun e => hne (by
    rw [← map_smul, e, map_zero])
  obtain ⟨t, ht, a, b, c, hsum⟩ := exists_sum_weylCoeff_fef _ hg0
  have hval : ((RatFunc.X : RatFunc ℚ) • Finsupp.linearCombination (RatFunc ℚ) weylCoeff g)
      (fef a b c) = ((RatFunc.X : RatFunc ℚ) • g) t *
        qBinomial (genericParameter ℚ) t.1 (t.1 - (t.2.2 : ℕ)) := by
    rw [← hsum, ← map_smul, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
    rfl
  have h1 := hint a b c
  have h2 := hbar (fef a b c)
  rw [barInvolution_fef] at h2
  rw [hval] at h1 h2
  obtain ⟨y, hy, e⟩ := hg t
  have hl : (t.2.2 : ℕ) ≤ t.1 := Nat.lt_succ_iff.mp t.2.2.isLt
  have h3 : ((RatFunc.X : RatFunc ℚ) • g) t * qBinomial (genericParameter ℚ) t.1
      (t.1 - (t.2.2 : ℕ)) = RatFunc.X * (y * (RatFunc.X ^ ((t.2.2 : ℕ) * (t.1 - (t.2.2 : ℕ))) *
        qBinomial (genericParameter ℚ) t.1 (t.1 - (t.2.2 : ℕ)))) := by
    rw [Finsupp.smul_apply, e, smul_eq_mul]
    ring
  have h4 := eq_zero_of_mem_laurentSubalgebra_of_bar_mem (mem_laurentSubalgebra_rat_of_mem_int h1)
    (mul_mem hy (X_pow_mul_qBinomial_mem_regularAtZero hl)) h3 (by
      rw [h2, h3]
      exact mul_mem X_mem_regularAtZero
        (mul_mem hy (X_pow_mul_qBinomial_mem_regularAtZero hl)))
  rcases mul_eq_zero.mp h4 with h5 | h5
  · exact ht h5
  · exact qBinomial_generic_ne_zero (Nat.sub_le _ _) h5

/-!
## Lattices with a diagonal basis, and the expansion of a matrix coefficient
-/

/-- A vector lies in the span over `A₀` of the multiples `d k • e_k` of the standard basis
vectors exactly when each coordinate `v k` lies in `d k A₀`. -/
theorem mem_span_range_smul_single_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → RatFunc ℚ) (v : ι → RatFunc ℚ) :
    v ∈ Submodule.span regularAtZero
        (Set.range fun k : ι => d k • (Pi.single k 1 : ι → RatFunc ℚ)) ↔
      ∀ k, ∃ y ∈ regularAtZero, v k = d k * y := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      intro k
      by_cases hk : k = j
      · subst hk
        exact ⟨1, one_mem _, by simp⟩
      · exact ⟨0, zero_mem _, by simp [hk]⟩
    | zero => exact fun k => ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      intro k
      obtain ⟨y₁, hy₁, e₁⟩ := hx k
      obtain ⟨y₂, hy₂, e₂⟩ := hy k
      exact ⟨y₁ + y₂, add_mem hy₁ hy₂, by rw [Pi.add_apply, e₁, e₂, mul_add]⟩
    | smul a x _ hx =>
      intro k
      obtain ⟨y, hy, e⟩ := hx k
      exact ⟨a * y, mul_mem a.2 hy, by
        rw [Pi.smul_apply, e, Subalgebra.smul_def, smul_eq_mul, mul_left_comm]⟩
  · intro h
    choose y hy e using h
    have hv : v = ∑ k, (⟨y k, hy k⟩ : regularAtZero) • (d k • (Pi.single k 1 : ι → RatFunc ℚ)) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [Subalgebra.smul_def, e j, mul_comm]
      · intro k _ hk
        simp [hk.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hv]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- The value of a linear form on the image of a vector under a matrix, in coordinates. -/
theorem apply_mulVec_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Module.Dual (RatFunc ℚ) (ι → RatFunc ℚ)) (M : Matrix ι ι (RatFunc ℚ))
    (v : ι → RatFunc ℚ) :
    f (M *ᵥ v) = ∑ k, ∑ l, f (Pi.single k 1) * v l * M k l := by
  have h : M *ᵥ v = ∑ k, (M *ᵥ v) k • (Pi.single k 1 : ι → RatFunc ℚ) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- A matrix coefficient `x ↦ f (x v)` of the Weyl module of highest weight `n` is the
combination of the `weylCoeff ⟨n, k, l⟩` with the coefficients `f (e_k) * v l`. -/
theorem eq_sum_smul_weylCoeff (n : ℕ)
    (f : Module.Dual (RatFunc ℚ) (Fin (n + 1) → RatFunc ℚ)) (v : Fin (n + 1) → RatFunc ℚ)
    (φ : Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ)))
    (hφ : ∀ x, φ x = f (genericWeylRep n x *ᵥ v)) :
    φ = ∑ k, ∑ l, (f (Pi.single k 1) * v l) • weylCoeff ⟨n, k, l⟩ := by
  refine LinearMap.ext fun x => ?_
  rw [hφ, apply_mulVec_eq_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.sum_apply]
  rfl

/-- A matrix coefficient `x ↦ f (x v)` of the Weyl module of highest weight `n` lies in the
lattice of the matrix coefficients when the values `f (e_k)` are regular at `q = 0` and the
coordinates `v l` lie in `q ^ (l (n - l)) A₀`. -/
theorem mem_weylLattice_of_forall (n : ℕ)
    (f : Module.Dual (RatFunc ℚ) (Fin (n + 1) → RatFunc ℚ)) (v : Fin (n + 1) → RatFunc ℚ)
    (hf : ∀ k, f (Pi.single k 1) ∈ regularAtZero)
    (hv : ∀ l : Fin (n + 1), ∃ y ∈ regularAtZero,
      v l = RatFunc.X ^ ((l : ℕ) * (n - (l : ℕ))) * y)
    (φ : Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ)))
    (hφ : ∀ x, φ x = f (genericWeylRep n x *ᵥ v)) : φ ∈ weylLattice := by
  rw [eq_sum_smul_weylCoeff n f v φ hφ]
  refine Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ => ?_
  obtain ⟨y, hy, e⟩ := hv l
  have h : (f (Pi.single k 1) * v l) • weylCoeff ⟨n, k, l⟩ =
      (⟨f (Pi.single k 1) * y, mul_mem (hf k) hy⟩ : regularAtZero) •
        ((RatFunc.X : RatFunc ℚ) ^ ((l : ℕ) * (n - (l : ℕ))) • weylCoeff ⟨n, k, l⟩) := by
    rw [Subalgebra.smul_def, smul_smul, e]
    congr 1
    ring
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨n, k, l⟩, rfl⟩)

/-- The coefficients of an element of the lattice of the matrix coefficients: the coefficient of
`weylCoeff ⟨n, k, l⟩` lies in `q ^ (l (n - l)) A₀`. -/
theorem coeff_of_linearCombination_mem_weylLattice {g : WeylIndex →₀ RatFunc ℚ}
    (h : Finsupp.linearCombination (RatFunc ℚ) weylCoeff g ∈ weylLattice) (t : WeylIndex) :
    ∃ y ∈ regularAtZero, g t = RatFunc.X ^ ((t.2.2 : ℕ) * (t.1 - (t.2.2 : ℕ))) * y := by
  obtain ⟨g', hg', e⟩ := exists_finsupp_of_mem_weylLattice h
  rw [← linearIndependent_weylCoeff e]
  exact hg' t

/-- The coefficients of an element of `q L`, for `L` the lattice of the matrix coefficients: the
coefficient of `weylCoeff ⟨n, k, l⟩` lies in `q ^ (l (n - l) + 1) A₀`. -/
theorem coeff_of_linearCombination_mem_X_smul_weylLattice {g : WeylIndex →₀ RatFunc ℚ}
    (h : Finsupp.linearCombination (RatFunc ℚ) weylCoeff g ∈
      (RatFunc.X : RatFunc ℚ) • weylLattice) (t : WeylIndex) :
    ∃ y ∈ regularAtZero,
      g t = RatFunc.X * (RatFunc.X ^ ((t.2.2 : ℕ) * (t.1 - (t.2.2 : ℕ))) * y) := by
  rw [mem_X_smul_iff, ← map_smul] at h
  obtain ⟨y, hy, e⟩ := coeff_of_linearCombination_mem_weylLattice h t
  refine ⟨y, hy, ?_⟩
  rw [← e, Finsupp.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ RatFunc.X_ne_zero]

end QuantumSlTwo

end QuantumGroup
