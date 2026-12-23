import Canon.Lemmas.QuantumGroup.ClusterRealisation.HahnDilog
import Canon.Lemmas.QuantumGroup.TypeAStraightening.PathSums

/-!
# The factorisation in the completed quantum torus

The monomials of a quantum torus, placed at their degree, give the algebra map `torusToHahn` into
the completion. Under it the factors of the product over root vectors are the quantum
dilogarithms of the images of `-(c ^ d (rootVec E * rootVec F))` for the path sums `E`, `F` in
the torus itself, and this product is that of the dilogarithms of the monomials of the pairs of
exponents of a common node.

## Main results

* `coeff_ofPowerSeries_dilog`: the coefficients of a quantum dilogarithm through partial sums of
  powers in the completion.
* `ofPowerSeries_rootArg`: the argument of a root factor.
* `prod_rootFactor_eq`: the factorisation.
-/

open PowerSeries NoncommutativeDilog QuantumGroup.TypeAStraightening Skein

namespace QuasiRFactorisation

variable {k : Type*} [Field k]

/-- The power series as Hahn series, as an algebra map. -/
noncomputable def ofPowerSeriesAlgHom (A : Type*) [Ring A] [Algebra k A] :
    PowerSeries A →ₐ[k] HahnSeries ℤ A where
  __ := HahnSeries.ofPowerSeries ℤ A
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    show HahnSeries.ofPowerSeries ℤ A (c • 1) = _
    rw [ofPowerSeries_smul, map_one]

/-- The underlying map of `ofPowerSeriesAlgHom`. -/
@[simp] theorem ofPowerSeriesAlgHom_apply {A : Type*} [Ring A] [Algebra k A] (x : PowerSeries A) :
    ofPowerSeriesAlgHom (k := k) A x = HahnSeries.ofPowerSeries ℤ A x := rfl

/-- The coefficients of a quantum dilogarithm are those of the partial sums of powers in the
completion. -/
theorem coeff_ofPowerSeries_dilog {A : Type*} [Ring A] [Algebra k A] (q : k) {x : PowerSeries A}
    (hx : constantCoeff x = 0) {n N : ℕ} (h : n < N) :
    (HahnSeries.ofPowerSeries ℤ A (dilog q x)).coeff n =
      (∑ j ∈ Finset.range N, dilogCoeff q j • HahnSeries.ofPowerSeries ℤ A x ^ j).coeff n := by
  rw [HahnSeries.ofPowerSeries_apply_coeff, coeff_dilog hx h,
    ← HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ), map_sum]
  simp only [ofPowerSeries_smul, map_pow]

variable (t : kˣ) {Λ : Type*} [AddCommGroup Λ] (ω : Λ →+ Λ →+ ℤ) (φ : Λ →+ ℤ)

/-- The algebra map from the quantum torus to its completion. -/
noncomputable def torusToHahn :
    QuantumTorus k t ω →ₐ[k] HahnSeries ℤ (QuantumTorus k t ω) :=
  QuantumTorus.lift (hahnMono t ω φ) hahnMono_mul
    (by rw [hahnMono, map_zero, QuantumTorus.e_zero, HahnSeries.single_zero_one])

/-- The path sums of a word of exponents in the torus. -/
noncomputable def torusFamily (l : List (ℕ × Λ)) (i : ℕ) : QuantumTorus k t ω :=
  ((l.filter fun p => p.1 = i).map fun p => QuantumTorus.e t ω p.2).sum

/-- The scalar attached to an interval in the argument of its factor. -/
noncomputable def rootScalar (q : k) (d : ℕ) : k :=
  (-q⁻¹ * ((q - q⁻¹) ^ 2)⁻¹) ^ d

variable {t ω φ}

/-- The completion map sends a generator to its monomial. -/
@[simp] theorem torusToHahn_e (a : Λ) :
    torusToHahn t ω φ (QuantumTorus.e t ω a) = hahnMono t ω φ a :=
  QuantumTorus.lift_e ..

/-- The path sums in the power series become those of the torus. -/
theorem ofPowerSeries_exponentFamily {l : List (ℕ × Λ)} (hl : ∀ p ∈ l, 0 < φ p.2) (i : ℕ) :
    HahnSeries.ofPowerSeries ℤ _ (exponentFamily t ω φ l i) =
      torusToHahn t ω φ (torusFamily t ω l i) := by
  rw [exponentFamily, wordFamily_apply, torusFamily, map_list_sum, map_list_sum, List.filter_map]
  simp only [List.map_map, Function.comp_def, torusToHahn_e]
  exact congrArg List.sum (List.map_congr_left fun p hp =>
    ofPowerSeries_gradedMonomial (hl p (List.mem_of_mem_filter hp)).le)

/-- The argument of a root factor, carried to the completion, is the image of the product of the
root vectors in the torus. -/
theorem ofPowerSeries_rootArg {lW lM : List (ℕ × Λ)} (hW : ∀ p ∈ lW, 0 < φ p.2)
    (hM : ∀ p ∈ lM, 0 < φ p.2) (q : k) (a d : ℕ) :
    HahnSeries.ofPowerSeries ℤ _ (-(rootVec q (exponentFamily t ω φ lW) a d *
        lowerRootVector q (fun j => -exponentFamily t ω φ lM j) a d)) =
      torusToHahn t ω φ (-(rootScalar q d • (rootVec q (torusFamily t ω lW) a d *
        rootVec q (fun j => -torusFamily t ω lM j) a d))) := by
  rw [lowerRootVector, mul_smul_comm, ← rootScalar]
  simp only [← ofPowerSeriesAlgHom_apply (k := k), map_neg, map_smul, map_mul, map_rootVec]
  simp only [ofPowerSeriesAlgHom_apply, ofPowerSeries_exponentFamily hW,
    ofPowerSeries_exponentFamily hM]

/-- The product over the intervals as the product of a list. -/
theorem theta_eq_prod {A : Type*} [Ring A] [Algebra k A] (q : k) (E F : ℕ → PowerSeries A)
    (n : ℕ) : theta q E F n = ((List.range n).flatMap fun a =>
      (List.range (n - a)).map fun d => rootFactor q E F a d).prod := by
  have row : ∀ a m, rowProd q E F a m =
      ((List.range m).map fun d => rootFactor q E F a d).prod := by
    intro a m
    induction m with
    | zero => rw [rowProd]; simp
    | succ m ih => rw [rowProd, ih, List.range_succ]; simp
  have up : ∀ m, thetaUpTo q E F n m = ((List.range m).flatMap fun a =>
      (List.range (n - a)).map fun d => rootFactor q E F a d).prod := by
    intro m
    induction m with
    | zero => rw [thetaUpTo]; simp
    | succ m ih => rw [thetaUpTo, ih, row, List.range_succ]; simp
  exact up n

/-- **The factorisation in the completion**: the product over the intervals, in lexicographic
order, of the factors of the root vectors is the product of the quantum dilogarithms of the
monomials of the pairs of exponents of a common node. -/
theorem prod_rootFactor_eq (hq : IsGeneric ((t : k) ^ 2)) (hω : ∀ a b, ω b a = -ω a b) {n : ℕ}
    {lW lM : List (ℕ × Λ)} (hW : IsExponentWord ω φ n lW) (hM : IsExponentWord ω φ n lM)
    (hWM : ∀ p ∈ lW, ∀ r ∈ lM, ω p.2 r.2 = 0) :
    ((List.range n).flatMap fun a => (List.range (n - a)).map fun d =>
        HahnSeries.ofPowerSeries ℤ (QuantumTorus k t ω) (rootFactor ((t : k) ^ 2)
          (exponentFamily t ω φ lW) (fun j => -exponentFamily t ω φ lM j) a d)).prod =
      (lM.flatMap fun r => (lW.filter fun p => p.1 = r.1).map fun p =>
        hahnDilog t ω φ (p.2 + r.2)).prod := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ (QuantumTorus k t ω))
    (theta_exponentWord hq hω hW hM hWM)
  rw [theta_eq_prod, map_list_prod, map_list_prod, List.map_flatMap, List.map_flatMap] at h
  simpa only [List.map_map, Function.comp_def, hahnDilog] using h

end QuasiRFactorisation
