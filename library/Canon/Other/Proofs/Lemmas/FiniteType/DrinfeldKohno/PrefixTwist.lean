import Canon.Other.Proofs.Lemmas.Algebra.EigenInterpolation
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FullTwist
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Spectrum
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.DoubleCrossing

/-!
# The full twist of the first places on highest vectors

For the standard Casimir tensor the full twist of the first `m` places is the exponential of half
a difference of Casimir operators, so on a highest vector of their block with Casimir values at
the places it is a scalar. Where these scalars separate the weights, an interpolation polynomial
in the full twist keeps the highest vectors of one weight and kills the others.

## Main results

* `Canon.FiniteType.KZ.innerSum_apply_of_highest`: the sum of the chords of a block on a highest
  vector.
* `Canon.FiniteType.KZ.prod_doubleCrossing_apply_of_highest`: the full twist on a highest vector.
* `Canon.FiniteType.KZ.coeff_prod_doubleCrossing_exchange_apply`: the same at a formal parameter.
* `Canon.FiniteType.KZ.interpolationProjection_prod_doubleCrossing_apply`: the projection on the
  highest vectors of one weight.
-/

open scoped TensorProduct
open Set

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Canon.Jet.completeSpace_matrix

noncomputable section

namespace Canon.FiniteType.KZ

open LinearExpansion (mat)

open SerreAlgebra

/-- The exponential of an operator acts on an eigenvector by the exponential of the eigenvalue. -/
theorem endExp_apply_of_eq_smul {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {A : Module.End ℂ W} {v : W} {r : ℂ} (h : A v = r • v) : endExp A v = Complex.exp r • v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℂ hv
  have hX : φ.smulRight v * (r • 1) = A * φ.smulRight v := LinearMap.ext fun x => by
    simp [Module.End.mul_apply, h, smul_smul, mul_comm]
  have hs : endExp (r • 1 : Module.End ℂ W) = Complex.exp r • 1 := by
    rw [endExp, map_smul, map_one, ← Algebra.algebraMap_eq_smul_one, Matrix.algebraMap_eq_diagonal,
      Matrix.exp_diagonal]
    refine (mat W).injective ?_
    rw [AlgEquiv.apply_symm_apply, map_smul, map_one, ← Algebra.algebraMap_eq_smul_one,
      Matrix.algebraMap_eq_diagonal]
    congr 1
    funext i
    simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  have e := LinearMap.congr_fun (endExp_intertwine hX) v
  rw [hs] at e
  simp only [Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
    LinearMap.smulRight_apply, map_smul, smul_smul] at e
  refine smul_right_injective W hφ ?_
  simpa [smul_smul, mul_comm] using e.symm

/-- Exponentials at a parameter outside `πiℚ` separate the rational numbers. -/
theorem exp_mul_ratCast_injective {ℏ : ℂ} (hℏ : ∀ r : ℚ, ℏ ≠ Real.pi * Complex.I * r) :
    Function.Injective fun r : ℚ => Complex.exp (ℏ * r) := fun r s e => by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  by_contra hne
  have hne' : (r : ℂ) - s ≠ 0 := sub_ne_zero.2 fun h => hne (by exact_mod_cast h)
  refine hℏ ((2 * k : ℤ) / (r - s)) ?_
  push_cast
  field_simp
  linear_combination hk

section Formal

open BraidedPair EnvelopingPower

universe u

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type u} [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] {n : ℕ} {t : g ⊗[ℂ] g}

/-- At a formal parameter the product of the double crossings of the first `m` places is the
exponential series of the sum of their chords. -/
theorem prod_doubleCrossing_exchange (ht : IsQuasitriangularTensor t)
    {Φ : (PowerSeries (EnvelopingPower ℂ g 3))ˣ} {R : (PowerSeries (EnvelopingPower ℂ g 2))ˣ}
    (h : IsHexagonPair R Φ) (hR : R.val = halfExp t)
    {B : ℕ → PowerSeries (Module.End ℂ (⨂[ℂ] _ : Fin n, V))}
    (hB : ∀ (i : ℕ) (h : i < n - 1),
      B i = PowerSeries.C (exchange V (⟨i, h⟩ : Fin (n - 1))) *
        seriesAction V n (bracketedExchange Φ R n i).val) :
    ∀ m ≤ n, ((List.range m).map (doubleCrossing B)).prod = expOf (k := ℂ)
      ((2 : ℂ) • innerSum V t ({a | (a : ℕ) < m} : Finset (Fin n)))
  | 0, _ => PowerSeries.ext fun N => by
    rcases N with - | N <;> simp [innerSum, expOf, zero_pow]
  | m + 1, hm => by
    have eI : ({a | (a : ℕ) < m} : Finset (Fin n)) = Finset.Iio (⟨m, hm⟩ : Fin n) := by
      ext a; simp [Fin.lt_def]
    have eS : ({a | (a : ℕ) < m + 1} : Finset (Fin n)) =
        insert (⟨m, hm⟩ : Fin n) (Finset.Iio (⟨m, hm⟩ : Fin n)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_Iio,
        Fin.lt_def, Fin.ext_iff]
      omega
    have hc : Commute (innerSum V t (Finset.Iio (⟨m, hm⟩ : Fin n)))
        (blockSum V t (Finset.Iio (⟨m, hm⟩ : Fin n)) {⟨m, hm⟩}) :=
      Commute.sum_left _ _ _ fun a ha => Commute.sum_left _ _ _ fun b hb =>
        commute_chord_blockSum ht ha (Finset.mem_filter.1 hb).1 (by simp)
    have eX : placeAction g V ((∑ a ∈ Finset.Iio (⟨m, hm⟩ : Fin n), placeTwo (k := ℂ) a ⟨m, hm⟩ t) +
          ∑ a ∈ Finset.Iio (⟨m, hm⟩ : Fin n), placeTwo (k := ℂ) a ⟨m, hm⟩ t) =
        (2 : ℂ) • blockSum V t (Finset.Iio (⟨m, hm⟩ : Fin n)) {⟨m, hm⟩} := by
      rw [two_smul, map_add, map_sum, blockSum]
      simp only [Finset.sum_singleton]
      exact congrArg (fun x => x + x) (Finset.sum_congr rfl fun a ha => by
        rw [chord, if_neg (Finset.mem_Iio.1 ha).ne])
    rw [List.range_succ, List.map_append, List.prod_append,
      prod_doubleCrossing_exchange ht h hR hB m (by omega), List.map_singleton, List.prod_singleton,
      show doubleCrossing B m = doubleCrossing B (⟨m, hm⟩ : Fin n) from rfl,
      doubleCrossing_exchange Φ R hB _ (Fin.is_lt _), h.crossedBlock_val ht hR, eI, eS,
      innerSum_insert fun a ha => by simpa using ha, smul_add,
      expOf_add ((hc.smul_left (2 : ℂ)).smul_right (2 : ℂ))]
    congr 1
    refine PowerSeries.ext fun N => ?_
    rw [coeff_seriesAction, expOf, expOf, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_smul,
      map_pow, eX]

end Formal

variable {I : Type} [DecidableEq I] [Fintype I] {D : CartanDatum I} {V : Type} [AddCommGroup V]
  [Module ℂ V] [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V]
  [FiniteDimensional ℂ V] {n : ℕ} {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ} {v : ⨂[ℂ] _ : Fin n, V}
  {μ : I → ℤ} {c : Fin n → ℚ}

omit [FiniteDimensional ℂ V] in
/-- On a highest vector of a block with Casimir values at its places the sum of the chords of the
block is half the difference of the Casimir values. -/
theorem innerSum_apply_of_highest (hD : D.IsFiniteType) (ht : IsStandardCasimir D t)
    (S : Finset (Fin n))
    (hμ : ∀ i, blockLie D V S (genH ℂ (Matrix.of D.a) i) v = (μ i : ℂ) • v)
    (hE : ∀ i, blockLie D V S (genE ℂ (Matrix.of D.a) i) v = 0)
    (hc : ∀ a ∈ S, actProduct (placeLie (D.lieAlgebra ℂ) V a) t v = (c a : ℂ) • v) :
    innerSum V t S v = (((D.casimirValue μ - ∑ a ∈ S, c a) / 2 : ℚ) : ℂ) • v := by
  rw [innerSum_eq hD ht, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.sum_apply,
    (standardCasimir_spec hD ht).2.2 _ _ v μ hμ hE, Finset.sum_congr rfl hc, ← Finset.sum_smul,
    ← sub_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- The full twist of the first `m` places on a highest vector of their block. -/
theorem prod_doubleCrossing_apply_of_highest (hD : D.IsFiniteType) (ht : IsStandardCasimir D t)
    (hq : IsQuasitriangularTensor t) {ℏ : ℂ} (hℏ : ℏ ∈ braidDomain V n t)
    {B : ℕ → Module.End ℂ (⨂[ℂ] _ : Fin n, V)}
    (hB : ∀ (i : ℕ) (h : i < n - 1), B i = assocBraid V t ⟨i, h⟩ ℏ) {m : ℕ} (hm : m ≤ n)
    (hμ : ∀ i, blockLie D V ({a | (a : ℕ) < m} : Finset (Fin n))
      (genH ℂ (Matrix.of D.a) i) v = (μ i : ℂ) • v)
    (hE : ∀ i, blockLie D V ({a | (a : ℕ) < m} : Finset (Fin n))
      (genE ℂ (Matrix.of D.a) i) v = 0)
    (hc : ∀ a : Fin n, (a : ℕ) < m →
      actProduct (placeLie (D.lieAlgebra ℂ) V a) t v = (c a : ℂ) • v) :
    ((List.range m).map (doubleCrossing B)).prod v = Complex.exp (ℏ *
      (((D.casimirValue μ - ∑ a ∈ ({a | (a : ℕ) < m} : Finset (Fin n)), c a) / 2 : ℚ) : ℂ)) • v :=
          by
  rw [prod_doubleCrossing_assocBraid hq hℏ hB m hm]
  refine endExp_apply_of_eq_smul ?_
  rw [LinearMap.smul_apply,
    innerSum_apply_of_highest hD ht _ hμ hE fun a ha => hc a (Finset.mem_filter.1 ha).2,
    smul_smul]

omit [FiniteDimensional ℂ V] in
/-- At a formal parameter the full twist of the first `m` places acts on a highest vector of their
block by an exponential series. -/
theorem coeff_prod_doubleCrossing_exchange_apply (hD : D.IsFiniteType)
    (ht : IsStandardCasimir D t) (hq : IsQuasitriangularTensor t)
    {Φ : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 3))ˣ}
    {R : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2))ˣ} (h : IsHexagonPair R Φ)
    (hR : R.val = halfExp t) {B : ℕ → PowerSeries (Module.End ℂ (⨂[ℂ] _ : Fin n, V))}
    (hB : ∀ (i : ℕ) (h : i < n - 1),
      B i = PowerSeries.C (exchange V (⟨i, h⟩ : Fin (n - 1))) *
        seriesAction V n (bracketedExchange Φ R n i).val) {m : ℕ} (hm : m ≤ n)
    (hμ : ∀ i, blockLie D V ({a | (a : ℕ) < m} : Finset (Fin n))
      (genH ℂ (Matrix.of D.a) i) v = (μ i : ℂ) • v)
    (hE : ∀ i, blockLie D V ({a | (a : ℕ) < m} : Finset (Fin n))
      (genE ℂ (Matrix.of D.a) i) v = 0)
    (hc : ∀ a : Fin n, (a : ℕ) < m →
      actProduct (placeLie (D.lieAlgebra ℂ) V a) t v = (c a : ℂ) • v) (N : ℕ) :
    PowerSeries.coeff N ((List.range m).map (doubleCrossing B)).prod v =
      ((((D.casimirValue μ - ∑ a ∈ ({a | (a : ℕ) < m} : Finset (Fin n)), c a) / 2) ^ N /
        N.factorial : ℚ) : ℂ) • v := by
  have hr := innerSum_apply_of_highest hD ht ({a | (a : ℕ) < m} : Finset (Fin n)) hμ hE
    fun a ha => hc a (Finset.mem_filter.1 ha).2
  rw [prod_doubleCrossing_exchange hq h hR hB m hm, BraidedPair.expOf, PowerSeries.coeff_mk,
    LinearMap.smul_apply]
  generalize (D.casimirValue μ - ∑ a ∈ ({a | (a : ℕ) < m} : Finset (Fin n)), c a) / 2 = r at hr ⊢
  have hp : ∀ N : ℕ, (((2 : ℂ) • innerSum V t ({a | (a : ℕ) < m} : Finset (Fin n))) ^ N) v =
      ((2 : ℂ) * r) ^ N • v := fun N => by
    induction N with
    | zero => simp
    | succ N ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, LinearMap.smul_apply, hr,
        smul_smul, smul_smul]; congr 1; ring
  rw [hp, smul_smul, eq_ratCast, mul_pow, div_pow]
  congr 1
  push_cast
  field_simp
  rw [one_pow, one_mul]

/-- Where the Casimir values at `l + μ` are distinct for the finitely many weights `μ`, the
interpolation polynomials in the full twist of the first `m` places, after operators that fix the
Casimir values at the places, keep the highest vectors of weight `l + ν` and kill the others. -/
theorem interpolationProjection_prod_doubleCrossing_apply (hD : D.IsFiniteType)
    (ht : IsStandardCasimir D t) (hq : IsQuasitriangularTensor t) {ℏ : ℂ}
    (hℏ : ℏ ∈ braidDomain V n t) (hℏ' : ∀ r : ℚ, ℏ ≠ Real.pi * Complex.I * r)
    {B : ℕ → Module.End ℂ (⨂[ℂ] _ : Fin n, V)}
    (hB : ∀ (i : ℕ) (h : i < n - 1), B i = assocBraid V t ⟨i, h⟩ ℏ) {m : ℕ} (hm : m ≤ n)
    {R : Type*} [Fintype R] {e : R → Module.End ℂ (⨂[ℂ] _ : Fin n, V)} {d : R → Fin n → ℚ}
    {l : I → ℤ} {s : Finset (I → ℤ)}
    (hs : Set.InjOn (fun μ => D.casimirValue (l + μ)) s) {ν : I → ℤ} (hμs : μ ∈ s)
    (hsum : ∑ r, e r v = v)
    (hμ : ∀ r i, blockLie D V ({a | (a : ℕ) < m} : Finset (Fin n))
      (genH ℂ (Matrix.of D.a) i) (e r v) = ((l + μ) i : ℂ) • e r v)
    (hE : ∀ r i, blockLie D V ({a | (a : ℕ) < m} : Finset (Fin n))
      (genE ℂ (Matrix.of D.a) i) (e r v) = 0)
    (hd : ∀ r (a : Fin n), (a : ℕ) < m →
      actProduct (placeLie (D.lieAlgebra ℂ) V a) t (e r v) = (d r a : ℂ) • e r v) :
    interpolationProjection s (fun r μ => Complex.exp (ℏ * (((D.casimirValue (l + μ) -
        ∑ a ∈ ({a | (a : ℕ) < m} : Finset (Fin n)), d r a) / 2 : ℚ) : ℂ)))
      ((List.range m).map (doubleCrossing B)).prod e ν v = if μ = ν then v else 0 :=
  interpolationProjection_apply (fun r x hx y hy h => hs hx hy (by
      simpa using exp_mul_ratCast_injective hℏ' h))
    hμs hsum fun r => prod_doubleCrossing_apply_of_highest hD ht hq hℏ hB hm (hμ r) (hE r) (hd r)

end Canon.FiniteType.KZ

end
