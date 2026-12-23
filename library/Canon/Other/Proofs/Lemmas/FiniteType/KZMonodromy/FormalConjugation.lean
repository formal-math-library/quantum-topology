import Canon.Other.Proofs.FiniteType.Associator.Series
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.PlaceAction
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.ComplexIdentities
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.FormalExistence
import Canon.Other.Proofs.Lemmas.FiniteType.TopologicallyFreeBraiding

/-!
# The formal monodromy and the representation of the associator

The Taylor series of the bracketed crossings of the chords of a tensor are the exchange after the
bracketed exchange of the KZ associator and `exp (ℏt/2)`. So the formal monodromy of the
Knizhnik–Zamolodchikov equations is conjugated to the braid representation of the associator by
the Taylor series of the left conjugator.

## Main results

* `Canon.FiniteType.KZ.exists_conj_bracketedExchange`: the conjugation.
-/

open scoped TensorProduct
open Complex Set

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Canon.Jet.completeSpace_matrix

noncomputable section

namespace Canon.NilpotentODE

open IsInfinitesimalBraidFamily (merge)

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- The solution of the equation without coefficients is `1`. -/
theorem solution_zero (t : ℝ) : SimplePole.solution (0 : 𝔸) (fun _ => 0) t = 1 := by
  rw [SimplePole.solution, SimplePole.holomorphicPart, tsum_eq_single 0 fun m hm => ?_]
  · simp [SimplePole.coeff_zero, logExp]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    simp [SimplePole.coeff_succ]

/-- The left conjugator of the zero family is `1`. -/
theorem leftConjugator_zero : ∀ (n : ℕ) (x : Fin (n + 1) → ℝ),
    leftConjugator n (fun _ _ => (0 : 𝔸)) x = 1
  | 0, _ => rfl
  | n + 1, x => by
    have h₁ : merge (0 : Fin (n + 1)).predAbove (fun _ _ : Fin (n + 2) => (0 : 𝔸)) =
        fun _ _ => 0 := by funext a b; simp [merge]
    have h₂ : pairCoeff 0 (fun _ _ : Fin (n + 2) => (0 : 𝔸)) (leftCentre x) = fun _ => 0 := by
      funext j
      exact map_pairCoeff (0 : 𝔸 →ₗ[ℂ] 𝔸) 0 (fun _ _ : Fin (n + 2) => (0 : 𝔸)) (leftCentre x) j
    rw [leftConjugator, h₁, h₂, leftConjugator_zero n]
    simp [solution_zero]

/-- The Taylor series of the associators of two elements in either order are inverse. -/
theorem mk_taylor_complexPhi_swap_mul [CompleteSpace 𝔸] (A B : 𝔸) :
    PowerSeries.mk (Jet.taylor fun z : ℂ => SimplePole.complexPhi (z • B) (z • A)) *
      PowerSeries.mk (Jet.taylor fun z : ℂ => SimplePole.complexPhi (z • A) (z • B)) = 1 :=
  Jet.toeplitz_ext fun N => by
    rw [map_mul, map_one, Jet.toeplitz_mk_taylor, Jet.toeplitz_mk_taylor,
      SimplePole.jet_complexPhi, SimplePole.jet_complexPhi,
      phi_swap_mul_phi Jet.isNilpotentSpace_strictUpper (Jet.shift_mem A) (Jet.shift_mem B)]

/-- The Taylor series of a bracketed crossing is the product of those of its factors. -/
theorem mk_taylor_crossingAt [CompleteSpace 𝔸] {n : ℕ} (T : Fin (n + 1) → Fin (n + 1) → 𝔸)
    (e : 𝔸) (i : Fin n) :
    PowerSeries.mk (Jet.taylor (crossingAt T e i)) =
      PowerSeries.mk (Jet.taylor fun z : ℂ =>
            SimplePole.complexPhi (z • pairChord i T) (z • leftBlock T i)) *
          PowerSeries.C e *
          PowerSeries.mk (Jet.taylor fun z : ℂ =>
            NormedSpace.exp (z • (Real.pi * I : ℂ) • pairChord i T)) *
        PowerSeries.mk (Jet.taylor fun z : ℂ =>
          SimplePole.complexPhi (z • leftBlock T i) (z • pairChord i T)) := by
  have he := (SimplePole.differentiable_exp_smul
    ((Real.pi * I : ℂ) • pairChord i T)).analyticAt 0
  have hΦ₁ := SimplePole.analyticAt_complexPhi_smul (pairChord i T) (leftBlock T i)
  have hΦ₂ := SimplePole.analyticAt_complexPhi_smul (leftBlock T i) (pairChord i T)
  have hE : AnalyticAt ℂ
      (fun z : ℂ => e * NormedSpace.exp (z • (Real.pi * I : ℂ) • pairChord i T)) 0 :=
    analyticAt_const.fun_mul he
  unfold crossingAt
  rw [Jet.mk_taylor_mul (hΦ₁.fun_mul hE) hΦ₂, Jet.mk_taylor_mul hΦ₁ hE,
    Jet.mk_taylor_mul analyticAt_const he, Jet.mk_taylor_const]
  simp only [mul_assoc]

end Canon.NilpotentODE

namespace Canon.FiniteType

open EnvelopingPower

/-- A map of legs sends a placed tensor to the sum of its placements over the two legs. -/
theorem EnvelopingPower.legMap_placeTwo_eq_sum {k : Type*} [CommRing k] {g : Type*} [LieRing g]
    [LieAlgebra k g] {m n : ℕ} (f : Fin n → Option (Fin m)) (a b : Fin m) (s : g ⊗[k] g) :
    legMap f (placeTwo (k := k) a b s) =
      ∑ c with f c = some a, ∑ d with f d = some b, placeTwo c d s := by
  induction s with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib]
  | tmul x y =>
    rw [placeTwo_tmul, map_mul, legMap_apply_leg, legMap_apply_leg, Finset.sum_mul_sum]
    rfl

namespace KZ

open NilpotentODE
open LinearExpansion (mat)

universe u

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type u} [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] [FiniteDimensional ℂ V] {t : g ⊗[ℂ] g} {n m : ℕ}

variable (g V n) in
/-- The matrices of the action of `U(g)^{⊗n}`. -/
def placeMatrix : EnvelopingPower ℂ g n →ₐ[ℂ] PowerMatrix V n :=
  (mat _).toAlgHom.comp (placeAction g V)

/-- The matrix of an element is that of its action. -/
theorem placeMatrix_apply (u : EnvelopingPower ℂ g n) :
    placeMatrix g V n u = mat _ (placeAction g V u) := rfl

/-- A placed tensor acts as a multiple of the member of the family. -/
theorem placeMatrix_placeTwo (t : g ⊗[ℂ] g) {a b : Fin n} (h : a ≠ b) :
    placeMatrix g V n (placeTwo a b t) = (2 * Real.pi * I : ℂ) • rateFamily V t a b := by
  rw [rateFamily, smul_smul, mul_one_div_cancel two_pi_I_ne_zero, one_smul, chord, if_neg h]
  rfl

/-- The exchange carries a series in exchanged legs to the series. -/
theorem exchangeMatrix_mul_map_legMapSeries (i : Fin m) (h : (i : ℕ) + 1 < m + 1)
    (w : PowerSeries (EnvelopingPower ℂ g (m + 1))) :
    PowerSeries.C (exchangeMatrix V i) * PowerSeries.map (placeMatrix g V (m + 1)).toRingHom
        (legMapSeries (swapLeg (m + 1) i h) w) =
      PowerSeries.map (placeMatrix g V (m + 1)).toRingHom w *
        PowerSeries.C (exchangeMatrix V i) := by
  have hs : (fun j => (swapLeg (m + 1) i h j).bind (swapLeg (m + 1) i h)) = some :=
    funext fun j => by simp [swapLeg]
  ext1 k
  simp only [legMapSeries, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C,
    PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, placeMatrix_apply,
    exchangeMatrix, ← map_mul,
    exchange_mul_placeAction (n := m + 1) i h, legMap_legMap, hs, legMap_some_apply]

/-- The prefix legs of the first pair of the associator. -/
theorem placeMatrix_prefix_zero_one (t : g ⊗[ℂ] g) (i : Fin m) :
    placeMatrix g V (m + 1) (legMap (prefixLeg (m + 1) i) (placeTwo 0 1 t)) =
      (2 * Real.pi * I : ℂ) • leftBlock (rateFamily (n := m + 1) V t) i := by
  have h₀ : (Finset.univ.filter fun c => prefixLeg (m + 1) i c = some 0) =
      Finset.univ.filter (· < i.castSucc) := by
    ext c; rw [Finset.mem_filter, Finset.mem_filter]
    simp only [prefixLeg, Finset.mem_univ, true_and, Fin.lt_def,
      Fin.val_castSucc]
    split_ifs <;> simp_all
  have h₁ : (Finset.univ.filter fun c => prefixLeg (m + 1) i c = some 1) = {i.castSucc} := by
    ext c; rw [Finset.mem_filter]
    simp only [prefixLeg, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc]
    split_ifs <;> simp_all; omega
  rw [legMap_placeTwo_eq_sum, h₀, h₁, leftBlock, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun c hc => by
    rw [Finset.sum_singleton, placeMatrix_placeTwo t (ne_of_lt (Finset.mem_filter.1 hc).2)]

/-- The prefix legs of the last pair of the associator. -/
theorem placeMatrix_prefix_one_two (t : g ⊗[ℂ] g) (i : Fin m) :
    placeMatrix g V (m + 1) (legMap (prefixLeg (m + 1) i) (placeTwo 1 2 t)) =
      (2 * Real.pi * I : ℂ) • pairChord i (rateFamily (n := m + 1) V t) := by
  have h₁ : (Finset.univ.filter fun c => prefixLeg (m + 1) i c = some 1) = {i.castSucc} := by
    ext c; rw [Finset.mem_filter]
    simp only [prefixLeg, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc]
    split_ifs <;> simp_all; omega
  have h₂ : (Finset.univ.filter fun c => prefixLeg (m + 1) i c = some 2) = {i.succ} := by
    ext c; rw [Finset.mem_filter]
    simp only [prefixLeg, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff, Fin.val_succ]
    split_ifs <;> simp_all; omega
  rw [legMap_placeTwo_eq_sum, h₁, h₂, Finset.sum_singleton, Finset.sum_singleton,
    placeMatrix_placeTwo t (Fin.castSucc_lt_succ).ne]

/-- An algebra map on a word is the product of the values of the letters. -/
theorem algHom_wordProd {A : Type*} [Ring A] [Algebra ℂ A] (φ : FreeAlgebra ℂ (Fin 2) →ₐ[ℂ] A)
    (c : ℂ) (v : Fin 2 → A) (h : ∀ j, φ (FreeAlgebra.ι ℂ j) = c • v j) (w : List (Fin 2)) :
    φ (FreeSeries.wordProd w) = c ^ w.length • (w.map v).prod := by
  induction w with
  | nil => simp [FreeSeries.wordProd]
  | cons a w ih =>
    rw [FreeSeries.wordProd] at ih ⊢
    rw [List.map_cons, List.prod_cons, map_mul, ih, h, List.map_cons, List.prod_cons,
      List.length_cons, smul_mul_smul_comm, ← pow_succ']

/-- The action of the associator in the prefix legs is the Taylor series of the associator of the
block and the chord. -/
theorem map_legUnit_associatorAt (i : Fin m) {Φ : (PowerSeries (EnvelopingPower ℂ g 3))ˣ}
    (hΦ : Φ.val = associatorAt t kzSeries) :
    PowerSeries.map (placeMatrix g V (m + 1)).toRingHom (legUnit (prefixLeg (m + 1) i) Φ).val =
      PowerSeries.mk (Jet.taylor fun z : ℂ => SimplePole.complexPhi
        (z • leftBlock (rateFamily (n := m + 1) V t) i)
        (z • pairChord i (rateFamily (n := m + 1) V t))) := by
  ext1 k
  rw [coe_legUnit, legMapSeries, PowerSeries.coeff_map, PowerSeries.coeff_map, hΦ, associatorAt,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, SimplePole.taylor_complexPhi,
    FreeSeries.component_eq_sum]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h := algHom_wordProd ((placeMatrix g V (m + 1)).comp ((legMap (prefixLeg (m + 1) i)).comp
      (FreeAlgebra.lift ℂ ![placeTwo 0 1 t, placeTwo 1 2 t]))) (2 * Real.pi * I)
    ![leftBlock (rateFamily (n := m + 1) V t) i, pairChord i (rateFamily (n := m + 1) V t)]
    (fun j => by
      fin_cases j
      · simpa using placeMatrix_prefix_zero_one t i
      · simpa using placeMatrix_prefix_one_two t i) (List.ofFn f)
  simp only [AlgHom.comp_apply] at h
  rw [map_smul, map_smul, map_smul, h, smul_smul, List.length_ofFn, kzSeries,
    FreeSeries.coeff_ofCoeff, List.length_ofFn,
    div_mul_cancel₀ _ (pow_ne_zero k two_pi_I_ne_zero), List.map_ofFn]
  rfl

/-- The action of `exp (ℏt/2)` in the pair is the Taylor series of the exponential of the chord. -/
theorem map_legUnit_halfExp (i : Fin m) {E : (PowerSeries (EnvelopingPower ℂ g 2))ˣ}
    (hE : E.val = halfExp t) :
    PowerSeries.map (placeMatrix g V (m + 1)).toRingHom
        (legUnit (prefixLeg (m + 1) i) (legUnit ![none, some 0, some 1] E)).val =
      PowerSeries.mk (Jet.taylor fun z : ℂ =>
        NormedSpace.exp (z • (Real.pi * I : ℂ) • pairChord i (rateFamily (n := m + 1) V t))) := by
  ext1 k
  rw [coe_legUnit, coe_legUnit, legMapSeries, legMapSeries, PowerSeries.coeff_map,
    PowerSeries.coeff_map, PowerSeries.coeff_map, hE, halfExp, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk]
  refine Eq.trans ?_ (Jet.taylor_exp_smul _ k).symm
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, map_pow,
    (BraidedPair.legMap_placeTwo t).2.2.2.2, placeMatrix_prefix_one_two, smul_pow, smul_smul]
  congr 1
  rw [eq_ratCast, mul_pow, mul_pow]
  push_cast
  field_simp
  rw [← mul_pow, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_pow, one_mul, mul_pow]

/-- The Taylor series of the bracketed crossing of a pair is the exchange after the action of
the bracketed exchange of the KZ associator and `exp (ℏt/2)`. -/
theorem C_exchangeMatrix_mul_bracketedExchange (i : Fin m)
    {Φ : (PowerSeries (EnvelopingPower ℂ g 3))ˣ} (hΦ : Φ.val = associatorAt t kzSeries)
    {E : (PowerSeries (EnvelopingPower ℂ g 2))ˣ} (hE : E.val = halfExp t) :
    PowerSeries.C (exchangeMatrix V i) * PowerSeries.map (placeMatrix g V (m + 1)).toRingHom
        (bracketedExchange Φ E (m + 1) i).val =
      PowerSeries.mk (Jet.taylor
        (crossingAt (rateFamily (n := m + 1) V t) (exchangeMatrix V i) i)) := by
  set T := rateFamily (n := m + 1) V t
  set w := legUnit (prefixLeg (m + 1) i) Φ
  set ι := PowerSeries.map (placeMatrix g V (m + 1)).toRingHom
  have hw : ι w⁻¹.val = PowerSeries.mk (Jet.taylor fun z : ℂ =>
      SimplePole.complexPhi (z • pairChord i T) (z • leftBlock T i)) := by
    refine (left_inv_eq_right_inv (mk_taylor_complexPhi_swap_mul _ _) ?_).symm
    rw [← map_legUnit_associatorAt i hΦ, ← map_mul, Units.mul_inv, map_one]
  have hswap : legUnit (swapLeg (m + 1) i (by omega)) w =
      legUnit (prefixLeg (m + 1) i) (legUnit ![some 0, some 2, some 1] Φ) := by
    rw [legUnit_legUnit (f' := fun j => (swapLeg (m + 1) i (by omega) j).bind
      (prefixLeg (m + 1) i)) fun _ => rfl, legUnit_legUnit]
    intro j
    simp only [swapLeg, prefixLeg, Option.bind_some, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp_all
  rw [bracketedExchange, map_mul, map_mul, map_inv, ← hswap, ← map_inv, Units.val_mul,
    Units.val_mul, coe_legUnit, map_mul, map_mul, ← mul_assoc, ← mul_assoc,
    exchangeMatrix_mul_map_legMapSeries, hw, map_legUnit_halfExp i hE,
    map_legUnit_associatorAt i hΦ]
  exact (mk_taylor_crossingAt T (exchangeMatrix V i) i).symm

/-- The formal monodromy is conjugated to the representation of the associator by a series with
constant coefficient `1`: on a generator the latter is the exchange after the bracketed exchange of
the KZ associator and `exp (ℏt/2)`. -/
theorem exists_conj_bracketedExchange (ht : IsQuasitriangularTensor t)
    {ρ : BraidGroup n →*
      (Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)))ˣ}
    (hρ : IsFormalMonodromy t ρ) {Φ : (PowerSeries (EnvelopingPower ℂ g 3))ˣ}
    (hΦ : Φ.val = associatorAt t kzSeries) {E : (PowerSeries (EnvelopingPower ℂ g 2))ˣ}
    (hE : E.val = halfExp t) :
    ∃ C : ℕ → Module.End ℂ (⨂[ℂ] _ : Fin n, V), C 0 = 1 ∧ ∀ (i : Fin (n - 1)) (k : ℕ),
      ∑ p ∈ Finset.antidiagonal k, endCoeff (ρ (BraidGroup.σ i)).val p.1 * C p.2 =
        ∑ p ∈ Finset.antidiagonal k, C p.1 * (exchange V i *
          placeAction g V (PowerSeries.coeff p.2 (bracketedExchange Φ E n i).val)) := by
  obtain _ | m := n
  · exact ⟨fun _ => 1, rfl, fun i => i.elim0⟩
  set T := rateFamily (n := m + 1) V t
  set J := fun z : ℂ => leftConjugator m (fun a b => z • T a b) fun k => ((k : ℕ) : ℝ)
  refine ⟨fun k => (mat _).symm (Jet.taylor J k), ?_, fun (i : Fin m) k => ?_⟩
  · simp [Jet.taylor, J, leftConjugator_zero]
  obtain ⟨P, hP, eρ⟩ := hρ i
  obtain ⟨F, hF⟩ := exists_isHalfTurnExpansion T i
  have hser : endSeries V (m + 1) (ρ (BraidGroup.σ (n := m + 1) i)).val =
      halfTurnSeries (exchangeMatrix V i) F := by
    rw [eρ, hP.unique (isFormalTransport_expansion hF), ← endSeries_symm_halfTurnSeries,
      RingEquiv.apply_symm_apply]
  have hconj := halfTurnSeries_conj (isInfinitesimalBraidFamily_rateFamily ht) i
    (exchangeMatrix_mul_self i) (exchangeMatrix_rateFamily t i) hF
  set ι := PowerSeries.map (placeMatrix g V (m + 1)).toRingHom
  have hcross : PowerSeries.C (exchangeMatrix V i) * ι (bracketedExchange Φ E (m + 1) i).val =
      PowerSeries.mk (Jet.taylor (crossingAt T (exchangeMatrix V i) i)) :=
    C_exchangeMatrix_mul_bracketedExchange i hΦ hE
  rw [← hcross, ← hser] at hconj
  have hZ : ∀ q, (mat _).symm (PowerSeries.coeff q
      (PowerSeries.C (exchangeMatrix V i) * ι (bracketedExchange Φ E (m + 1) i).val)) =
        exchange V (n := m + 1) i *
          placeAction g V (PowerSeries.coeff q (bracketedExchange Φ E (m + 1) i).val) := fun q => by
    simp only [ι, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, map_mul, exchangeMatrix,
      placeMatrix_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.symm_apply_apply]
  generalize PowerSeries.C (exchangeMatrix V i) *
    ι (bracketedExchange Φ E (m + 1) i).val = Z at hconj hZ
  have := congrArg (fun A => (mat _).symm (PowerSeries.coeff k A)) hconj
  simp only [PowerSeries.coeff_mul, map_sum, map_mul, coeff_endSeries, PowerSeries.coeff_mk,
    AlgEquiv.symm_apply_apply] at this
  exact this.trans (Finset.sum_congr rfl fun p _ => by rw [hZ])

end KZ

end Canon.FiniteType

end
