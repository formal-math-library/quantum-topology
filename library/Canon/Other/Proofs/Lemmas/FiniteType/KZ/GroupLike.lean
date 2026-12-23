import Canon.Other.Proofs.FiniteType.Associator.Series
import Canon.Other.Proofs.Lemmas.FiniteType.Series.GroupLike
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.PhiProduct
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Regularisation
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Truncation

/-!
# The KZ series is group-like

A series which evaluates to the KZ associator at all nilpotent arguments is group-like, because
the associator of a sum of commuting pairs is the product of the associators. Its coefficients
are then the regularisation of those of the convergent words.
-/

noncomputable section

namespace Canon.FreeSeries

open GradedCompletion Finset

section Truncated

variable {R : Type*} [CommRing R] {X : Type*} [Fintype X] {B : Type*} [Ring B] [Algebra R B]

omit [Fintype X] in
theorem component_prod_map_var (w : List X) (j : ℕ) :
    component j ((w.map (var (R := R))).prod) = if j = w.length then wordProd w else 0 := by
  induction w generalizing j with
  | nil => simp [component_one, wordProd]
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, component_mul]
    rcases j with _ | j
    · simp [component_var]
    · rw [Finset.sum_eq_single (1, j)]
      · simp [component_var, ih, wordProd]
      · rintro ⟨p, q⟩ hp hne
        have : p ≠ 1 := fun h => hne (by simp [Finset.mem_antidiagonal] at hp; simp; omega)
        simp [component_var, this]
      · simp [add_comm]

/-- A map of series that kills degree `n` is a finite sum over words. -/
theorem algHom_eq_sum {n : ℕ} {π : FreeSeries R X →ₐ[R] B}
    (hπ : ∀ z, z ∈ degreeGE n → π z = 0) (Φ : FreeSeries R X) :
    π Φ = ∑ k ∈ range n, ∑ f : Fin k → X,
      coeff (List.ofFn f) Φ • (List.ofFn fun i => π (var (f i))).prod := by
  calc π Φ = π (∑ k ∈ range n, ∑ f : Fin k → X,
        coeff (List.ofFn f) Φ • ((List.ofFn f).map var).prod) := by
        refine map_eq_map_of_component_eq hπ fun j hj => ?_
        simp only [map_sum, map_smul, component_prod_map_var, List.length_ofFn]
        rw [Finset.sum_eq_single j]
        · simp [component_eq_sum]
        · intro k _ hk; simp [hk.symm]
        · simp [hj]
    _ = _ := by simp [map_list_prod, List.map_ofFn, Function.comp_def]

end Truncated

instance finite_pairGrading {R X : Type*} [CommRing R] [Finite X] (n : ℕ) :
    Module.Finite R (pairGrading R X n) :=
  Module.Finite.iff_fg.2 (Submodule.FG.pow (Submodule.fg_span
    ((Set.finite_range _).union (Set.finite_range _))) n)

end Canon.FreeSeries

namespace Canon.FiniteType.KZ

open FreeSeries GradedCompletion Finset NilpotentODE

/-- `c` gives the value of the KZ associator at every pair of nilpotent elements. -/
def EvaluatesPhi (c : List (Fin 2) → ℂ) : Prop :=
  ∀ ⦃𝔸 : Type⦄ [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] ⦃I : Submodule ℂ 𝔸⦄
    ⦃n : ℕ⦄ ⦃A B : 𝔸⦄, IsNilpotentSpace I n → A ∈ I → B ∈ I →
      phi A B = ∑ k ∈ range n, ∑ f : Fin k → Fin 2,
        c (List.ofFn f) • (List.ofFn fun i => ![A, B] (f i)).prod

theorem EvaluatesPhi.isGroupLike {c : List (Fin 2) → ℂ} (hc : EvaluatesPhi c) (h0 : c [] = 1) :
    IsGroupLike (ofCoeff c : FreeSeries ℂ (Fin 2)) := by
  set Φ : FreeSeries ℂ (Fin 2) := ofCoeff c
  refine (isGroupLike_iff Φ).2
    ⟨by simp [component_eq_sum, Φ, h0, wordProd], GradedCompletion.ext fun j => ?_⟩
  set n := j + 1
  obtain ⟨N, π, hπ⟩ := exists_truncation (pairGrading ℂ (Fin 2)) n
  refine (hπ _ _).1 ?_ j (Nat.lt_succ_self j)
  have hπ0 : ∀ z ∈ degreeGE n, π z = 0 := fun z hz => by
    rw [← map_zero π]
    exact (hπ z 0).2 fun i hi => by rw [hz i hi, map_zero]
  set I : Submodule ℂ _ := (degreeGE 1 : Submodule ℂ
    (gradedCompletion (pairGrading ℂ (Fin 2)))).map π.toLinearMap
  have hI : IsNilpotentSpace I n := by
    refine ⟨Submodule.mul_le.2 ?_, map_degreeGE_one_pow_eq_bot hπ0⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x * y, fun i hi => mul_mem_degreeGE hx hy i (by omega), map_mul π x y⟩
  have key : ∀ (F : FreeSeries ℂ (Fin 2) →ₐ[ℂ] gradedCompletion (pairGrading ℂ (Fin 2))),
      (∀ z ∈ degreeGE n, F z ∈ degreeGE n) → (∀ i, π (F (var i)) ∈ I) →
        π (F Φ) = phi (π (F (var 0))) (π (F (var 1))) := by
    intro F hF hI'
    rw [hc hI (hI' 0) (hI' 1)]
    refine (algHom_eq_sum (π := π.comp F) (fun z hz => hπ0 _ (hF z hz)) Φ).trans
      (sum_congr rfl fun k _ => sum_congr rfl fun f _ => ?_)
    rw [coeff_ofCoeff]
    congr 3
    funext i
    match f i with
    | 0 => rfl
    | 1 => rfl
  have hmem : ∀ (F : FreeSeries ℂ (Fin 2) →ₐ[ℂ] gradedCompletion (pairGrading ℂ (Fin 2))),
      (∀ z m, component m z = 0 → component m (F z) = 0) →
        (∀ z ∈ degreeGE n, F z ∈ degreeGE n) ∧ ∀ i, π (F (var i)) ∈ I := fun F hF =>
    ⟨fun z hz i hi => hF z i (hz i hi), fun i => Submodule.mem_map_of_mem
      (mem_degreeGE_one.2 (hF _ 0 (component_zero_var i)))⟩
  obtain ⟨hl, hl'⟩ := hmem leftCopy fun z m h => by simp [leftCopy, h]
  obtain ⟨hr, hr'⟩ := hmem rightCopy fun z m h => by simp [rightCopy, h]
  obtain ⟨hs, hs'⟩ := hmem seriesCoproduct fun z m h => by simp [seriesCoproduct, h]
  have hadd : ∀ i, π (seriesCoproduct (var i)) = π (leftCopy (var i)) + π (rightCopy (var i)) := by
    intro i
    rw [← map_add]
    refine congrArg π (GradedCompletion.ext fun m => ?_)
    simp only [seriesCoproduct, leftCopy, rightCopy, component_map, map_add, component_var]
    split_ifs <;> simp [freeCoproduct]
  have hcomm : ∀ i k, Commute (π (leftCopy (var i))) (π (rightCopy (var k))) := fun i k =>
    (commute_leftCopy_rightCopy _ _).map π
  rw [map_mul, key _ hs hs', key _ hl hl', key _ hr hr', hadd, hadd]
  exact phi_add_commuting hI (hl' 0) (hl' 1) (hr' 0) (hr' 1) (hcomm 0 0) (hcomm 0 1) (hcomm 1 0)
    (hcomm 1 1)

/-- The coefficients of the associator are those of Le and Murakami. -/
theorem EvaluatesPhi.eq_coeff {c : List (Fin 2) → ℂ} (hc : EvaluatesPhi c)
    (h1 : ∀ i, c [i] = 0)
    (hconv : ∀ u, IsConvergent u →
      c u = (-1 : ℂ) ^ u.count 1 * (multipleZeta (zetaArgs u) : ℂ)) (v : List (Fin 2)) :
    c v = coeff v := by
  have h0 : c [] = 1 := by
    rw [hconv [] (by decide)]
    have : multipleZeta [] = 1 := by
      rw [multipleZeta, tsum_eq_single ⟨fun i => i.elim0, fun i => i.elim0⟩ fun k hk =>
        absurd (Subtype.ext (funext fun i => i.elim0)) hk]
      exact Fin.prod_univ_zero _
    simp [zetaArgs, zetaArgsAux, this]
  have h := coeff_eq_sum_regularised (hc.isGroupLike h0) (fun i => by simp [h1]) v
  rw [FreeSeries.coeff_ofCoeff] at h
  rw [h, coeff]
  refine sum_congr rfl fun u _ => ?_
  rw [FreeSeries.coeff_ofCoeff]
  split_ifs with hu
  · rw [hconv _ hu]
  · rfl

end Canon.FiniteType.KZ

namespace Canon.FreeSeries

open GradedCompletion Finset TensorProduct

/-- Scaling the variables of a group-like series keeps it group-like. -/
theorem IsGroupLike.scale {R : Type*} [CommRing R] {X : Type*} [Fintype X] {c : List X → R}
    (h : IsGroupLike (ofCoeff c : FreeSeries R X)) (r : R) :
    IsGroupLike (ofCoeff fun w => r ^ w.length * c w : FreeSeries R X) := by
  have hk : ∀ k, component k (ofCoeff fun w => r ^ w.length * c w : FreeSeries R X) =
      r ^ k • component k (ofCoeff c : FreeSeries R X) := fun k => by
    simp [component_eq_sum, mul_smul, Finset.smul_sum]
  refine ⟨by simpa [hk] using h.1, fun n => ?_⟩
  rw [hk, map_smul, h.2, Finset.smul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [hk, hk, TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    smul_smul, ← pow_add, add_comm, mem_antidiagonal.1 hp]

end Canon.FreeSeries

namespace Canon.FiniteType

/-- The KZ series is group-like when the coefficients of the KZ associator are. -/
theorem isGroupLike_kzSeries_of (h : FreeSeries.IsGroupLike
    (FreeSeries.ofCoeff KZ.coeff : FreeSeries ℂ (Fin 2))) : FreeSeries.IsGroupLike kzSeries := by
  have hc : (fun w : List (Fin 2) => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ^ w.length * KZ.coeff w) =
      fun w => KZ.coeff w / (2 * (Real.pi : ℂ) * Complex.I) ^ w.length :=
    funext fun w => by rw [inv_pow, div_eq_inv_mul]
  rw [kzSeries, ← hc]
  exact h.scale _

/-- The coefficients of the KZ associator are group-like, given values at the letters and at the
convergent words. -/
theorem KZ.EvaluatesPhi.isGroupLike_coeff {c : List (Fin 2) → ℂ} (hc : KZ.EvaluatesPhi c)
    (h1 : ∀ i, c [i] = 0)
    (hconv : ∀ u, KZ.IsConvergent u →
      c u = (-1 : ℂ) ^ u.count 1 * (multipleZeta (KZ.zetaArgs u) : ℂ))
    (h0 : c [] = 1) : FreeSeries.IsGroupLike kzSeries :=
  isGroupLike_kzSeries_of (funext (hc.eq_coeff h1 hconv) ▸ hc.isGroupLike h0)

end Canon.FiniteType
