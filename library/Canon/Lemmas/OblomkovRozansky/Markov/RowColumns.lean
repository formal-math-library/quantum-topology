/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Markov.RowSections

/-!
# Exact columns of the two covers of the row space

On each column the leading homology is, by the cohomology of the fibres over the charts of rank
`n + 1`, the image of the constants where the degree at the first entry of the torus is `0`, that of
the class of the fibres where it is `-(n + 2)`, and zero strictly between.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `OblomkovRozansky.Markov.IsRowClass.hasExactColumns_constant`: the constants.
* `OblomkovRozansky.Markov.IsRowClass.hasExactColumns_classFn`: the class of the fibres.
* `OblomkovRozansky.Markov.IsRowModel.exists_leadingOn_eq_of_middle`: the degrees between.
-/

noncomputable section

open Finset MatrixFactorization MatrixFactorization.BorelSpace MvPolynomial
open LocalizedCech LocalizedCech.WeightedModule

namespace OblomkovRozansky.Markov

variable {n : ℕ}

section Coefficient

variable {A : Type*} [CommRing A] {σ : Type*} [LinearOrder σ]
  {τ : Type*} [LinearOrder τ] {β : Type*} [LinearOrder β] (g : β → MvPolynomial σ A)
  {N : Finset β → Type*} [∀ J, AddCommGroup (N J)] [∀ J, Module (MvPolynomial σ A) (N J)]
  (φ : ∀ J, (Finset τ → MvPolynomial τ (MvPolynomial σ A)) →ₗ[MvPolynomial σ A] N J)
  [∀ J, IsLocalizedModule (Submonoid.powers (∏ b ∈ J, g b)) (φ J)] (e : σ ↪o β)
  (hge : ∀ i, ∃ u : A, IsUnit u ∧ g (e i) = C u * X i)

omit [LinearOrder τ] in
theorem fibreCoefficient_sub (x y : ∀ J, N J) (J : Finset σ) :
    fibreCoefficient g φ e hge (x - y) J =
      fibreCoefficient g φ e hge x J - fibreCoefficient g φ e hge y J := by
  simp [fibreCoefficient, fibreEvaluation, CechHomotopy.cochainMap_apply]

omit [LinearOrder τ] in
theorem fibreCoefficient_congr {x y : ∀ J, N J} {J : Finset σ}
    (h : x (J.map e.toEmbedding) = y (J.map e.toEmbedding)) :
    fibreCoefficient g φ e hge x J = fibreCoefficient g φ e hge y J := by
  simp [fibreCoefficient, fibreEvaluation, CechHomotopy.cochainMap_apply, h]

include hge in
omit [LinearOrder τ] in
/-- The coefficient at all exponents `-1` of a fraction with constant numerator. -/
theorem exists_mul_fibreCoefficient_eq [Fintype σ] :
    ∃ u : A, IsUnit u ∧ ∀ (x : ∀ J, N J) (p : Finset τ → MvPolynomial τ (MvPolynomial σ A))
      (r : A), (∏ b ∈ (univ : Finset σ).map e.toEmbedding, g b) •
          x (univ.map e.toEmbedding) = φ _ p → coeff 0 (p ∅) = C r →
        u * fibreCoefficient g φ e hge x univ (-LaurentCech.ones univ) = r := by
  obtain ⟨u, hu, hprod⟩ := exists_prod_coordinate g e hge univ
  refine ⟨u, hu, fun x p r h hp => ?_⟩
  have h₁ := smul_pow_fibreEvaluation g φ e hge (x := x) (J := univ) (k := 1) (p := p)
    (by rw [pow_one]; exact h)
  rw [pow_one, hprod, mul_smul, hp] at h₁
  have h₂ := congrArg (fun f => f 0) (congrArg (LaurentCech.coefficients coordinateLocal univ) h₁)
  rw [LaurentCech.coefficients_C_smul, LaurentCech.coefficients_apply, Finsupp.smul_apply,
    smul_eq_mul] at h₂
  change u * (LaurentCech.toLaurent coordinateLocal univ _).coeff 0 = _ at h₂
  rw [LaurentCech.toLaurent_smul, show LaurentCech.ofPolynomial A σ (∏ i, X i) =
      AddMonoidAlgebra.single (LaurentCech.ones univ) 1 by
      simpa using LaurentCech.ofPolynomial_prod_pow (A := A) (univ : Finset σ) 1,
    ← add_neg_cancel (LaurentCech.ones (univ : Finset σ)),
    AddMonoidAlgebra.coeff_single_mul_add, one_mul, add_neg_cancel] at h₂
  refine h₂.trans ?_
  rw [← monomial_zero', ← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.coeff_single,
    Finsupp.mapDomain_single, show LaurentCech.toExponent (0 : σ →₀ ℕ) = 0 from
      Finsupp.mapRange_zero, Finsupp.single_eq_same]

end Coefficient

variable {A₁ : Finset (ChartIndex (n + 1))} {A : Type} [CommRing A] [Algebra ℂ A]
  [Algebra (restrictedRing (n + 1)) A] [IsLocalization.Away (baseProduct A₁) A]
  {w₀ : ChartIndex (n + 1)} (hw₀ : w₀ ∈ A₁)

include hw₀ in
omit [Algebra ℂ A] in
variable (A) in
/-- The free words of a chart and their order as members. -/
theorem exists_freeEmbedding [Nontrivial A] :
    Fintype.card (FreeWord (ofLex w₀.1)) = n + 2 ∧
      ∃ (ord : LinearOrder (FreeWord (ofLex w₀.1)))
        (e : @OrderEmbedding (FreeWord (ofLex w₀.1)) (ChartIndex (n + 2)) ord.toLE _),
        ∀ p, e p = freeMember p := by
  constructor
  · have h := natCard_freeWord (Z := fun a => (baseFamily n a).map (baseMap A))
      (v := baseMap A ∘ baseVec n) (isChartRing_baseMap hw₀)
      (isSuffixClosed_of_mem_chartWords w₀.2)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at h
    omega
  · have hinj := freeMember_injective (A := A) hw₀
    exact ⟨LinearOrder.lift' freeMember hinj, ⟨⟨freeMember, hinj⟩, Iff.rfl⟩, fun _ => rfl⟩

variable (A A₁) in
/-- The inverse of the product of the charts. -/
abbrev baseInv : A :=
  ↑(IsLocalization.Away.algebraMap_isUnit (S := A) (baseProduct A₁)).unit⁻¹

variable {N : Finset (ChartIndex (n + 2)) → Type} [∀ K, AddCommGroup (N K)]
  [∀ K, Module (ColumnRing A w₀) (N K)]
  (φ : ∀ K, ColumnSpace A w₀ →ₗ[ColumnRing A w₀] N K)
  [∀ K, IsLocalizedModule (Submonoid.powers (∏ b ∈ K, columnFn A hw₀ b)) (φ K)]

variable {χ : JointIndex n → ScaledTorus (n + 2) 1 × ℤˣ →* ℂˣ}
  {δ : ScaledTorus (n + 2) 1 × ℤˣ →* ℂˣ} {M : WeightedModule χ δ} {κ : Type}
  {split : M.carrier ≃+
    (κ →₀ (Finset (Fin (n + 1)) → MvPolynomial (RowIndex n) (restrictedRing (n + 1))))}
  {L : M.LevelSplit} (hM : IsRowModel L split)
  {z : M.Cochain} {wt : ScaledTorus (n + 2) 1 × ℤˣ →* ℂˣ}

include hw₀ in
omit [Algebra ℂ A] [IsLocalization.Away (baseProduct A₁) A] in
theorem columnFn_mem_span [IsLocalization.Away (baseProduct A₁) A] (b : ChartIndex (n + 2)) :
    columnFn A hw₀ b ∈
      Ideal.span (Set.range (X : FreeWord (ofLex w₀.1) → ColumnRing A w₀)) :=
  columnScalar_fibre_mem hw₀ b

include hw₀ hM φ in
/-- **Strictly between the two degrees** the leading cycles are boundaries. -/
theorem IsRowModel.exists_boundary_of_weight_middle
    (hz : z ∈ M.supported (rowColumn A₁) wt) {m : ℤ} (hm₀ : m < 0) (hm : -((n : ℤ) + 2) < m)
    (hwt : ∀ t : ℂˣ, wt (entryTorus n t, 1) = (t ^ m)⁻¹)
    (h0 : L.leadingOn (fibreSet n) (rowColumn A₁) z = 0) :
    ∃ y : M.Cochain, (∀ J ∉ rowColumn A₁, y J = 0) ∧
      z = L.leadingOn (fibreSet n) (rowColumn A₁) y := by
  refine hM.exists_eq_leadingOn hw₀ φ hz.1 fun c => ?_
  rcases subsingleton_or_nontrivial A with hA | hA
  · have := fun K => Module.subsingleton (ColumnRing A w₀) (N K)
    exact ⟨0, fun _ _ => rfl, fun _ _ => Subsingleton.elim _ _⟩
  obtain ⟨hcard, ord, e, he⟩ := exists_freeEmbedding A hw₀
  exact exists_boundary_of_middle (hge := columnFn_freeMember hw₀ e he) ℂ
    (columnFn_mem_span hw₀) (hM.sections_empty hw₀ φ hz.1 c) (hM.sections_cycle hw₀ φ h0 c) hm₀
    (by rw [hcard]; exact_mod_cast hm) (hM.sum_eq_of_weight hw₀ φ e he hz hwt c)

/-! ### A class -/

variable {χ₁ : ChartIndex (n + 1) → ScaledTorus (n + 1) 1 × ℤˣ →* ℂˣ}
  {δ₁ : ScaledTorus (n + 1) 1 × ℤˣ →* ℂˣ} {Q : WeightedModule χ₁ δ₁}
  {splitBase : Q.carrier ≃+ (κ →₀ restrictedRing (n + 1))}
  {g : Q.carrier →ₗ[MvPolynomial (ChartIndex (n + 1)) ℂ] (M.comapIndex (baseEmbedding n)).carrier}
  {h : Finset (JointIndex n) → Module.End (MvPolynomial (JointIndex n) ℂ) M.carrier}
  {num : Finset (ChartIndex (n + 2)) → MvPolynomial (RowIndex n) (restrictedRing (n + 1))}
  (hcls : IsRowClass split splitBase g h num)
  {π : (ScaledTorus (n + 1) 1 × ℤˣ →* ℂˣ) →* (ScaledTorus (n + 2) 1 × ℤˣ →* ℂˣ)}
  {w : ScaledTorus (n + 2) 1 × ℤˣ →* ℂˣ} {deg : ℕ}
  (H : IsClassData (baseEmbedding n) g (fibreSet n) h deg π w)

/-- The section of the map of a class. -/
abbrev classSections (hM : IsRowModel L split) (a : Q.Cochain) (c : κ) : ∀ K, N K :=
  hM.sections hw₀ φ (M.projOn (rowColumn A₁) (M.classMap (baseEmbedding n) g h (fibreSet n) a)) c

include H in
omit [Algebra ℂ A] in
/-- The map of a class of degree `deg` lives at `deg` members. -/
theorem classSections_eq_zero (a : Q.Cochain) (c : κ) {K : Finset (ChartIndex (n + 2))}
    (hK : K.card ≠ deg) : classSections (g := g) (h := h) hw₀ φ hM a c K = 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact hM.sections_empty hw₀ φ (fun J hJ => proj_apply_of_notMem hJ) c
  set J := columnSet (A₁.map (baseEmbedding n).toEmbedding) (fibreEmbedding n) K
  have hJ : (J ∩ fibreSet n).card ≠ deg := by
    rw [show J ∩ fibreSet n = K.map (fibreEmbedding n).toEmbedding by
      rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.1
          (Finset.disjoint_left.2 fun i hi hi' => ?_), Finset.empty_union,
        Finset.inter_eq_left.2 (Finset.map_subset_map.2 (Finset.subset_univ K))]
      obtain ⟨W, -, rfl⟩ := Finset.mem_map.1 hi'
      exact fibreEmbedding_notMem_base A₁ W hi, Finset.card_map]
    exact hK
  have hz : M.projOn (rowColumn A₁) (M.classMap (baseEmbedding n) g h (fibreSet n) a) J = 0 := by
    by_cases hC : J ∈ rowColumn A₁
    · rw [LinearMap.restrictScalars_apply, proj_apply_of_mem hC, classMap_apply,
        H.classTerm_eq_zero _ _ hJ, LinearMap.zero_apply]
    · exact proj_apply_of_notMem hC
  rw [classSections, IsRowModel.sections, IsCoordinates.columnCoord_apply, hz, map_zero,
    Pi.zero_apply]

include hcls in
omit [Algebra ℂ A] in
/-- The map of a class, with the constant of rank `n + 1` in the localised functions. -/
theorem smul_classSections {a : Q.Cochain} {k : ℕ} {v : Q.carrier}
    (hv : indexProd A₁ ^ k • a A₁ = Q.toLocal A₁ v) (c : κ)
    {K : Finset (ChartIndex (n + 2))} (hK : K.Nonempty) :
    (∏ b ∈ K, columnFn A hw₀ b) • classSections (g := g) (h := h) hw₀ φ hM a c K =
      φ K fun R => if R = ∅ then chartCoordinates A hw₀ (num K) *
        C (C (baseInv A₁ A ^ k * baseMap A (splitBase v c))) else 0 := by
  have e : (C (baseInv A₁ A ^ k) : ColumnRing A w₀) *
      (C (baseMap A (baseProduct A₁) ^ k) * ∏ b ∈ K, columnFn A hw₀ b) =
      ∏ b ∈ K, columnFn A hw₀ b := by
    rw [← mul_assoc, ← map_mul, ← mul_pow, IsUnit.val_inv_mul, one_pow, map_one, one_mul]
  rw [← e, mul_smul, hcls.smul_sections_classMap hw₀ φ hM hv c hK, ← map_smul]
  refine congrArg _ (funext fun R => ?_)
  rw [Pi.smul_apply, smul_ite, smul_zero]
  split_ifs
  · rw [smul_eq_C_mul, map_mul C, map_mul C, mul_left_comm]
  · rfl

omit [Algebra ℂ A] in
/-- Families of constants of rank `n + 1` come from cochains. -/
theorem exists_baseCochain (S : Finset κ) (α : κ → A) (hα : ∀ c ∉ S, α c = 0) :
    ∃ b : Q.Cochain, (∀ A' ∉ ({A₁} : Set (Finset (ChartIndex (n + 1)))), b A' = 0) ∧
      ∃ (k : ℕ) (v : Q.carrier), indexProd A₁ ^ k • b A₁ = Q.toLocal A₁ v ∧
        ∀ c, baseInv A₁ A ^ k * baseMap A (splitBase v c) = α c := by
  classical
  choose k r hr using fun c => IsLocalization.Away.surj (baseProduct A₁) (α c)
  set v := splitBase.symm (Finsupp.onFinset S
    (fun c => if c ∈ S then baseProduct A₁ ^ (S.sup k - k c) * r c else 0)
    fun c hc => by_contra fun h => hc (if_neg h))
  obtain ⟨x, hx⟩ := Q.exists_smul_pow_eq A₁ (S.sup k) v
  refine ⟨Pi.single A₁ x, fun A' hA' => Pi.single_eq_of_ne (by simpa using hA') _, S.sup k, v,
    by rw [Pi.single_eq_same]; exact hx, fun c => ?_⟩
  simp only [v, AddEquiv.apply_symm_apply, Finsupp.onFinset_apply]
  by_cases hc : c ∈ S
  · rw [if_pos hc, map_mul, map_pow, ← hr c, mul_left_comm (baseMap A _ ^ _), ← mul_assoc,
      mul_comm (baseInv A₁ A ^ _), mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.le_sup hc),
      ← mul_pow, IsUnit.val_inv_mul, one_pow, mul_one]
  · rw [if_neg hc, map_zero, mul_zero, hα c hc]

include hcls in
omit [Algebra ℂ A] in
/-- A cochain with no constants is zero. -/
theorem eq_zero_of_baseValue {a : Q.Cochain}
    (ha : ∀ A' ∉ ({A₁} : Set (Finset (ChartIndex (n + 1)))), a A' = 0) {k : ℕ} {v : Q.carrier}
    (hv : indexProd A₁ ^ k • a A₁ = Q.toLocal A₁ v)
    (h0 : ∀ c, baseInv A₁ A ^ k * baseMap A (splitBase v c) = 0) : a = 0 := by
  classical
  have h1 : ∀ c, ∃ l : ℕ, baseProduct A₁ ^ l * splitBase v c = 0 := fun c => by
    have := ((Units.isUnit _).pow k).mul_right_eq_zero.1 (h0 c)
    obtain ⟨⟨_, l, rfl⟩, hl⟩ := (IsLocalization.map_eq_zero_iff
      (Submonoid.powers (baseProduct A₁)) A _).1 this
    exact ⟨l, hl⟩
  choose l hl using h1
  set T := (splitBase v).support.sup l
  have hv0 : indexProd A₁ ^ T • v = 0 := splitBase.injective (Finsupp.ext fun c => C_injective
    (RowIndex n) _ (by
    rw [map_zero, Finsupp.zero_apply, map_zero, hcls.splitBase_smul, map_pow, map_pow,
      show jointPolynomial n (rename (baseEmbedding n) (indexProd A₁)) = C (baseProduct A₁) by
        rw [← jointPolynomial_indexProd]
        simp [indexProd, Finset.prod_map], ← map_pow C, ← map_mul]
    by_cases hc : c ∈ (splitBase v).support
    · rw [← Nat.sub_add_cancel (show l c ≤ T from Finset.le_sup (f := l) hc), pow_add, mul_assoc,
        hl c, mul_zero,
        map_zero]
    · rw [Finsupp.notMem_support_iff.1 hc, mul_zero, map_zero]))
  have hA : a A₁ = 0 := by
    refine Q.smul_pow_injective A₁ (T + k) ?_
    show indexProd A₁ ^ (T + k) • a A₁ = indexProd A₁ ^ (T + k) • 0
    rw [smul_zero, pow_add, mul_smul, hv, ← map_smul, hv0, map_zero]
  funext A'
  by_cases hA' : A' ∈ ({A₁} : Set (Finset (ChartIndex (n + 1))))
  · rw [Set.mem_singleton_iff.1 hA']
    exact hA
  · exact ha A' hA'

include hcls H in
omit [Algebra ℂ A] in
/-- The classes are leading cycles. -/
theorem classSections_cycle {a : Q.Cochain} {k : ℕ} {v : Q.carrier}
    (hfree : ∀ K, K.card = deg → ∃ r, chartCoordinates A hw₀ (num K) = C r)
    (hv : indexProd A₁ ^ k • a A₁ = Q.toLocal A₁ v) (c : κ) (K : Finset (ChartIndex (n + 2))) :
    chartDifferential hw₀ φ (classSections (g := g) (h := h) hw₀ φ hM a c) K = 0 := by
  let : DecidableEq (ChartIndex (n + 2)) := LinearOrder.toDecidableEq
  let : DecidableEq (JointIndex n) := LinearOrder.toDecidableEq
  set x := classSections (g := g) (h := h) hw₀ φ hM a c with hx
  have hinj : ∀ K, Function.Injective fun y : N K => (∏ b ∈ K, columnFn A hw₀ b) • y := fun K =>
    IsLocalizedModule.smul_injective (φ K)
      (⟨_, Submonoid.mem_powers _⟩ : Submonoid.powers (∏ i ∈ K, columnFn A hw₀ i))
  refine hinj K ?_
  show (∏ b ∈ K, columnFn A hw₀ b) • _ = _ • (0 : N K)
  rw [smul_zero, LocalizedCech.differential_apply, smul_add, Finset.smul_sum]
  have h₁ : (∏ b ∈ K, columnFn A hw₀ b) • (-1 : ColumnRing A w₀) ^ K.card •
      localEnd (columnFn A hw₀) φ K
        (FibreKoszul.translationDifferential (ColumnRing A w₀) (Fin (n + 1))) (x K) = 0 := by
    by_cases hK : K.card = deg
    swap
    · rw [hx, classSections_eq_zero hw₀ φ hM H a c hK, map_zero, smul_zero, smul_zero]
    have hne : K.Nonempty := Finset.card_pos.1 (hK ▸ H.pos)
    obtain ⟨r, hr⟩ := hfree K hK
    rw [smul_comm, ← map_smul, hx, smul_classSections hw₀ φ hM hcls hv c hne, localEnd_apply,
      show (fun R : Finset (Fin (n + 1)) => if R = ∅ then chartCoordinates A hw₀ (num K) *
          C (C (baseInv A₁ A ^ k * baseMap A (splitBase v c))) else 0) =
        FibreKoszul.inclusion (ColumnRing A w₀) (Fin (n + 1))
          (r * C (baseInv A₁ A ^ k * baseMap A (splitBase v c))) from funext fun R => by
        simp only [FibreKoszul.inclusion_apply, hr, map_mul],
      ← LinearMap.comp_apply (FibreKoszul.translationDifferential _ _),
      FibreKoszul.translationDifferential_comp_inclusion, LinearMap.zero_apply, map_zero,
      smul_zero]
  rw [h₁, zero_add]
  by_cases hK : K.card = deg + 1
  swap
  · refine Finset.sum_eq_zero fun b hb => ?_
    rw [show x (K.erase b) = 0 from classSections_eq_zero hw₀ φ hM H a c (K := K.erase b)
      (fun he => hK (by rw [← he, Finset.card_erase_add_one hb])), map_zero, smul_zero, smul_zero]
  have hne : ∀ b ∈ K, (K.erase b).Nonempty := fun b hb => Finset.card_pos.1 (by
    rw [Finset.card_erase_of_mem hb, hK]; exact H.pos)
  have hterm : ∀ b ∈ K, (∏ i ∈ K, columnFn A hw₀ i) • (sign b K : ColumnRing A w₀) •
      restrict (columnFn A hw₀) φ (K.erase b) K (x (K.erase b)) =
      φ K fun R => if R = ∅ then chartCoordinates A hw₀
          ((sign b K : MvPolynomial (RowIndex n) (restrictedRing (n + 1))) *
            jointPolynomial n (X (fibreEmbedding n b)) * num (K.erase b) * C (splitBase v c)) *
          C (C (baseInv A₁ A ^ k)) else 0 := fun b hb => by
    rw [← Finset.mul_prod_erase K _ hb, smul_comm, mul_smul, ← map_smul (restrict _ _ _ _), hx,
      smul_classSections hw₀ φ hM hcls hv c (hne b hb), restrict_apply _ _ (K.erase_subset b),
      ← map_smul, ← map_smul]
    refine congrArg _ (funext fun R => ?_)
    rw [Pi.smul_apply, Pi.smul_apply, smul_ite, smul_ite, smul_zero, smul_zero]
    split_ifs
    · simp only [map_mul, chartCoordinates_jointPolynomial, chartCoordinates_C, smul_eq_C_mul]
      rw [show chartCoordinates A hw₀ (sign b K) = C (sign b K : ColumnRing A w₀) by
        simp [LocalizedCech.sign]]
      ring
    · rfl
  rw [Finset.sum_congr rfl hterm, ← map_sum]
  have hcoc := congrArg (fun m => split m c ∅) (LinearMap.congr_fun (H.cocycle
    (K.map (fibreEmbedding n).toEmbedding) (Finset.map_subset_map.2 (Finset.subset_univ _))
    (by rw [Finset.card_map, hK])) (g v))
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, Finsupp.finsetSum_apply,
    Finset.sum_apply, LinearMap.zero_apply, map_zero, Finsupp.zero_apply, Pi.zero_apply,
    Finset.sum_map, hM.split_smul, RelEmbedding.coe_toEmbedding] at hcoc
  refine (congrArg _ (_root_.funext fun R => ?_)).trans (map_zero (φ K))
  rw [Finset.sum_apply, Pi.zero_apply]
  by_cases hR : R = ∅
  swap
  · exact Finset.sum_eq_zero fun b _ => if_neg hR
  simp only [if_pos hR, ← Finset.sum_mul, ← map_sum]
  rw [Finset.sum_mul, Finset.sum_congr rfl fun b hb => ?_, hcoc, map_zero, zero_mul]
  rw [show (K.map (fibreEmbedding n).toEmbedding).erase (fibreEmbedding n b) =
      (K.erase b).map (fibreEmbedding n).toEmbedding from (Finset.map_erase _ _ _).symm,
    hcls.split_class, hcls.split_map, if_pos rfl, map_mul, show jointPolynomial n
      (sign (fibreEmbedding n b) (K.map (fibreEmbedding n).toEmbedding)) = sign b K by
        simp [LocalizedCech.sign, Finset.filter_map]]
  ring

omit [Algebra ℂ A] in
/-- A class of constants in coordinates. -/
theorem classSections_constant {n' : ℕ} (hn : n' = 1)
    (H : IsClassData (baseEmbedding n) g (fibreSet n) h n' π w)
    (hcls : IsRowClass split splitBase g h num)
    (hnum : ∀ b, num {b} = jointPolynomial n (X (fibreEmbedding n b)))
    {a : Q.Cochain} {k : ℕ} {v : Q.carrier}
    (hv : indexProd A₁ ^ k • a A₁ = Q.toLocal A₁ v) (c : κ) :
    classSections (g := g) (h := h) hw₀ φ hM a c =
      constantCochain φ (baseInv A₁ A ^ k * baseMap A (splitBase v c)) := by
  subst hn
  funext K
  by_cases hK : K.card = 1
  swap
  · rw [classSections_eq_zero hw₀ φ hM H a c hK, constantCochain, if_neg hK]
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hK
  refine IsLocalizedModule.smul_injective (φ {b})
    (⟨_, Submonoid.mem_powers _⟩ : Submonoid.powers (∏ i ∈ {b}, columnFn A hw₀ i)) ?_
  show (∏ i ∈ {b}, columnFn A hw₀ i) • classSections (g := g) (h := h) hw₀ φ hM a c {b} =
    (∏ i ∈ {b}, columnFn A hw₀ i) • constantCochain φ _ {b}
  rw [smul_classSections hw₀ φ hM hcls hv c (Finset.singleton_nonempty b), constantCochain,
    if_pos hK, ← map_smul, Finset.prod_singleton]
  refine congrArg _ (funext fun R => ?_)
  rw [hnum, chartCoordinates_jointPolynomial, Pi.smul_apply, FibreKoszul.inclusion_apply,
    smul_ite, smul_zero]
  split_ifs
  · rw [smul_eq_C_mul]
  · rfl

include hw₀ hM hcls φ in
/-- **The constants**: their leading cycles. -/
theorem exists_constant_cycle {n' : ℕ} (hn : n' = 1)
    (H : IsClassData (baseEmbedding n) g (fibreSet n) h n' π w)
    (hnum : ∀ b, num {b} = jointPolynomial n (X (fibreEmbedding n b)))
    (hz : z ∈ M.supported (rowColumn A₁) wt) (hwt : ∀ t : ℂˣ, wt (entryTorus n t, 1) = 1)
    (h0 : L.leadingOn (fibreSet n) (rowColumn A₁) z = 0) :
    ∃ b : Q.Cochain, (∀ A' ∉ ({A₁} : Set (Finset (ChartIndex (n + 1)))), b A' = 0) ∧
      ∃ y : M.Cochain, (∀ J ∉ rowColumn A₁, y J = 0) ∧
        z = M.projOn (rowColumn A₁) (M.classMap (baseEmbedding n) g h (fibreSet n) b) +
          L.leadingOn (fibreSet n) (rowColumn A₁) y := by
  classical
  have key : ∀ c, ∃ (α : A) (y : ∀ K, N K),
      (∀ K ∉ cover (univ : Finset (ChartIndex (n + 2))), y K = 0) ∧
        ∀ K ∈ cover univ, hM.sections hw₀ φ z c K =
          chartDifferential hw₀ φ y K + constantCochain φ α K := fun c => by
    rcases subsingleton_or_nontrivial A with hA | hA
    · have := fun K => Module.subsingleton (ColumnRing A w₀) (N K)
      exact ⟨0, 0, fun _ _ => rfl, fun _ _ => Subsingleton.elim _ _⟩
    obtain ⟨hcard, ord, e, he⟩ := exists_freeEmbedding A hw₀
    have : Nonempty (FreeWord (ofLex w₀.1)) := Fintype.card_pos_iff.1 (by omega)
    exact exists_constant_of_zero (hge := columnFn_freeMember hw₀ e he) ℂ
      (columnFn_mem_span hw₀) (hM.sections_empty hw₀ φ hz.1 c) (hM.sections_cycle hw₀ φ h0 c)
      (hM.sum_eq_of_weight hw₀ φ e he hz (m := 0)
        (fun t => by rw [hwt t, zpow_zero, inv_one]) c)
  choose α y hy₀ hy using key
  obtain ⟨S, hS⟩ := (hM.isCoordinates (A := A) hw₀).exists_columnCoord_eq_zero (fibreEmbedding n) φ
    (fibreEmbedding_notMem_base A₁) z
  obtain ⟨b, hb, k, v, hv, hα⟩ := exists_baseCochain (A₁ := A₁) (A := A) (Q := Q)
    (splitBase := splitBase) S (fun c => if c ∈ S then α c else 0)
    fun c hc => if_neg hc
  set fb := M.projOn (rowColumn A₁) (M.classMap (baseEmbedding n) g h (fibreSet n) b)
  obtain ⟨x, hx, hxe⟩ := hM.exists_eq_leadingOn hw₀ φ (z := z - fb)
    (fun J hJ => by rw [Pi.sub_apply, hz.1 J hJ,
      show fb J = 0 from proj_apply_of_notMem hJ, sub_zero]) fun c => by
    refine ⟨if c ∈ S then y c else 0, fun K hK => ?_, fun K hK => ?_⟩
    · split_ifs
      · exact hy₀ c K hK
      · rfl
    rw [hM.sections_sub hw₀ φ, Pi.sub_apply,
      show hM.sections hw₀ φ fb c = _ from classSections_constant hw₀ φ hM hn H hcls hnum hv c,
      hα c]
    by_cases hc : c ∈ S
    · rw [if_pos hc, if_pos hc, hy c K hK, add_sub_cancel_right]
    · rw [if_neg hc, if_neg hc, map_zero, show hM.sections hw₀ φ z c = 0 from hS c hc,
        constantCochain]
      simp
  exact ⟨b, hb, x, hx, (sub_eq_iff_eq_add'.1 hxe)⟩

include hw₀ hM hcls φ in
omit [Algebra ℂ A] in
/-- **The constants**: they are no leading boundaries. -/
theorem eq_zero_of_constant_leadingOn {n' : ℕ} (hn : n' = 1)
    (H : IsClassData (baseEmbedding n) g (fibreSet n) h n' π w)
    (hnum : ∀ b, num {b} = jointPolynomial n (X (fibreEmbedding n b)))
    {a : Q.Cochain} (ha : ∀ A' ∉ ({A₁} : Set (Finset (ChartIndex (n + 1)))), a A' = 0)
    {y : M.Cochain} (hy : ∀ J ∉ rowColumn A₁, y J = 0)
    (hay : M.projOn (rowColumn A₁) (M.classMap (baseEmbedding n) g h (fibreSet n) a) =
      L.leadingOn (fibreSet n) (rowColumn A₁) y) : a = 0 := by
  obtain ⟨k, v, hv⟩ := exists_smul_pow_eq_toLocal Q (a A₁)
  refine eq_zero_of_baseValue (A := A) hcls ha hv fun c => ?_
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  obtain ⟨hcard, ord, e, he⟩ := exists_freeEmbedding A hw₀
  obtain ⟨i⟩ : Nonempty (FreeWord (ofLex w₀.1)) := Fintype.card_pos_iff.1 (by omega)
  set s := (A₁.map (baseEmbedding n).toEmbedding).card
  refine eq_zero_of_constant_eq (columnFn_freeMember hw₀ e he)
    (y := (-1 : ColumnRing A w₀) ^ s • hM.sections hw₀ φ y c) (φ := φ)
    (by rw [Pi.smul_apply, hM.sections_empty hw₀ φ hy, smul_zero]) (i := i) ?_
  rw [map_smul, Pi.smul_apply, ← hM.differential_sections hw₀ φ y c
    (Finset.singleton_nonempty _), ← hay]
  exact congrFun (classSections_constant hw₀ φ hM hn H hcls hnum hv c) _

omit [Algebra ℂ A] in
/-- The numerator of the free members, in their order. -/
theorem exists_isUnit_num [Nontrivial A]
    (hnum : ∀ K (hK : K.card = n + 2),
      num K = C (classNumerator fun i => ofLex (K.orderEmbOfFin hK i).1))
    [ord : LinearOrder (FreeWord (ofLex w₀.1))]
    (e : @OrderEmbedding (FreeWord (ofLex w₀.1)) (ChartIndex (n + 2)) ord.toLE _)
    (he : ∀ p, e p = freeMember p) :
    ∃ r : A, IsUnit r ∧
      chartCoordinates A hw₀ (num ((univ : Finset (FreeWord (ofLex w₀.1))).map e.toEmbedding)) =
        C (C r) := by
  have hcard := (exists_freeEmbedding A hw₀).1
  set K := (univ : Finset (FreeWord (ofLex w₀.1))).map e.toEmbedding
  have hK : K.card = n + 2 := by rw [Finset.card_map, Finset.card_univ, hcard]
  have hmem : ∀ i, ∃ p, e p = K.orderEmbOfFin hK i := fun i => by
    obtain ⟨p, -, hp⟩ := Finset.mem_map.1 (K.orderEmbOfFin_mem hK i)
    exact ⟨p, hp⟩
  choose p hp using hmem
  have hbij : Function.Bijective p := (Fintype.bijective_iff_injective_and_card p).2
    ⟨fun i j hij => (K.orderEmbOfFin hK).injective (by rw [← hp i, ← hp j, hij]),
      by rw [hcard, Fintype.card_fin]⟩
  refine ⟨baseMap A (classNumerator fun i => ofLex (K.orderEmbOfFin hK i).1), ?_,
    by rw [hnum K hK, chartCoordinates_C]⟩
  rw [show (fun i => ofLex (K.orderEmbOfFin hK i).1) = fun b => Fin.cons
      ((p b).1.1 :: ofLex w₀.1 (p b).1.2) (ofLex w₀.1) from funext fun b => by
    rw [← hp b, he]; rfl]
  refine isUnit_classNumerator (isChartRing_baseMap hw₀) (isSuffixClosed_of_mem_chartWords w₀.2)
    ?_ (Equiv.ofBijective p hbij)
  rw [← closureCover_fn_eq_cornerMinors]
  exact isUnit_baseMap_fn A₁ hw₀

omit [Algebra ℂ A] in
/-- The coefficient of the class at all exponents `-1`, up to a fixed unit, is the constant. -/
theorem exists_classCoefficient [Nontrivial A] (hcls : IsRowClass split splitBase g h num)
    (hnum : ∀ K (hK : K.card = n + 2),
      num K = C (classNumerator fun i => ofLex (K.orderEmbOfFin hK i).1))
    [ord : LinearOrder (FreeWord (ofLex w₀.1))]
    (e : @OrderEmbedding (FreeWord (ofLex w₀.1)) (ChartIndex (n + 2)) ord.toLE _)
    (he : ∀ p, e p = freeMember p) :
    ∃ ρ : A, IsUnit ρ ∧ ∀ (a : Q.Cochain) (k : ℕ) (v : Q.carrier),
      indexProd A₁ ^ k • a A₁ = Q.toLocal A₁ v → ∀ c,
        fibreCoefficient (columnFn A hw₀) φ e (columnFn_freeMember hw₀ e he)
            (classSections (g := g) (h := h) hw₀ φ hM a c) univ (-LaurentCech.ones univ) =
          ρ * (baseInv A₁ A ^ k * baseMap A (splitBase v c)) := by
  obtain ⟨u, hu, hcoef⟩ := exists_mul_fibreCoefficient_eq (columnFn A hw₀) φ e
    (columnFn_freeMember hw₀ e he)
  obtain ⟨r, hr, hnr⟩ := exists_isUnit_num (A := A) hw₀ hnum e he
  have hne : (univ : Finset (FreeWord (ofLex w₀.1))).Nonempty := Finset.card_pos.1 (by
    rw [Finset.card_univ, (exists_freeEmbedding A hw₀).1]; omega)
  refine ⟨↑hu.unit⁻¹ * r, (Units.isUnit _).mul hr, fun a k v hv c => hu.mul_left_cancel ?_⟩
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc u (↑hu.unit⁻¹ : A) r, hu.mul_val_inv, one_mul]
  refine hcoef _ _ _ (smul_classSections hw₀ φ hM hcls hv c hne.map) ?_
  rw [if_pos rfl, hnr, ← map_mul, ← map_mul, coeff_zero_C, mul_assoc r]

include hw₀ hM hcls φ in
/-- **The class of the fibres**: its leading cycles. -/
theorem exists_class_cycle {n' : ℕ} (hn : n' = n + 2)
    (H : IsClassData (baseEmbedding n) g (fibreSet n) h n' π w)
    (hnum : ∀ K (hK : K.card = n + 2),
      num K = C (classNumerator fun i => ofLex (K.orderEmbOfFin hK i).1))
    (hz : z ∈ M.supported (rowColumn A₁) wt)
    (hwt : ∀ t : ℂˣ, wt (entryTorus n t, 1) = t ^ (n + 2))
    (h0 : L.leadingOn (fibreSet n) (rowColumn A₁) z = 0) :
    ∃ b : Q.Cochain, (∀ A' ∉ ({A₁} : Set (Finset (ChartIndex (n + 1)))), b A' = 0) ∧
      ∃ y : M.Cochain, (∀ J ∉ rowColumn A₁, y J = 0) ∧
        z = M.projOn (rowColumn A₁) (M.classMap (baseEmbedding n) g h (fibreSet n) b) +
          L.leadingOn (fibreSet n) (rowColumn A₁) y := by
  classical
  rcases subsingleton_or_nontrivial A with hA | hA
  · have := fun K => Module.subsingleton (ColumnRing A w₀) (N K)
    obtain ⟨x, hx, hxe⟩ := hM.exists_eq_leadingOn hw₀ φ hz.1 fun c =>
      ⟨0, fun _ _ => rfl, fun _ _ => Subsingleton.elim _ _⟩
    exact ⟨0, fun _ _ => rfl, x, hx, by rw [map_zero, map_zero, zero_add, ← hxe]⟩
  subst hn
  obtain ⟨hcard, ord, e, he⟩ := exists_freeEmbedding A hw₀
  have : Nonempty (FreeWord (ofLex w₀.1)) := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨ρ, hρ, hcoef⟩ := exists_classCoefficient (g := g) (h := h) hw₀ φ hM hcls hnum e he
  obtain ⟨S, hS⟩ := (hM.isCoordinates (A := A) hw₀).exists_columnCoord_eq_zero (fibreEmbedding n) φ
    (fibreEmbedding_notMem_base A₁) z
  set hge := columnFn_freeMember (A := A) hw₀ e he
  obtain ⟨b, hb, k, v, hv, hα⟩ := exists_baseCochain (A₁ := A₁) (A := A) (Q := Q)
    (splitBase := splitBase) S
    (fun c => ↑hρ.unit⁻¹ *
      fibreCoefficient (columnFn A hw₀) φ e hge (hM.sections hw₀ φ z c) univ
        (-LaurentCech.ones univ)) fun c hc => by
    rw [show hM.sections hw₀ φ z c = 0 from hS c hc,
      show fibreCoefficient (columnFn A hw₀) φ e hge 0 univ = 0 by
        simpa using fibreCoefficient_sub (columnFn A hw₀) φ e hge 0 0 univ,
      Finsupp.zero_apply, mul_zero]
  set fb := M.projOn (rowColumn A₁) (M.classMap (baseEmbedding n) g h (fibreSet n) b) with hfb
  have hxzero : ∀ J ∉ rowColumn A₁, (z - fb) J = 0 := fun J hJ => by
    rw [Pi.sub_apply, hz.1 J hJ, show fb J = 0 from proj_apply_of_notMem hJ, sub_zero]
  obtain ⟨x, hx, hxe⟩ := hM.exists_eq_leadingOn hw₀ φ hxzero fun c => by
    have hfc : hM.sections hw₀ φ fb c = classSections (g := g) (h := h) hw₀ φ hM b c := rfl
    refine exists_boundary_of_bottom (hge := hge) ℂ (columnFn_mem_span hw₀)
      (hM.sections_empty hw₀ φ hxzero c) ?_ ?_ ?_
    · intro K hK
      rw [hM.sections_sub hw₀ φ, map_sub, Pi.sub_apply, hM.sections_cycle hw₀ φ h0 c K hK,
        zero_sub, neg_eq_zero, hfc]
      exact classSections_cycle hw₀ φ hM hcls H (fun K hK => ⟨_, by
        rw [hnum K hK, chartCoordinates_C]⟩) hv c K
    · intro K f hf
      rw [hM.sections_sub hw₀ φ, fibreCoefficient_sub, Finsupp.sub_apply] at hf
      by_cases h₁ : fibreCoefficient (columnFn A hw₀) φ e hge (hM.sections hw₀ φ z c) K f = 0
      swap
      · exact hM.sum_eq_of_weight hw₀ φ e he hz
          (fun t => by rw [hwt t, zpow_neg, inv_inv, hcard, zpow_natCast]) c K f h₁
      rw [h₁, zero_sub, neg_ne_zero, hfc] at hf
      have hK : K = univ := by
        by_contra hK
        refine hf ?_
        rw [fibreCoefficient_congr (columnFn A hw₀) φ e hge (y := 0)
          (classSections_eq_zero hw₀ φ hM H b c ?_),
          show fibreCoefficient (columnFn A hw₀) φ e hge 0 K = 0 by
            simpa using fibreCoefficient_sub (columnFn A hw₀) φ e hge 0 0 K]
        · rfl
        · rw [Finset.card_map]
          exact fun hc => hK (Finset.eq_univ_of_card K (by rw [hc, hcard]))
      subst hK
      refine sum_eq_of_fibreCoefficient_ne_zero hge (k := 1) (d := 0) ?_ (by
        rw [pow_one]
        exact smul_classSections hw₀ φ hM hcls hv c Finset.univ_nonempty.map) ?_ hf
      · rw [Finset.card_univ]; push_cast; ring
      · obtain ⟨r, -, hnr⟩ := exists_isUnit_num (A := A) hw₀ hnum e he
        rw [if_pos rfl, hnr, ← map_mul, ← map_mul, coeff_zero_C]
        exact isHomogeneous_C _ _
    · rw [hM.sections_sub hw₀ φ, fibreCoefficient_sub, Finsupp.sub_apply, hfc, hcoef b k v hv c,
        hα c, ← mul_assoc, hρ.mul_val_inv, one_mul, sub_self]
  exact ⟨b, hb, x, hx, (sub_eq_iff_eq_add'.1 hxe)⟩

include hw₀ hM hcls φ in
omit [Algebra ℂ A] in
/-- **The class of the fibres**: it is no leading boundary. -/
theorem eq_zero_of_class_leadingOn
    (hnum : ∀ K (hK : K.card = n + 2),
      num K = C (classNumerator fun i => ofLex (K.orderEmbOfFin hK i).1))
    {a : Q.Cochain} (ha : ∀ A' ∉ ({A₁} : Set (Finset (ChartIndex (n + 1)))), a A' = 0)
    {y : M.Cochain}
    (hay : M.projOn (rowColumn A₁) (M.classMap (baseEmbedding n) g h (fibreSet n) a) =
      L.leadingOn (fibreSet n) (rowColumn A₁) y) : a = 0 := by
  obtain ⟨k, v, hv⟩ := exists_smul_pow_eq_toLocal Q (a A₁)
  refine eq_zero_of_baseValue (A := A) hcls ha hv fun c => ?_
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  obtain ⟨hcard, ord, e, he⟩ := exists_freeEmbedding A hw₀
  obtain ⟨ρ, hρ, hcoef⟩ := exists_classCoefficient (g := g) (h := h) hw₀ φ hM hcls hnum e he
  have hne : (univ : Finset (FreeWord (ofLex w₀.1))).Nonempty := Finset.card_pos.1 (by
    rw [Finset.card_univ, hcard]; omega)
  set s := (A₁.map (baseEmbedding n).toEmbedding).card
  refine hρ.mul_right_eq_zero.1 ((hcoef a k v hv c).symm.trans ?_)
  rw [fibreCoefficient_congr _ φ e _ (y := chartDifferential hw₀ φ
    ((-1 : ColumnRing A w₀) ^ s • hM.sections hw₀ φ y c)) (by
      rw [map_smul, Pi.smul_apply, ← hM.differential_sections hw₀ φ y c hne.map, ← hay])]
  exact fibreCoefficient_differential _ _ (fun i => by simp [LaurentCech.ones_apply]) _

/-! ### The columns -/

omit [Algebra ℂ A] in
/-- The weights at the first entry do not change with the power of the differential. -/
theorem weight_entry_zpow (hM : IsRowModel L split) (c : ScaledTorus (n + 2) 1 × ℤˣ →* ℂˣ)
    (j : ℤ) (t : ℂˣ) : (c * δ ^ j) (entryTorus n t, 1) = c (entryTorus n t, 1) := by
  rw [MonoidHom.mul_apply, MonoidHom.zpow_apply, hM.differential_entry, one_zpow, mul_one]

include hM hcls H in
/-- The map of a class of degree `deg` has that degree. -/
theorem columnπ_classMap (B : Finset (ChartIndex (n + 1))) (a : Q.Cochain) :
    L.columnπ (fibreSet n) deg
        (M.projOn (rowColumn B) (M.classMap (baseEmbedding n) g h (fibreSet n) a)) =
      M.projOn (rowColumn B) (M.classMap (baseEmbedding n) g h (fibreSet n) a) := by
  let : DecidableEq (JointIndex n) := LinearOrder.toDecidableEq
  funext J
  rw [LevelSplit.columnπ_apply]
  by_cases hC : J ∈ rowColumn B
  swap
  · rw [LinearMap.restrictScalars_apply, proj_apply_of_notMem hC, map_zero]
  rw [LinearMap.restrictScalars_apply, proj_apply_of_mem hC, classMap_apply]
  by_cases hJ : (J ∩ fibreSet n).card = deg
  swap
  · rw [H.classTerm_eq_zero _ _ hJ, LinearMap.zero_apply, map_zero]
  obtain ⟨K, -, hK⟩ := Finset.subset_map_iff.1
    (Finset.inter_subset_right : J ∩ fibreSet n ⊆ fibreSet n)
  obtain ⟨k, v, hv⟩ := exists_smul_pow_eq_toLocal Q (a (basePart (baseEmbedding n) J))
  have hA : (basePart (baseEmbedding n) J).map (baseEmbedding n).toEmbedding ⊆ J := by
    rw [map_basePart]
    exact Finset.inter_subset_left
  have hs := M.smul_classTerm (baseEmbedding n) g h hA (K := J ∩ fibreSet n)
    Finset.inter_subset_left hv
  refine M.smul_pow_mul_injective hA (Finset.inter_subset_left (s₂ := fibreSet n)) k ?_
  beta_reduce
  rw [← map_smul, hs, localEnd_apply, hJ, sub_self]
  refine congrArg _ (split.injective (Finsupp.ext fun c => funext fun R => ?_))
  rw [hM.split_π, hK, hcls.split_class, hcls.split_map]
  by_cases hR : R = ∅
  · rw [hR, Finset.card_empty, if_pos (by rfl)]
  · rw [if_neg hR, mul_zero, ite_self]

include hM in
/-- **Strictly between the two degrees** the leading cycles of every column are boundaries. -/
theorem IsRowModel.exists_leadingOn_eq_of_middle {B : Finset (ChartIndex (n + 1))}
    (hB : B.Nonempty) (hz : z ∈ M.supported (rowColumn B) wt) {m : ℤ} (hm₀ : m < 0)
    (hm : -((n : ℤ) + 2) < m) (hwt : ∀ t : ℂˣ, wt (entryTorus n t, 1) = (t ^ m)⁻¹)
    (h0 : L.leadingOn (fibreSet n) (rowColumn B) z = 0) :
    ∃ y : M.Cochain, (∀ J ∉ rowColumn B, y J = 0) ∧
      z = L.leadingOn (fibreSet n) (rowColumn B) y := by
  obtain ⟨u, hu⟩ := hB
  exact hM.exists_boundary_of_weight_middle (A := Localization.Away (baseProduct B))
    (N := fun K => LocalizedModule (Submonoid.powers (∏ b ∈ K, columnFn _ hu b))
      (ColumnSpace (Localization.Away (baseProduct B)) u))
    hu (fun K => LocalizedModule.mkLinearMap _ _) hz hm₀ hm hwt h0

include hM hcls in
/-- **Exact columns of the constants.** -/
theorem IsRowClass.hasExactColumns_constant
    (H : IsClassData (baseEmbedding n) g (fibreSet n) h 1 π w)
    (hnum : ∀ b, num {b} = jointPolynomial n (X (fibreEmbedding n b)))
    (hQ : Q.differential * Q.differential = 0) (hMd : M.differential * M.differential = 0)
    {c : ScaledTorus (n + 1) 1 × ℤˣ →* ℂˣ}
    (hc : ∀ t : ℂˣ, (π c * w * (δ ^ 1)⁻¹) (entryTorus n t, 1) = 1) :
    HasExactColumns (M.classMap (baseEmbedding n) g h (fibreSet n)) (baseEmbedding n)
      (fibreSet n) (fun b => π b * w * (δ ^ 1)⁻¹) c := by
  refine hasExactColumns_of_leading (isDoubleMap_classMap H) L (k := (1 : ℕ))
    (fun B a => columnπ_classMap hM hcls H B a) (fun B hB j q z hz _ h0 => ?_)
    (fun B hB j a ha y hy hay => ?_) hQ hMd
  · obtain ⟨u, hu⟩ := hB.1
    exact exists_constant_cycle (A := Localization.Away (baseProduct B))
      (N := fun K => LocalizedModule (Submonoid.powers (∏ b ∈ K, columnFn _ hu b))
        (ColumnSpace (Localization.Away (baseProduct B)) u))
      hu (fun K => LocalizedModule.mkLinearMap _ _) hM hcls rfl H hnum hz
      (fun t => (weight_entry_zpow hM _ _ t).trans (hc t)) h0
  · obtain ⟨u, hu⟩ := hB.1
    exact eq_zero_of_constant_leadingOn (A := Localization.Away (baseProduct B))
      (N := fun K => LocalizedModule (Submonoid.powers (∏ b ∈ K, columnFn _ hu b))
        (ColumnSpace (Localization.Away (baseProduct B)) u))
      hu (fun K => LocalizedModule.mkLinearMap _ _) hM hcls rfl H hnum ha.1 hy hay

include hM hcls in
/-- **Exact columns of the class of the fibres.** -/
theorem IsRowClass.hasExactColumns_classFn
    (H : IsClassData (baseEmbedding n) g (fibreSet n) h (n + 2) π w)
    (hnum : ∀ K (hK : K.card = n + 2),
      num K = C (classNumerator fun i => ofLex (K.orderEmbOfFin hK i).1))
    (hQ : Q.differential * Q.differential = 0) (hMd : M.differential * M.differential = 0)
    {c : ScaledTorus (n + 1) 1 × ℤˣ →* ℂˣ}
    (hc : ∀ t : ℂˣ, (π c * w * (δ ^ (n + 2))⁻¹) (entryTorus n t, 1) = t ^ (n + 2)) :
    HasExactColumns (M.classMap (baseEmbedding n) g h (fibreSet n)) (baseEmbedding n)
      (fibreSet n) (fun b => π b * w * (δ ^ (n + 2))⁻¹) c := by
  refine hasExactColumns_of_leading (isDoubleMap_classMap H) L (k := (n + 2 : ℕ))
    (fun B a => columnπ_classMap hM hcls H B a) (fun B hB j q z hz _ h0 => ?_)
    (fun B hB j a ha y hy hay => ?_) hQ hMd
  · obtain ⟨u, hu⟩ := hB.1
    exact exists_class_cycle (A := Localization.Away (baseProduct B))
      (N := fun K => LocalizedModule (Submonoid.powers (∏ b ∈ K, columnFn _ hu b))
        (ColumnSpace (Localization.Away (baseProduct B)) u))
      hu (fun K => LocalizedModule.mkLinearMap _ _) hM hcls rfl H hnum hz
      (fun t => (weight_entry_zpow hM _ _ t).trans (hc t)) h0
  · obtain ⟨u, hu⟩ := hB.1
    exact eq_zero_of_class_leadingOn (A := Localization.Away (baseProduct B))
      (N := fun K => LocalizedModule (Submonoid.powers (∏ b ∈ K, columnFn _ hu b))
        (ColumnSpace (Localization.Away (baseProduct B)) u))
      hu (fun K => LocalizedModule.mkLinearMap _ _) hM hcls hnum ha.1 hay

end OblomkovRozansky.Markov
