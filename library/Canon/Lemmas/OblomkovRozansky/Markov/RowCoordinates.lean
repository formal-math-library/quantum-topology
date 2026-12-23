/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Markov.FibreClass
import Canon.Lemmas.OblomkovRozansky.Markov.RowModel
import Canon.Lemmas.OblomkovRozansky.Markov.FibreProjection
import Canon.Lemmas.OblomkovRozansky.WeightedCechCoordinates

/-!
# The chart coordinates of a module over the two covers of the row space

Over a set of charts of rank `n + 1` and one of them `w₀` a module with a model has coordinates in
the families of polynomials in the translation coordinates over those in the homogeneous
coordinates of `w₀`.  There the members of the row space are linear forms, those with a free word
before `w₀` are units times the homogeneous coordinates, the leading differential is that of the
partial derivatives and the degree is that in the homogeneous coordinates.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.columnScalar`: a product of members over the charts.
* `OblomkovRozansky.Markov.columnPoint`: the coordinates of the module.

## Main results

* `OblomkovRozansky.Markov.IsRowModel.isCoordinates`: they are coordinates.
* `OblomkovRozansky.Markov.IsRowModel.columnPoint_d₀`: the leading differential.
-/

noncomputable section

open Finset MatrixFactorization MatrixFactorization.BorelSpace MvPolynomial
open LocalizedCech LocalizedCech.WeightedModule

namespace OblomkovRozansky.Markov

variable {n : ℕ} (A₁ : Finset (ChartIndex (n + 1)))

/-- The product of the functions of the charts. -/
abbrev baseProduct : restrictedRing (n + 1) :=
  ∏ w ∈ A₁, ⟨_, ((closureCover (n + 1)).fn w).2.1.1⟩

variable {A : Type} [CommRing A] [Algebra (restrictedRing (n + 1)) A]
  [IsLocalization.Away (baseProduct A₁) A]

variable (A) in
/-- The map to the functions where all the charts are defined. -/
abbrev baseMap : restrictedRing (n + 1) →+* A :=
  algebraMap _ _

include A₁ in
theorem isUnit_baseMap_fn {w : ChartIndex (n + 1)} (hw : w ∈ A₁) :
    IsUnit (baseMap A ⟨_, ((closureCover (n + 1)).fn w).2.1.1⟩) := by
  refine isUnit_of_dvd_unit (map_dvd (baseMap A) ?_)
    (IsLocalization.Away.algebraMap_isUnit (baseProduct A₁))
  exact Finset.dvd_prod_of_mem _ hw

variable {A₁} {w₀ : ChartIndex (n + 1)}

/-- The ring of the homogeneous coordinates of a chart. -/
abbrev ColumnRing (A : Type) [CommRing A] (w₀ : ChartIndex (n + 1)) : Type :=
  MvPolynomial (FreeWord (ofLex w₀.1)) A

/-- The chain module of a column in these coordinates. -/
abbrev ColumnSpace (A : Type) [CommRing A] (w₀ : ChartIndex (n + 1)) : Type :=
  Finset (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) (ColumnRing A w₀)

/-- A word in front of the chart as a member of the row space. -/
def freeMember (p : FreeWord (ofLex w₀.1)) : ChartIndex (n + 2) :=
  ⟨toLex (Fin.cons (p.1.1 :: ofLex w₀.1 p.1.2) (ofLex w₀.1)), cons_mem_chartWords w₀.2 _ _⟩

variable (hw₀ : w₀ ∈ A₁)

include hw₀ in
theorem isChartRing_baseMap : IsChartRing (baseMap A) (ofLex w₀.1) :=
  (isChartRing_of_isUnit w₀ (isUnit_baseMap_fn A₁ hw₀)).1

include hw₀ in
theorem freeMember_injective [Nontrivial A] :
    Function.Injective (freeMember (w₀ := w₀)) := by
  rintro ⟨⟨a, i⟩, hp⟩ ⟨⟨b, j⟩, hq⟩ h
  have h₀ : a :: ofLex w₀.1 i = b :: ofLex w₀.1 j := by
    simpa [freeMember] using congrArg (fun W : ChartIndex (n + 2) => ofLex W.1 0) h
  obtain ⟨rfl, hij⟩ := List.cons_eq_cons.1 h₀
  obtain rfl : i = j := by
    by_contra hne
    simpa [Pi.single_apply, Ne.symm hne] using
      apply_eq_of_word_eq (isChartRing_baseMap hw₀) hij (Pi.single i (1 : A))
  rfl

variable (A) in
/-- A polynomial in the free entries in the coordinates of the chart. -/
def chartCoordinates : MvPolynomial (RowIndex n) (restrictedRing (n + 1)) →+*
    MvPolynomial (Fin (n + 1)) (ColumnRing A w₀) :=
  (rowChartEquiv (isChartRing_baseMap hw₀)
    (isSuffixClosed_of_mem_chartWords w₀.2)).symm.toRingHom.comp (MvPolynomial.map (baseMap A))

theorem chartCoordinates_C (a : restrictedRing (n + 1)) :
    chartCoordinates A hw₀ (C a) = C (C (baseMap A a)) := by
  rw [chartCoordinates, RingHom.comp_apply, map_C]
  exact (rowChartEquiv (isChartRing_baseMap hw₀)
    (isSuffixClosed_of_mem_chartWords w₀.2)).symm.commutes _

theorem jointPolynomial_base (w : ChartIndex (n + 1)) :
    jointPolynomial n (X (baseEmbedding n w)) = C ⟨_, ((closureCover (n + 1)).fn w).2.1.1⟩ := by
  show (rowRingEquiv n).symm (aeval (jointFn n) (X (baseEmbedding n w))) = _
  rw [aeval_X, AlgEquiv.symm_apply_eq]
  exact Subtype.ext (rowBaseCover_fn_eq w)

theorem jointPolynomial_fibre {W : ChartIndex (n + 2)} {w' : ChartIndex (n + 1)}
    {l : List (Fin 2)} (h : ofLex W.1 = Fin.cons l (ofLex w'.1)) :
    jointPolynomial n (X (fibreEmbedding n W)) =
      C ⟨_, ((closureCover (n + 1)).fn w').2.1.1⟩ * memberPolynomial l (ofLex w'.1) := by
  show (rowRingEquiv n).symm (aeval (jointFn n) (X (fibreEmbedding n W))) = _
  rw [aeval_X, AlgEquiv.symm_apply_eq]
  exact Subtype.ext (rowCover_fn_eq h)

theorem jointPolynomial_indexProd (A₁ : Finset (ChartIndex (n + 1))) :
    jointPolynomial n (indexProd (A₁.map (baseEmbedding n).toEmbedding)) = C (baseProduct A₁) := by
  simp only [indexProd, Finset.prod_map, map_prod]
  exact Finset.prod_congr rfl fun w _ => jointPolynomial_base w

variable (A) in
/-- The members over the chart, as functions of the homogeneous coordinates. -/
def columnScalar : MvPolynomial (JointIndex n) ℂ →+* ColumnRing A w₀ :=
  MvPolynomial.constantCoeff.comp ((chartCoordinates A hw₀).comp (jointPolynomial n))

/-- A member of the row space is linear in the homogeneous coordinates. -/
theorem exists_chartCoordinates_fibre (W : ChartIndex (n + 2)) :
    ∃ r ∈ Ideal.span (Set.range (X : FreeWord (ofLex w₀.1) → ColumnRing A w₀)),
      chartCoordinates A hw₀ (jointPolynomial n (X (fibreEmbedding n W))) = C r := by
  obtain ⟨w', a, j, h⟩ := exists_chart_eq_cons W
  obtain ⟨c, hc⟩ := exists_map_memberPolynomial_eq (φ := baseMap A) (isChartRing_baseMap hw₀)
    (isSuffixClosed_of_mem_chartWords w₀.2) (a :: ofLex w'.1 j) (ofLex w'.1)
  refine ⟨C (baseMap A ⟨_, ((closureCover (n + 1)).fn w').2.1.1⟩) * ∑ p, C (c p) * X p,
    Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun p _ =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨p, rfl⟩)), ?_⟩
  rw [jointPolynomial_fibre h, map_mul, chartCoordinates_C, map_mul (C (σ := Fin (n + 1)))]
  congr 1
  rw [chartCoordinates, RingHom.comp_apply, hc]
  exact (rowChartEquiv (isChartRing_baseMap hw₀)
    (isSuffixClosed_of_mem_chartWords w₀.2)).symm_apply_apply _

/-- The members have no translation coordinates. -/
theorem chartCoordinates_jointPolynomial (q : MvPolynomial (JointIndex n) ℂ) :
    chartCoordinates A hw₀ (jointPolynomial n q) = C (columnScalar A hw₀ q) := by
  suffices H : ∃ r, chartCoordinates A hw₀ (jointPolynomial n q) = C r by
    obtain ⟨r, hr⟩ := H
    rw [columnScalar, RingHom.comp_apply, RingHom.comp_apply, hr, constantCoeff_C]
  induction q using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C (baseMap A (algebraMap ℂ (restrictedRing (n + 1)) c)), ?_⟩
    rw [← chartCoordinates_C hw₀]
    congr 1
    show (rowRingEquiv n).symm (aeval (jointFn n) (C c)) = _
    rw [aeval_C, AlgEquiv.commutes, IsScalarTower.algebraMap_apply ℂ (restrictedRing (n + 1))]
    rfl
  | add p q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨r', hr'⟩ := hq
    exact ⟨r + r', by rw [map_add, map_add, hr, hr', map_add]⟩
  | mul_X p i hp =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨r', hr'⟩ : ∃ r', chartCoordinates A hw₀ (jointPolynomial n (X i)) = C r' := by
      obtain ⟨u, rfl⟩ := toLex.surjective i
      rcases u with w | W
      · exact ⟨_, (congrArg _ (jointPolynomial_base w)).trans
          (chartCoordinates_C (A := A) hw₀ _)⟩
      · exact (exists_chartCoordinates_fibre hw₀ W).imp fun _ h => h.2
    exact ⟨r * r', by rw [map_mul, map_mul, hr, hr', map_mul]⟩

theorem columnScalar_eq {q : MvPolynomial (JointIndex n) ℂ} {r : ColumnRing A w₀}
    (h : chartCoordinates A hw₀ (jointPolynomial n q) = C r) : columnScalar A hw₀ q = r :=
  C_injective _ _ ((chartCoordinates_jointPolynomial hw₀ q).symm.trans h)

/-- The members of the row space are in the ideal of the homogeneous coordinates. -/
theorem columnScalar_fibre_mem (W : ChartIndex (n + 2)) :
    columnScalar A hw₀ (X (fibreEmbedding n W)) ∈
      Ideal.span (Set.range (X : FreeWord (ofLex w₀.1) → ColumnRing A w₀)) := by
  obtain ⟨r, hr, h⟩ := exists_chartCoordinates_fibre (A := A) hw₀ W
  rwa [columnScalar_eq (A := A) hw₀ h]

/-- The members with a free word are units times the coordinates. -/
theorem exists_columnScalar_freeMember (p : FreeWord (ofLex w₀.1)) :
    ∃ u : A, IsUnit u ∧
      columnScalar A hw₀ (X (fibreEmbedding n (freeMember p))) = C u * X p := by
  refine ⟨_, (isUnit_baseMap_fn A₁ hw₀).mul (isChartRing_baseMap hw₀), columnScalar_eq hw₀ ?_⟩
  rw [jointPolynomial_fibre (w' := w₀) (l := p.1.1 :: ofLex w₀.1 p.1.2) rfl, map_mul,
    chartCoordinates_C, chartCoordinates, RingHom.comp_apply,
    map_memberPolynomial_free (isChartRing_baseMap hw₀) (isSuffixClosed_of_mem_chartWords w₀.2),
    map_mul (rowChartEquiv _ _).symm.toRingHom,
    show ∀ a b : A, C (σ := Fin (n + 1)) (C (a * b) * (X p : ColumnRing A w₀)) =
        C (C a) * (C (C b) * C (X p)) from fun a b => by rw [map_mul, map_mul, map_mul, mul_assoc]]
  refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) ?_ ?_)
  · exact (rowChartEquiv (isChartRing_baseMap hw₀)
      (isSuffixClosed_of_mem_chartWords w₀.2)).symm.commutes _
  · exact (rowChartEquiv (isChartRing_baseMap hw₀)
      (isSuffixClosed_of_mem_chartWords w₀.2)).symm_apply_apply _

theorem columnScalar_indexProd :
    columnScalar A hw₀ (indexProd (A₁.map (baseEmbedding n).toEmbedding)) =
      C (baseMap A (baseProduct A₁)) :=
  columnScalar_eq hw₀ (by rw [jointPolynomial_indexProd, chartCoordinates_C])

/-- A polynomial over the localisation is one over the functions, up to a power of the product. -/
theorem exists_chartCoordinates_eq (v : MvPolynomial (Fin (n + 1)) (ColumnRing A w₀)) :
    ∃ (k : ℕ) (p : MvPolynomial (RowIndex n) (restrictedRing (n + 1))),
      chartCoordinates A hw₀ p = C (C (baseMap A (baseProduct A₁) ^ k)) * v := by
  obtain ⟨q, hq⟩ := (rowChartEquiv (isChartRing_baseMap hw₀)
    (isSuffixClosed_of_mem_chartWords w₀.2)).symm.surjective v
  let := MvPolynomial.algebraMvPolynomial (σ := RowIndex n) (R := restrictedRing (n + 1))
    (S := A)
  have hloc : IsLocalization ((Submonoid.powers (baseProduct A₁)).map (C (σ := RowIndex n)))
      (MvPolynomial (RowIndex n) A) := MvPolynomial.isLocalization _ _
  obtain ⟨⟨p, ⟨_, a, ⟨k, rfl⟩, rfl⟩⟩, e⟩ := IsLocalization.surj
    ((Submonoid.powers (baseProduct A₁)).map (C (σ := RowIndex n))) q
  refine ⟨k, p, ?_⟩
  rw [← map_pow, ← chartCoordinates_C (A := A) hw₀, ← hq, chartCoordinates, RingHom.comp_apply,
    RingHom.comp_apply]
  refine (congrArg _ e.symm).trans ?_
  rw [map_mul, mul_comm]
  rfl

/-- A polynomial with zero coordinates is killed by a power of the product. -/
theorem exists_mul_eq_zero {p : MvPolynomial (RowIndex n) (restrictedRing (n + 1))}
    (hp : chartCoordinates A hw₀ p = 0) : ∃ k : ℕ, C (baseProduct A₁ ^ k) * p = 0 := by
  let := MvPolynomial.algebraMvPolynomial (σ := RowIndex n) (R := restrictedRing (n + 1))
    (S := A)
  have hloc : IsLocalization ((Submonoid.powers (baseProduct A₁)).map (C (σ := RowIndex n)))
      (MvPolynomial (RowIndex n) A) := MvPolynomial.isLocalization _ _
  have h0 : algebraMap _ (MvPolynomial (RowIndex n) A) p = 0 :=
    (map_eq_zero_iff (rowChartEquiv (isChartRing_baseMap (A := A) hw₀)
      (isSuffixClosed_of_mem_chartWords w₀.2)).symm (AlgEquiv.injective _)).1 hp
  obtain ⟨⟨_, a, ⟨k, rfl⟩, rfl⟩, h⟩ := (IsLocalization.map_eq_zero_iff
    ((Submonoid.powers (baseProduct A₁)).map (C (σ := RowIndex n))) _ p).1 h0
  exact ⟨k, h⟩

/-- **The degree**: the part without translations of a homogeneous polynomial is homogeneous in
the homogeneous coordinates. -/
theorem isHomogeneous_chartCoordinates {p : MvPolynomial (RowIndex n) (restrictedRing (n + 1))}
    {d : ℕ} (hp : p.IsHomogeneous d) :
    IsHomogeneous (coeff 0 (chartCoordinates A hw₀ p) : ColumnRing A w₀) d := by
  set E := (rowChartEquiv (isChartRing_baseMap (A := A) hw₀)
    (isSuffixClosed_of_mem_chartWords w₀.2)).symm with hE
  let F : MvPolynomial (RowIndex n) A →ₐ[A] ColumnRing A w₀ :=
    { MvPolynomial.constantCoeff.comp E.toRingHom with
      commutes' := fun a => by
        show constantCoeff (E (algebraMap _ _ a)) = _
        rw [E.commutes]
        exact constantCoeff_C _ _ }
  have hX : ∀ o, (F (X o)).IsHomogeneous 1 := fun o => by
    show (constantCoeff (sumAlgEquiv (A) (Fin (n + 1)) (FreeWord (ofLex w₀.1))
      (linearSubst _ (X o)))).IsHomogeneous 1
    rw [linearSubst_X, map_sum, map_sum, Fintype.sum_sum_type]
    refine (IsHomogeneous.sum _ _ _ fun i _ => ?_).add (IsHomogeneous.sum _ _ _ fun i _ => ?_)
    · simp [isHomogeneous_zero]
    · simpa using (isHomogeneous_C (FreeWord (ofLex w₀.1)) _).mul (isHomogeneous_X _ i)
  have h := (hp.map (baseMap A)).aeval (fun o => F (X o)) hX
  rw [one_mul] at h
  rw [show aeval (fun o => F (X o)) = F from MvPolynomial.algHom_ext fun o => by simp] at h
  exact h

section Point

variable {χ : JointIndex n → ScaledTorus (n + 2) 1 × ℤˣ →* ℂˣ}
  {δ : ScaledTorus (n + 2) 1 × ℤˣ →* ℂˣ} {M : WeightedModule χ δ} {κ : Type}
  (split : M.carrier ≃+
    (κ →₀ (Finset (Fin (n + 1)) → MvPolynomial (RowIndex n) (restrictedRing (n + 1)))))

variable (A) in
/-- The coordinates of the module over the chart. -/
def columnPoint : M.carrier →+ (κ → ColumnSpace A w₀) :=
  AddMonoidHom.mk' (fun m c R => chartCoordinates A hw₀ (split m c R)) fun m m' => by
    funext c R
    simp [map_add]

theorem columnPoint_apply (m : M.carrier) (c : κ) (R : Finset (Fin (n + 1))) :
    columnPoint A hw₀ split m c R = chartCoordinates A hw₀ (split m c R) :=
  rfl

variable {split} {L : M.LevelSplit} (hM : IsRowModel L split)

include hM in
/-- **They are coordinates.** -/
theorem IsRowModel.isCoordinates :
    M.IsCoordinates (A₁.map (baseEmbedding n).toEmbedding) (columnScalar A hw₀)
      (columnPoint A hw₀ split) where
  map_smul q m := by
    funext c R
    rw [columnPoint_apply, hM.split_smul, map_mul, chartCoordinates_jointPolynomial,
      ← smul_eq_C_mul]
    rfl
  isUnit := by
    rw [columnScalar_indexProd]
    exact (IsLocalization.Away.algebraMap_isUnit (baseProduct A₁)).map C
  finite m := ⟨(split m).support, fun c hc => by
    funext R
    rw [columnPoint_apply, Finsupp.notMem_support_iff.1 hc]
    exact map_zero _⟩
  exists_eq S v hv := by
    classical
    choose k p hp using fun i : κ × Finset (Fin (n + 1)) =>
      exists_chartCoordinates_eq hw₀ (v i.1 i.2)
    set T := S ×ˢ (univ : Finset (Finset (Fin (n + 1))))
    refine ⟨T.sup k, split.symm (Finsupp.onFinset S (fun c R => if c ∈ S then
      C (baseProduct A₁ ^ (T.sup k - k (c, R))) * p (c, R) else 0)
      fun c hc => by_contra fun h => hc (funext fun R => if_neg h)), ?_⟩
    funext c R
    rw [columnPoint_apply, AddEquiv.apply_symm_apply, Finsupp.onFinset_apply]
    by_cases hc : c ∈ S
    swap
    · simp only [if_neg hc, map_zero, Pi.smul_apply, hv c hc, smul_zero, Pi.zero_apply]
    rw [if_pos hc, map_mul, hp, chartCoordinates_C, map_pow, ← mul_assoc, ← map_mul C,
      ← map_mul C, ← pow_add,
      Nat.sub_add_cancel (Finset.le_sup
        (show (c, R) ∈ T from Finset.mem_product.2 ⟨hc, Finset.mem_univ R⟩)),
      columnScalar_indexProd, ← map_pow C, ← smul_eq_C_mul]
    rfl
  exists_smul_eq_zero m hm := by
    classical
    choose k hk using fun i : κ × Finset (Fin (n + 1)) => exists_mul_eq_zero (A := A) hw₀
      (p := split m i.1 i.2) (congrFun (congrFun hm i.1) i.2)
    set T := (split m).support ×ˢ (univ : Finset (Finset (Fin (n + 1))))
    refine ⟨T.sup k, split.injective (Finsupp.ext fun c => funext fun R => ?_)⟩
    rw [map_zero, hM.split_smul, map_pow, jointPolynomial_indexProd, ← map_pow C]
    by_cases hc : c ∈ (split m).support
    swap
    · rw [Finsupp.notMem_support_iff.1 hc]
      exact mul_zero _
    rw [← Nat.sub_add_cancel (Finset.le_sup (f := k) (show (c, R) ∈ T from
        Finset.mem_product.2 ⟨hc, Finset.mem_univ R⟩)), pow_add, map_mul, mul_assoc, hk (c, R),
      mul_zero]
    rfl

include hM in
/-- **The leading differential is that of the partial derivatives.** -/
theorem IsRowModel.columnPoint_d₀ (m : M.carrier) (c : κ) :
    columnPoint A hw₀ split (L.d₀ m) c =
      FibreKoszul.translationDifferential (ColumnRing A w₀) (Fin (n + 1))
        (columnPoint A hw₀ split m c) := by
  funext R
  rw [columnPoint_apply, hM.split_d₀, map_sum, FibreKoszul.translationDifferential,
    WeylKoszul.koszul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, smul_eq_C_mul]
  congr 1
  · simp [LocalizedCech.sign, map_pow]
  · exact map_translation_eq_pderiv (φ := baseMap A) (isChartRing_baseMap hw₀)
      (isSuffixClosed_of_mem_chartWords w₀.2) i _

end Point

end OblomkovRozansky.Markov
