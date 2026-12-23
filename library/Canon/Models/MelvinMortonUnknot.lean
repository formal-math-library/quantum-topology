import Canon.Topology.Knot.FiniteType.LieWeightSystem
import Canon.Topology.Knot.ColoredJones.KauffmanBracket.ColoredJonesValue
import Canon.Models.UnknotCable
import Canon.Models.UnknotFraming


noncomputable section

namespace MelvinMortonUnknotModel

open Set LaurentPolynomial unitInterval Real Polynomial.Chebyshev RoundUnknotModel
  ConcentricCirclesModel UnknotCableModel
open scoped Manifold TensorProduct

instance : Unique FramedLink.unknot.ι := inferInstanceAs (Unique Unit)

theorem unknot_cable_isBracketValue (n : ℕ) :
    (FramedLink.unknot.cable fun _ => n).IsBracketValue ((-T 2 - T (-2)) ^ n) :=
  ⟨_, ⟨_, ⟨ContinuousMap.id _, ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl _, rfl⟩,
    image_id _⟩, unknot_cable_isBlackboardRibbon n⟩, concentricDiagram_kauffmanBracket⟩

theorem isUnknotBracketValue_eval (P : Polynomial ℤ[T;T⁻¹]) :
    Kauffman.IsUnknotBracketValue P (P.eval (-T 2 - T (-2))) := by
  refine ⟨fun i => (-T 2 - T (-2)) ^ (i default), fun i _ => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = fun _ => n :=
      ⟨i default, funext fun k => by rw [Subsingleton.elim k default]⟩
    exact unknot_cable_isBracketValue n
  · have hrepr : ∀ i : FramedLink.unknot.ι → ℕ,
        (Basis.piTensorProduct fun _ : FramedLink.unknot.ι =>
          Polynomial.basisMonomials ℤ[T;T⁻¹]).repr (⨂ₜ[ℤ[T;T⁻¹]] _, P) i = P.coeff (i default) := by
      intro i
      rw [Basis.piTensorProduct_repr_tprod_apply, Fintype.prod_unique]
      rfl
    rw [Finsupp.sum, Polynomial.eval_eq_sum, Polynomial.sum_def]
    refine (Finset.sum_nbij' (fun i => i default) (fun n => fun _ => n) ?_ ?_ ?_ ?_ ?_).symm
    · intro i hi
      rw [Finsupp.mem_support_iff, hrepr] at hi
      exact Polynomial.mem_support_iff.2 hi
    · intro n hn
      rw [Finsupp.mem_support_iff, hrepr]
      exact Polynomial.mem_support_iff.1 hn
    · intro i _
      exact funext fun k => by rw [Subsingleton.elim k default]
    · intro n _
      rfl
    · intro i _
      rw [hrepr]

def unknotFamily (k : ℕ) : ℤ[T;T⁻¹] := (S ℤ[T;T⁻¹] ((k : ℤ) - 1)).eval (T 2 + T (-2))

theorem isColoredJonesValue_unknotFamily (k : ℕ) :
    FramedLink.unknot.IsColoredJonesValue UnknotFramingModel.unknotFraming
      (fun _ => (k : ℤ)) (unknotFamily k) := by
  have hsq : ((((k : ℤ) - 1).negOnePow : ℤ) : ℤ[T;T⁻¹]) *
      ((((k : ℤ) - 1).negOnePow : ℤ) : ℤ[T;T⁻¹]) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul,
      Units.val_one, Int.cast_one]
  have e : (((k : ℤ) - 1).negOnePow : ℤ) • (S ℤ[T;T⁻¹] ((k : ℤ) - 1)).eval (-T 2 - T (-2)) =
      unknotFamily k := by
    rw [unknotFamily, show -T 2 - T (-2) = -(T 2 + T (-2) : ℤ[T;T⁻¹]) by ring,
      Kauffman.chebyshevS_eval_neg, zsmul_eq_mul, ← mul_assoc, hsq, one_mul]
  refine (FramedLink.isColoredJonesValue_iff_of_framing_eq_zero rfl _ _).2 ?_
  rw [← e]
  exact ⟨_, isUnknotBracketValue_eval (S ℤ[T;T⁻¹] ((k : ℤ) - 1)), by rw [Fintype.sum_unique]⟩

theorem unknotFamily_mul (k : ℕ) :
    (T 2 - T (-2)) * unknotFamily k = T (2 * (k : ℤ)) - T (-(2 * (k : ℤ))) := by
  have h := Kauffman.chebyshevS_eval_quantum ((k : ℤ) - 1)
  rwa [sub_add_cancel] at h

theorem expSubst_T (c : ℚ) (m : ℤ) :
    expSubst c (T m) = PowerSeries.rescale (c * m) (PowerSeries.exp ℚ) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [expSubst, eval₂_T, zpow_natCast, Units.val_pow_eq_pow_val]
    change (PowerSeries.rescale c (PowerSeries.exp ℚ)) ^ n = _
    rw [← map_pow, PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.rescale_rescale]
    congr 1
    push_cast
    ring_nf
  · rw [expSubst, eval₂_T, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    change (PowerSeries.rescale (-c) (PowerSeries.exp ℚ)) ^ n = _
    rw [← map_pow, PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.rescale_rescale]
    congr 1
    push_cast
    ring_nf

theorem coeff_rescale_exp (a : ℚ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.rescale a (PowerSeries.exp ℚ)) =
      a ^ n / (n.factorial : ℚ) := by
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp [div_eq_mul_inv]

theorem coeff_expSubst_unknotFamily (k : ℕ) :
    PowerSeries.coeff 0 (expSubst (-1 / 4) (unknotFamily k)) = k ∧
      PowerSeries.coeff 1 (expSubst (-1 / 4) (unknotFamily k)) = 0 ∧
      PowerSeries.coeff 2 (expSubst (-1 / 4) (unknotFamily k)) = ((k : ℚ) ^ 3 - k) / 24 := by
  have hm := congrArg (expSubst (-1 / 4)) (unknotFamily_mul k)
  simp only [map_mul, map_sub, expSubst_T] at hm
  set E := expSubst (-1 / 4) (unknotFamily k)
  have h1 := congrArg (PowerSeries.coeff 1) hm
  have h2 := congrArg (PowerSeries.coeff 2) hm
  have h3 := congrArg (PowerSeries.coeff 3) hm
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_zero, map_sub, coeff_rescale_exp] at h1 h2 h3
  push_cast at h1 h2 h3
  norm_num [Nat.factorial] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    linear_combination -h1
  · exact h2
  · linear_combination -h3 + h1 / 24

theorem infinite_pos_nat {s : Set ℚ} (h : ∀ k : ℕ, ((k + 1 : ℕ) : ℚ) ∈ s) : s.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((k + 1 : ℕ) : ℚ))
    (fun _ _ hab => Nat.succ_injective (Nat.cast_injective hab)) h

theorem coloredJonesExpansionCoeff_eq_coeff (J : ℕ → ℤ[T;T⁻¹]) (n j : ℕ) (P : Polynomial ℚ)
    (hP : P.natDegree ≤ n) (h : ∀ k : ℕ, 0 < k → (k : ℚ) * P.eval (k : ℚ) =
      PowerSeries.coeff n (expSubst (-1 / 4) (J k))) :
    LaurentPolynomial.coloredJonesExpansionCoeff J n j = P.coeff j := by
  have hex : ∃ Q : Polynomial ℚ, Q.natDegree ≤ n ∧ ∀ k : ℕ, 0 < k → (k : ℚ) * Q.eval (k : ℚ) =
      PowerSeries.coeff n (expSubst (-1 / 4) (J k)) := ⟨P, hP, h⟩
  have key : hex.choose = P := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine infinite_pos_nat fun k => ?_
    have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    exact mul_left_cancel₀ hk ((hex.choose_spec.2 (k + 1) k.succ_pos).trans (h _ k.succ_pos).symm)
  rw [LaurentPolynomial.coloredJonesExpansionCoeff, dif_pos hex, key]

def sinhcSeries (a : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if Even n then (a / 2) ^ n / ((n + 1).factorial : ℚ) else 0

theorem smul_X_mul_sinhcSeries (a : ℚ) :
    (-a) • (PowerSeries.X * sinhcSeries a) =
      PowerSeries.rescale (-a / 2) (PowerSeries.exp ℚ) -
        PowerSeries.rescale (a / 2) (PowerSeries.exp ℚ) := by
  ext n
  rcases n with _ | n
  · rw [PowerSeries.coeff_smul, map_sub, coeff_rescale_exp, coeff_rescale_exp]
    simp
  · rw [PowerSeries.coeff_smul, PowerSeries.coeff_succ_X_mul, map_sub, coeff_rescale_exp,
      coeff_rescale_exp, sinhcSeries, PowerSeries.coeff_mk, neg_div]
    rcases Nat.even_or_odd n with hn | hn
    · rw [if_pos hn, Odd.neg_pow hn.add_one, pow_succ, smul_eq_mul]
      ring
    · rw [if_neg (Nat.not_even_iff_odd.2 hn), Even.neg_pow hn.add_one, smul_eq_mul]
      ring

theorem coeff_sinhcSeries (a : ℚ) (i : ℕ) :
    PowerSeries.coeff i (sinhcSeries a) = a ^ i * PowerSeries.coeff i (sinhcSeries 1) := by
  simp only [sinhcSeries, PowerSeries.coeff_mk]
  split_ifs
  · rw [div_pow, div_pow, one_pow]
    ring
  · ring

theorem constantCoeff_sinhcSeries_one : PowerSeries.constantCoeff (sinhcSeries 1) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, sinhcSeries, PowerSeries.coeff_mk]
  simp

theorem expSubst_unknotFamily (k : ℕ) :
    expSubst (-1 / 4) (unknotFamily k) = ((k : ℚ) • sinhcSeries k) * (sinhcSeries 1)⁻¹ := by
  have hm := congrArg (expSubst (-1 / 4)) (unknotFamily_mul k)
  have e1 : expSubst (-1 / 4) (T 2) - expSubst (-1 / 4) (T (-2)) =
      (-1 : ℚ) • (PowerSeries.X * sinhcSeries 1) := by
    rw [expSubst_T, expSubst_T, smul_X_mul_sinhcSeries,
      show (-1 / 4 : ℚ) * ((2 : ℤ) : ℚ) = -1 / 2 by norm_num,
      show (-1 / 4 : ℚ) * ((-2 : ℤ) : ℚ) = 1 / 2 by norm_num]
  have e2 : expSubst (-1 / 4) (T (2 * (k : ℤ))) - expSubst (-1 / 4) (T (-(2 * (k : ℤ)))) =
      (-(k : ℚ)) • (PowerSeries.X * sinhcSeries k) := by
    rw [expSubst_T, expSubst_T, smul_X_mul_sinhcSeries,
      show (-1 / 4 : ℚ) * ((2 * (k : ℤ) : ℤ) : ℚ) = -(k : ℚ) / 2 by push_cast; ring,
      show (-1 / 4 : ℚ) * ((-(2 * (k : ℤ)) : ℤ) : ℚ) = (k : ℚ) / 2 by push_cast; ring]
  rw [map_mul, map_sub, map_sub, e1, e2, neg_smul, one_smul, neg_smul] at hm
  have key : sinhcSeries 1 * expSubst (-1 / 4) (unknotFamily k) = (k : ℚ) • sinhcSeries k := by
    apply PowerSeries.X_mul_cancel
    rw [mul_smul_comm]
    linear_combination -hm
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by rw [constantCoeff_sinhcSeries_one]; exact one_ne_zero),
    mul_comm, key]

theorem coloredJonesExpansionCoeff_unknotFamily (n : ℕ) :
    LaurentPolynomial.coloredJonesExpansionCoeff unknotFamily n n =
      PowerSeries.coeff n (sinhcSeries 1) := by
  have hP : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      Polynomial.C (PowerSeries.coeff p.1 (sinhcSeries 1) *
        PowerSeries.coeff p.2 (sinhcSeries 1)⁻¹) * Polynomial.X ^ p.1).natDegree ≤ n :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun p hp =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
        (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega)
  rw [coloredJonesExpansionCoeff_eq_coeff unknotFamily n n _ hP fun k _ => ?_,
    Polynomial.finsetSum_coeff, Finset.sum_eq_single (n, 0)]
  · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_inv, constantCoeff_sinhcSeries_one, inv_one, mul_one]
  · intro p hp hne
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    intro h
    apply hne
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    ext <;> simp <;> omega
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero n)) h
  · rw [expSubst_unknotFamily, PowerSeries.coeff_mul, Polynomial.eval_finsetSum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [PowerSeries.coeff_smul, coeff_sinhcSeries (k : ℚ), smul_eq_mul]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring

theorem melvinMortonSeries_unknotFamily :
    LaurentPolynomial.melvinMortonSeries unknotFamily = sinhcSeries 1 ∧
      sinhcSeries 1 = (Khovanov.alexanderConwayUnknot 1)⁻¹ := by
  refine ⟨PowerSeries.ext fun n => ?_, ?_⟩
  · rw [LaurentPolynomial.melvinMortonSeries, PowerSeries.coeff_mk,
      coloredJonesExpansionCoeff_unknotFamily]
  · have h1 : PowerSeries.constantCoeff (sinhcSeries 1) ≠ 0 := by
      rw [constantCoeff_sinhcSeries_one]; exact one_ne_zero
    have h2 : PowerSeries.constantCoeff (sinhcSeries 1)⁻¹ ≠ 0 := by
      rw [PowerSeries.constantCoeff_inv]; exact inv_ne_zero h1
    change sinhcSeries 1 = (sinhcSeries 1)⁻¹⁻¹
    exact ((PowerSeries.inv_eq_iff_mul_eq_one h2).2 (PowerSeries.mul_inv_cancel _ h1)).symm

theorem isColoredJonesValue_one_iff (L : FramedLink (ℝ × ℝ × ℝ))
    (fr : {fr : L.ι → ℤ // ∀ k, L.IsFramingNumber k (fr k)}) (c : ℤ[T;T⁻¹]) :
    L.IsColoredJonesValue fr (fun _ => 1) c ↔ c = 1 := by
  have ht : (⨂ₜ[ℤ[T;T⁻¹]] k, S ℤ[T;T⁻¹] ((fun _ : L.ι => (1 : ℤ)) k - 1)) =
      ⨂ₜ[ℤ[T;T⁻¹]] k, Polynomial.X ^ (fun _ : L.ι => 0) k := by
    simp only [sub_self, S_zero, pow_zero]
  have hv : ∀ c', L.IsMultiBracketValue
      (⨂ₜ[ℤ[T;T⁻¹]] k, S ℤ[T;T⁻¹] ((fun _ : L.ι => (1 : ℤ)) k - 1)) c' ↔ c' = 1 := by
    intro c'
    rw [ht, FramedLink.isMultiBracketValue_tprod_X_pow_iff]
    exact isBracketValue_iff_of_isEmpty (L.cable fun _ => 0) ⟨fun x => Fin.elim0 x.2⟩ c'
  have hf : ∀ c', L.IsFramedColoredJonesValue (fun _ => 1) c' ↔ c' = 1 := by
    intro c'
    rw [FramedLink.IsFramedColoredJonesValue]
    simp_rw [hv]
    simp only [sub_self, Finset.sum_const_zero, Int.negOnePow_zero, Units.val_one, one_smul,
      exists_eq_left]
  rw [FramedLink.IsColoredJonesValue]
  simp_rw [hf]
  have e : (((∑ k, ((fun _ : L.ι => (1 : ℤ)) k - 1) * fr.1 k).negOnePow : ℤ) •
      T (-∑ k, ((fun _ : L.ι => (1 : ℤ)) k ^ 2 - 1) * fr.1 k) : ℤ[T;T⁻¹]) = 1 := by
    simp only [sub_self, zero_mul, one_pow, Finset.sum_const_zero, neg_zero, Int.negOnePow_zero,
      Units.val_one, one_smul]
    exact T_zero
  rw [e]
  simp only [one_mul, exists_eq_left]

theorem ribbon_eq_empty_iff {L L' : FramedLink (ℝ × ℝ × ℝ)}
    (h : Relation.EqvGen FramedLink.Isotopic L L') : L.ribbon = ∅ ↔ L'.ribbon = ∅ := by
  induction h with
  | rel a b hab => obtain ⟨φ, -, hφ⟩ := hab; rw [← hφ, Set.image_eq_empty]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem not_knot_empty :
    ¬ ∃ (L : FramedLink (ℝ × ℝ × ℝ)) (_ : Unique L.ι)
      (_ : {fr : L.ι → ℤ // ∀ k, L.IsFramingNumber k (fr k)}),
      (Quot.mk _ L : FramedLinkClass (ℝ × ℝ × ℝ)) = Quot.mk _ (FramedLink.empty _) := by
  rintro ⟨L, hL, -, h⟩
  have h2 := (ribbon_eq_empty_iff (Quot.eqvGen_exact h)).2
    (Set.eq_empty_iff_forall_notMem.2 (by rintro x ⟨k, -⟩; exact k.elim))
  exact (Set.eq_empty_iff_forall_notMem.1 h2) _ ⟨@default _ hL.toInhabited, 1, 0, rfl⟩

def asSingular (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
    (L : FramedLink (ℝ × ℝ × ℝ)) : SingularFramedLink o 0 where
  ribbon := L.ribbon
  ball i := i.elim0
  ball_mem i := i.elim0
  pairwise_disjoint i := i.elim0
  preimage_ribbon i := i.elim0
  resolution _ := L
  resolution_diff _ := rfl
  preimage_resolution _ i := i.elim0
  preimage_resolution_core _ i := i.elim0
  resolution_core_diff _ _ := rfl

theorem single_mem_zero (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
    (L : FramedLink (ℝ × ℝ × ℝ)) :
    Finsupp.single (Quot.mk _ L) (1 : ℂ) ∈ FramedLinkClass.vassilievFiltration o 0 := by
  apply Submodule.subset_span
  refine ⟨asSingular o L, Fin.elim0, ?_⟩
  simp [SingularFramedLink.combination, asSingular]

end MelvinMortonUnknotModel
