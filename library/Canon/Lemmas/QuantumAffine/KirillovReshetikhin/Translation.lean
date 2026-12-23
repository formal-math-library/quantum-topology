import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.KeyLemma

/-!
# Translating the points

Multiplying all points by a nonzero number respects the relations of the screening modules, so it
maps the string character of a string at `b` to that of the string at `b t`: a string character is
determined by the string.

## Main statements

* `QuantumGroup.QuantumAffine.screeningOperator_translate`.
* `QuantumGroup.QuantumAffine.IsStringCharacter.translate_eq`.
-/

open AddMonoidAlgebra

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- The points of the exponent vectors multiplied by `t`. -/
noncomputable def translatePoints (t : ℂˣ) : (I × ℂˣ →₀ ℤ) →+ (I × ℂˣ →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom fun x => (x.1, x.2 * t)

/-- The translate of one variable. -/
@[simp]
theorem translatePoints_single (t : ℂˣ) (x : I × ℂˣ) (n : ℤ) :
    translatePoints t (Finsupp.single x n) = Finsupp.single (x.1, x.2 * t) n :=
  Finsupp.mapDomain_single

/-- A translated exponent. -/
theorem translatePoints_apply (t : ℂˣ) (m : I × ℂˣ →₀ ℤ) (x : I × ℂˣ) :
    translatePoints t m (x.1, x.2 * t) = m x :=
  Finsupp.mapDomain_apply (f := fun x : I × ℂˣ => (x.1, x.2 * t))
    (Function.injective_id.prodMap (mul_left_injective t)) m x

variable [Fintype I] [DecidableEq I]

/-- The translate of `A_{i,c}`. -/
theorem translatePoints_aExponent (t : ℂˣ) (i : I) (c : ℂˣ) :
    translatePoints t (aExponent C q i c) = aExponent C q i (c * t) := by
  simp [aExponent, rootExponent, mul_right_comm]

/-- The ring endomorphism of the translation. -/
noncomputable def translateRingHom (t : ℂˣ) : QCharacterRing I →+* QCharacterRing I :=
  mapDomainRingHom ℤ (translatePoints t)

/-- **Translation keeps the kernels of the screening operators.** -/
theorem screeningOperator_translate (t : ℂˣ) (i : I) {P : QCharacterRing I}
    (hP : screeningOperator C q i P = 0) :
    screeningOperator C q i (translateRingHom t P) = 0 := by
  let f : (ℂˣ →₀ QCharacterRing I) →+ (ℂˣ →₀ QCharacterRing I) :=
    Finsupp.liftAddHom fun x =>
      (Finsupp.singleAddHom (x * t)).comp (translateRingHom t).toAddMonoidHom
  have hsingle : ∀ x g, f (Finsupp.single x g) = Finsupp.single (x * t) (translateRingHom t g) :=
    fun x g => by simp [f]
  have hsmul : ∀ (g : QCharacterRing I) (v : ℂˣ →₀ QCharacterRing I),
      f (g • v) = translateRingHom t g • f v := fun g v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [smul_add, map_add, hv, hw]
    | single x g' =>
      rw [Finsupp.smul_single, hsingle, hsingle, Finsupp.smul_single, smul_eq_mul, map_mul,
        smul_eq_mul]
  have hA : ∀ u c, translateRingHom t (single u c : QCharacterRing I) =
      single (translatePoints t u) c := fun u c => mapDomain_single
  have hrel : ∀ v ∈ screeningRelations C q i, f v ∈ screeningRelations C q i := fun v hv => by
    induction hv using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw
    | smul g v _ hv => rw [hsmul]; exact Submodule.smul_mem _ _ hv
    | mem v hv =>
      obtain ⟨x, rfl⟩ := hv
      refine Submodule.subset_span ⟨x * t, ?_⟩
      simp [hsingle, hA, translatePoints_aExponent, mul_right_comm]
  let Ψ : ScreeningModule C q i →+ ScreeningModule C q i :=
    QuotientAddGroup.map (screeningRelations C q i).toAddSubgroup
      (screeningRelations C q i).toAddSubgroup f hrel
  suffices h : screeningOperator C q i (translateRingHom t P) = Ψ (screeningOperator C q i P) by
    rw [h, hP, map_zero]
  clear hP
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | single m c =>
    have hraw : screeningValue C q i (translatePoints t m) =
        Ψ (screeningValue C q i m) := by
      change _ = Submodule.Quotient.mk (f _)
      rw [screeningValue, map_finsuppSum, translatePoints, Finsupp.mapDomain.addMonoidHom_apply,
        Finsupp.sum_mapDomain_index_inj (f := fun x : I × ℂˣ => (x.1, x.2 * t))
          (Function.injective_id.prodMap (mul_left_injective t))]
      congr 1
      refine Finsupp.sum_congr fun x _ => ?_
      split_ifs <;> simp [hsingle, hA, translatePoints]
    rw [hA]
    change Finsupp.linearCombination ℤ _ (Finsupp.single (translatePoints t m) c) =
      Ψ (Finsupp.linearCombination ℤ _ (Finsupp.single m c))
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_zsmul, hraw]

/-- The string character at `b t` is the translate of that at `b`. -/
theorem IsStringCharacter.translate_eq (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {i : I}
    {n : ℕ} {b t : ℂˣ} {χ χ' : QCharacterRing I} (hχ : IsStringCharacter C q i n b χ)
    (hχ' : IsStringCharacter C q i n (b * t) χ') : χ' = translateRingHom t χ := by
  classical
  have hstr : translatePoints t (stringExponent (qPow C q i) i n b) =
      stringExponent (qPow C q i) i n (b * t) := by
    simp [stringExponent, mul_right_comm]
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_exists_neg hC hq
    (fun j => by rw [map_sub, hχ'.screening, screeningOperator_translate t j (hχ.screening j),
      sub_zero]) fun x hx => ?_
  rw [show χ' - translateRingHom t χ = (χ' - single (stringExponent (qPow C q i) i n (b * t)) 1) -
      translateRingHom t (χ - single (stringExponent (qPow C q i) i n b) 1) by
    rw [map_sub, show translateRingHom t (single (stringExponent (qPow C q i) i n b) 1) = _ from
      mapDomain_single, hstr, sub_sub_sub_cancel_right], coeff_sub, Finsupp.sub_apply] at hx
  by_cases h1 : (χ' - single (stringExponent (qPow C q i) i n (b * t)) 1).coeff x = 0
  · rw [h1, zero_sub, neg_ne_zero] at hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hx))
    obtain ⟨y, hy⟩ := (isStrictlyRightNegative_of_mem_belowSet hC hq (hχ.below hm)).exists_neg
    exact ⟨(y.1, y.2 * t), by rw [translatePoints_apply]; exact hy⟩
  · exact (isStrictlyRightNegative_of_mem_belowSet hC hq
      (hχ'.below (Finsupp.mem_support_iff.mpr h1))).exists_neg

/-- The string character of the empty string is `1`. -/
theorem IsStringCharacter.eq_one {i : I} {b : ℂˣ} {χ : QCharacterRing I}
    (hχ : IsStringCharacter C q i 0 b χ) : χ = 1 := by
  rw [← sub_eq_zero]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
  have h := mem_supported'.mp hχ.below m fun ⟨_, ⟨h, _⟩, _⟩ => h rfl
  simpa [one_def] using h

end QuantumGroup.QuantumAffine
