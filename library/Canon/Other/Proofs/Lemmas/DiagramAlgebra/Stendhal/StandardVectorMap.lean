import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.EulerForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedStandardVector
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralTensorInjective
import Canon.Other.Proofs.Lemmas.QuantumGroup.TwistedShapovalovNondegenerate

/-!
# From classes of projectives to standard vectors

A linear map from `V_{λ₁} ⊗ ⋯ ⊗ V_{λ_ℓ}` to `ℚ(q) ⊗ K₀(T^lam)` sending standard vectors to
classes of triples is bijective: onto, as the classes span, and into, as the Euler form matches
the nondegenerate twisted Shapovalov form. Its inverse is an injective map on `K₀(T^lam)` that
turns the Euler form into the twisted Shapovalov form and has the integral form as image.

## Main statements

* `Canon.TensorProductAlgebra.exists_injective_map_of_lift`: the inverse map.
* `Canon.TensorProductAlgebra.eulerSeries_eq_of_map`: it carries the forms to each other.
* `Canon.TensorProductAlgebra.range_eq_integralForm_of_map`: its image.
-/

noncomputable section

namespace Canon.TensorProductAlgebra

universe u v

open CategoryTheory Stendhal QuantumGroup QuantumGroup.HighestWeightTensor TensorProduct
open KLR (laurentExpansion)
open scoped Classical RatFunc

attribute [local instance] KLR.laurentAlgebra

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin ℓ → I → ℕ)

/-- `K₀(T^lam)` is free over Laurent polynomials. -/
lemma free_total_K0 : Module.Free (LaurentPolynomial ℤ) (K0 P lam) :=
  have := fun ν : I →₀ ℕ => free_K0 P lam (ν := ν)
  Module.Free.of_basis (DFinsupp.basis (η := fun ν => Module.Free.ChooseBasisIndex
    (LaurentPolynomial ℤ) (GradedProjective.K0 (degreePiece P lam ν)))
      fun ν => Module.Free.chooseBasis (LaurentPolynomial ℤ)
        (GradedProjective.K0 (degreePiece P lam ν)))

/-- `K₀(T^lam)` is a lattice in its rationalisation. -/
lemma one_tmul_injective :
    Function.Injective fun z : K0 P lam => (1 : RatFunc ℚ) ⊗ₜ[LaurentPolynomial ℤ] z := by
  intro z z' h
  have := free_total_K0 P lam
  have b := Module.Free.chooseBasis (LaurentPolynomial ℤ) (K0 P lam)
  refine b.repr.injective (Finsupp.ext fun a => integralLaurentHom_injective ?_)
  simpa [RingHom.algebraMap_toAlgebra, Algebra.smul_def] using
    congrArg (fun t => (b.baseChange (RatFunc ℚ)).repr t a) h

/-- A combination of standard vectors. -/
abbrev standardCombination : (List (Option I) →₀ LaurentPolynomial ℤ) →ₗ[LaurentPolynomial ℤ]
    HighestWeightTensor D lam :=
  Finsupp.linearCombination _ (standardVector D lam)

/-- A combination of classes of triples. -/
abbrev classCombination :
    (List (Option I) →₀ LaurentPolynomial ℤ) →ₗ[LaurentPolynomial ℤ] K0 P lam :=
  Finsupp.linearCombination _ (classOfList P lam)

/-- A nonzero Laurent polynomial acts injectively on the tensor product. -/
lemma smul_left_cancel_laurent {c : LaurentPolynomial ℤ} (hc : c ≠ 0)
    {z z' : HighestWeightTensor D lam} (h : c • z = c • z') : z = z' := by
  rw [laurent_smul_def, laurent_smul_def] at h
  exact smul_right_injective _
    ((map_ne_zero_iff _ integralLaurentHom_injective).2 hc) h

/-- A class has a nonzero multiple that is a combination of classes of triples. -/
lemma exists_smul_eq_classCombination (x : K0 P lam) :
    ∃ (c : LaurentPolynomial ℤ) (a : List (Option I) →₀ LaurentPolynomial ℤ),
      c ≠ 0 ∧ c • x = classCombination P lam a := by
  obtain ⟨c, hc, h⟩ := exists_smul_mem_span_classOfList P lam x
  rw [plainSpan, Finsupp.mem_span_range_iff_exists_finsupp] at h
  obtain ⟨a, ha⟩ := h
  exact ⟨c, a, hc, ha.symm⟩

/-- A vector has a nonzero multiple that is an integral combination of standard vectors. -/
lemma exists_smul_eq_standardCombination (z : HighestWeightTensor D lam) :
    ∃ (c : LaurentPolynomial ℤ) (a : List (Option I) →₀ LaurentPolynomial ℤ),
      c ≠ 0 ∧ c • z = standardCombination lam a := by
  have hz : z ∈ Submodule.span (RatFunc ℚ) (Set.range (standardVector D lam)) := by
    rw [span_standardVector]; trivial
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l, rfl⟩ := hz
    exact ⟨1, Finsupp.single l 1, one_ne_zero, by simp⟩
  | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨c, a, hc, hy⟩ := hy
    obtain ⟨d, b, hd, hz⟩ := hz
    refine ⟨c * d, d • a + c • b, mul_ne_zero hc hd, ?_⟩
    rw [map_add, map_smul, map_smul, ← hy, ← hz, smul_add, smul_smul, smul_smul, mul_comm d c]
  | smul r y _ hy =>
    obtain ⟨c, a, hc, hy⟩ := hy
    obtain ⟨e, f, he, hr⟩ := NegativeHalf.exists_integralLaurentHom_mul r
    refine ⟨e * c, f • a, mul_ne_zero he hc, ?_⟩
    rw [map_smul, ← hy, laurent_smul_def, laurent_smul_def, laurent_smul_def, smul_smul,
      smul_smul, map_mul, ← hr]
    congr 1
    ring

/-- The forms agree on combinations. -/
lemma eulerSeries_classCombination (a b : List (Option I) →₀ LaurentPolynomial ℤ) :
    eulerSeries P lam (classCombination P lam a) (classCombination P lam b) =
      ((quasiRTwistedForm D lam (standardCombination lam a)
        (standardCombination lam b) : RatFunc ℚ) : LaurentSeries ℚ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' =>
    simp only [map_add, AddMonoidHom.add_apply, LinearMap.add_apply, ha, ha']
  | single l c =>
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add b b' hb hb' => simp only [map_add, hb, hb']
    | single l' c' =>
      simp only [Finsupp.linearCombination_single, eulerSeries_smul_left, eulerSeries_smul_right,
        eulerSeries_classOfList, laurent_smul_def, map_smul, map_smulₛₗ, LinearMap.smul_apply,
        smul_eq_mul, map_mul, RingHom.coe_coe, ← KLR.integralLaurentHom_invert]
      simp only [laurentExpansion, RingHom.comp_apply]

section inverse

variable (ζ : HighestWeightTensor D lam →ₗ[RatFunc ℚ]
    RatFunc ℚ ⊗[LaurentPolynomial ℤ] K0 P lam)
  (hζ : ∀ l, ζ (standardVector D lam l) = 1 ⊗ₜ classOfList P lam l)

include hζ in
/-- Combinations go to combinations. -/
lemma lift_standardCombination (a : List (Option I) →₀ LaurentPolynomial ℤ) :
    ζ (standardCombination lam a) = 1 ⊗ₜ classCombination P lam a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, ha, ha', tmul_add]
  | single l c =>
    simp only [Finsupp.linearCombination_single, laurent_smul_def, map_smul, hζ, tmul_smul]
    rw [algebra_compatible_smul (RatFunc ℚ) c]
    rfl

include hζ in
/-- Such a map is bijective. -/
theorem lift_bijective : Function.Bijective ζ := by
  refine ⟨(injective_iff_map_eq_zero ζ).2 fun z hz => ?_, fun t => ?_⟩
  · obtain ⟨c, a, hc, ha⟩ := exists_smul_eq_standardCombination lam z
    refine smul_left_cancel_laurent lam hc ?_
    rw [smul_zero, ha]
    have h0 : classCombination P lam a = 0 := one_tmul_injective P lam (by
      show (1 : RatFunc ℚ) ⊗ₜ classCombination P lam a = 1 ⊗ₜ 0
      rw [← lift_standardCombination P lam ζ hζ, ← ha, laurent_smul_def, map_smul, hz,
        smul_zero, tmul_zero])
    refine eq_zero_of_forall_standardVector fun l => ?_
    have h := eulerSeries_classCombination P lam a (Finsupp.single l 1)
    rw [h0, map_zero, AddMonoidHom.zero_apply, eq_comm, map_eq_zero,
      Finsupp.linearCombination_single, one_smul] at h
    exact h
  · show t ∈ LinearMap.range ζ
    induction t using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | tmul r x =>
      obtain ⟨c, a, hc, ha⟩ := exists_smul_eq_classCombination P lam x
      have hc' : integralLaurentHom c ≠ 0 :=
        (map_ne_zero_iff _ integralLaurentHom_injective).2 hc
      refine ⟨(r * (integralLaurentHom c)⁻¹) • standardCombination lam a, ?_⟩
      rw [map_smul, lift_standardCombination P lam ζ hζ, ← ha, tmul_smul,
        algebra_compatible_smul (RatFunc ℚ) c, smul_smul, TensorProduct.smul_tmul',
        RingHom.algebraMap_toAlgebra, mul_assoc, inv_mul_cancel₀ hc']
      simp

include hζ in
/-- The inverse is an injective map on `K₀(T^lam)` that sends classes of triples to standard
vectors. -/
theorem exists_injective_map_of_lift :
    ∃ η : K0 P lam →ₗ[LaurentPolynomial ℤ] HighestWeightTensor D lam,
      Function.Injective η ∧ ∀ l, η (classOfList P lam l) = standardVector D lam l := by
  let e := LinearEquiv.ofBijective ζ (lift_bijective P lam ζ hζ)
  let η : K0 P lam →ₗ[LaurentPolynomial ℤ] HighestWeightTensor D lam :=
    { toFun := fun x => e.symm (1 ⊗ₜ x)
      map_add' := fun x y => by rw [tmul_add, map_add]
      map_smul' := fun c x => by
        rw [RingHom.id_apply, laurent_smul_def, ← map_smul, tmul_smul,
          algebra_compatible_smul (RatFunc ℚ) c]
        rfl }
  refine ⟨η, fun x y h => one_tmul_injective P lam (e.symm.injective h), fun l => ?_⟩
  show e.symm (1 ⊗ₜ classOfList P lam l) = _
  rw [← hζ]
  exact e.symm_apply_apply _

end inverse

section map

variable {η : K0 P lam →ₗ[LaurentPolynomial ℤ] HighestWeightTensor D lam}
  (hη : ∀ l, η (classOfList P lam l) = standardVector D lam l)

include hη in
/-- The map is determined by the classes of triples. -/
lemma map_classCombination (a : List (Option I) →₀ LaurentPolynomial ℤ) :
    η (classCombination P lam a) = standardCombination lam a := by
  rw [classCombination, Finsupp.apply_linearCombination]
  congr 1
  exact congrArg _ (funext hη)

include hη in
/-- Two maps that send classes of triples to standard vectors agree. -/
theorem map_unique {η' : K0 P lam →ₗ[LaurentPolynomial ℤ] HighestWeightTensor D lam}
    (hη' : ∀ l, η' (classOfList P lam l) = standardVector D lam l) : η' = η := by
  exact hom_ext_classOfList P lam fun l => by rw [hη', hη]

include hη in
/-- The Euler form is the twisted Shapovalov form of the images. -/
theorem eulerSeries_eq_of_map (x y : K0 P lam) :
    eulerSeries P lam x y =
      ((quasiRTwistedForm D lam (η x) (η y) : RatFunc ℚ) : LaurentSeries ℚ) := by
  obtain ⟨c, a, hc, ha⟩ := exists_smul_eq_classCombination P lam x
  obtain ⟨d, b, hd, hb⟩ := exists_smul_eq_classCombination P lam y
  have hne : ∀ {c : LaurentPolynomial ℤ}, c ≠ 0 → laurentExpansion c ≠ 0 := fun h => by
    rw [laurentExpansion, RingHom.comp_apply, map_ne_zero,
      map_ne_zero_iff _ integralLaurentHom_injective]
    exact h
  refine mul_left_cancel₀ (hne (c := LaurentPolynomial.invert c) (by simpa using hc))
    (mul_left_cancel₀ (hne hd) ?_)
  have h := eulerSeries_classCombination P lam a b
  rw [← map_classCombination P lam hη a, ← map_classCombination P lam hη b, ← ha, ← hb,
    eulerSeries_smul_left, eulerSeries_smul_right, η.map_smul, η.map_smul,
    HighestWeightTensor.laurent_smul_def, HighestWeightTensor.laurent_smul_def] at h
  rw [mul_left_comm, h]
  simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_mul, RingHom.coe_coe,
    ← KLR.integralLaurentHom_invert, laurentExpansion, RingHom.comp_apply]

include hη in
/-- Appending `n` strands of one colour applies the power of the lowering generator. -/
lemma map_appendClass_replicate (x : K0 P lam) (i : I) (n : ℕ) :
    η (appendClass P lam x
        (KLR.K0.of P (KLR.seqModule P ((List.replicate n i).map fun i => (i, 1))))) =
      (F i : QuantumGroup D.rootLattice qVar) ^ n • η x := by
  have hstd : ∀ l, standardVector D lam (l ++ (List.replicate n i).map some) =
      (F i : QuantumGroup D.rootLattice qVar) ^ n • standardVector D lam l := by
    intro l
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ', List.map_append, List.map_singleton, ← List.append_assoc,
        standardVector_append_some, ih, ← mul_smul, ← pow_succ']
  obtain ⟨c, a, hc, ha⟩ := exists_smul_eq_classCombination P lam x
  refine smul_left_cancel_laurent lam hc ?_
  rw [← map_smul, ← LinearMap.smul_apply, ← map_smul, ha, laurent_smul_def,
    smul_comm, ← laurent_smul_def, ← map_smul η, ha]
  clear ha hc c x
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' h h' => simp only [map_add, LinearMap.add_apply, h, h', smul_add]
  | single l c =>
    simp only [Finsupp.linearCombination_single, map_smul, LinearMap.smul_apply,
      appendClass_classOfList, hη, hstd]
    rw [laurent_smul_def, laurent_smul_def, smul_comm]

include hη in
/-- Appending a divided power applies the divided power. -/
lemma map_appendClass_divided (x : K0 P lam) (i : I) (n : ℕ) :
    η (appendClass P lam x (KLR.K0.of P (KLR.seqModule P [(i, n)]))) =
      (dividedF i n : QuantumGroup D.rootLattice qVar) • η x := by
  refine smul_left_cancel_laurent lam (qFactorial_qUnit_ne_zero (D := D) i n) ?_
  rw [← map_smul, qFactorial_smul_appendClass, map_appendClass_replicate P lam hη,
    laurent_smul_def, KLR.integralLaurentHom_qFactorial, dividedF, smul_assoc, smul_smul,
    mul_inv_cancel₀ (NegativeHalf.qFactorial_qVar_pow_ne_zero i n), one_smul]

end map

/-- Appending a red strand tensors with a highest weight vector. -/
lemma map_redClass {m : ℕ} (lam : Fin (m + 1) → I → ℕ)
    {η : K0 P lam →ₗ[LaurentPolynomial ℤ] HighestWeightTensor D lam}
    (hη : ∀ l, η (classOfList P lam l) = standardVector D lam l)
    {η₀ : K0 P (Fin.init lam) →ₗ[LaurentPolynomial ℤ] HighestWeightTensor D (Fin.init lam)}
    (hη₀ : ∀ l, η₀ (classOfList P (Fin.init lam) l) = standardVector D (Fin.init lam) l)
    (x : K0 P (Fin.init lam)) :
    η (redClass P lam x) =
      snoc D lam (η₀ x ⊗ₜ highestWeightVector D (lam (Fin.last m))) := by
  obtain ⟨c, a, hc, ha⟩ := exists_smul_eq_classCombination P (Fin.init lam) x
  refine smul_left_cancel_laurent lam hc ?_
  rw [← map_smul, ← map_smul, ha, laurent_smul_def, ← map_smul, TensorProduct.smul_tmul',
    ← laurent_smul_def, ← map_smul η₀, ha]
  clear ha hc c x
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' h h' => simp only [map_add, h, h', add_tmul]
  | single l c =>
    simp only [Finsupp.linearCombination_single, map_smul, redClass_classOfList, hη, hη₀,
      standardVector_append_none, laurent_smul_def, ← TensorProduct.smul_tmul']

/-- The image is the integral form, when such maps exist for all lists of weights. -/
theorem range_eq_integralForm_of_map
    (hex : ∀ {ℓ : ℕ} (lam : Fin ℓ → I → ℕ),
      ∃ η : K0 P lam →ₗ[LaurentPolynomial ℤ] HighestWeightTensor D lam,
        ∀ l, η (classOfList P lam l) = standardVector D lam l) :
    ∀ {ℓ : ℕ} {lam : Fin ℓ → I → ℕ}
      {η : K0 P lam →ₗ[LaurentPolynomial ℤ] HighestWeightTensor D lam},
      (∀ l, η (classOfList P lam l) = standardVector D lam l) →
        LinearMap.range η = integralForm D lam := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro lam η hη
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      induction x using DirectSum.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | of ν x =>
        let S := fun ν => (integralForm D lam).comap (η ∘ₗ
          DirectSum.lof (LaurentPolynomial ℤ) (I →₀ ℕ)
            (fun ν => GradedProjective.K0 (degreePiece P lam ν)) ν)
        have htop := eq_top_of_appendBlack P (ν := ν) lam S ?_ ?_
        · exact (eq_top_iff.1 htop) (Submodule.mem_top (x := x))
        · show η (K0.of P lam _) ∈ integralForm D lam
          rw [of_free_eq_classOfList_nil, hη, standardVector_nil]
          exact Submodule.subset_span rfl
        · intro ν Q i n hQ
          show η (K0.of P lam (appendDivided P lam Q i n)) ∈ integralForm D lam
          rw [of_appendDivided, map_smul, map_appendClass_divided P lam hη]
          exact Submodule.smul_mem _ _ (dividedF_smul_mem_integralForm i n hQ)
    · rw [← span_dividedStandardVector, Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      induction w using List.reverseRecOn with
      | nil =>
        refine ⟨classOfList P lam [], ?_⟩
        rw [hη, standardVector_nil, dividedStandardVector_nil]
      | append_singleton w s ih =>
        rcases s with _ | ⟨i, r⟩
        · rw [show dividedStandardVector D lam (w ++ [none]) = 0 by
            simp [dividedStandardVector, dividedStandardVectorFromRight]]
          exact zero_mem _
        · obtain ⟨y, hy⟩ := ih
          rw [dividedStandardVector_append_some, ← hy, ← map_appendClass_divided P lam hη]
          exact LinearMap.mem_range_self _ _
  | succ m ih =>
    intro lam η hη
    obtain ⟨η₀, hη₀⟩ := hex (Fin.init lam)
    have hrange := ih hη₀
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      induction x using DirectSum.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | of ν x =>
        let S := fun ν => (integralForm D lam).comap (η ∘ₗ
          DirectSum.lof (LaurentPolynomial ℤ) (I →₀ ℕ)
            (fun ν => GradedProjective.K0 (degreePiece P lam ν)) ν)
        have htop := eq_top_of_appendRed_appendBlack P (ν := ν) lam S ?_ ?_
        · exact (eq_top_iff.1 htop) (Submodule.mem_top (x := x))
        · intro ν Q
          show η (K0.of P lam (appendRedObj P lam Q)) ∈ integralForm D lam
          rw [appendRedObj, ← redClass_of, map_redClass P lam hη hη₀]
          refine snoc_mem_integralForm ?_ highestWeightVector_mem_integralHighestWeight
          rw [← hrange]
          exact LinearMap.mem_range_self _ _
        · intro ν Q i n hQ
          show η (K0.of P lam (appendDivided P lam Q i n)) ∈ integralForm D lam
          rw [of_appendDivided, map_smul, map_appendClass_divided P lam hη]
          exact Submodule.smul_mem _ _ (dividedF_smul_mem_integralForm i n hQ)
    · rw [← span_dividedStandardVector, Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      induction w using List.reverseRecOn with
      | nil =>
        rw [show dividedStandardVector D lam [] = 0 by
          simp [dividedStandardVector, dividedStandardVectorFromRight]]
        exact zero_mem _
      | append_singleton w s ihw =>
        rcases s with _ | ⟨i, r⟩
        · have hmem : dividedStandardVector D (Fin.init lam) w ∈ LinearMap.range η₀ := by
            rw [hrange]
            exact dividedStandardVector_mem_integralForm _ w
          obtain ⟨y, hy⟩ := hmem
          rw [dividedStandardVector_append_none, ← hy, ← map_redClass P lam hη hη₀]
          exact LinearMap.mem_range_self _ _
        · obtain ⟨y, hy⟩ := ihw
          rw [dividedStandardVector_append_some, ← hy, ← map_appendClass_divided P lam hη]
          exact LinearMap.mem_range_self _ _

end Canon.TensorProductAlgebra

end
