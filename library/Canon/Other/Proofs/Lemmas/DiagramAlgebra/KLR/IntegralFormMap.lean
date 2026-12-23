import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.DividedPowerClasses
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.FormLinear
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.GrothendieckGroup
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Surjectivity
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralFormWords
import Canon.Other.Proofs.Lemmas.QuantumGroup.NegativeHalf.Nondegenerate
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Free

/-!
# The integral form of `f` and the Grothendieck group of KLR algebras

If the classes of single strands satisfy the quantum Serre relations and the form on plain words
is that of `f`, the combinations of products of divided powers that vanish in `f` are those that
vanish in `K₀(R)`: one inclusion is that `f` acts on `ℚ(q) ⊗ K₀(R)`, which contains `K₀(R)` as it
is free, and the other is the nondegeneracy of the form of `f`. Hence `θ^(w) ↦ [P_w]` is an
isomorphism `_A f ≅ K₀(R)`.

## Main definitions

* `Canon.KLR.integralFormEquiv`: the isomorphism `γ`.
-/

noncomputable section

namespace Canon.KLR

open NegativeHalf TensorProduct CategoryTheory

open scoped RatFunc

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v}

/-- `ℚ(q)` as an algebra over Laurent polynomials. -/
abbrev laurentAlgebra : Algebra (LaurentPolynomial ℤ) (RatFunc ℚ) := integralLaurentHom.toAlgebra

attribute [local instance] laurentAlgebra

lemma integralLaurentHom_qUnit (d : ℕ) :
    Units.map (integralLaurentHom : LaurentPolynomial ℤ →* RatFunc ℚ) (qUnit (d : ℤ)) =
      qVar ^ d := by
  ext
  simp [qUnit, Units.val_pow_eq_pow_val]

instance : IsScalarTower (LaurentPolynomial ℤ) (RatFunc ℚ) (NegativeHalf D) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

section words

/-- The plain word of a word in divided powers. -/
def expandWord (w : List (I × ℕ)) : List (I × ℕ) :=
  w.flatMap fun p => List.replicate p.2 (p.1, 1)

lemma expandWord_eq_map (w : List (I × ℕ)) :
    expandWord w = (w.flatMap fun p => List.replicate p.2 p.1).map fun i => (i, 1) := by
  simp [expandWord, List.map_flatMap]

/-- The product of the quantum factorials of a word in divided powers. -/
def wordFactorial (D : CartanDatum I) (w : List (I × ℕ)) : LaurentPolynomial ℤ :=
  (w.map fun p => qFactorial (qUnit (D.d p.1)) p.2).prod

lemma integralLaurentHom_qFactorial (i : I) (n : ℕ) :
    integralLaurentHom (qFactorial (qUnit (D.d i)) n) = qFactorial (qVar ^ D.d i) n := by
  rw [map_qFactorial, integralLaurentHom_qUnit]

lemma integralLaurentHom_wordFactorial_ne_zero (w : List (I × ℕ)) :
    integralLaurentHom (wordFactorial D w) ≠ 0 := by
  induction w with
  | nil => simp [wordFactorial]
  | cons p w ih =>
    rw [wordFactorial, List.map_cons, List.prod_cons, map_mul, integralLaurentHom_qFactorial]
    exact mul_ne_zero (qFactorial_qVar_pow_ne_zero p.1 p.2) ih

lemma invert_wordFactorial (w : List (I × ℕ)) :
    LaurentPolynomial.invert (wordFactorial D w) = wordFactorial D w := by
  induction w with
  | nil => simp [wordFactorial]
  | cons p w ih =>
    rw [wordFactorial, List.map_cons, List.prod_cons, map_mul, ← wordFactorial, ih]
    congr 1
    show (LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom _ = _
    rw [map_qFactorial, ← qFactorial_inv (qUnit (D.d p.1 : ℤ))]
    congr 1
    ext
    simp [qUnit]

lemma dividedWord_expandWord (w : List (I × ℕ)) :
    dividedWord D (expandWord w) = wordFactorial D w • dividedWord D w := by
  induction w with
  | nil => simp [expandWord, wordFactorial]
  | cons p w ih =>
    have hp : dividedWord D (List.replicate p.2 (p.1, 1)) = theta p.1 ^ p.2 := by
      simp [dividedWord, NegativeHalf.dividedPower_one]
    rw [expandWord, List.flatMap_cons, dividedWord_append, hp, ← expandWord, ih, theta_pow_eq,
      ← integralLaurentHom_qFactorial, ← laurent_smul_def, smul_mul_smul_comm, dividedWord_cons,
      wordFactorial, wordFactorial, List.map_cons, List.prod_cons]

lemma seqWeight_eq_sum (w : List (I × ℕ)) :
    seqWeight w = (w.map fun p => Finsupp.single p.1 p.2).sum := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    show Finsupp.single p.1 p.2 + seqWeight w = _
    rw [ih, List.map_cons, List.sum_cons]

variable [CommRing k] (P : KLRParameters D k)

/-- The idempotent of a plain word is that of its colour sequence. -/
lemma exists_seqIdempotent_eq_e (w : List I) :
    ∃ s, reflectedSeqIdempotent P (w.map fun i => (i, 1)) = e P s ∧ s.1 = w := by
  induction w with
  | nil =>
    refine ⟨⟨[], by simp [seqWeight_eq_sum]⟩, ?_, rfl⟩
    show (1 : KLRAlgebra P 0) = _
    rw [← sum_e P, Fintype.sum_eq_single ⟨[], by simp⟩ fun t ht =>
      absurd (Seq.eq_of_weight_zero rfl t _) ht]
    rfl
  | cons i w ih =>
    obtain ⟨s, hs, hw⟩ := ih
    refine ⟨(Seq.const i 1).append s, ?_, congrArg (i :: ·) hw⟩
    show juxtapose P _ _ (dividedPowerIdempotent P i 1 ⊗ₜ reflectedSeqIdempotent P _) = _
    rw [hs, dividedPowerIdempotent_one, ← e_const P (i := i) (m := 1), juxtapose_e]
    rfl

lemma seqShift_map_one (w : List I) : seqShift D (w.map fun i => (i, 1)) = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [seqShift, ih]

/-- The bar involution fixes the class of a plain word. -/
lemma bar_of_seqModule_plain (w : List I) :
    bar P (K0.of P (seqModule P (w.map fun i => (i, 1)))) =
      K0.of P (seqModule P (w.map fun i => (i, 1))) := by
  obtain ⟨s, hs, -⟩ := exists_seqIdempotent_eq_e P w
  rw [bar_of]
  refine K0.of_eq_of_presentation P rfl _ _ (Equiv.refl Unit) (fun _ => ?_) fun _ _ => ?_
  · show -seqShift D _ = - -seqShift D _
    rw [seqShift_map_one]
    simp
  · show reflectedSeqIdempotent P _ = weightCast P rfl
      (reflection P _ (reflectedSeqIdempotent P (w.map fun i => (i, 1)))).unop
    rw [weightCast_rfl, hs, reflection_e, MulOpposite.unop_op]

lemma of_seqModule_nil : K0.of P (seqModule P []) = K0.of P (unitModule P) :=
  K0.of_eq_of_presentation P rfl _ _ (Equiv.refl Unit) (fun _ => neg_zero.symm) fun _ _ => rfl

/-- A combination of words of divided powers, in `K₀(R)`. -/
def wordsToK0 : (List (I × ℕ) →₀ LaurentPolynomial ℤ) →ₗ[LaurentPolynomial ℤ] K0 P :=
  Finsupp.linearCombination _ fun w => K0.of P (seqModule P w)

end words

variable [Field k] (P : KLRParameters D k)

/-- The class of a plain word is that of the word of divided powers times the factorials. -/
lemma of_seqModule_expandWord (w : List (I × ℕ)) :
    K0.of P (seqModule P (expandWord w)) = wordFactorial D w • K0.of P (seqModule P w) := by
  induction w with
  | nil =>
    rw [show expandWord ([] : List (I × ℕ)) = [] from rfl, wordFactorial, List.map_nil,
      List.prod_nil, one_smul]
  | cons p w ih =>
    rw [expandWord, List.flatMap_cons, of_seqModule_append, ← expandWord, ih,
      of_seqModule_replicate, map_smul, map_smul, LinearMap.smul_apply, smul_smul,
      ← of_seqModule_append, wordFactorial, wordFactorial, List.map_cons, List.prod_cons,
      List.singleton_append, mul_comm]

instance : Module.Free (LaurentPolynomial ℤ) (K0 P) :=
  have := fun ν : I →₀ ℕ => GradedProjective.free_K0 (degreePiece_fg P (ν := ν))
    (degreePiece_bddBelow P) (isAbsolutelyLocal_of_isLocalRing P)
  Module.Free.of_basis (DFinsupp.basis (η := fun ν => Module.Free.ChooseBasisIndex
    (LaurentPolynomial ℤ) (GradedProjective.K0 (degreePiece P ν)))
      fun ν =>
        Module.Free.chooseBasis (LaurentPolynomial ℤ) (GradedProjective.K0 (degreePiece P ν)))

lemma tmul_one_injective :
    Function.Injective fun z : K0 P => (1 : RatFunc ℚ) ⊗ₜ[LaurentPolynomial ℤ] z := by
  intro z z' h
  have b := Module.Free.chooseBasis (LaurentPolynomial ℤ) (K0 P)
  refine b.repr.injective (Finsupp.ext fun a => integralLaurentHom_injective ?_)
  simpa [RingHom.algebraMap_toAlgebra, Algebra.smul_def] using
    congrArg (fun t => (b.baseChange (RatFunc ℚ)).repr t a) h

/-- `K₀(R)` tensored with `ℚ(q)`. -/
abbrev ratK0 : Type _ := RatFunc ℚ ⊗[LaurentPolynomial ℤ] K0 P

/-- Left multiplication by the class of a strand. -/
def strandMul (i : I) : Module.End (LaurentPolynomial ℤ) (K0 P) :=
  indProduct P (K0.of P (seqModule P [(i, 1)]))

/-- The classes of single strands satisfy the quantum Serre relations. -/
def StrandsSatisfySerre : Prop :=
  ∀ ⦃i j⦄, i ≠ j → D.quantumSerre (qUnit 1) (strandMul P) i j = 0

/-- The form on plain words is that of `f`. -/
def FormAgreesOnWords : Prop :=
  ∀ v w : List I, formRat P (K0.of P (seqModule P (v.map fun i => (i, 1))))
      (K0.of P (seqModule P (w.map fun i => (i, 1)))) =
    ((NegativeHalf.form D (v.map theta).prod (w.map theta).prod : RatFunc ℚ) : LaurentSeries ℚ)

variable {P} (hS : StrandsSatisfySerre P) (hB : FormAgreesOnWords P)

include hS in
lemma quantumSerre_baseChange {i j : I} (h : i ≠ j) :
    D.quantumSerre qVar (fun l => (strandMul P l).baseChange (RatFunc ℚ)) i j = 0 := by
  have e := congrArg (Module.End.baseChangeHom (LaurentPolynomial ℤ) (RatFunc ℚ) (K0 P)) (hS h)
  rw [map_zero] at e
  simp only [CartanDatum.quantumSerre, map_sum, map_smul, map_mul, map_pow] at e ⊢
  rw [← e]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [algebra_compatible_smul (RatFunc ℚ)
    ((-1 : LaurentPolynomial ℤ) ^ s * qBinom (qUnit 1 ^ D.d i) (1 - D.a i j).toNat s)]
  congr 1
  · have hu : Units.map (integralLaurentHom : LaurentPolynomial ℤ →* RatFunc ℚ)
        ((qUnit 1) ^ D.d i) = qVar ^ D.d i := by
      ext
      simp [qUnit, Units.val_pow_eq_pow_val]
    rw [RingHom.algebraMap_toAlgebra, map_mul, map_pow, map_neg, map_one,
      map_qBinom, hu]

include hS in
/-- The action of `f` on `ℚ(q) ⊗ K₀(R)` by induction. -/
def ratAction : NegativeHalf D →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (ratK0 P) :=
  NegativeHalf.lift _ fun _ _ h => quantumSerre_baseChange hS h

lemma ratAction_plain (w : List I) (z : K0 P) :
    ratAction hS (w.map theta).prod (1 ⊗ₜ z) =
      1 ⊗ₜ indProduct P (K0.of P (seqModule P (w.map fun i => (i, 1)))) z := by
  induction w with
  | nil =>
    simp only [List.map_nil, List.prod_nil, map_one, Module.End.one_apply]
    show _ = 1 ⊗ₜ indProduct P (K0.of P (seqModule P [])) z
    rw [of_seqModule_nil, one_indProduct]
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, ih, ratAction, lift_theta,
      LinearMap.baseChange_tmul, strandMul, ← indProduct_assoc, ← of_seqModule_append]
    rfl

lemma dividedWord_map_one (w : List I) :
    dividedWord D (w.map fun i => (i, 1)) = (w.map theta).prod := by
  simp [dividedWord, Function.comp_def, NegativeHalf.dividedPower_one]

lemma ratAction_dividedWord (w : List (I × ℕ)) :
    ratAction hS (dividedWord D w) (1 ⊗ₜ K0.of P (unitModule P)) =
      1 ⊗ₜ K0.of P (seqModule P w) := by
  refine smul_right_injective (ratK0 P) (integralLaurentHom_wordFactorial_ne_zero (D := D) w) ?_
  show integralLaurentHom (wordFactorial D w) • _ = integralLaurentHom (wordFactorial D w) • _
  rw [← LinearMap.smul_apply, ← map_smul, ← laurent_smul_def, ← dividedWord_expandWord,
    expandWord_eq_map, dividedWord_map_one, ratAction_plain, indProduct_one, ← expandWord_eq_map,
    of_seqModule_expandWord, TensorProduct.tmul_smul, algebra_compatible_smul (RatFunc ℚ)]
  rfl

variable (D) in
/-- A combination of words of divided powers, in `_A f`. -/
def wordsToForm : (List (I × ℕ) →₀ LaurentPolynomial ℤ) →ₗ[LaurentPolynomial ℤ] integralForm D :=
  Finsupp.linearCombination _ fun w => ⟨dividedWord D w, dividedWord_mem w⟩

lemma coe_wordsToForm (c : List (I × ℕ) →₀ LaurentPolynomial ℤ) :
    (wordsToForm D c : NegativeHalf D) =
      Finsupp.linearCombination (LaurentPolynomial ℤ) (dividedWord D) c :=
  Finsupp.apply_linearCombination _ (integralForm D).val.toLinearMap _ c

lemma wordsToForm_surjective : Function.Surjective (wordsToForm D) := by
  intro x
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1
    (span_dividedWord.ge x.2 : (x : NegativeHalf D) ∈
      Submodule.span (LaurentPolynomial ℤ) (Set.range (dividedWord D)))
  exact ⟨c, Subtype.ext (by rw [coe_wordsToForm, Finsupp.linearCombination_apply, hc])⟩

lemma wordsToK0_surjective : Function.Surjective (wordsToK0 P) := by
  rw [← LinearMap.range_eq_top]
  refine eq_top_of_divided_powers P _
    ⟨Finsupp.single [] 1, by simp [wordsToK0, of_seqModule_nil]⟩ ?_
  rintro _ ⟨c, rfl⟩ i n
  have hp : K0.of P (dividedPowerSummand P i n) =
      (LaurentPolynomial.T (D.d i * n.choose 2) : LaurentPolynomial ℤ) •
        K0.of P (seqModule P [(i, n)]) := by
    rw [of_seqModule_single, K0.of_T_smul]
    exact K0.of_eq_of_presentation P rfl _ _ (Equiv.refl Unit)
      (fun _ => neg_add_cancel _) fun _ _ => rfl
  rw [hp, map_smul]
  refine Submodule.smul_mem _ _ ⟨c.mapDomain fun w => w ++ [(i, n)], ?_⟩
  rw [wordsToK0, Finsupp.linearCombination_mapDomain, ← LinearMap.flip_apply,
    Finsupp.apply_linearCombination]
  congr 1
  refine congrArg _ (funext fun w => ?_)
  exact of_seqModule_append P w [(i, n)]

include hB in
lemma formRat_dividedWord (v w : List (I × ℕ)) :
    formRat P (K0.of P (seqModule P v)) (K0.of P (seqModule P w)) =
      ((NegativeHalf.form D (dividedWord D v) (dividedWord D w) : RatFunc ℚ) :
        LaurentSeries ℚ) := by
  have hne : ∀ u : List (I × ℕ), laurentExpansion (wordFactorial D u) ≠ 0 := fun u => by
    rw [laurentExpansion, RingHom.comp_apply, map_ne_zero]
    exact integralLaurentHom_wordFactorial_ne_zero u
  refine mul_left_cancel₀ (hne v) (mul_left_cancel₀ (hne w) ?_)
  have h := hB (v.flatMap fun p => List.replicate p.2 p.1) (w.flatMap fun p =>
    List.replicate p.2 p.1)
  rw [← expandWord_eq_map, ← expandWord_eq_map, of_seqModule_expandWord, of_seqModule_expandWord,
    formRat_smul_left, formRat_smul_right, ← dividedWord_map_one, ← dividedWord_map_one,
    ← expandWord_eq_map, ← expandWord_eq_map, dividedWord_expandWord, dividedWord_expandWord,
    laurent_smul_def, laurent_smul_def] at h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul] at h
  rw [mul_left_comm, h]
  simp only [laurentExpansion, RingHom.comp_apply]

include hB in
lemma formRat_wordsToK0 (c c' : List (I × ℕ) →₀ LaurentPolynomial ℤ) :
    formRat P (wordsToK0 P c) (wordsToK0 P c') =
      ((NegativeHalf.form D (wordsToForm D c : NegativeHalf D) (wordsToForm D c') : RatFunc ℚ) :
        LaurentSeries ℚ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, AddMonoidHom.add_apply, Subalgebra.coe_add,
      LinearMap.add_apply, ha, hb]
  | single v a =>
    induction c' using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, Subalgebra.coe_add, ha, hb]
    | single w b =>
      simp only [wordsToK0, wordsToForm, Finsupp.linearCombination_single, formRat_smul_left,
        formRat_smul_right, formRat_dividedWord hB, SetLike.val_smul, laurent_smul_def, map_smul,
        LinearMap.smul_apply, smul_eq_mul, map_mul]
      rfl

/-- An element of `f` orthogonal to all words is zero. -/
lemma eq_zero_of_form_words {x : NegativeHalf D}
    (h : ∀ w : List I, NegativeHalf.form D x (w.map theta).prod = 0) : x = 0 := by
  refine eq_zero_of_form_eq_zero fun y => ?_
  suffices key : ∀ y z : NegativeHalf D,
      (∀ v : List I, NegativeHalf.form D x ((v.map theta).prod * z) = 0) →
      ∀ v : List I, NegativeHalf.form D x ((v.map theta).prod * (y * z)) = 0 by
    simpa using key y 1 (fun v => by simpa using h v) []
  intro y
  induction y using NegativeHalf.induction with
  | algebraMap r => intro z hz v; simp [← Algebra.smul_def, hz v]
  | theta i => intro z hz v; simpa [mul_assoc] using hz (v ++ [i])
  | mul a b ha hb => intro z hz; simpa [mul_assoc] using ha _ (hb _ hz)
  | add a b ha hb => intro z hz v; simp [add_mul, mul_add, ha _ hz v, hb _ hz v]

include hS hB in
/-- A combination of words vanishes in `_A f` exactly when it vanishes in `K₀(R)`. -/
lemma ker_wordsToForm : LinearMap.ker (wordsToForm D) = LinearMap.ker (wordsToK0 P) := by
  ext c
  simp only [LinearMap.mem_ker]
  constructor <;> intro h
  · refine tmul_one_injective P ?_
    have e : (1 : RatFunc ℚ) ⊗ₜ[LaurentPolynomial ℤ] wordsToK0 P c =
        ratAction hS (wordsToForm D c : NegativeHalf D) (1 ⊗ₜ K0.of P (unitModule P)) := by
      clear h
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
        simp only [map_add, TensorProduct.tmul_add, Subalgebra.coe_add, LinearMap.add_apply, ha, hb]
      | single w a =>
        simp only [wordsToK0, wordsToForm, Finsupp.linearCombination_single,
          TensorProduct.tmul_smul, SetLike.val_smul, laurent_smul_def, map_smul,
          LinearMap.smul_apply, ratAction_dividedWord]
        rw [algebra_compatible_smul (RatFunc ℚ)]
        rfl
    simp only [e, h, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero]
  · refine Subtype.ext (eq_zero_of_form_words fun w => ?_)
    have e := formRat_wordsToK0 hB c (Finsupp.single (w.map fun i => (i, 1)) 1)
    rw [h, map_zero, AddMonoidHom.zero_apply] at e
    rw [← dividedWord_map_one]
    refine (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective ?_
    rw [map_zero]
    simpa [wordsToForm, eq_comm] using e

/-- The isomorphism `γ : _A f ≅ K₀(R)` that sends a product of divided powers to its projective
module. -/
def integralFormEquiv : integralForm D ≃ₗ[LaurentPolynomial ℤ] K0 P :=
  ((wordsToForm D).quotKerEquivOfSurjective wordsToForm_surjective).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (ker_wordsToForm hS hB) ≪≫ₗ
      (wordsToK0 P).quotKerEquivOfSurjective wordsToK0_surjective

@[simp] lemma integralFormEquiv_wordsToForm (c : List (I × ℕ) →₀ LaurentPolynomial ℤ) :
    integralFormEquiv hS hB (wordsToForm D c) = wordsToK0 P c := by
  have : ((wordsToForm D).quotKerEquivOfSurjective wordsToForm_surjective).symm
      (wordsToForm D c) = Submodule.Quotient.mk c := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [integralFormEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply, this]
  rfl

lemma integralFormEquiv_of_eq {w : List (I × ℕ)} {x : integralForm D}
    (h : (x : NegativeHalf D) = dividedWord D w) :
    integralFormEquiv hS hB x = K0.of P (seqModule P w) := by
  have : x = wordsToForm D (Finsupp.single w 1) := Subtype.ext (by simp [wordsToForm, h])
  rw [this, integralFormEquiv_wordsToForm]
  simp [wordsToK0]

lemma integralFormEquiv_one : integralFormEquiv hS hB 1 = K0.of P (unitModule P) :=
  (integralFormEquiv_of_eq hS hB (w := []) rfl).trans (of_seqModule_nil P)

lemma integralFormEquiv_mul (x y : integralForm D) :
    integralFormEquiv hS hB (x * y) =
      indProduct P (integralFormEquiv hS hB x) (integralFormEquiv hS hB y) := by
  obtain ⟨c, rfl⟩ := wordsToForm_surjective x
  obtain ⟨c', rfl⟩ := wordsToForm_surjective y
  rw [integralFormEquiv_wordsToForm, integralFormEquiv_wordsToForm]
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_mul, LinearMap.add_apply, ha, hb]
  | single v a =>
    induction c' using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
    | single w b =>
      simp only [wordsToForm, wordsToK0, Finsupp.linearCombination_single, smul_mul_smul_comm,
        map_smul, LinearMap.smul_apply, smul_smul]
      rw [integralFormEquiv_of_eq hS hB (w := v ++ w) (dividedWord_append v w).symm,
        of_seqModule_append, mul_comm]

/-- `γ` preserves the forms. -/
lemma formRat_integralFormEquiv (x y : integralForm D) :
    formRat P (integralFormEquiv hS hB x) (integralFormEquiv hS hB y) =
      ((NegativeHalf.form D (x : NegativeHalf D) (y : NegativeHalf D) : RatFunc ℚ) :
        LaurentSeries ℚ) := by
  obtain ⟨c, rfl⟩ := wordsToForm_surjective x
  obtain ⟨c', rfl⟩ := wordsToForm_surjective y
  rw [integralFormEquiv_wordsToForm, integralFormEquiv_wordsToForm, formRat_wordsToK0 hB]

lemma integralLaurentHom_invert (c : LaurentPolynomial ℤ) :
    integralLaurentHom (LaurentPolynomial.invert c) = barQ (integralLaurentHom c) := by
  induction c using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n r => simp [map_mul, eq_intCast LaurentPolynomial.C r]

variable (P) in
lemma bar_of_seqModule (w : List (I × ℕ)) :
    bar P (K0.of P (seqModule P w)) = K0.of P (seqModule P w) := by
  have h0 : wordFactorial D w ≠ 0 := fun h =>
    integralLaurentHom_wordFactorial_ne_zero (D := D) w (by rw [h, map_zero])
  refine smul_right_injective (K0 P) h0 ?_
  show wordFactorial D w • _ = wordFactorial D w • _
  conv_lhs => rw [← invert_wordFactorial, ← bar_smul, ← of_seqModule_expandWord,
    expandWord_eq_map, bar_of_seqModule_plain, ← expandWord_eq_map, of_seqModule_expandWord]

/-- `_A f` is stable under the bar involution, with which `γ` commutes. -/
lemma exists_bar_integralFormEquiv (x : integralForm D) :
    ∃ y : integralForm D, (y : NegativeHalf D) = NegativeHalf.bar (x : NegativeHalf D) ∧
      integralFormEquiv hS hB y = KLR.bar P (integralFormEquiv hS hB x) := by
  obtain ⟨c, rfl⟩ := wordsToForm_surjective x
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨y, hy, hy'⟩ := ha
    obtain ⟨z, hz, hz'⟩ := hb
    exact ⟨y + z, by simp [hy, hz], by simp [map_add, hy', hz']⟩
  | single w a =>
    refine ⟨wordsToForm D (Finsupp.single w (LaurentPolynomial.invert a)), ?_, ?_⟩
    · simp only [wordsToForm, Finsupp.linearCombination_single, SetLike.val_smul,
        laurent_smul_def, NegativeHalf.bar_smul, integralLaurentHom_invert]
      congr 1
      rw [dividedWord, map_list_prod, List.map_map]
      exact congrArg _ (List.map_congr_left fun p _ => (bar_dividedPower p.1 p.2).symm)
    · rw [integralFormEquiv_wordsToForm, integralFormEquiv_wordsToForm, wordsToK0,
        Finsupp.linearCombination_single, Finsupp.linearCombination_single, KLR.bar_smul,
        bar_of_seqModule]

open scoped Classical in
/-- `γ` preserves weights. -/
lemma integralFormEquiv_mem {ν : I →₀ ℕ} {x : integralForm D}
    (hx : x ∈ integralWeightSpace D ν) :
    integralFormEquiv hS hB x ∈ LinearMap.range (DirectSum.lof (LaurentPolynomial ℤ) (I →₀ ℕ)
      (fun μ => GradedProjective.K0 (degreePiece P μ)) ν) := by
  obtain ⟨c, rfl⟩ := wordsToForm_surjective x
  have hx' : (wordsToForm D c : NegativeHalf D) ∈ weightSpace ν := hx
  set c₁ := c.filter fun w => seqWeight w = ν
  set c₂ := c.filter fun w => seqWeight w ≠ ν
  have hc : c = c₁ + c₂ := (Finsupp.filter_add_filter_not c _).symm
  have hmem : ∀ (d : List (I × ℕ) →₀ LaurentPolynomial ℤ) (S : Submodule (RatFunc ℚ)
      (NegativeHalf D)), (∀ w ∈ d.support, dividedWord D w ∈ S) →
      (wordsToForm D d : NegativeHalf D) ∈ S := fun d S h => by
    rw [coe_wordsToForm, Finsupp.linearCombination_apply]
    exact sum_mem fun w hw => by
      show d w • dividedWord D w ∈ S
      rw [laurent_smul_def]
      exact S.smul_mem _ (h w hw)
  have hw : ∀ w, dividedWord D w ∈ weightSpace (seqWeight w) := fun w =>
    seqWeight_eq_sum w ▸ dividedWord_mem_weightSpace w
  have h1 : (wordsToForm D c₁ : NegativeHalf D) ∈ weightSpace ν := hmem _ _ fun w h => by
    rw [Finsupp.support_filter, Finset.mem_filter] at h
    exact h.2 ▸ hw w
  have h2 : (wordsToForm D c₂ : NegativeHalf D) ∈ ⨆ (μ) (_ : μ ≠ ν), weightSpace μ :=
    hmem _ _ fun w h => by
      rw [Finsupp.support_filter, Finset.mem_filter] at h
      exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem h.2 (hw w))
  have h2' : wordsToForm D c₂ = 0 := by
    refine Subtype.ext (Submodule.disjoint_def.1 (iSupIndep_weightSpace (D := D) ν) _ ?_ h2)
    have := sub_mem hx' h1
    rwa [hc, map_add, Subalgebra.coe_add, add_sub_cancel_left] at this
  rw [hc, map_add, h2', add_zero, integralFormEquiv_wordsToForm, wordsToK0,
    Finsupp.linearCombination_apply]
  refine sum_mem fun w hw' => Submodule.smul_mem _ _ ?_
  rw [Finsupp.support_filter, Finset.mem_filter] at hw'
  obtain ⟨-, rfl⟩ := hw'
  exact ⟨_, rfl⟩

end Canon.KLR

end
