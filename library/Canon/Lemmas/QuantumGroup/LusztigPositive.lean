/-
Lusztig's algebra `f` as the positive part of the quantum group.
-/
import Canon.QuantumGroup.LusztigPBW
import Canon.Lemmas.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.QuantumGroup.LusztigWords
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.VermaRelations
import Canon.Lemmas.Crystal.Global.Star
import Canon.Lemmas.QuantumGroup.PBW.AntiInvolution
import Canon.Lemmas.QuantumGroup.PBW.PosForm

/-!
# Lusztig's algebra `f` and the positive part of the quantum group

For a Cartan datum of finite type, the algebra map `θ_i ↦ E_i` identifies Lusztig's algebra `f`
with the positive part `U⁺` of the quantum group `U` over `ℚ(q)` at the parameter `v = q⁻¹`, for
the root lattice datum.

* `QuantumGroup.LusztigAlgebraB.toUq`: the algebra map `f → U`, `θ_i ↦ E_i`; it is injective
  (`toUq_injective`) with image `U⁺` (`range_toUq`).
* `toUq_der`, `toUq_derRight`, `toUq_star`: Lusztig's maps `_i r`, `r_i` and the
  anti-involution `*` become the skew derivations `Uq.derLU`, `Uq.derRU` of `U⁺` and the
  anti-involution `Uq.sigma`.
* `toUq_mem_gradedPart`: the weight spaces of `f` are mapped into the homogeneous parts of `U⁺`.
* `form_eq_posForm`: on the weight space `f_ν`, Lusztig's form is `v ^ (∑ d_i ν_i)` times the
  form `Uq.posForm` of `U⁺`.
* `mem_pbwMonomials_iff`: the PBW monomials of `f` are the elements whose image in `U` is an
  ordered product of divided powers of root vectors.
-/

namespace QuantumGroup

open LusztigFree (vParameter toWords)

namespace LusztigAlgebraB

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- In finite type, the kernel of `x ↦ x⁺` at `v = q⁻¹` is the radical of the form on words. -/
theorem eval_E_eq_zero_iff (hC : C.IsFiniteType) (x : List I →₀ RatFunc ℚ) :
    Words.eval (Uq.E (RatFunc ℚ) vParameter (RootDatum.rootLattice C)) x = 0 ↔
      x ∈ Words.radical vParameter C :=
  Uq.eval_E_eq_zero_iff inv_mk0_X_pow_ne_one
    (fun _ hx => Uq.eval_E_eq_zero_of_mem_radical hC inv_mk0_X_pow_ne_one hx) x

/-- The algebra map from Lusztig's algebra `f` of a Cartan datum of finite type to the quantum
group over `ℚ(q)` at the parameter `v = q⁻¹`, for the root lattice datum, with `θ_i ↦ E_i`: the
map `LusztigAlgebraB.toUqPos`, which is defined for every Cartan datum, named in finite type,
where its image is the positive part with its PBW bases. -/
noncomputable def toUq (_hC : C.IsFiniteType) :
    LusztigAlgebraB C →ₐ[RatFunc ℚ] Uq (RatFunc ℚ) vParameter (RootDatum.rootLattice C) :=
  toUqPos C

variable (hC : C.IsFiniteType)

omit [DecidableEq I] in
/-- The image in `U` of the class of an element of the free algebra. -/
theorem toUq_mk (a : FreeAlgebra (RatFunc ℚ) I) :
    toUq hC (mk C a) =
      FreeAlgebra.lift (RatFunc ℚ) (Uq.E (RatFunc ℚ) vParameter (RootDatum.rootLattice C)) a :=
  rfl

omit [DecidableEq I] in
/-- The image in `U` of the class of an element of the free algebra, through the space of
words. -/
theorem toUq_mk_eq_eval (a : FreeAlgebra (RatFunc ℚ) I) :
    toUq hC (mk C a) =
      Words.eval (Uq.E (RatFunc ℚ) vParameter (RootDatum.rootLattice C)) (toWords a) := by
  rw [toUq_mk, LusztigFree.eval_toWords]

omit [DecidableEq I] in
/-- The image of `θ_i` is `E_i`. -/
@[simp]
theorem toUq_theta (i : I) :
    toUq hC (theta C i) = Uq.E (RatFunc ℚ) vParameter (RootDatum.rootLattice C) i := by
  rw [theta, toUq_mk, FreeAlgebra.lift_ι_apply]

/-- The map `f → U` is injective: `f` is the positive part of `U`. -/
theorem toUq_injective : Function.Injective (toUq hC) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := mk_surjective (C := C) x
  rw [toUq_mk_eq_eval, eval_E_eq_zero_iff hC, ← LusztigFree.forall_form_eq_zero_iff] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

omit [DecidableEq I] in
/-- The image of `f → U` is the positive part `U⁺`. -/
theorem range_toUq :
    LinearMap.range (toUq hC).toLinearMap = Uq.posSub vParameter (RootDatum.rootLattice C) := by
  ext u
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := mk_surjective (C := C) x
    exact ⟨toWords a, (toUq_mk_eq_eval hC a).symm⟩
  · rintro ⟨y, rfl⟩
    refine ⟨mk C (toWords.symm y), ?_⟩
    rw [AlgHom.toLinearMap_apply, toUq_mk_eq_eval, LinearEquiv.apply_symm_apply]

omit [DecidableEq I] in
/-- The image of `f → U` lies in the positive part `U⁺`. -/
theorem toUq_mem_posSub (x : LusztigAlgebraB C) :
    toUq hC x ∈ Uq.posSub vParameter (RootDatum.rootLattice C) := by
  rw [← range_toUq hC]
  exact ⟨x, rfl⟩

/-- Lusztig's `_i r` on `f` is the skew derivation `derL i` of `U⁺`. -/
theorem toUq_der (i : I) (x : LusztigAlgebraB C) :
    toUq hC (der C i x) = Uq.derLU vParameter (RootDatum.rootLattice C) i (toUq hC x) := by
  obtain ⟨a, rfl⟩ := mk_surjective (C := C) x
  rw [der_mk, toUq_mk_eq_eval, toUq_mk_eq_eval, LusztigFree.toWords_der,
    Uq.derLU_eval inv_mk0_X_pow_ne_one (eval_E_eq_zero_iff hC)]

/-- Lusztig's `r_i` on `f` is the skew derivation `derR i` of `U⁺`. -/
theorem toUq_derRight (i : I) (x : LusztigAlgebraB C) :
    toUq hC (derRight C i x) = Uq.derRU vParameter (RootDatum.rootLattice C) i (toUq hC x) := by
  obtain ⟨a, rfl⟩ := mk_surjective (C := C) x
  rw [derRight_mk, toUq_mk_eq_eval, toUq_mk_eq_eval, LusztigFree.toWords_derRight,
    Uq.derRU_eval inv_mk0_X_pow_ne_one (eval_E_eq_zero_iff hC)]

omit [DecidableEq I] in
/-- The image in `U` of the class of a monomial is the product of the generators `E_i`. -/
theorem toUq_mk_word (w : List I) :
    toUq hC (mk C (LusztigFree.word w)) =
      (w.map (Uq.E (RatFunc ℚ) vParameter (RootDatum.rootLattice C))).prod := by
  rw [toUq_mk_eq_eval, LusztigFree.toWords_word, Words.eval_single, one_smul]

omit [DecidableEq I] in
/-- The anti-involution `*` of `f` is the anti-involution `σ` of `U`. -/
theorem toUq_star (x : LusztigAlgebraB C) :
    toUq hC (star C x) =
      Uq.sigma (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (toUq hC x) := by
  have hprod : ∀ w : List I,
      Uq.sigma (RatFunc ℚ) vParameter (RootDatum.rootLattice C)
        (w.map (Uq.E (RatFunc ℚ) vParameter (RootDatum.rootLattice C))).prod =
      (w.reverse.map (Uq.E (RatFunc ℚ) vParameter (RootDatum.rootLattice C))).prod := by
    intro w
    induction w with
    | nil => rw [List.map_nil, List.prod_nil, Uq.sigma_one, List.reverse_nil, List.map_nil,
        List.prod_nil]
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, Uq.sigma_mul, ih, Uq.sigma_E, List.reverse_cons,
        List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
  obtain ⟨a, rfl⟩ := mk_surjective (C := C) x
  induction a using LusztigFree.induction_word with
  | hw w => rw [star_mk_word, toUq_mk_word, toUq_mk_word, hprod]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]

omit [DecidableEq I] in
/-- The map `f → U` commutes with divided powers. -/
theorem toUq_dividedPower (u : (RatFunc ℚ)ˣ) (x : LusztigAlgebraB C) (n : ℕ) :
    toUq hC (dividedPowerB u x n) = dividedPowerB u (toUq hC x) n :=
  map_dividedPower u x (toUq hC) n

/-! ### Weights -/

omit [Fintype I] [DecidableEq I] in
/-- A weight `ν ∈ ℕ[I]` is determined by its image in the root lattice. -/
theorem mapRange_ofNat_injective :
    Function.Injective fun ν : I →₀ ℕ => (ν.mapRange Int.ofNat rfl : I →₀ ℤ) :=
  Finsupp.mapRange_injective _ rfl Int.ofNat_injective

omit [Fintype I] [DecidableEq I] in
/-- The weight of a word, seen in the root lattice, is the sum of the simple roots of its
letters. -/
theorem mapRange_weight (w : List I) :
    (LusztigFree.weight w).mapRange Int.ofNat rfl =
      (w.map (RootDatum.rootLattice C).root).sum := by
  induction w with
  | nil => simp [LusztigFree.weight_nil]
  | cons i w ih =>
    rw [LusztigFree.weight_cons, List.map_cons, List.sum_cons, ← ih,
      Finsupp.mapRange_add (f := Int.ofNat) (fun _ _ => rfl), Finsupp.mapRange_single,
      LatticeDatum.rootLattice_root]
    rfl

omit [DecidableEq I] in
/-- The image in `U` of an element of `f` of weight `ν` is homogeneous of the degree of `ν`. -/
theorem toUq_mem_gradedPart {ν : I →₀ ℕ} {x : LusztigAlgebraB C} (hx : x ∈ weightSpace C ν) :
    toUq hC x ∈ Uq.gradedPart (RatFunc ℚ) vParameter (RootDatum.rootLattice C)
      (ν.mapRange Int.ofNat rfl) := by
  refine Submodule.span_induction (p := fun x _ => toUq hC x ∈
    Uq.gradedPart (RatFunc ℚ) vParameter (RootDatum.rootLattice C)
      (ν.mapRange Int.ofNat rfl)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, rfl, rfl⟩
    rw [toUq_mk_word, mapRange_weight (C := C)]
    exact Uq.prod_E_mem_gradedPart _ _ w
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro c a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ c ha

/-- A nonzero element of `f` whose image in `U` is homogeneous of degree `μ` has a weight, of
degree `μ`. -/
theorem exists_mem_weightSpace_of_toUq_mem_gradedPart {μ : I →₀ ℤ} {x : LusztigAlgebraB C}
    (hx : toUq hC x ∈ Uq.gradedPart (RatFunc ℚ) vParameter (RootDatum.rootLattice C) μ)
    (hx0 : x ≠ 0) : ∃ ν : I →₀ ℕ, ν.mapRange Int.ofNat rfl = μ ∧ x ∈ weightSpace C ν := by
  classical
  have hmem : x ∈ ⨆ ν, weightSpace C ν := by
    rw [iSup_weightSpace]
    trivial
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hmem
  have h1 : toUq hC (f.sum fun _ y => y) =
      ∑ ν ∈ f.support, if ν.mapRange Int.ofNat rfl = μ then toUq hC (f ν) else 0 := by
    have h2 := Uq.degreeProj_of_mem (RatFunc ℚ) vParameter (RootDatum.rootLattice C) hx μ
    rw [if_pos rfl] at h2
    rw [← h2, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    exact Uq.degreeProj_of_mem (RatFunc ℚ) vParameter (RootDatum.rootLattice C)
      (toUq_mem_gradedPart hC (hf ν)) μ
  by_cases hex : ∃ ν ∈ f.support, ν.mapRange Int.ofNat rfl = μ
  · obtain ⟨ν, hν, hνμ⟩ := hex
    refine ⟨ν, hνμ, ?_⟩
    rw [Finset.sum_eq_single ν, if_pos hνμ] at h1
    · rw [toUq_injective hC h1]
      exact hf ν
    · intro ν' _ hne
      rw [if_neg fun h => hne (mapRange_ofNat_injective (h.trans hνμ.symm))]
    · intro h
      exact absurd hν h
  · exfalso
    apply hx0
    apply toUq_injective hC
    rw [h1, map_zero]
    exact Finset.sum_eq_zero fun ν hν => if_neg fun h => hex ⟨ν, hν, h⟩

/-! ### The form -/

omit [Fintype I] [DecidableEq I] in
/-- The scalar of a word is the power `v ^ (∑ d_i ν_i)` of `v = q⁻¹`, for `ν` the weight of the
word. -/
theorem wordScale_eq (w : List I) :
    LusztigFree.wordScale C w = ((vParameter : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^
      ((LusztigFree.weight w).sum fun i m => m * C.d i) := by
  induction w with
  | nil => rw [LusztigFree.wordScale_nil, LusztigFree.weight_nil, Finsupp.sum_zero_index, pow_zero]
  | cons i w ih =>
    have hX : (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ)) =
        ((vParameter : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ C.d i := by
      rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow, zpow_neg, zpow_natCast]
    rw [LusztigFree.wordScale_cons, ih, LusztigFree.weight_cons,
      Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _), one_mul, pow_add, hX]

/-- **Lusztig's form and the form of the positive part.**  On the weight space `f_ν`, Lusztig's
form of `f` is the form of the positive part of `U` times `v ^ (∑ d_i ν_i)`, where `v = q⁻¹`:
the normalisations are related by `(1 - q_i²)⁻¹ = v_i (v_i - v_i⁻¹)⁻¹`. -/
theorem form_eq_posForm {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C ν) (y : LusztigAlgebraB C) :
    form C x y = ((vParameter : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ (ν.sum fun i m => m * C.d i) *
      Uq.posForm vParameter (RootDatum.rootLattice C) (toUq hC x) (toUq hC y) := by
  obtain ⟨b, rfl⟩ := mk_surjective (C := C) y
  refine Submodule.span_induction (p := fun x _ => form C x (mk C b) =
    ((vParameter : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ (ν.sum fun i m => m * C.d i) *
      Uq.posForm vParameter (RootDatum.rootLattice C) (toUq hC x) (toUq hC (mk C b))) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, rfl, rfl⟩
    rw [form_mk, LusztigFree.form_eq, LusztigFree.toWords_word, LusztigFree.scaleWords_single,
      one_mul, toUq_mk_eq_eval, toUq_mk_eq_eval, LusztigFree.toWords_word,
      Uq.posForm_eval (eval_E_eq_zero_iff hC), ← wordScale_eq]
    have h : Finsupp.single w (LusztigFree.wordScale C w) =
        LusztigFree.wordScale C w • Finsupp.single w (1 : RatFunc ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h, map_smul, LinearMap.smul_apply, smul_eq_mul]
  · simp only [map_zero, LinearMap.zero_apply, mul_zero]
  · intro a c _ _ ha hc
    simp only [map_add, LinearMap.add_apply, ha, hc, mul_add]
  · intro r a _ ha
    simp only [map_smul, LinearMap.smul_apply, ha, smul_eq_mul, mul_left_comm]

/-! ### The PBW monomials -/

omit [DecidableEq I] in
/-- The PBW monomials of `f` attached to a word `w` are the elements whose image in `U` is an
ordered product of divided powers of the root vectors of `w`. -/
theorem mem_pbwMonomials_iff (w : List I) (x : LusztigAlgebraB C) :
    x ∈ pbwMonomials C w ↔ ∃ c : Fin w.length → ℕ, toUq hC x =
      (List.ofFn fun r : Fin w.length =>
        dividedPowerB (vParameter ^ C.d (w.get r))
          (rootVectorInv vParameter inv_mk0_X_pow_ne_one C
            (Uq.E (RatFunc ℚ) vParameter (RootDatum.rootLattice C))
            (Uq.F (RatFunc ℚ) vParameter (RootDatum.rootLattice C))
            (fun i => Uq.K (RatFunc ℚ) vParameter (RootDatum.rootLattice C)
              ((RootDatum.rootLattice C).root i))
            (fun i => Uq.K (RatFunc ℚ) vParameter (RootDatum.rootLattice C)
              (-(RootDatum.rootLattice C).root i)) w r) (c r)).prod :=
  Iff.rfl

end LusztigAlgebraB

end QuantumGroup
