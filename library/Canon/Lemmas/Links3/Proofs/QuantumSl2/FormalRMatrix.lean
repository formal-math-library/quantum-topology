/-
The tensor powers of `U_h(sl₂)` modulo a power of `h`, and the factors of its universal R-matrix.
-/
import Canon.Lemmas.QuantumSl2.TensorPowerLift
import Canon.Lemmas.QuantumSl2.ThetaConvolution
import Canon.Other.Proofs.Lemmas.Algebra.CompletedBaseChange
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.KRatio
import Canon.Other.Proofs.Lemmas.QuantumGroup.FormalRMatrixSl2
import Canon.Published3.QuantumSl2.FormalRMatrix

/-!
# The universal R-matrix of `U_h(sl₂)` factor by factor

The proofs present the `n`-th tensor power of `U_h(sl₂)` modulo `h ^ N` by series over the `n`-th
tensor power of the free algebra in the letters `H`, `E`, `F`.  The official presentation has series
over the free algebra in `n` sets of these letters, and the letters of different sets commute by
relations.

## Main definitions

* `truncationEquiv`: the isomorphism of the two truncated tensor powers.

## Main results

* `truncationEquiv_gen`: the isomorphism matches the generators.
* `truncationEquiv_formalCartanFactor`: it matches the Cartan factors of the R-matrix.
* `thetaSeries_eq`: the series of the second factor of the R-matrix is the official one.
-/

noncomputable section

namespace Published3.Links.FormalRMatrix

open PowerSeries Canon.FormalQuantumGroup Canon.FormalQuantumGroup.RankOne
open _root_.QuantumSl2 (Words Generator TensorPower relations wordGen wordExpH cartanQuotient
  cartanWord)
open Canon (legSeries)
open Published3.QuantumSl2 (TruncatedTensorPower formalCartanFactor)

variable {n N : ℕ}

/-! ### The letters -/

/-- The letters of the proofs. -/
def letter : Generator → Sym
  | .H => freeH ()
  | .E => freeE ()
  | .F => freeF ()

variable (n) in
/-- A polynomial in `n` sets of letters as a tensor. -/
def word : Words n →ₐ[ℚ] Pow n := FreeAlgebra.lift ℚ fun x => leg x.1 (letter x.2)

@[simp]
theorem word_ι (i : Fin n) (g : Generator) : word n (FreeAlgebra.ι ℚ (i, g)) = leg i (letter g) :=
  FreeAlgebra.lift_ι_apply _ _

/-- Every tensor is the value of a polynomial. -/
theorem word_surjective : Function.Surjective (word n) := by
  have hleg (i : Fin n) (x : Sym) : leg i x ∈ (word n).range := by
    induction x using FreeAlgebra.induction with
    | grade0 c => exact (AlgHom.commutes (leg i) c).symm ▸ Subalgebra.algebraMap_mem _ c
    | grade1 x =>
      rcases x with _ | _ | _
      · exact ⟨_, word_ι i .H⟩
      · exact ⟨_, word_ι i .E⟩
      · exact ⟨_, word_ι i .F⟩
    | mul x y hx hy => exact map_mul (leg i) x y ▸ mul_mem hx hy
    | add x y hx hy => exact map_add (leg i) x y ▸ add_mem hx hy
  intro z
  change z ∈ (word n).range
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    rw [Canon.tprod_eq_prod_single]
    refine Subalgebra.smul_mem _ (list_prod_mem fun x hx => ?_) c
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact hleg i (v i)
  | add x y hx hy => exact add_mem hx hy

variable (n) in
/-- A series over the polynomials in `n` sets of letters as a series of tensors. -/
def wordSeries : (Words n)⟦X⟧ →ₐ[ℚ] PowerSeries (Pow n) := mapAlgHom (word n)

theorem wordSeries_surjective : Function.Surjective (wordSeries n) :=
  PowerSeries.map_surjective _ word_surjective

@[simp]
theorem wordSeries_X : wordSeries n X = X := PowerSeries.map_X _

@[simp]
theorem wordSeries_wordGen (i : Fin n) (g : Generator) :
    wordSeries n (wordGen i g) = PowerSeries.C (leg i (letter g)) :=
  (PowerSeries.map_C _ _).trans (congrArg _ (word_ι i g))

theorem wordSeries_algebraMap (r : ℚ⟦X⟧) :
    wordSeries n (algebraMap ℚ⟦X⟧ (Words n)⟦X⟧ r) = scalarSeries r :=
  mapAlgHom_scalarSeries (word n) r

/-- The coefficients of `exp (s h x)`. -/
private theorem coeff_expSeries_smul {A : Type*} [Ring A] [Algebra ℚ A] (s : ℚ) (x : A) (k : ℕ) :
    coeff k (expSeries (k := ℚ) (s • x)) = (s ^ k / k.factorial : ℚ) • x ^ k := by
  rw [expSeries, coeff_mk, smul_pow, smul_smul, div_eq_inv_mul]
  rfl

theorem wordSeries_wordExpH (i : Fin n) (s : ℚ) :
    wordSeries n (wordExpH i s) = expSeries (k := ℚ) (s • h i) := by
  ext k : 1
  rw [coeff_expSeries_smul, wordSeries, mapAlgHom_apply, coeff_map, wordExpH, coeff_mk]
  exact (map_smul (word n) _ _).trans (congrArg _ ((map_pow (word n) _ k).trans
    (congrArg (· ^ k) (word_ι i .H))))

theorem wordSeries_cartanWord (i j : Fin n) (s : ℚ) :
    wordSeries n (cartanWord i j s) = expSeries (k := ℚ) (s • (h i * h j)) := by
  ext k : 1
  rw [coeff_expSeries_smul, wordSeries, mapAlgHom_apply, coeff_map, cartanWord, coeff_mk]
  refine (map_smul (word n) _ _).trans (congrArg _ ((map_pow (word n) _ k).trans
    (congrArg (· ^ k) ?_)))
  rw [map_mul, word_ι, word_ι]
  rfl

/-! ### The relations -/

/-- The series `v - v⁻¹`. -/
theorem vDiff_eq : _root_.QuantumSl2.vDiff = qDiff scaling () := by
  have hs : half scaling () = 1 / 2 := by simp [half]
  rw [_root_.QuantumSl2.vDiff_eq_sub, qDiff, q, hs]
  change rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-1 / 2 : ℚ) (exp ℚ) =
    rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-(1 / 2) : ℚ) (exp ℚ)
  rw [neg_div]

/-- The series `(K - K⁻¹) / (v - v⁻¹)`. -/
theorem wordSeries_cartanQuotient (i : Fin n) :
    wordSeries n (cartanQuotient i) = legSeries i (kRatio scaling () (freeH ())) := by
  have hs : half scaling () = 1 / 2 := by simp [half]
  have hx (x : (Words n)⟦X⟧) : wordSeries n (mk fun k => coeff (k + 1) x) =
      divX (wordSeries n x) := by
    ext k : 1
    simp [wordSeries, mapAlgHom_apply, divX]
  rw [cartanQuotient, Algebra.smul_def, map_mul, wordSeries_algebraMap, hx, map_sub,
    wordSeries_wordExpH, wordSeries_wordExpH]
  refine Eq.trans ?_ (mapAlgHom_kRatio scaling _ () (freeH ())).symm
  rw [kRatio, ← qDiff, invOfUnit_eq' _ _ (constantCoeff_divX_qDiff scaling ()), vDiff_eq, kSeries,
    kSeries, hs, smul_neg, ← neg_smul, neg_div]
  rfl

/-- Twice an element of the free algebra. -/
private theorem cartan_smul (x : Sym) : ((cartan () () : ℤ) : ℚ) • x = 2 * x := by
  rw [Int.cast_ofNat, ofNat_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_ofNat]

/-- The relator of `H` and `E`. -/
theorem wordSeries_H_E (i : Fin n) :
    wordSeries n (wordGen i .H * wordGen i .E - wordGen i .E * wordGen i .H - 2 * wordGen i .E) =
      legSeries i (PowerSeries.C (freeH () * freeE () - freeE () * freeH () -
        (cartan () () : ℚ) • freeE ())) := by
  simp only [cartan_smul, map_sub, map_mul, map_ofNat, wordSeries_wordGen, legSeries_C_apply]
  rfl

/-- The relator of `H` and `F`. -/
theorem wordSeries_H_F (i : Fin n) :
    wordSeries n (wordGen i .H * wordGen i .F - wordGen i .F * wordGen i .H + 2 * wordGen i .F) =
      legSeries i (PowerSeries.C (freeH () * freeF () - freeF () * freeH () +
        (cartan () () : ℚ) • freeF ())) := by
  simp only [cartan_smul, map_sub, map_add, map_mul, map_ofNat, wordSeries_wordGen,
    legSeries_C_apply]
  rfl

/-- The relator of `E` and `F`. -/
theorem wordSeries_E_F (i : Fin n) :
    wordSeries n (wordGen i .E * wordGen i .F - wordGen i .F * wordGen i .E - cartanQuotient i) =
      legSeries i (PowerSeries.C (freeE () * freeF () - freeF () * freeE ()) -
        kRatio scaling () (freeH ())) := by
  rw [map_sub, wordSeries_cartanQuotient]
  simp only [map_sub, map_mul, wordSeries_wordGen, legSeries_C_apply]
  rfl

/-! ### The isomorphism -/

/-- The official relators vanish in the quotient of the proofs. -/
theorem toQuo_wordSeries {r : (Words n)⟦X⟧} (hr : r ∈ relations n) :
    toQuo (N := N) (wordSeries n r) = 0 := by
  rcases hr with ⟨i, rfl | rfl | rfl⟩ | ⟨i, j, g, g', hij, rfl⟩
  · rw [wordSeries_H_E]
    exact toQuo_rel (.H_E () ()) i
  · rw [wordSeries_H_F]
    exact toQuo_rel (.H_F () ()) i
  · have hr := Rel.E_F (d := scaling) (a := cartan) () ()
    rw [if_pos rfl] at hr
    rw [wordSeries_E_F]
    exact toQuo_rel hr i
  · rw [map_sub, map_mul, map_mul, wordSeries_wordGen, wordSeries_wordGen, map_sub, map_mul,
      map_mul, toQuo_C, toQuo_C, (commute_cst hij _ _).eq, sub_self]

variable (n N) in
/-- The map of the official tensor power to the quotient of the proofs. -/
def toQuoHom : TensorPower n →ₐ[ℚ⟦X⟧] Quo n N :=
  RingQuot.liftAlgHom ℚ⟦X⟧ ⟨{
      toQuo.comp (wordSeries n) with
      commutes' := fun r => congrArg toQuo (wordSeries_algebraMap r) }, fun x y hxy => by
    let f : (Words n)⟦X⟧ →ₐ[ℚ] Quo n N := toQuo.comp (wordSeries n)
    have hX : f (X ^ N) = 0 := by
      rw [AlgHom.comp_apply, map_pow, wordSeries_X, toQuo_X_pow]
    have hle : TwoSidedIdeal.span (relations n) ⊔ TwoSidedIdeal.span {(X : (Words n)⟦X⟧) ^ N} ≤
        TwoSidedIdeal.ker f :=
      sup_le (TwoSidedIdeal.span_le.2 fun r hr => (TwoSidedIdeal.mem_ker f).2 (toQuo_wordSeries hr))
        (TwoSidedIdeal.span_le.2 (Set.singleton_subset_iff.2 ((TwoSidedIdeal.mem_ker f).2 hX)))
    have h := (TwoSidedIdeal.mem_ker f).1 (hle ((TwoSidedIdeal.mem_iInf _).1 hxy N))
    rw [map_sub, sub_eq_zero] at h
    exact h⟩

theorem toQuoHom_mk (p : (Words n)⟦X⟧) :
    toQuoHom n N (TensorPower.mk n p) = toQuo (wordSeries n p) :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- The generators of one factor of the official tensor power, on the letters of the proofs. -/
def generator (i : Fin n) : Unit ⊕ Unit ⊕ Unit → TensorPower n
  | .inl _ => _root_.QuantumSl2.gen i .H
  | .inr (.inl _) => _root_.QuantumSl2.gen i .E
  | .inr (.inr _) => _root_.QuantumSl2.gen i .F

/-- Values of noncommutative polynomials commute if the values of the letters do. -/
private theorem commute_lift {ι κ B : Type*} [Ring B] [Algebra ℚ B] {f : ι → B} {g : κ → B}
    (h : ∀ a b, Commute (f a) (g b)) (x : FreeAlgebra ℚ ι) (y : FreeAlgebra ℚ κ) :
    Commute (FreeAlgebra.lift ℚ f x) (FreeAlgebra.lift ℚ g y) := by
  induction x using FreeAlgebra.induction with
  | grade0 c => exact (AlgHom.commutes (FreeAlgebra.lift ℚ f) c).symm ▸
      Algebra.commute_algebraMap_left c _
  | grade1 a =>
    rw [FreeAlgebra.lift_ι_apply]
    induction y using FreeAlgebra.induction with
    | grade0 c => exact (AlgHom.commutes (FreeAlgebra.lift ℚ g) c).symm ▸
        Algebra.commute_algebraMap_right c _
    | grade1 b =>
      rw [FreeAlgebra.lift_ι_apply]
      exact h a b
    | mul x y hx hy => exact (map_mul (FreeAlgebra.lift ℚ g) x y).symm ▸ hx.mul_right hy
    | add x y hx hy => exact (map_add (FreeAlgebra.lift ℚ g) x y).symm ▸ hx.add_right hy
  | mul x y hx hy => exact (map_mul (FreeAlgebra.lift ℚ f) x y).symm ▸ hx.mul_left hy
  | add x y hx hy => exact (map_add (FreeAlgebra.lift ℚ f) x y).symm ▸ hx.add_left hy

/-- Generators in different factors commute. -/
theorem commute_generator {i j : Fin n} (hij : i ≠ j) (a b : Unit ⊕ Unit ⊕ Unit) :
    Commute (generator i a) (generator j b) := by
  have h (g g' : Generator) :
      Commute (_root_.QuantumSl2.gen i g) (_root_.QuantumSl2.gen j g') := by
    have hr := TensorPower.mk_eq_zero_of_mem_relations (n := n) (Or.inr ⟨i, j, g, g', hij, rfl⟩)
    rw [map_sub, sub_eq_zero, map_mul, map_mul] at hr
    exact hr
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> exact h _ _

variable (n) in
/-- The value of a tensor of polynomials in the official tensor power. -/
def tensorValue : Pow n →ₐ[ℚ] TensorPower n :=
  Canon.tensorPowerLift (fun i => FreeAlgebra.lift ℚ (generator i)) fun _ _ hij =>
    commute_lift (commute_generator hij)

theorem tensorValue_leg (i : Fin n) (g : Generator) :
    tensorValue n (leg i (letter g)) = _root_.QuantumSl2.gen i g := by
  refine (Canon.tensorPowerLift_single _ _ i _).trans ?_
  cases g <;> exact FreeAlgebra.lift_ι_apply _ _

theorem tensorValue_word (w : Words n) :
    tensorValue n (word n w) = TensorPower.mk n (PowerSeries.C w) := by
  induction w using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, AlgHom.commutes, TensorPower.mk_apply, ← PowerSeries.algebraMap_apply,
      ← RingHom.coe_coe (RingQuot.mkAlgHom ℚ⟦X⟧ _), RingQuot.mkAlgHom_coe,
      ← RingQuot.mkAlgHom_coe ℚ]
    exact (AlgHom.commutes _ c).symm
  | grade1 x => exact (congrArg _ (word_ι x.1 x.2)).trans (tensorValue_leg x.1 x.2)
  | mul x y hx hy => simp only [map_mul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (n) in
/-- The value of a series of tensors in the official tensor power. -/
def seriesValue : PowerSeries (Pow n) →+* TensorPower n :=
  Hadic.seriesEval (X : ℚ⟦X⟧) (tensorValue n).toRingHom

theorem seriesValue_wordSeries (p : (Words n)⟦X⟧) :
    seriesValue n (wordSeries n p) = TensorPower.mk n p := by
  refine DFunLike.congr_fun (Hadic.ringHom_ext_of_C (X : ℚ⟦X⟧)
    ((seriesValue n).comp (wordSeries n).toRingHom) (TensorPower.mk n) ?_ TensorPower.mk_X
    fun w => ?_) p
  · exact (congrArg (seriesValue n) wordSeries_X).trans (Hadic.seriesEval_X _ _)
  · refine Eq.trans ?_ (tensorValue_word w)
    exact (congrArg (seriesValue n) (PowerSeries.map_C _ _)).trans (Hadic.seriesEval_C _ _ _)

/-- The relators of the proofs vanish in the official tensor power. -/
theorem seriesValue_legSeries {r : PowerSeries Sym} (hr : Rel scaling cartan r) (i : Fin n) :
    seriesValue n (legSeries i r) = 0 := by
  cases hr with
  | H_H => rw [sub_self, map_zero, map_zero, map_zero]
  | H_E =>
    rw [← wordSeries_H_E, seriesValue_wordSeries]
    exact TensorPower.mk_eq_zero_of_mem_relations (Or.inl ⟨i, Or.inl rfl⟩)
  | H_F =>
    rw [← wordSeries_H_F, seriesValue_wordSeries]
    exact TensorPower.mk_eq_zero_of_mem_relations (Or.inl ⟨i, Or.inr (Or.inl rfl)⟩)
  | E_F =>
    rw [if_pos rfl, ← wordSeries_E_F, seriesValue_wordSeries]
    exact TensorPower.mk_eq_zero_of_mem_relations (Or.inl ⟨i, Or.inr (Or.inr rfl)⟩)
  | serre_E _ _ h => exact absurd rfl h
  | serre_F _ _ h => exact absurd rfl h

/-- The map to the quotient of the proofs vanishes exactly on the multiples of `h ^ N`. -/
theorem toQuoHom_eq_zero_iff {x : TensorPower n} :
    toQuoHom n N x = 0 ↔ ∃ y, (X ^ N : ℚ⟦X⟧) • y = x := by
  constructor
  · obtain ⟨p, rfl⟩ := TensorPower.mk_surjective x
    intro hp
    let f : PowerSeries (Pow n) →+* Hadic.Truncation ℚ (TensorPower n) N :=
      (Hadic.Truncation.mk ℚ (TensorPower n) N).toRingHom.comp (seriesValue n)
    have hX : f (X ^ N) = 0 := (Hadic.Truncation.mk_eq_zero_iff ℚ).2 ⟨1, by
      rw [map_pow, seriesValue, Hadic.seriesEval_X, smul_pow, one_pow]⟩
    have hle : level n N ≤ TwoSidedIdeal.ker f := TwoSidedIdeal.span_le.2 (by
      rintro _ (⟨i, r, hr, rfl⟩ | rfl)
      · exact (TwoSidedIdeal.mem_ker f).2 ((congrArg (Hadic.Truncation.mk ℚ (TensorPower n) N)
          (seriesValue_legSeries hr i)).trans (map_zero _))
      · exact (TwoSidedIdeal.mem_ker f).2 hX)
    rw [toQuoHom_mk] at hp
    have h := (TwoSidedIdeal.mem_ker f).1 (hle ((Hadic.mk'_eq_zero_iff (level n N)).1 hp))
    rw [← seriesValue_wordSeries]
    exact (Hadic.Truncation.mk_eq_zero_iff ℚ).1 h
  · rintro ⟨y, rfl⟩
    obtain ⟨p, rfl⟩ := TensorPower.mk_surjective y
    rw [map_smul, toQuoHom_mk, smul_toQuo, map_pow, scalarSeries, PowerSeries.map_X, map_mul,
      toQuo_X_pow, zero_mul]

/-- Every element of the quotient of the proofs is a value. -/
theorem toQuoHom_surjective : Function.Surjective (toQuoHom n N) := fun y => by
  obtain ⟨u, rfl⟩ : ∃ u, toQuo (N := N) u = y := Quotient.exists_rep y
  obtain ⟨p, rfl⟩ := wordSeries_surjective u
  exact ⟨_, toQuoHom_mk p⟩

variable (n N) in
/-- **The tensor power modulo `h ^ N`.**  The official tensor power of `U_h(sl₂)` modulo `h ^ N` is
the quotient of the proofs. -/
def truncationEquiv : TruncatedTensorPower n N ≃ₐ[ℚ⟦X⟧] Quo n N :=
  AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ (Hadic.powIdeal ℚ (TensorPower n) N) (toQuoHom n N) fun x hx =>
      toQuoHom_eq_zero_iff.2 ((Hadic.mem_powIdeal ℚ _).1 hx) :
      TruncatedTensorPower n N →ₐ[ℚ⟦X⟧] Quo n N)
    ⟨(injective_iff_map_eq_zero _).2 fun x hx => by
      obtain ⟨x, rfl⟩ := Hadic.Truncation.mk_surjective ℚ _ N x
      exact (Hadic.Truncation.mk_eq_zero_iff ℚ).2 (toQuoHom_eq_zero_iff.1 hx),
    fun y => by
      obtain ⟨x, rfl⟩ := toQuoHom_surjective y
      exact ⟨Hadic.Truncation.mk ℚ _ N x, rfl⟩⟩

/-- The isomorphism on the class of an element. -/
theorem truncationEquiv_mk (x : TensorPower n) :
    truncationEquiv n N (Hadic.Truncation.mk ℚ (TensorPower n) N x) = toQuoHom n N x :=
  rfl

/-- **The generators.**  The isomorphism takes `H`, `E` and `F` in the `i`-th factor to `H`, `E` and
`F` in the `i`-th leg. -/
theorem truncationEquiv_gen (i : Fin n) (g : Generator) :
    truncationEquiv n N (Hadic.Truncation.mk ℚ (TensorPower n) N (_root_.QuantumSl2.gen i g)) =
      cst (leg i (letter g)) := by
  rw [truncationEquiv_mk]
  exact (toQuoHom_mk (wordGen i g)).trans (congrArg _ (wordSeries_wordGen i g))

/-- **The Cartan factor.**  The isomorphism takes the factor `exp (h H_i H_j / 4)` of the official
R-matrix to that of the proofs. -/
theorem truncationEquiv_formalCartanFactor (i j : Fin n) :
    truncationEquiv n N (Hadic.Truncation.mk ℚ (TensorPower n) N (formalCartanFactor i j)) =
      gD i j := by
  rw [truncationEquiv_mk]
  exact (toQuoHom_mk (cartanWord i j (1 / 4))).trans (congrArg _ (wordSeries_cartanWord i j _))

/-! ### The second factor -/

/-- The series `exp (-h)` is `v⁻²`. -/
theorem p_eq : p = ((_root_.QuantumSl2.vUnit⁻¹ ^ 2 : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) := by
  have h : ((_root_.QuantumSl2.vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = rescale (-1 / 2 : ℚ) (exp ℚ) := rfl
  rw [Units.val_pow_eq_pow_val, h, pow_two, exp_mul_exp_eq_exp_add]
  norm_num
  rfl

/-- The quantum integers in the two normalisations. -/
theorem balancedInt_eq (m : ℕ) : balancedInt _root_.QuantumSl2.vUnit ((m : ℤ) + 1) =
    (_root_.QuantumSl2.vUnit : ℚ⟦X⟧) ^ m * Canon.RankOneQExponential.geom p (m + 1) := by
  have h : ((m : ℤ) + 1).natAbs = m + 1 := by omega
  rw [balancedInt, Int.sign_eq_one_of_pos (by omega), Int.cast_one, one_mul, h,
    Canon.RankOneQExponential.geom, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [p_eq, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 1
  rw [← pow_mul, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add]
  congr 1
  push_cast
  ring

/-- The coefficients of the second factor of the R-matrix. -/
theorem coef_eq : ∀ m, coef m = _root_.QuantumSl2.thetaCoeff m
  | 0 => _root_.QuantumSl2.thetaCoeff_zero.symm
  | m + 1 => by
    have h := _root_.QuantumSl2.thetaCoeff_succ m
    have h1 := coef_succ m
    rw [balancedInt_eq, vDiff_eq] at h
    rw [coef_eq m] at h1
    refine (isUnit_geom m).mul_right_cancel (h1.trans ?_)
    refine (_root_.QuantumSl2.vUnit ^ m).isUnit.mul_left_cancel ?_
    rw [Units.val_pow_eq_pow_val]
    change _ * (qDiff scaling () * _) = _
    linear_combination -h

/-- **The second factor.**  The series `∑ cₘ x ^ m` of the proofs is the official one. -/
theorem thetaSeries_eq (x : Pow n) : thetaSeries x = Published3.QuantumSl2.thetaSeries x := by
  ext k : 1
  simp only [thetaSeries, Published3.QuantumSl2.thetaSeries, coeff_mk, coef_eq]

end Published3.Links.FormalRMatrix
