import Canon.Lemmas.MainEquivalence.Frame.CharacteristicCriterion
import Canon.Lemmas.MainEquivalence.Frame.CharacteristicPullback
import Canon.Lemmas.MainEquivalence.Frame.WeightedFiltration
import Canon.Lemmas.MainEquivalence.Torsors.TorsionFibres
import Mathlib.Algebra.Algebra.Rat

/-!
# Coefficients and split covectors

Let a frame have coordinates `xᵢ` with integral weights, let the eigenvectors of the Euler operator
span a module `M`, and let `c` be a character: values `cᵢ` for the coordinates of weight one. The
top coefficient of `M` at `c` is the quotient by the values of the operators `∂ᵢ - cᵢ`, for positive
weights, and `xᵢ`, for the others. If it is not zero for one `c`, then for every character `c'` the
covector `c'` at the point `x = 0` lies in the characteristic variety of `M`.

The quotient by the relations that do not involve `c` is a module over the polynomials in the `∂ᵢ`
of weight one, with derivations `-xᵢ`, whose fibres are the coefficients. An operator that kills an
eigenvector kills its class by its symbol at `x = 0`, so if one `c'` is missing, this module is
torsion and its fibres vanish.

## Main results

* `DifferentialFrame.WeightedCoordinates.mem_relations_univ`: torsion vanishes in the coefficients.
* `DifferentialFrame.WeightedCoordinates.symbolAtPoint_smul_mem_relations`: symbols as relations.
* `DifferentialFrame.WeightedCoordinates.isCharacteristic_of_forall_ne`: the theorem.
-/

noncomputable section

open Module MvPolynomial

namespace DifferentialFrame.WeightedCoordinates

variable {k R D : Type*} [Field k] [CommRing R] [Ring D] [Algebra k R] [Algebra k D]
  {n : ℕ} {Φ : DifferentialFrame R D n} (W : Φ.WeightedCoordinates k)

/-- Polynomials in the derivations of weight one, as operators. -/
def characterHom : MvPolynomial {i // W.weight i = 1} k →ₐ[k] D :=
  haveI := Algebra.isMulCommutative_adjoin k
    (s := Set.range fun i : {i // W.weight i = 1} => Φ.op i)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact Φ.op_commute i j)
  open scoped IsMulCommutative in
  (Algebra.adjoin k (Set.range fun i : {i // W.weight i = 1} => Φ.op i)).val.comp
    (aeval fun i => ⟨Φ.op i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)

theorem characterHom_X (i : {i // W.weight i = 1}) : W.characterHom (X i) = Φ.op i := by
  simp [characterHom]

theorem commute_characterHom (i : Fin n) (a : MvPolynomial {i // W.weight i = 1} k) :
    Commute (W.operator i) (W.characterHom a) := by
  induction a using MvPolynomial.induction_on with
  | C a =>
    rw [← algebraMap_eq, AlgHom.commutes]
    exact (Algebra.commutes _ _).symm
  | add p q hp hq => exact map_add W.characterHom p q ▸ hp.add_right hq
  | mul_X p j hp =>
    rw [map_mul, characterHom_X]
    refine hp.mul_right ?_
    have h := W.commute_operator i j
    rw [W.operator_of_pos (i := j) (by rw [j.2]; exact one_pos)] at h
    have h1 := h.add_right (Algebra.commutes (W.value j) (W.operator i)).symm
    rwa [sub_add_cancel] at h1

theorem characterHom_mul_coord (j : {i // W.weight i = 1})
    (a : MvPolynomial {i // W.weight i = 1} k) : W.characterHom a * Φ.coeff (W.coord j) =
      Φ.coeff (W.coord j) * W.characterHom a + W.characterHom (pderiv j a) := by
  classical
  induction a using MvPolynomial.induction_on with
  | C a =>
    rw [pderiv_C, map_zero, add_zero, ← algebraMap_eq, AlgHom.commutes]
    exact Algebra.commutes _ _
  | add p q hp hq => rw [map_add, add_mul, hp, hq, map_add, map_add, mul_add]; abel
  | mul_X p i hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (X i), pderiv_X, map_add, map_mul,
      map_mul, map_mul, characterHom_X, mul_assoc, W.op_mul_coord, mul_add, ← mul_assoc, hp,
      add_mul, mul_assoc (Φ.coeff _)]
    obtain rfl | h := eq_or_ne i j
    · simp only [if_pos, Pi.single_eq_same, map_one]
      abel
    · rw [if_neg (fun h' => h (Subtype.ext h')), Pi.single_eq_of_ne h, map_zero]
      abel

variable {M : Type*} [AddCommGroup M] [Module D M]
  [Module (MvPolynomial {i // W.weight i = 1} k) M]
  (hM : ∀ (a : MvPolynomial {i // W.weight i = 1} k) (x : M), a • x = W.characterHom a • x)

include hM in
theorem smul_operator_smul (a : MvPolynomial {i // W.weight i = 1} k) (i : Fin n) (x : M) :
    a • W.operator i • x = W.operator i • a • x := by
  rw [hM, hM, ← mul_smul, ← mul_smul, (W.commute_characterHom i a).eq]

/-- The combinations of values of some of the operators. -/
def relations (s : Finset (Fin n)) : Submodule (MvPolynomial {i // W.weight i = 1} k) M where
  carrier := {x | ∃ c : Fin n → M, ∑ i ∈ s, W.operator i • c i = x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨c', rfl⟩
    exact ⟨c + c', by simp [smul_add, Finset.sum_add_distrib]⟩
  smul_mem' a := by
    rintro _ ⟨c, rfl⟩
    refine ⟨fun i => a • c i, ?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (W.smul_operator_smul hM a i (c i)).symm

theorem operator_smul_mem_relations {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) (x : M) :
    W.operator i • x ∈ W.relations hM s := by
  classical
  refine ⟨Pi.single i x, ?_⟩
  rw [Finset.sum_eq_single_of_mem i hi fun j _ hj => by rw [Pi.single_eq_of_ne hj, smul_zero],
    Pi.single_eq_same]

theorem relations_mono {s t : Finset (Fin n)} (h : s ⊆ t) :
    W.relations hM s ≤ W.relations hM t := by
  rintro _ ⟨c, rfl⟩
  exact sum_mem fun i hi => W.operator_smul_mem_relations hM (h hi) _

/-- Modulo all relations the derivations of weight one act by the values of the character. -/
theorem smul_sub_mem_relations (a : MvPolynomial {i // W.weight i = 1} k) (x : M) :
    a • x - (C (eval (fun i : {i // W.weight i = 1} => W.value i) a) :
        MvPolynomial {i // W.weight i = 1} k) • x ∈
      W.relations hM Finset.univ := by
  induction a using MvPolynomial.induction_on generalizing x with
  | C a => rw [eval_C, sub_self]; exact zero_mem _
  | add p q hp hq =>
    rw [map_add, map_add, add_smul, add_smul, add_sub_add_comm]
    exact add_mem (hp x) (hq x)
  | mul_X p i hp =>
    have h1 : (X i : MvPolynomial {i // W.weight i = 1} k) • x -
        (C (W.value i) : MvPolynomial {i // W.weight i = 1} k) • x ∈
        W.relations hM Finset.univ := by
      have h2 := W.operator_smul_mem_relations hM (Finset.mem_univ (i : Fin n)) x
      rwa [W.operator_of_pos (by rw [i.2]; exact one_pos), sub_smul, ← characterHom_X, ← hM,
        ← AlgHom.commutes W.characterHom, ← hM] at h2
    have h2 := add_mem (Submodule.smul_mem _ p h1) (Submodule.smul_mem _
      (C (W.value i) : MvPolynomial {i // W.weight i = 1} k) (hp x))
    rw [smul_sub, smul_sub, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul,
      mul_comm (C (W.value i)) p, sub_add_sub_cancel, ← C_mul] at h2
    rwa [eval_mul, eval_X, mul_comm (eval _ p)]

section Symbol

variable (ε : R →ₐ[k] k)

/-- The restriction of symbols to the point where all coordinates vanish and to the covectors that
are characters. -/
def symbolAtPoint : MvPolynomial (Fin n) R →+* MvPolynomial {i // W.weight i = 1} k :=
  eval₂Hom (C.comp ε.toRingHom) fun i => if h : W.weight i = 1 then X ⟨i, h⟩ else 0

theorem symbolAtPoint_C (f : R) : W.symbolAtPoint ε (C f) = C (ε f) := eval₂Hom_C _ _ _

theorem symbolAtPoint_X_of_eq {i : Fin n} (h : W.weight i = 1) :
    W.symbolAtPoint ε (X i) = X ⟨i, h⟩ := (eval₂Hom_X' _ _ _).trans (dif_pos h)

theorem symbolAtPoint_X_of_ne {i : Fin n} (h : W.weight i ≠ 1) :
    W.symbolAtPoint ε (X i) = 0 := (eval₂Hom_X' _ _ _).trans (dif_neg h)

end Symbol

omit [Algebra k R] [Algebra k D] in
/-- Polynomials in characteristic zero have no proper ideals other than zero that are stable under
all partial derivatives. -/
theorem eq_bot_of_pderiv_mem [CharZero k] {σ : Type} [Fintype σ] {I : Ideal (MvPolynomial σ k)}
    (hI : ∀ i, ∀ f ∈ I, pderiv i f ∈ I) (h : I ≠ ⊤) : I = ⊥ := by
  classical
  have : Algebra.Smooth k (MvPolynomial σ k) := ⟨inferInstance, inferInstance⟩
  by_contra hne
  refine h (SatakeCategory.eq_top_of_derivation_mem (k := k) I hne fun d f hf => ?_)
  have h1 : d = ∑ i, d (X i) • pderiv i := derivation_ext fun j => by
    rw [← Derivation.coeFnAddMonoidHom_apply (∑ i, _), map_sum, Finset.sum_apply]
    simp [pderiv_X, Pi.single_apply]
  rw [h1, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  exact sum_mem fun i _ => I.mul_mem_left _ (hI i f hf)

variable [CharZero k]

/-- **Torsion vanishes in the coefficients.** -/
theorem mem_relations_univ {a : MvPolynomial {i // W.weight i = 1} k} (ha : a ≠ 0) {x : M}
    (h : a • x ∈ W.relations hM {i | W.weight i ≠ 1}) : x ∈ W.relations hM Finset.univ := by
  set S := W.relations hM {i | W.weight i ≠ 1}
  set T := W.relations hM Finset.univ
  have hST : S ≤ T := W.relations_mono hM (Finset.subset_univ _)
  let t (j : {i // W.weight i = 1}) : M ⧸ S →+ M ⧸ S :=
    QuotientAddGroup.map S.toAddSubgroup S.toAddSubgroup
      (DistribSMul.toAddMonoidHom M (-Φ.coeff (W.coord j))) (by
        rintro _ ⟨c, rfl⟩
        refine ⟨fun i => -Φ.coeff (W.coord j) • c i, ?_⟩
        refine Eq.trans ?_ (Finset.smul_sum (r := -Φ.coeff (W.coord j))).symm
        refine Finset.sum_congr rfl fun i hi => ?_
        have h1 := W.operator_mul_partner i j
        rw [W.partner_of_pos (i := j) (by rw [j.2]; exact one_pos), if_neg (by
          rintro rfl
          exact (Finset.mem_filter.1 hi).2 j.2), add_zero] at h1
        rw [← mul_smul, ← mul_smul, mul_neg, neg_mul, h1])
  let P := RingHom.ker (eval fun i : {i // W.weight i = 1} => W.value i)
  have ht : ∀ (j : {i // W.weight i = 1}) (a : MvPolynomial {i // W.weight i = 1} k) (y : M ⧸ S),
      t j (a • y) = a • t j y + (pderiv j a) • y := by
    intro j a y
    obtain ⟨y, rfl⟩ := S.mkQ_surjective y
    refine congrArg S.mkQ (?_ : -Φ.coeff (W.coord j) • a • y =
      a • -Φ.coeff (W.coord j) • y + pderiv j a • y)
    rw [hM, hM, hM, ← mul_smul, ← mul_smul, ← add_smul, mul_neg, characterHom_mul_coord]
    congr 1
    rw [neg_mul]
    abel
  obtain ⟨s, hs, hsx⟩ := exists_smul_mem_smul_top_of_smul_eq_zero
    (fun j : {i // W.weight i = 1} => (pderiv j).restrictScalars ℤ) t ht (P := P)
    (fun I hI hst => eq_bot_of_pderiv_mem hst (ne_top_of_le_ne_top (RingHom.ker_ne_top _) hI)) ha
    (x := S.mkQ x) ((Submodule.Quotient.mk_eq_zero S).2 h)
  have h1 : P • (⊤ : Submodule _ (M ⧸ S)) ≤ T.map S.mkQ := Submodule.smul_le.2 fun b hb y _ => by
    obtain ⟨y, rfl⟩ := S.mkQ_surjective y
    refine ⟨b • y, ?_, map_smul _ _ _⟩
    have h2 := W.smul_sub_mem_relations hM b y
    rwa [RingHom.mem_ker.1 hb, map_zero, zero_smul, sub_zero] at h2
  obtain ⟨z, hz, hzx⟩ := h1 hsx
  have h2 : s • x ∈ T := by
    have h3 := hST ((Submodule.Quotient.eq S).1 (hzx.trans (map_smul S.mkQ s x).symm))
    exact (Submodule.sub_mem_iff_right _ hz).1 h3
  have h3 := (Submodule.sub_mem_iff_right _ h2).1 (W.smul_sub_mem_relations hM s x)
  have h4 := T.smul_mem (C (eval (fun i : {i // W.weight i = 1} => W.value i) s)⁻¹) h3
  rwa [← mul_smul, ← C_mul, inv_mul_cancel₀ (fun h0 => hs (RingHom.mem_ker.2 h0)), C_1,
    one_smul] at h4

section Weights

variable [Module ℚ M] (ε : R →ₐ[k] k) (hε : ∀ i, ε (W.coord i) = 0)

/-- Induction over exponents, one variable at a time. -/
private theorem induction_single {motive : (Fin n →₀ ℕ) → Prop} (zero : motive 0)
    (add : ∀ β i, motive β → motive (β + Finsupp.single i 1)) (α : Fin n →₀ ℕ) : motive α := by
  classical
  induction hd : α.degree generalizing α with
  | zero => rwa [(Finsupp.degree_eq_zero_iff α).1 hd]
  | succ d ih =>
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 (fun h => by simp [h] at hd : α ≠ 0)
    have h1 : α - Finsupp.single i 1 + Finsupp.single i 1 = α := tsub_add_cancel_of_le
      (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)))
    have h2 := congrArg Finsupp.degree h1
    rw [map_add, Finsupp.degree_single, hd] at h2
    exact h1 ▸ add _ i (ih _ (Nat.succ.inj h2))

omit [CharZero k] in
include hM in
/-- A symbol at the point lowers the weights by its degree. -/
theorem symbolAtPoint_monomial_smul_mem (α : Fin n →₀ ℕ) (f : R) {μ : ℚ} {v : M}
    (hv : v ∈ (W.eulerEnd M).eigenspace μ) : W.symbolAtPoint ε (monomial α f) • v ∈
      (W.eulerEnd M).eigenspace (μ - α.degree) := by
  induction α using induction_single generalizing μ v with
  | zero =>
    rw [monomial_zero', symbolAtPoint_C, hM, ← algebraMap_eq, AlgHom.commutes, map_zero,
      Nat.cast_zero, sub_zero]
    exact W.algebraMap_smul_mem_eigenspace hv _
  | add β i ih =>
    rw [monomial_add_single, pow_one, map_mul]
    by_cases h : W.weight i = 1
    · have h1 := ih (W.op_smul_mem_eigenspace hv i)
      rw [symbolAtPoint_X_of_eq _ _ h, mul_smul, hM (X _), characterHom_X]
      convert h1 using 2
      rw [map_add, Finsupp.degree_single, h]
      push_cast
      ring
    · rw [symbolAtPoint_X_of_ne _ _ h, mul_zero, zero_smul]
      exact zero_mem _

/-- The relations that do not involve the character, as a rational subspace. -/
def relationSpace : Submodule ℚ M where
  __ := (W.relations hM {i | W.weight i ≠ 1}).toAddSubmonoid
  smul_mem' q x hx := by
    rw [← algebraMap_algebraMap_smul (A := k) (D := D) q x, ← AlgHom.commutes W.characterHom, ← hM]
    exact Submodule.smul_mem _ _ hx

theorem euler_smul_mem_relationSpace {x : M} (hx : x ∈ W.relationSpace hM) :
    W.eulerEnd M x ∈ W.relationSpace hM := by
  obtain ⟨c, rfl⟩ := hx
  rw [map_sum]
  refine sum_mem fun i hi => ?_
  have h1 : ∃ m : ℤ, W.euler * W.operator i = W.operator i * (W.euler + m • 1) := by
    by_cases h : 0 < W.weight i
    · refine ⟨-W.weight i, ?_⟩
      rw [W.operator_of_pos h, W.value_eq_zero i (Finset.mem_filter.1 hi).2, map_zero, sub_zero,
        W.euler_mul_op, mul_add, mul_smul_comm, mul_one, neg_smul, sub_eq_add_neg]
    · exact ⟨W.weight i, by
        rw [W.operator_of_nonpos h, W.euler_mul_coord, mul_add, mul_smul_comm, mul_one]⟩
  obtain ⟨m, hm⟩ := h1
  change W.euler • W.operator i • c i ∈ W.relations hM _
  rw [← mul_smul, hm, mul_smul]
  exact W.operator_smul_mem_relations hM hi _

/-- The sum of the weight spaces of the quotient whose weights are larger than a given one. -/
def weightsAbove (ν : ℚ) : Submodule ℚ (M ⧸ W.relationSpace hM) :=
  ⨆ (κ : ℚ) (_ : ν < κ), End.eigenspace ((W.relationSpace hM).mapQ (W.relationSpace hM)
    (W.eulerEnd M) fun _ hx => W.euler_smul_mem_relationSpace hM hx) κ

theorem mkQ_mem_weightsAbove {ν μ : ℚ} (h : ν < μ) {v : M}
    (hv : v ∈ (W.eulerEnd M).eigenspace μ) :
    (W.relationSpace hM).mkQ v ∈ W.weightsAbove hM ν := by
  refine Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem h (End.mem_eigenspace_iff.2 ?_))
  exact congrArg (W.relationSpace hM).mkQ (End.mem_eigenspace_iff.1 hv)

theorem weightsAbove_anti {ν μ : ℚ} (h : ν ≤ μ) : W.weightsAbove hM μ ≤ W.weightsAbove hM ν :=
  iSup_mono fun _ => iSup_mono' fun h' => ⟨h.trans_lt h', le_rfl⟩

include hε in
/-- Modulo the relations a function acts by its value at the point, up to higher weights. -/
theorem coeff_smul_sub_mem (f : R) {μ : ℚ} {v : M} (hv : v ∈ (W.eulerEnd M).eigenspace μ) :
    (W.relationSpace hM).mkQ (Φ.coeff f • v - algebraMap k D (ε f) • v) ∈
      W.weightsAbove hM μ := by
  -- the coordinates of weight at most zero are relations
  have h0 : ∀ h ∈ Ideal.span (W.coord '' {i | W.weight i ≤ 0}),
      (∀ v : M, Φ.coeff h • v ∈ W.relationSpace hM) ∧ ε h = 0 := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      have hi' : ¬0 < W.weight i := not_lt.2 hi
      refine ⟨fun v => ?_, hε i⟩
      have h1 := W.operator_smul_mem_relations hM (s := {i | W.weight i ≠ 1}) (i := i)
        (Finset.mem_filter.2 ⟨Finset.mem_univ i, fun h => hi' (by rw [h]; exact one_pos)⟩) v
      rwa [W.operator_of_nonpos hi'] at h1
    | zero => exact ⟨fun v => by rw [map_zero, zero_smul]; exact zero_mem _, map_zero ε⟩
    | add x y _ _ hx hy =>
      exact ⟨fun v => by rw [map_add, add_smul]; exact add_mem (hx.1 v) (hy.1 v),
        by rw [map_add, hx.2, hy.2, add_zero]⟩
    | smul a x _ hx =>
      exact ⟨fun v => by rw [smul_eq_mul, mul_comm, map_mul, mul_smul]; exact hx.1 _,
        by rw [smul_eq_mul, map_mul, hx.2, mul_zero]⟩
  -- the coordinates of positive weight raise the weights
  let U (μ : ℚ) : Submodule ℚ M := ⨆ (κ : ℚ) (_ : μ < κ), (W.eulerEnd M).eigenspace κ
  have hU {μ κ : ℚ} (h : μ < κ) {v : M} (hv : v ∈ (W.eulerEnd M).eigenspace κ) : v ∈ U μ :=
    Submodule.mem_iSup_of_mem κ (Submodule.mem_iSup_of_mem h hv)
  have hU' {μ κ : ℚ} (h : μ ≤ κ) : U κ ≤ U μ :=
    iSup_mono fun _ => iSup_mono' fun h' => ⟨h.trans_lt h', le_rfl⟩
  have h1 : ∀ g ∈ Algebra.adjoin k (W.coord '' {i | 0 < W.weight i}), ∀ μ,
      ∀ v ∈ (W.eulerEnd M).eigenspace μ, Φ.coeff g • v - algebraMap k D (ε g) • v ∈ U μ := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      intro μ v hv
      rw [hε, map_zero, zero_smul, sub_zero]
      exact hU (lt_add_of_pos_right μ (Int.cast_pos.2 hi)) (W.coord_smul_mem_eigenspace hv i)
    | algebraMap a =>
      intro μ v _
      rw [W.coeff_algebraMap, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
      exact zero_mem _
    | add x y _ _ hx hy =>
      intro μ v hv
      rw [map_add, map_add, map_add, add_smul, add_smul, add_sub_add_comm]
      exact add_mem (hx μ v hv) (hy μ v hv)
    | mul x y _ _ hx hy =>
      intro μ v hv
      have h2 : U μ ≤ (U μ).comap (DistribSMul.toAddMonoidHom M (Φ.coeff x)).toRatLinearMap :=
        iSup₂_le fun κ hκ u hu => by
          have h3 := add_mem (hU' hκ.le (hx κ u hu))
            (hU hκ (W.algebraMap_smul_mem_eigenspace hu (ε x)))
          rwa [sub_add_cancel] at h3
      have h3 : Φ.coeff (x * y) • v - algebraMap k D (ε (x * y)) • v =
          Φ.coeff x • (Φ.coeff y • v - algebraMap k D (ε y) • v) +
            (Φ.coeff x • algebraMap k D (ε y) • v -
              algebraMap k D (ε x) • algebraMap k D (ε y) • v) := by
        simp only [map_mul, mul_smul, smul_sub]
        abel
      rw [h3]
      exact add_mem (h2 (hy μ v hv)) (hx μ _ (W.algebraMap_smul_mem_eigenspace hv _))
  obtain ⟨g, hg, hfg⟩ := W.exists_sub_mem f
  have h2 : U μ ≤ (W.weightsAbove hM μ).comap (W.relationSpace hM).mkQ :=
    iSup₂_le fun κ hκ v hv => W.mkQ_mem_weightsAbove hM hκ hv
  have h3 : Φ.coeff f • v - algebraMap k D (ε f) • v = Φ.coeff (f - g) • v +
      (Φ.coeff g • v - algebraMap k D (ε g) • v) := by
    rw [← sub_add_cancel f g, map_add ε, (h0 _ hfg).2, zero_add, sub_add_cancel, map_sub, sub_smul]
    abel
  rw [h3, map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 ((h0 _ hfg).1 v),
    zero_add]
  exact h2 (h1 g hg μ v hv)

include hε in
/-- Modulo the relations an operator lowers the weights by its order at most, and its symbol gives
the part of lowest weight. -/
theorem monomial_smul_sub_mem (α : Fin n →₀ ℕ) (f : R) {μ : ℚ} {v : M}
    (hv : v ∈ (W.eulerEnd M).eigenspace μ) : (W.relationSpace hM).mkQ
      (Φ.nf (monomial α f) • v - W.symbolAtPoint ε (monomial α f) • v) ∈
        W.weightsAbove hM (μ - α.degree) := by
  induction α using induction_single generalizing f μ v with
  | zero =>
    rw [monomial_zero', nf_C, symbolAtPoint_C, hM, ← algebraMap_eq, AlgHom.commutes, map_zero,
      Nat.cast_zero, sub_zero]
    exact W.coeff_smul_sub_mem hM ε hε f hv
  | add β i ih =>
    have h1 : μ - (β + Finsupp.single i 1).degree < μ - β.degree := by
      rw [map_add, Finsupp.degree_single]
      push_cast
      linarith
    have h2 (f : R) {κ : ℚ} {u : M} (hu : u ∈ (W.eulerEnd M).eigenspace κ) (hκ : μ ≤ κ) :
        (W.relationSpace hM).mkQ (Φ.nf (monomial β f) • u) ∈
          W.weightsAbove hM (μ - (β + Finsupp.single i 1).degree) := by
      have h3 := h1.trans_le (sub_le_sub_right hκ _)
      have h4 := add_mem (W.weightsAbove_anti hM h3.le (ih f hu))
        (W.mkQ_mem_weightsAbove hM h3 (W.symbolAtPoint_monomial_smul_mem hM ε β f hu))
      rwa [← map_add, sub_add_cancel] at h4
    rw [monomial_add_single, pow_one, map_mul (W.symbolAtPoint ε), nf_mul_X]
    by_cases h : W.weight i = 1
    · have h3 := ih f (W.op_smul_mem_eigenspace hv i)
      rw [symbolAtPoint_X_of_eq _ _ h, mul_smul, mul_smul, hM (X _), characterHom_X]
      convert h3 using 2
      rw [map_add, Finsupp.degree_single, h]
      push_cast
      ring
    rw [symbolAtPoint_X_of_ne _ _ h, mul_zero, zero_smul, sub_zero]
    by_cases hi : 0 < W.weight i
    · have h3 : Φ.nf (monomial β f) * Φ.op i = W.operator i * Φ.nf (monomial β f) -
          Φ.nf (monomial β (Φ.der i f)) := by
        rw [W.operator_of_pos hi, W.value_eq_zero i h, map_zero, sub_zero, nf_monomial,
          nf_monomial, ← mul_assoc, Φ.op_coeff, add_mul, add_sub_cancel_right, mul_assoc,
          mul_assoc, ← opMonomial_single, ← opMonomial_add, ← opMonomial_add, add_comm]
      have h4 : W.operator i • Φ.nf (monomial β f) • v ∈ W.relationSpace hM :=
        W.operator_smul_mem_relations hM (s := {i | W.weight i ≠ 1})
          (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩) _
      rw [h3, sub_smul, map_sub, mul_smul, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).2 h4, zero_sub]
      exact neg_mem (h2 _ hv le_rfl)
    · rw [mul_smul]
      exact h2 f (W.op_smul_mem_eigenspace hv i) (by
        have : (W.weight i : ℚ) ≤ 0 := Int.cast_nonpos.2 (not_lt.1 hi)
        linarith)

include hε in
/-- The same for operators that are no monomials. -/
theorem smul_sub_mem {r : ℕ} {P : D} (hP : P ∈ Φ.orderLT (r + 1)) {μ : ℚ} {v : M}
    (hv : v ∈ (W.eulerEnd M).eigenspace μ) :
    W.symbolAtPoint ε (Φ.symbol r P) • v ∈ (W.eulerEnd M).eigenspace (μ - r) ∧
      (W.relationSpace hM).mkQ (P • v - W.symbolAtPoint ε (Φ.symbol r P) • v) ∈
        W.weightsAbove hM (μ - r) := by
  obtain ⟨s, rfl⟩ := Φ.nf.surjective P
  rw [symbol_apply, AddEquiv.symm_apply_apply]
  rw [mem_orderLT, AddEquiv.symm_apply_apply] at hP
  refine polyLT_induction (P := fun s =>
    W.symbolAtPoint ε (homogeneousComponent r s) • v ∈ (W.eulerEnd M).eigenspace (μ - r) ∧
      (W.relationSpace hM).mkQ (Φ.nf s • v -
        W.symbolAtPoint ε (homogeneousComponent r s) • v) ∈ W.weightsAbove hM (μ - r))
    ?_ (fun p q hp hq => ?_) (fun α f hα => ?_) hP
  · simp
  · simp only [map_add, add_smul, add_sub_add_comm]
    exact ⟨add_mem hp.1 hq.1, add_mem hp.2 hq.2⟩
  · have h1 := W.symbolAtPoint_monomial_smul_mem hM ε α f hv
    have h2 := W.monomial_smul_sub_mem hM ε hε α f hv
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial f rfl)]
    split_ifs with h
    · rw [h]
      exact ⟨h1, h2⟩
    · have h3 : μ - r < μ - α.degree := sub_lt_sub_left (Nat.cast_lt.2 (by omega)) μ
      rw [map_zero, zero_smul, sub_zero]
      have h4 := add_mem (W.weightsAbove_anti hM h3.le h2) (W.mkQ_mem_weightsAbove hM h3 h1)
      rw [← map_add, sub_add_cancel] at h4
      exact ⟨zero_mem _, h4⟩

include hε in
/-- If an operator kills an eigenvector, its symbol does so modulo the relations. -/
theorem symbolAtPoint_smul_mem_relations {r : ℕ} {P : D} (hP : P ∈ Φ.orderLT (r + 1)) {μ : ℚ}
    {v : M} (hv : v ∈ (W.eulerEnd M).eigenspace μ) (hPv : P • v = 0) :
    W.symbolAtPoint ε (Φ.symbol r P) • v ∈ W.relations hM {i | W.weight i ≠ 1} := by
  obtain ⟨h1, h2⟩ := W.smul_sub_mem hM ε hε hP hv
  rw [hPv, zero_sub, map_neg, neg_mem_iff] at h2
  have h3 := (End.eigenspaces_iSupIndep ((W.relationSpace hM).mapQ (W.relationSpace hM)
    (W.eulerEnd M) fun _ hx => W.euler_smul_mem_relationSpace hM hx) (μ - r)).le_bot
      ⟨End.mem_eigenspace_iff.2 (congrArg (W.relationSpace hM).mkQ (End.mem_eigenspace_iff.1 h1)),
        (iSup_mono fun κ => iSup_mono' fun h => ⟨h.ne', le_rfl⟩ :
          W.weightsAbove hM (μ - r) ≤ _) h2⟩
  exact (Submodule.Quotient.mk_eq_zero _).1 h3

end Weights

omit [Module (MvPolynomial {i // W.weight i = 1} k) M] in
/-- **A coefficient other than zero**: if the operators of one character do not generate `M`, then
every character is a covector of `M` at the point where all coordinates vanish. -/
theorem isCharacteristic_of_forall_ne [Module ℚ M]
    (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤) {v : M}
    (hv : ∀ c : Fin n → M, ∑ i, W.operator i • c i ≠ v) (ε : R →ₐ[k] k)
    (hε : ∀ i, ε (W.coord i) = 0) {c : Fin n → k} (hc : ∀ i, W.weight i ≠ 1 → c i = 0) :
    Φ.IsCharacteristic M ε.toRingHom c := by
  let _ : Module (MvPolynomial {i // W.weight i = 1} k) M :=
    Module.compHom M W.characterHom.toRingHom
  have hM (a : MvPolynomial {i // W.weight i = 1} k) (x : M) : a • x = W.characterHom a • x := rfl
  by_contra hθ
  rw [IsCharacteristic, notMem_characteristicPrimes_iff] at hθ
  have h1 : ∀ μ, ∀ x ∈ (W.eulerEnd M).eigenspace μ, x ∈ W.relations hM Finset.univ := by
    intro μ x hx
    obtain ⟨r, P, hP, hPθ, hPx⟩ := hθ x
    refine W.mem_relations_univ hM (fun h0 => hPθ ?_)
      (W.symbolAtPoint_smul_mem_relations hM ε hε hP hx hPx)
    have h2 : eval₂Hom ε.toRingHom c =
        (eval fun i : {i // W.weight i = 1} => c i).comp (W.symbolAtPoint ε) := by
      refine ringHom_ext (fun f => ?_) fun i => ?_
      · rw [eval₂Hom_C, RingHom.comp_apply, symbolAtPoint_C, eval_C]
        rfl
      · rw [eval₂Hom_X', RingHom.comp_apply]
        by_cases h : W.weight i = 1
        · rw [symbolAtPoint_X_of_eq _ _ h, eval_X]
        · rw [symbolAtPoint_X_of_ne _ _ h, map_zero, hc i h]
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, h2, RingHom.comp_apply, h0, map_zero]
    exact Ideal.zero_mem _
  obtain ⟨c, hc⟩ := Submodule.iSup_induction _
    (motive := fun x => x ∈ W.relations hM Finset.univ)
    (hE ▸ Submodule.mem_top : v ∈ ⨆ μ, (W.eulerEnd M).eigenspace μ) h1 (zero_mem _)
    fun _ _ => add_mem
  exact hv c hc

end DifferentialFrame.WeightedCoordinates

end
