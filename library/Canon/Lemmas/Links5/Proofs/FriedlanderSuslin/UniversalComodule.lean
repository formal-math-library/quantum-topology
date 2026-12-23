import Canon.Lemmas.Comodule.Grothendieck
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.Universal
import Canon.Lemmas.Links5.Proofs.FriedlanderSuslin.ComoduleModule
import Canon.Lemmas.Links5.Proofs.FriedlanderSuslin.ExtLift
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.Data.Fin.Tuple.NatAntidiagonal

/-!
# The complex of the universal class as a complex of comodules

Over the dual algebra of a commutative bialgebra `O` with a matrix that multiplies like a generic
invertible matrix the modules of the complex that gives the universal classes are rational, so the
classes come from a class of comodules over `O`.

## Main statement

* `Published5.FriedlanderSuslin.exists_universalClass`: the class of comodules.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits TensorProduct GarsideBaxter.FiniteGeneration
open scoped ModuleCat

namespace Published5.FriedlanderSuslin

variable {k O : Type u} [Field k] [CommRing O] [Bialgebra k O] {ι : Type} [Fintype ι]
  [DecidableEq ι]

/-- All functionals on a bialgebra with a matrix that multiplies like a generic invertible
matrix. -/
def dualCoaction (g : Matrix ι ι O)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (g i j) = ∑ l, g i l ⊗ₜ[k] g l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (g i j) = (1 : Matrix ι ι k) i j) :
    MatrixCoaction k (Hopf.Dual k O) O ι where
  functional := AlgHom.id k _
  matrix := g
  comul_matrix := hΔ
  counit_matrix := hε

/-- The coefficients of a polynomial over `O` at functionals are the values of a tensor. -/
theorem exists_coeffMap_eq_contract {σ : Type*} (F : MvPolynomial σ O) :
    ∃ t : MvPolynomial σ k ⊗[k] O, ∀ φ : Hopf.Dual k O,
      Substitution.coeffMap (Hopf.Dual.linearEquiv k O φ) F = contract φ _ t := by
  refine ⟨∑ d ∈ F.support, MvPolynomial.monomial d 1 ⊗ₜ F.coeff d, fun φ => ?_⟩
  nth_rw 1 [F.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [contract_tmul, Substitution.coeffMap_monomial, MvPolynomial.smul_monomial, smul_eq_mul,
    mul_one]
  rfl

variable (g : Matrix ι ι O)
  (hΔ : ∀ i j, Coalgebra.comul (R := k) (g i j) = ∑ l, g i l ⊗ₜ[k] g l j)
  (hε : ∀ i j, Coalgebra.counit (R := k) (g i j) = (1 : Matrix ι ι k) i j)
  (p r : ℕ) [Fact p.Prime] [CharP k p] (m : ℕ)

/-- A polynomial at a place. -/
def placed (a : Fin r → ℕ) : MvPolynomial (ι × (Fin r → Fin p)) k →ₗ[k]
    Universal.FormsModule (dualCoaction g hΔ hε) p r where
  toFun q := (Pi.single a q : Forms k p ι r)
  map_add' q q' := (LinearMap.single k (fun _ : Fin r → ℕ => MvPolynomial (ι × (Fin r → Fin p)) k)
    a).map_add q q'
  map_smul' c q := (LinearMap.single k (fun _ : Fin r → ℕ => MvPolynomial (ι × (Fin r → Fin p)) k)
    a).map_smul c q

omit [Fact p.Prime] [CharP k p] in
/-- The values of a polynomial at a place. -/
theorem value_placed (a b : Fin r → ℕ) (q : MvPolynomial (ι × (Fin r → Fin p)) k) :
    Universal.value (dualCoaction g hΔ hε) p r b (placed g hΔ hε p r a q) =
      if b = a then q else 0 :=
  Pi.single_apply a q b

omit [Fact p.Prime] [CharP k p] in
/-- The terms of the complex are rational. -/
theorem isRational_T (N : ℕ) : IsRational (Universal.T (dualCoaction g hΔ hε) p r m N) := by
  refine isRational_of_injective (Universal.form (dualCoaction g hΔ hε) p r m N)
    Subtype.val_injective fun f => ?_
  choose t ht using fun a => exists_coeffMap_eq_contract (k := k)
    (Substitution.subst (k := k) ((dualCoaction g hΔ hε).variableMatrix (Fin r → Fin p)) (f.1 a))
  refine ⟨∑ a ∈ Finset.Nat.antidiagonalTuple r N, (placed g hΔ hε p r a).rTensor O (t a),
    fun φ => ?_⟩
  rw [map_sum]
  simp only [contract_rTensor, ← ht]
  refine funext fun b => ?_
  have hv := map_sum (Universal.value (dualCoaction g hΔ hε) p r b) (fun a =>
    placed g hΔ hε p r a ((dualCoaction g hΔ hε).act (Fin r → Fin p) φ (f.1 a)))
    (Finset.Nat.antidiagonalTuple r N)
  refine Eq.trans ?_ hv.symm
  simp only [value_placed]
  rw [Finset.sum_ite_eq]
  split_ifs with hb
  · rfl
  · rw [Finset.Nat.mem_antidiagonalTuple] at hb
    exact (congrArg ((dualCoaction g hΔ hε).act (Fin r → Fin p) φ) ((f.2 b).2 hb)).trans
      (map_zero _)

omit [Fact p.Prime] [CharP k p] in
/-- The cycles of the complex are rational. -/
theorem isRational_Z (N : ℕ) : IsRational (Universal.Z (dualCoaction g hΔ hε) p r m N) :=
  isRational_of_injective (Universal.i (dualCoaction g hΔ hε) p r m N).hom
    (Submodule.inclusion_injective inf_le_left) fun _ => isRational_T g hΔ hε p r m N _

section Twist

/-- **The twisted action**: the powers of the variables are moved by the powers of the matrix. -/
theorem act_X_pow {k H O ι : Type*} [Field k] [Ring H] [Algebra k H] [CommRing O] [Bialgebra k O]
    [Fintype ι] [DecidableEq ι] (c : MatrixCoaction k H O ι) (U : Type*) [Fintype U] [DecidableEq U]
    (p r : ℕ) [Fact p.Prime] [CharP k p] (h : H) (i : ι) (u : U) :
    c.act U h (MvPolynomial.X (i, u) ^ p ^ r) =
      ∑ j, c.functional h (c.matrix j i ^ p ^ r) • MvPolynomial.X (j, u) ^ p ^ r := by
  have hsub : Substitution.subst (k := k) (c.variableMatrix U) (MvPolynomial.X (i, u) ^ p ^ r) =
      ∑ j, MvPolynomial.monomial (Finsupp.single (j, u) (p ^ r)) (c.matrix j i ^ p ^ r) := by
    rcases subsingleton_or_nontrivial O with hO | hO
    · exact Subsingleton.elim _ _
    have : CharP (MvPolynomial (ι × U) O) p :=
      charP_of_injective_algebraMap (algebraMap k (MvPolynomial (ι × U) O)).injective p
    rw [map_pow, Substitution.subst_X, ← iterateFrobenius_def, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single u]
    · rw [iterateFrobenius_def, mul_pow, MatrixCoaction.variableMatrix_apply, if_pos rfl,
        ← MvPolynomial.C_pow, MvPolynomial.C_mul_X_pow_eq_monomial]
    · intro v _ hv
      rw [iterateFrobenius_def, mul_pow, MatrixCoaction.variableMatrix_apply, if_neg hv, map_zero,
        zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), zero_mul]
    · simp
  rw [MatrixCoaction.act_apply, Substitution.op_apply, hsub, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Substitution.coeffMap_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.smul_monomial,
    smul_eq_mul, mul_one]

end Twist

section Coefficients

variable {H : Type u} [Ring H] [Algebra k H] (c : MatrixCoaction k H O ι) (hr : 0 < r)

/-- The polynomial of a cycle at a place. -/
def cycleValue (N : ℕ) (a : Fin r → ℕ) :
    Universal.Z c p r m N →ₗ[k] MvPolynomial (ι × (Fin r → Fin p)) k :=
  Universal.value c p r a ∘ₗ (Universal.cycleForm c p r m N).restrictScalars k

omit [Fact p.Prime] [CharP k p] in
/-- A cycle is determined by its polynomials. -/
theorem cycle_ext {N : ℕ} {z z' : Universal.Z c p r m N}
    (h : ∀ a, cycleValue p r m c N a z = cycleValue p r m c N a z') : z = z' :=
  Subtype.ext (funext h)

omit [Fact p.Prime] [CharP k p] in
/-- The action on the polynomials of a cycle. -/
theorem cycleValue_smul (N : ℕ) (a : Fin r → ℕ) (h : H) (z : Universal.Z c p r m N) :
    cycleValue p r m c N a (h • z) = c.act (Fin r → Fin p) h (cycleValue p r m c N a z) :=
  rfl

/-- The cocycle `x(v, (1, 0, …, 0)) ^ (p ^ r)`. -/
def twistCocycle (v : ι) : Universal.Z c p r 1 (2 * (p ^ (r - 1) * 1)) :=
  ⟨cocycleForm p r 1 hr v, cocycleForm_mem_term p r 1 hr v, differential_cocycleForm p r 1 hr v⟩

/-- The polynomials of the cocycle. -/
theorem cycleValue_twistCocycle (v : ι) (a : Fin r → ℕ) :
    cycleValue p r 1 c _ a (twistCocycle p r c hr v) = if a = cocyclePlace p r 1 hr then
      MvPolynomial.X (cocycleVariable p r hr v) ^ p ^ r else 0 := by
  refine (Pi.single_apply (cocyclePlace p r 1 hr)
    (MvPolynomial.expand (p ^ r) (MvPolynomial.X (cocycleVariable p r hr v) ^ 1)) a).trans ?_
  rw [pow_one, MvPolynomial.expand_X]

/-- The twisted action on the cocycles. -/
theorem smul_twistCocycle (v : ι) (h : H) : h • twistCocycle p r c hr v =
      ∑ j, (c.functional h (c.matrix j v ^ p ^ r) : k) • twistCocycle p r c hr j := by
  refine cycle_ext p r 1 c fun a => ?_
  rw [cycleValue_smul, map_sum]
  simp only [map_smul, cycleValue_twistCocycle]
  split_ifs with ha
  · exact act_X_pow c (Fin r → Fin p) p r h v _
  · simp

/-- The variable whose power is read. -/
def zeroVariable (l : ι) : ι × (Fin r → Fin p) :=
  (l, fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)

/-- The cycles of degree zero are the combinations of the powers `x(l, 0) ^ (p ^ r)`. -/
theorem exists_cycleValue_eq (z : Universal.Z c p r 1 0) :
    ∃ a : ι → k, ∀ b, cycleValue p r 1 c 0 b z =
      if ∑ i, b i = 0 then ∑ l, a l • MvPolynomial.X (zeroVariable p r l) ^ p ^ r else 0 := by
  obtain ⟨q, hq, e⟩ := exists_eq_frobeniusPower z.2.1 z.2.2
  have hq' : q ∈ MvPolynomial.homogeneousSubmodule ι k 1 := hq
  rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.mem_span_range_iff_exists_fun]
    at hq'
  obtain ⟨a, rfl⟩ := hq'
  refine ⟨a, fun b => (congrFun e b).trans ?_⟩
  simp only [map_sum, map_smul, frobeniusPower_X]
  rfl

/-- The coefficient of `x(l, 0) ^ (p ^ r)`. -/
def zeroCoefficient (l : ι) : Universal.Z c p r 1 0 →ₗ[k] k :=
  MvPolynomial.lcoeff k (Finsupp.single (zeroVariable p r l) (p ^ r)) ∘ₗ cycleValue p r 1 c 0 0

omit [CharP k p] in
/-- The coefficients of a combination of powers. -/
theorem coeff_sum_pow (a : ι → k) (l : ι) :
    MvPolynomial.coeff (Finsupp.single (zeroVariable p r l) (p ^ r))
      (∑ j, a j • (MvPolynomial.X (zeroVariable p r j) : MvPolynomial (ι × (Fin r → Fin p)) k)
        ^ p ^ r) = a l := by
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single l]
  · rw [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
      if_pos rfl, smul_eq_mul, mul_one]
  · intro j _ hj
    rw [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
      if_neg, smul_zero]
    intro h
    have h' := (Finsupp.single_left_inj (pow_ne_zero r (Fact.out : p.Prime).ne_zero)).1 h
    exact hj (congrArg Prod.fst h')
  · simp

/-- A cycle of degree zero and its coefficients. -/
theorem cycleValue_zero_eq (z : Universal.Z c p r 1 0) (b : Fin r → ℕ) :
    cycleValue p r 1 c 0 b z = if ∑ i, b i = 0 then
      ∑ l, zeroCoefficient p r c l z • MvPolynomial.X (zeroVariable p r l) ^ p ^ r else 0 := by
  obtain ⟨a, ha⟩ := exists_cycleValue_eq p r c z
  have h : ∀ l, zeroCoefficient p r c l z = a l := fun l => by
    show MvPolynomial.coeff _ (cycleValue p r 1 c 0 0 z) = a l
    rw [ha, if_pos (by simp), coeff_sum_pow]
  simp only [h, ha]

/-- The twisted action on the coefficients of a cycle of degree zero. -/
theorem zeroCoefficient_smul (h : H) (z : Universal.Z c p r 1 0) (j : ι) :
    zeroCoefficient p r c j (h • z) =
      ∑ l, c.functional h (c.matrix j l ^ p ^ r) * zeroCoefficient p r c l z := by
  show MvPolynomial.coeff _ (cycleValue p r 1 c 0 0 (h • z)) = _
  have e : c.act (Fin r → Fin p) h (cycleValue p r 1 c 0 0 z) =
      ∑ j, (∑ l, c.functional h (c.matrix j l ^ p ^ r) * zeroCoefficient p r c l z) •
        MvPolynomial.X (zeroVariable p r j) ^ p ^ r := by
    rw [cycleValue_zero_eq, if_pos (by simp), map_sum]
    simp only [map_smul, zeroVariable, act_X_pow, Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  rw [cycleValue_smul, e, coeff_sum_pow]

end Coefficients

section Representation

variable {V : Comod.{u, u, u} k O} (b : Module.Basis ι k V.carrier)
  (hV : ∀ j, V.coact (b j) = ∑ i, b i ⊗ₜ[k] (g i j ^ p ^ r)) (hr : 0 < r)

include hV in
omit [DecidableEq ι] [Fact p.Prime] [CharP k p] in
/-- The action of the functionals on the twisted representation. -/
theorem contract_coact_basis (φ : Hopf.Dual k O) (j : ι) :
    contract φ V.carrier (V.coact (b j)) = ∑ i, φ (g i j ^ p ^ r) • b i := by
  rw [hV, map_sum]
  exact Finset.sum_congr rfl fun i _ => contract_tmul φ _ _

/-- The map of the twisted representation onto the cocycles. -/
def cocycleMap : (toModule k O).obj V ⟶
    Universal.Z (dualCoaction g hΔ hε) p r 1 (2 * (p ^ (r - 1) * 1)) :=
  let L := b.constr k fun v => twistCocycle p r (dualCoaction g hΔ hε) hr v
  ModuleCat.ofHom (X := (toModule k O).obj V)
    (Y := Universal.Z (dualCoaction g hΔ hε) p r 1 (2 * (p ^ (r - 1) * 1)))
    { toFun := L
      map_add' := map_add L
      map_smul' := fun φ x => by
        have h : L ∘ₗ contract φ V.carrier ∘ₗ V.coact = Algebra.lsmul k k _ φ ∘ₗ L :=
          b.ext fun v => by
            rw [LinearMap.comp_apply, LinearMap.comp_apply, contract_coact_basis g p r b hV,
              map_sum, LinearMap.comp_apply, Module.Basis.constr_basis]
            simp only [map_smul, L, Module.Basis.constr_basis]
            exact (smul_twistCocycle p r (dualCoaction g hΔ hε) hr v φ).symm
        exact LinearMap.congr_fun h x }

/-- The map of the cycles of degree zero onto the twisted representation. -/
def coefficientMap : Universal.Z (dualCoaction g hΔ hε) p r 1 0 ⟶ (toModule k O).obj V :=
  let L : Universal.Z (dualCoaction g hΔ hε) p r 1 0 →ₗ[k] V.carrier :=
    ∑ l, (zeroCoefficient p r (dualCoaction g hΔ hε) l).smulRight (b l)
  ModuleCat.ofHom (X := Universal.Z (dualCoaction g hΔ hε) p r 1 0) (Y := (toModule k O).obj V)
    { toFun := L
      map_add' := map_add L
      map_smul' := fun φ z => by
        have h : L (φ • z) = contract φ V.carrier (V.coact (L z)) := by
          simp only [L, LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum, map_smul,
            contract_coact_basis g p r b hV, zeroCoefficient_smul, Finset.sum_smul,
            Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            rw [mul_comm]
            rfl
        exact h }

omit hr in
/-- The composed classes of the complex come from comodules. -/
theorem isLifted_iterated (N : ℕ) :
    IsLifted (toModule k O) (Universal.iterated (dualCoaction g hΔ hε) p r m N) := by
  induction N with
  | zero => exact isLifted_mk₀ _
  | succ N ih =>
    obtain ⟨_, ⟨eT⟩⟩ := (isRational_T g hΔ hε p r m N).exists_comod
    obtain ⟨_, ⟨eZ⟩⟩ := (isRational_Z g hΔ hε p r m N).exists_comod
    exact (isLifted_extClass (Universal.shortExact (dualCoaction g hΔ hε) p r m N) eT).comp ih
      (add_comm 1 N) eZ

/-- **The universal class of the twisted representation.** -/
theorem exists_universalClass : ∃ e : Ext.{u} V V (2 * (p ^ (r - 1) * 1)),
    e.mapExactFunctor (toModule k O) =
      ((Ext.mk₀ (cocycleMap g hΔ hε p r b hV hr)).comp
        (Universal.iterated (dualCoaction g hΔ hε) p r 1 (2 * (p ^ (r - 1) * 1)))
          (zero_add _)).comp (Ext.mk₀ (coefficientMap g hΔ hε p r b hV)) (add_zero _) := by
  obtain ⟨_, ⟨eZ⟩⟩ := (isRational_Z g hΔ hε p r 1 (2 * (p ^ (r - 1) * 1))).exists_comod
  obtain ⟨_, ⟨eZ₀⟩⟩ := (isRational_Z g hΔ hε p r 1 0).exists_comod
  obtain ⟨e, he⟩ := (((isLifted_mk₀ (cocycleMap g hΔ hε p r b hV hr)).comp
    (isLifted_iterated g hΔ hε p r 1 _) (zero_add _) eZ).comp
      (isLifted_mk₀ (coefficientMap g hΔ hε p r b hV)) (add_zero _) eZ₀) V V (Iso.refl _)
        (Iso.refl _)
  refine ⟨e, ?_⟩
  simpa using he

end Representation

end Published5.FriedlanderSuslin
