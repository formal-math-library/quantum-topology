import Canon.Lemmas.QuantumGroup.HalfTwist.Completion
import Canon.Lemmas.QuantumGroup.HalfTwist.ReducedWord

/-!
# The half-twist and the quantum Weyl group

The half-twist of a quantum group is `J T_(w₀)` for the operators `T_i = T''_{i,1}`. With the
operators `T_i = T''_{i,-1}` of the quantum Weyl group there is exactly one element `z` of the
completion with `z T_(w₀) = q ^ ((μ, μ) / 2)` on the vectors of weight `μ`. It is the half-twist
times a character of the weight lattice, so that both have the same formula for the coproduct.

## Main results

* `QuantumGroup.HalfTwist.apply_eq_smul_operator`: `z` is the half-twist times a character.
* `QuantumGroup.HalfTwist.exists_isCoproduct_prod_quantumWeylT`: `Δ(z) = (z ⊗ z) R`.
-/

open scoped TensorProduct

namespace QuantumGroup.Uq

open Finsupp FurtherNotions.QuantumWeylWords

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q (RootDatum.rootLattice C)) M]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M] [FiniteDimensional k M]

/-- `T''_{i,-1} T''_{i,1}` multiplies the vectors of weight `x` by `(-q_i) ^ x_i`. -/
theorem quantumWeylT_lusztigT_apply (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hM : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) (i : I) {x : I → ℤ} {v : M}
    (hv : v ∈ weightSpace q (RootDatum.rootLattice C) M (C.weight x)) :
    quantumWeylT q (RootDatum.rootLattice C) M i (lusztigT q (RootDatum.rootLattice C) M i v) =
      (((-(q ^ C.d i)) ^ x i : kˣ) : k) • v := by
  have hE := exists_E_pow_smul_eq_zero_of_finiteDimensional (C := C) (M := M) hq i
  have hF := exists_F_pow_smul_eq_zero_of_finiteDimensional (C := C) (M := M) hq i
  let ψ (n : ℤ) : M →ₗ[k] M := (((-(q ^ C.d i)) ^ n : kˣ) : k) • LinearMap.id
  have h : quantumWeylT q (RootDatum.rootLattice C) M i
      (lusztigT q (RootDatum.rootLattice C) M i v) = weightwise q (RootDatum.rootLattice C) M
        (fun wt => ψ (wt ((RootDatum.rootLattice C).root i) / (C.d i : ℤ))) v := by
    refine string_induction_of_iSup_weightSpace hq hM i hE hF
      (P := fun v => quantumWeylT q (RootDatum.rootLattice C) M i
        (lusztigT q (RootDatum.rootLattice C) M i v) = weightwise q _ M _ v) (by simp)
      (fun x y hx hy => by simp only [map_add, hx, hy]) (fun N j η hj hEη hKη => ?_) v
    rw [weightwise_apply_of_K_root_smul hq hM i ψ (K_root_smul_dividedPower_F_smul i hKη j),
      lusztigT_dividedPower_smul hq hM i hE hF hj hEη hKη, map_smul,
      FurtherTheory.QuantumWeyl.quantumWeylT_dividedPower_smul hq i hM hE hF (Nat.sub_le N j) hEη
        hKη, Nat.sub_sub_self hj, smul_smul]
    refine congrArg (· • _) ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_sub_cancel_left, neg_eq_neg_one_mul (q ^ C.d i), mul_zpow, mul_mul_mul_comm,
      ← pow_add, ← Units.val_mul, ← zpow_add, Units.val_mul, ← zpow_natCast (-1 : k)]
    congr 1
    · rw [show ((j + m + j + (j + m + m) : ℕ) : ℤ) = ((j + m : ℕ) - 2 * j) + 2 * (2 * j + m) by
        push_cast; ring, zpow_add₀ (by norm_num), zpow_mul]
      norm_num
    · push_cast
      ring_nf
  rw [h, weightwise_apply_of_K_root_smul hq hM i ψ (n := x i) ((hv _).trans ?_)]
  · rfl
  · rw [weight_rootLattice_root, zpow_mul, zpow_natCast]

end QuantumGroup.Uq

namespace QuantumGroup.HalfTwist

open Uq FurtherNotions

section Character

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

variable (C q) in
/-- The number by which `T''_{w,-1} T''_{w⁻¹,1}` multiplies the vectors of weight `x`. -/
def inverseFactor : List I → (I → ℤ) → kˣ
  | [], _ => 1
  | i :: w, x => (-(q ^ C.d i)) ^ x i * inverseFactor w (C.simpleReflection i x)

/-- `inverseFactor` is a character of the weight lattice. -/
theorem inverseFactor_add (w : List I) (x y : I → ℤ) :
    inverseFactor C q w (x + y) = inverseFactor C q w x * inverseFactor C q w y := by
  induction w generalizing x y with
  | nil => exact (one_mul 1).symm
  | cons i w ih =>
    have h := C.weightWord_add [i] x y
    simp only [CartanDatum.weightWord_cons, CartanDatum.weightWord_nil] at h
    rw [inverseFactor, inverseFactor, inverseFactor, h, ih, Pi.add_apply, zpow_add,
      mul_mul_mul_comm]

variable {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q (RootDatum.rootLattice C)) M]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M]

/-- `T''_{w,-1} T''_{w⁻¹,1}` is `inverseFactor` on the weight spaces. -/
theorem prod_quantumWeylT_prod_lusztigT_apply [Fintype I] [DecidableEq I] [FiniteDimensional k M]
    (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hM : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) (w : List I) {x : I → ℤ} {v : M}
    (hv : v ∈ weightSpace q (RootDatum.rootLattice C) M (C.weight x)) :
    (w.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod
        ((w.reverse.map (lusztigT q (RootDatum.rootLattice C) M)).prod v) =
      (inverseFactor C q w x : k) • v := by
  induction w generalizing x v with
  | nil => exact (one_smul k v).symm
  | cons i w ih =>
    have h := prod_lusztigT_mem_weightSpace hC hq hM [i] hv
    rw [CartanDatum.weightWord_cons, CartanDatum.weightWord_nil, List.map_singleton,
      List.prod_singleton] at h
    rw [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, Module.End.mul_apply, Module.End.mul_apply, ih h,
      map_smul, quantumWeylT_lusztigT_apply hq hM i hv, smul_smul, mul_comm, inverseFactor,
      Units.val_mul]

variable (C q M) in
/-- The operator of a module that multiplies the vectors of weight `x` by `h x`. -/
noncomputable def weightScalar (h : (I → ℤ) → kˣ) : Module.End k M :=
  weightwise q (RootDatum.rootLattice C) M fun μ =>
    ((h fun i => μ (Finsupp.single i 1) / C.d i : kˣ) : k) • LinearMap.id

/-- The value of `weightScalar` at the vectors of weight `x`. -/
theorem weightScalar_apply (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hM : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) (h : (I → ℤ) → kˣ) {x : I → ℤ}
    {v : M} (hv : v ∈ weightSpace q (RootDatum.rootLattice C) M (C.weight x)) :
    weightScalar C q M h v = (h x : k) • v := by
  have hx : (fun i => C.weight x (Finsupp.single i 1) / C.d i) = x := funext fun i => by
    rw [CartanDatum.weight_single, one_mul,
      Int.mul_ediv_cancel_left _ (by exact_mod_cast (C.d_pos i).ne')]
  rw [weightScalar, weightwise_apply_of_mem (iSupIndep_weightSpace hq) hM _ hv, hx]
  rfl

end Character

section Tensor

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V] [FiniteDimensional k V]
  {W : Type*} [AddCommGroup W] [Module k W] [Module (Uq k q (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) W] [FiniteDimensional k W]

/-- Let `h` be a character of the weight lattice. If `a'` is `h x` times `a` on the vectors of
weight `x`, and `b'` is `h x` times `b`, then `a' ⊗ b'` is `h z` times `a ⊗ b` on those of
weight `z`. -/
theorem map_apply_eq_smul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hV : IsTypeOne q (RootDatum.rootLattice C) V) (hW : IsTypeOne q (RootDatum.rootLattice C) W)
    {h : (I → ℤ) → kˣ} (hadd : ∀ x y, h (x + y) = h x * h y) {a a' : Module.End k V}
    {b b' : Module.End k W}
    (ha : ∀ x, ∀ v ∈ weightSpace q (RootDatum.rootLattice C) V (C.weight x), a' v = (h x : k) • a v)
    (hb : ∀ x, ∀ v ∈ weightSpace q (RootDatum.rootLattice C) W (C.weight x), b' v = (h x : k) • b v)
    {z : I → ℤ} {t : V ⊗[k] W}
    (ht : RepModule.of (Hopf.tensorRep (A := Uq k q (RootDatum.rootLattice C))
      (Algebra.lsmul k k V) (Algebra.lsmul k k W)) t ∈
        weightSpace q (RootDatum.rootLattice C) _ (C.weight z)) :
    TensorProduct.map a' b' t = (h z : k) • TensorProduct.map a b t := by
  obtain ⟨n, B, wt, hB⟩ := exists_basis_mem_weightSpace hq (S := Set.range C.weight) (by
    rw [iSup_range]
    exact iSup_weightSpace_weight_eq_top hq (iSup_weightSpace_eq_top_of_isTypeOne hV))
  obtain ⟨m, B', wt', hB'⟩ := exists_basis_mem_weightSpace hq (S := Set.range C.weight) (by
    rw [iSup_range]
    exact iSup_weightSpace_weight_eq_top hq (iSup_weightSpace_eq_top_of_isTypeOne hW))
  let e := RepModule.of (Hopf.tensorRep (A := Uq k q (RootDatum.rootLattice C))
    (Algebra.lsmul k k V) (Algebra.lsmul k k W))
  have h1 {x u} := weightScalar_apply (x := x) (v := u) hq (iSup_weightSpace_eq_top_of_isTypeOne
    (isTypeOne_tensorRep hq hV hW)) h
  have key : TensorProduct.map a' b' =
      TensorProduct.map a b ∘ₗ e.symm.toLinearMap ∘ₗ weightScalar C q _ h ∘ₗ e.toLinearMap := by
    refine (B.tensorProduct B').ext fun ⟨i, j⟩ => ?_
    obtain ⟨⟨x, hx⟩, hi⟩ := hB i
    obtain ⟨⟨y, hy⟩, hj⟩ := hB' j
    rw [← hx] at hi
    rw [← hy] at hj
    have h2 := tmul_mem_weightSpace_tensorRep hi hj
    rw [← CartanDatum.weight_add] at h2
    rw [Module.Basis.tensorProduct_apply]
    refine Eq.trans ?_ (congrArg (TensorProduct.map a b ∘ₗ e.symm.toLinearMap) (h1 h2)).symm
    rw [map_smul, TensorProduct.map_tmul, ha x _ hi, hb y _ hj, TensorProduct.smul_tmul_smul, hadd,
      Units.val_mul]
    rfl
  rw [key]
  exact (congrArg (TensorProduct.map a b ∘ₗ e.symm.toLinearMap) (h1 ht)).trans (map_smul _ _ _)

end Tensor

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]

section Coproduct

variable {s : kˣ} {V : Type*} [AddCommGroup V] [Module k V]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V] [FiniteDimensional k V]
  {W : Type*} [AddCommGroup W] [Module k W]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W] [FiniteDimensional k W]

/-- The universal R-matrix respects the weights of the tensor product. -/
theorem universalRMatrix_mem_weightSpace (h2 : (2 : k) ≠ 0) (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1)
    (w : {w : List I // C.IsLongestWord w})
    (hV : IsTypeOne (s ^ C.index) (RootDatum.rootLattice C) V)
    (hW : IsTypeOne (s ^ C.index) (RootDatum.rootLattice C) W) {μ : (I →₀ ℤ) →+ ℤ} {t : V ⊗[k] W}
    (ht : RepModule.of (Hopf.tensorRep (A := Uq k (s ^ C.index) (RootDatum.rootLattice C))
      (Algebra.lsmul k k V) (Algebra.lsmul k k W)) t ∈
        weightSpace (s ^ C.index) (RootDatum.rootLattice C) _ μ) :
    RepModule.of (Hopf.tensorRep (A := Uq k (s ^ C.index) (RootDatum.rootLattice C))
      (Algebra.lsmul k k V) (Algebra.lsmul k k W)) (universalRMatrix C s V W w t) ∈
        weightSpace (s ^ C.index) (RootDatum.rootLattice C) _ μ := by
  have hR : IsRMatrixBraiding C s (rMatrixBraiding C s V W w) :=
    (isRMatrixBraiding_iff_eq_rMatrixBraiding w hs h2 hV hW).2 rfl
  intro ν
  have hK := ((isRepHom_tensorRep_iff C s _).1 hR.2.2.2.2.1).2.2 ν
  have h : universalRMatrix C s V W w (tensorActK C s V W ν t) =
      tensorActK C s V W ν (universalRMatrix C s V W w t) :=
    (TensorProduct.comm k V W).injective
      ((LinearMap.congr_fun hK t).trans (TensorProduct.map_comm _ _ _))
  have ht' := ht ν
  rw [RepModule.smul_of, QuantumGroup.tensorRep_K] at ht' ⊢
  rw [← h]
  exact (congrArg (universalRMatrix C s V W w) ht').trans (map_smul _ _ _)

/-- Let `h` be a character of the weight lattice. If `Δ(X) = (X ⊗ X) R` and `Z` is `h μ` times `X`
on the vectors of weight `μ`, then `Δ(Z) = (Z ⊗ Z) R`. -/
theorem isCoproduct_of_apply_eq_smul (h2 : (2 : k) ≠ 0) (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1)
    (w : {w : List I // C.IsLongestWord w}) {h : (I → ℤ) → kˣ}
    (hadd : ∀ x y, h (x + y) = h x * h y) {X Z : Completion k (s ^ C.index) C}
    (hZ : ∀ (x : {x : I → ℤ // C.IsDominant x}) (μ : I → ℤ),
      ∀ v ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C)
        (SimpleModule (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) (C.weight μ),
          Z x v = (h μ : k) • X x v)
    (hX : IsCoproduct X fun x y => TensorProduct.map (X x) (X y) ∘ₗ universalRMatrix C s _ _ w) :
    IsCoproduct Z fun x y => TensorProduct.map (Z x) (Z y) ∘ₗ universalRMatrix C s _ _ w := by
  have hC := w.2.isFiniteType
  have hq := RMatrixBraiding.index_pow_ne_one (C.index_ne_zero hC) hs
  have hfin (x : {x : I → ℤ // C.IsDominant x}) :=
    finiteDimensional_simpleModule (k := k) (q := s ^ C.index) hC hq x.2
  have h1 (x : {x : I → ℤ // C.IsDominant x}) :=
    isTypeOne_simpleModule (k := k) (q := s ^ C.index) (C := C) x
  intro x y
  refine ⟨fun z φ hφ => LinearMap.ext fun v => ?_, (hX x y).2⟩
  refine Submodule.iSup_induction _ (motive := fun v => (TensorProduct.map (Z x) (Z y) ∘ₗ
      universalRMatrix C s _ _ w) (φ v) = φ (Z z v)) (iSup_weightSpace_weight_eq_top hq
        (iSup_weightSpace_eq_top_of_isTypeOne (h1 z)) ▸ Submodule.mem_top : v ∈ _)
    (fun μ v hv => ?_) (by simp only [map_zero]) fun v v' hv hv' => by simp only [map_add, hv, hv']
  have hφv : RepModule.of (Hopf.tensorRep (A := Uq k (s ^ C.index) (RootDatum.rootLattice C))
      (Algebra.lsmul k k _) (Algebra.lsmul k k _)) (φ v) ∈
        weightSpace (s ^ C.index) (RootDatum.rootLattice C) _ (C.weight μ) := fun ν =>
    (LinearMap.congr_fun (hφ (K k _ _ ν)) v).symm.trans
      ((congrArg φ (hv ν)).trans (map_smul φ _ _))
  rw [LinearMap.comp_apply, map_apply_eq_smul hq (h1 x) (h1 y) hadd (hZ x) (hZ y)
    (universalRMatrix_mem_weightSpace h2 hs w (h1 x) (h1 y) hφv), hZ z μ v hv, map_smul]
  exact congrArg _ (LinearMap.congr_fun ((hX x y).1 z φ hφ) v)

end Coproduct

section Longest

variable {t : kˣ} {M : Type*} [AddCommGroup M] [Module k M]
  [Module (Uq k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)) M]
  [IsScalarTower k (Uq k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)) M] [FiniteDimensional k M]

/-- On a finite-dimensional module that is the sum of its weight spaces there is exactly one
operator `Z` with `Z T_w = q ^ ((x, x) / 2)` on the vectors of weight `x`, for the operators
`T''_{i,-1}`. -/
theorem existsUnique_apply_prod_quantumWeylT (hq : ∀ n : ℕ, n ≠ 0 → ((t ^ 2) ^ C.index) ^ n ≠ 1)
    (hM : ⨆ μ, weightSpace ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M μ = ⊤) (w : List I) :
    ∃! Z : Module.End k M, ∀ x,
      ∀ v ∈ weightSpace ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M (C.weight x),
        Z ((w.map (quantumWeylT ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M)).prod v) =
          ((t ^ C.scaledWeightForm x x : kˣ) : k) • v := by
  let T := LinearEquiv.ofBijective _ (QuantumWeylWords.prod_quantumWeylT_bijective hq hM w)
  let D := weightScalar C ((t ^ 2) ^ C.index) M fun x => t ^ C.scaledWeightForm x x
  have hD {x v}
      (hv : v ∈ weightSpace ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M (C.weight x)) :
      (D ∘ₗ T.symm.toLinearMap) (T v) = ((t ^ C.scaledWeightForm x x : kˣ) : k) • v :=
    (congrArg D (T.symm_apply_apply v)).trans (weightScalar_apply hq hM _ hv)
  refine ⟨D ∘ₗ T.symm.toLinearMap, fun x v hv => hD hv, fun Z hZ => LinearMap.ext fun u => ?_⟩
  obtain ⟨v, rfl⟩ := T.surjective u
  exact Submodule.iSup_induction _ (motive := fun v => Z (T v) = (D ∘ₗ T.symm.toLinearMap) (T v))
    (iSup_weightSpace_weight_eq_top hq hM ▸ Submodule.mem_top : v ∈ _)
    (fun x v hv => (hZ x v hv).trans (hD hv).symm) (by simp only [map_zero])
    fun v v' hv hv' => by simp only [map_add, hv, hv']

variable (C t) in
/-- The quotient of the operator of `existsUnique_apply_prod_quantumWeylT` by the half-twist on the
vectors of weight `x`. -/
def quotient (w : List I) (x : I → ℤ) : kˣ :=
  (inverseFactor C ((t ^ 2) ^ C.index) w x)⁻¹ *
    t ^ (-(2 * C.scaledWeightForm (C.weightWord w x) C.rho))

/-- `quotient` is a character of the weight lattice. -/
theorem quotient_add (w : List I) (x y : I → ℤ) :
    quotient C t w (x + y) = quotient C t w x * quotient C t w y := by
  rw [quotient, quotient, quotient, inverseFactor_add, C.weightWord_add,
    C.scaledWeightForm_add_left, mul_inv, mul_mul_mul_comm, ← zpow_add]
  congr 2
  ring

variable [Algebra ℚ k]

/-- The operator of `existsUnique_apply_prod_quantumWeylT` is `quotient` times the half-twist. -/
theorem apply_eq_smul_operator (hC : C.IsFiniteType)
    (ht : Transcendental ℚ (((t ^ 2) ^ C.index : kˣ) : k))
    (hM : ⨆ μ, weightSpace ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M μ = ⊤) {w : List I}
    (hw : C.IsLongestWord w) {Z : Module.End k M}
    (hZ : ∀ x, ∀ v ∈ weightSpace ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M (C.weight x),
      Z ((w.map (quantumWeylT ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M)).prod v) =
        ((t ^ C.scaledWeightForm x x : kˣ) : k) • v) {x : I → ℤ} {v : M}
    (hv : v ∈ weightSpace ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M (C.weight x)) :
    Z v = (quotient C t w x : k) • operator C t M w v := by
  obtain ⟨σ, hσ⟩ := exists_ringHom_map_X ht
  have hq := pow_ne_one_of_map_X hσ
  have h1 := prod_quantumWeylT_prod_lusztigT_apply hC hq hM w hv
  rw [prod_lusztigT_eq_of_isReducedWord hC ht hM (CartanDatum.IsLongestWord.reverse C hw).1 hw.1
    (CartanDatum.IsLongestWord.wordProd_eq C (CartanDatum.IsLongestWord.reverse C hw) hw)] at h1
  have h2 := hZ _ _ (prod_lusztigT_mem_weightSpace hC hq hM w hv)
  rw [h1, map_smul] at h2
  rw [operator_apply hq hM hC w hv, smul_smul, ← Units.val_mul, quotient, mul_assoc, ← zpow_add,
    exponent, neg_add_cancel_comm_assoc, Units.val_mul, mul_smul, ← h2, smul_smul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_smul]

/-- **The coproduct of the quantum Weyl group element of the longest element.** For the operators
`T_i = T''_{i,-1}` of the quantum Weyl group exactly one element `z` of the completion has
`z T_(w₀) = q ^ ((μ, μ) / 2)`, that is `z (T_(w₀) v) = q ^ ((μ, μ) / 2) v` for all `v` of a
weight `μ` in some `V_λ`. Its coproduct is `Δ(z) = (z ⊗ z) R` with the universal R-matrix `R`. -/
theorem exists_isCoproduct_prod_quantumWeylT (hC : C.IsFiniteType)
    (ht : Transcendental ℚ (((t ^ 2) ^ C.index : kˣ) : k)) (w : {w : List I // C.IsLongestWord w}) :
    ∃ z : Completion k ((t ^ 2) ^ C.index) C,
      (∀ Z : Completion k ((t ^ 2) ^ C.index) C, Z = z ↔
        ∀ (x : {x : I → ℤ // C.IsDominant x}) (μ : I → ℤ),
          ∀ v ∈ weightSpace ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)
            (SimpleModule ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) (C.weight x)) (C.weight μ),
          Z x (((w : List I).map (quantumWeylT ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)
              (SimpleModule ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) (C.weight x)))).prod v) =
            ((t ^ C.scaledWeightForm μ μ : kˣ) : k) • v) ∧
      IsCoproduct z fun x y =>
        TensorProduct.map (z x) (z y) ∘ₗ universalRMatrix C (t ^ 2) _ _ w := by
  obtain ⟨σ, hσ⟩ := exists_ringHom_map_X ht
  have hq := pow_ne_one_of_map_X hσ
  have hfin (x : {x : I → ℤ // C.IsDominant x}) :=
    finiteDimensional_simpleModule (k := k) (q := (t ^ 2) ^ C.index) hC hq x.2
  have hM (x : {x : I → ℤ // C.IsDominant x}) := iSup_weightSpace_eq_top_of_isTypeOne
    (isTypeOne_simpleModule (k := k) (q := (t ^ 2) ^ C.index) (C := C) x)
  choose z hz hz' using fun x => existsUnique_apply_prod_quantumWeylT hq (hM x) w
  have := algebraRat.charZero k
  refine ⟨z, fun Z => ⟨fun h x => h ▸ hz x, fun h => funext fun x => hz' x _ (h x)⟩,
    isCoproduct_of_apply_eq_smul two_ne_zero (fun n hn h => hq n hn ?_) w
      (quotient_add (w : List I))
      (fun x μ v hv => apply_eq_smul_operator hC ht (hM x) w.2 (hz x) hv)
      (isUnit_and_isCoproduct_operator hC ht w).2⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h, one_zpow]

end Longest

end QuantumGroup.HalfTwist
