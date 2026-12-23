import Canon.NumberTheory.GaloisRepresentation.WeilDeligne.Parameter
import Mathlib.RepresentationTheory.Maschke

noncomputable section

universe u

open CategoryTheory TopologicalSpace Filter

/-- The unipotent representation `x ↦ !![1, x; 0, 1]` of `ℤ₂` on `ℚ₂²`. -/
def padicUnipotentRep : Multiplicative ℤ_[2] →* GL (Fin 2) ℚ_[2] where
  toFun x := ⟨!![1, (x.toAdd : ℚ_[2]); 0, 1], !![1, -(x.toAdd : ℚ_[2]); 0, 1],
    by simp only [Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons,
        Matrix.head_cons, one_smul, Matrix.tail_cons, Matrix.smul_cons, smul_eq_mul, mul_zero,
        mul_one, Matrix.smul_empty, Matrix.empty_vecMul, add_zero, Matrix.add_cons, neg_add_cancel,
        Matrix.empty_add_empty, zero_smul, zero_add, Matrix.empty_mul, Equiv.symm_apply_apply,
        Matrix.one_fin_two], by simp only [Matrix.cons_mul, Nat.succ_eq_add_one,
        Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons, one_smul, Matrix.tail_cons, neg_smul,
        Matrix.smul_cons, smul_eq_mul, mul_zero, mul_one, Matrix.smul_empty, Matrix.neg_cons,
        neg_zero, Matrix.neg_empty, Matrix.empty_vecMul, add_zero, Matrix.add_cons, add_neg_cancel,
        Matrix.empty_add_empty, zero_smul, zero_add, Matrix.empty_mul, Equiv.symm_apply_apply,
        Matrix.one_fin_two]⟩
  map_one' := Units.ext <| by simp only [toAdd_one, PadicInt.coe_zero, Units.val_one,
      Matrix.one_fin_two]
  map_mul' x y := Units.ext <| by simp only [toAdd_mul, PadicInt.coe_add, Units.val_mul,
      Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons,
      one_smul, Matrix.tail_cons, Matrix.smul_cons, smul_eq_mul, mul_zero, mul_one,
      Matrix.smul_empty, Matrix.empty_vecMul, add_zero, add_comm, Matrix.add_cons, zero_add,
      Matrix.empty_add_empty, zero_smul, Matrix.empty_mul, Equiv.symm_apply_apply]

/-- `t ↦ !![1, t; 0, 1]`, the unipotent one-parameter subgroup `G_a(ℚ) ⊆ GL₂(ℚ)`. -/
def ratUnipotentHom : Multiplicative ℚ →* GL (Fin 2) ℚ where
  toFun x := ⟨!![1, x.toAdd; 0, 1], !![1, -x.toAdd; 0, 1],
    by simp only [Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons,
        Matrix.head_cons, one_smul, Matrix.tail_cons, Matrix.smul_cons, smul_eq_mul, mul_zero,
        mul_one, Matrix.smul_empty, Matrix.empty_vecMul, add_zero, Matrix.add_cons, neg_add_cancel,
        Matrix.empty_add_empty, zero_smul, zero_add, Matrix.empty_mul, Equiv.symm_apply_apply,
        Matrix.one_fin_two], by simp only [Matrix.cons_mul, Nat.succ_eq_add_one,
        Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons, one_smul, Matrix.tail_cons, neg_smul,
        Matrix.smul_cons, smul_eq_mul, mul_zero, mul_one, Matrix.smul_empty, Matrix.neg_cons,
        neg_zero, Matrix.neg_empty, Matrix.empty_vecMul, add_zero, Matrix.add_cons, add_neg_cancel,
        Matrix.empty_add_empty, zero_smul, zero_add, Matrix.empty_mul, Equiv.symm_apply_apply,
        Matrix.one_fin_two]⟩
  map_one' := Units.ext <| by simp only [toAdd_one, Units.val_one, Matrix.one_fin_two]
  map_mul' x y := Units.ext <| by simp only [toAdd_mul, Units.val_mul, Matrix.cons_mul,
      Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons, one_smul,
      Matrix.tail_cons, Matrix.smul_cons, smul_eq_mul, mul_zero, mul_one, Matrix.smul_empty,
      Matrix.empty_vecMul, add_zero, add_comm, Matrix.add_cons, zero_add, Matrix.empty_add_empty,
      zero_smul, Matrix.empty_mul, Equiv.symm_apply_apply]

/-- The reflection `!![-1, 0; 0, 1]` in `GL₂(ℚ)`. -/
def ratReflection : GL (Fin 2) ℚ :=
  ⟨!![-1, 0; 0, 1], !![-1, 0; 0, 1], by simp only [Matrix.cons_mul, Nat.succ_eq_add_one,
      Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons, neg_smul, one_smul, Matrix.neg_cons,
      neg_neg, neg_zero, Matrix.neg_empty, Matrix.tail_cons, zero_smul, Matrix.empty_vecMul,
      add_zero, zero_add, Matrix.empty_mul, Equiv.symm_apply_apply, Matrix.one_fin_two],
    by simp only [Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons,
        Matrix.head_cons, neg_smul, one_smul, Matrix.neg_cons, neg_neg, neg_zero, Matrix.neg_empty,
        Matrix.tail_cons, zero_smul, Matrix.empty_vecMul, add_zero, zero_add, Matrix.empty_mul,
        Equiv.symm_apply_apply, Matrix.one_fin_two]⟩

/-- `G_a ⋊ ℤ/2 = {!![±1, b; 0, 1]}` in `GL₂(ℚ)`. -/
def affineSignSubgroup : Subgroup (GL (Fin 2) ℚ) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 1 ∧
    (g : Matrix (Fin 2) (Fin 2) ℚ) 0 0 ^ 2 = 1}
  mul_mem' := by
    rintro g h ⟨g10, g11, g00⟩ ⟨h10, h11, h00⟩
    simp only [Fin.isValue, Set.mem_ofPred_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      g10, zero_mul, g11, h10, mul_zero, add_zero, h11, mul_one, zero_add, true_and, mul_pow, g00,
      h00]
  one_mem' := by
    simp only [Fin.isValue, Set.mem_ofPred_eq, Units.val_one, ne_eq, one_ne_zero,
      not_false_eq_true, Matrix.one_apply_ne, Matrix.one_apply_eq, one_pow, and_self]
  inv_mem' := by
    rintro g ⟨g10, g11, g00⟩
    have h := Units.mul_inv g
    have e10 := congrFun (congrFun h 1) 0
    have e11 := congrFun (congrFun h 1) 1
    have e00 := congrFun (congrFun h 0) 0
    simp only [Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, g10, zero_mul, g11, one_mul,
      zero_add, ne_eq, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne,
      Matrix.one_apply_eq] at e10 e11 e00
    refine ⟨e10, e11, ?_⟩
    rw [e10, mul_zero, add_zero] at e00
    linear_combination (-((g⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 0 ^ 2) * g00 +
      ((g : Matrix (Fin 2) (Fin 2) ℚ) 0 0 * ((g⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 0
        + 1) * e00

/-- `{!![1, m; 0, 1] : m ∈ ℤ}`, the integer points of `G_a(ℚ) ⊆ GL₂(ℚ)`. -/
def intUnipotentSubgroup : Subgroup (GL (Fin 2) ℚ) :=
  (ratUnipotentHom.comp (AddMonoidHom.toMultiplicative (Int.castAddHom ℚ))).range

/-- `m ↦ !![1, m; 0, 1]`, the unipotent parameter `ℤ → G_a(ℚ) ⊆ GL₂(ℚ)`. -/
def intUnipotentParam : Multiplicative ℤ →* ratUnipotentHom.range :=
  ratUnipotentHom.rangeRestrict.comp (AddMonoidHom.toMultiplicative (Int.castAddHom ℚ))

/-- `G_a ⋊ ℤ/2` is Zariski closed in `GL₂(ℚ)`: `g₁₀ = 0`, `g₁₁ = 1`, `g₀₀² = 1`. -/
theorem affineSignSubgroup_isZariskiClosed : affineSignSubgroup.IsZariskiClosed := by
  refine ⟨Ideal.span {.X (1, 0), .X (1, 1) - 1, .X (0, 0) ^ 2 - 1}, fun g => ?_⟩
  rw [MvPolynomial.zeroLocus_span]
  simp only [Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff, MvPolynomial.aeval_eq_eval,
    forall_eq_or_imp, MvPolynomial.eval_X, map_sub, map_one, sub_eq_zero, forall_eq, map_pow,
    Set.mem_ofPred_eq]
  rfl

/-- `G_a` is Zariski closed in `GL₂(ℚ)`: `g₀₀ = 1`, `g₁₀ = 0`, `g₁₁ = 1`. -/
theorem ratUnipotentHom_range_isZariskiClosed : ratUnipotentHom.range.IsZariskiClosed := by
  refine ⟨Ideal.span {.X (0, 0) - 1, .X (1, 0), .X (1, 1) - 1}, fun g => ?_⟩
  rw [MvPolynomial.zeroLocus_span]
  simp only [MonoidHom.mem_range, Multiplicative.exists, Fin.isValue, Set.mem_insert_iff,
    Set.mem_singleton_iff, MvPolynomial.aeval_eq_eval, forall_eq_or_imp, map_sub,
    MvPolynomial.eval_X, map_one, sub_eq_zero, forall_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl⟩
    simp only [ratUnipotentHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
        Matrix.cons_val_one, and_self]
  · rintro ⟨h00, h10, h11⟩
    refine ⟨(g : Matrix (Fin 2) (Fin 2) ℚ) 0 1, Units.ext ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp only [ratUnipotentHom, Fin.isValue,
        MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Fin.zero_eta, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, h00, Fin.mk_one,
        Matrix.cons_val_one, h10, h11]

/-- `GL₁(ℚ)` is Zariski closed in itself (the zero ideal). -/
theorem top_glOne_isZariskiClosed : (⊤ : Subgroup (GL (Fin 1) ℚ)).IsZariskiClosed :=
  ⟨⊥, fun g => by
    simp only [Subgroup.mem_top, MvPolynomial.zeroLocus_bot, Set.top_eq_univ, Set.mem_univ]⟩

/-- The trivial subgroup `1 ⊆ GL_n(k)` is Zariski closed: `g_ij = δ_ij`. -/
theorem Subgroup.isZariskiClosed_bot (k : Type*) [Field k] (n : ℕ) :
    (⊥ : Subgroup (GL (Fin n) k)).IsZariskiClosed := by
  refine ⟨Ideal.span (Set.range fun ij : Fin n × Fin n =>
    .X ij - .C ((1 : Matrix (Fin n) (Fin n) k) ij.1 ij.2)), fun g => ?_⟩
  rw [MvPolynomial.zeroLocus_span, Subgroup.mem_bot, Units.ext_iff, Units.val_one,
    ← Matrix.ext_iff]
  simp only [Set.mem_ofPred_eq, Set.forall_mem_range, map_sub, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero, Prod.forall]

/-- `{!![1, m; 0, 1] : m ∈ ℤ}` is not Zariski closed in `GL₂(ℚ)`: a polynomial vanishing at
`!![1, m; 0, 1]` for every `m ∈ ℤ` vanishes at `!![1, 1/2; 0, 1]` (its Zariski closure is `G_a`). -/
theorem Subgroup.not_isZariskiClosed_intUnipotentSubgroup :
    ¬ intUnipotentSubgroup.IsZariskiClosed := by
  rintro ⟨I, hI⟩
  have hmem : ∀ t : ℚ, ratUnipotentHom (.ofAdd t) ∈ intUnipotentSubgroup ↔
      ∀ f ∈ I, Polynomial.eval t (MvPolynomial.aeval (fun ij : Fin 2 × Fin 2 =>
        (!![1, Polynomial.X; 0, 1] : Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) ij.1 ij.2) f) = 0 := by
    intro t
    rw [hI, MvPolynomial.mem_zeroLocus_iff]
    refine forall₂_congr fun f _ => ?_
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr! 2
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp only [ratUnipotentHom, MonoidHom.coe_mk,
        OneHom.coe_mk, toAdd_ofAdd, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        Fin.zero_eta, Fin.isValue, Fin.mk_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Polynomial.coe_aeval_eq_eval, Polynomial.eval_one,
        Polynomial.eval_X, Polynomial.eval_zero]
  have hint : ∀ m : ℤ, ratUnipotentHom (.ofAdd (m : ℚ)) ∈ intUnipotentSubgroup :=
    fun m => ⟨.ofAdd m, rfl⟩
  have hhalf := (hmem (1 / 2)).2 fun f hf => by
    have hP := Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem
      Int.cast_injective fun m : ℤ => (hmem m).1 (hint m) f hf)
    rw [hP, Polynomial.eval_zero]
  obtain ⟨m, hm⟩ := hhalf
  have h01 := congrArg (fun g : GL (Fin 2) ℚ => (g : Matrix (Fin 2) (Fin 2) ℚ) 0 1) hm
  simp only [ratUnipotentHom, MonoidHom.coe_comp, MonoidHom.coe_mk, OneHom.coe_mk,
    AddMonoidHom.coe_toMultiplicative, Int.coe_castAddHom, Function.comp_apply, toAdd_ofAdd,
    Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val_zero, one_div] at h01
  have h2 : ((2 * m.toAdd : ℤ) : ℚ) = 1 := by push_cast; rw [h01]; norm_num
  have h3 : 2 * Multiplicative.toAdd m = 1 := by exact_mod_cast h2
  omega

/-- The constant sheaf `ℤⁿ` on any space is a local system. -/
theorem TopCat.Sheaf.isIntegralLocalSystem_constantSheaf (X : TopCat.{u}) (n : ℕ) :
    TopCat.Sheaf.IsIntegralLocalSystem
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} (Fin n → ℤ)))) :=
  fun _ => ⟨n, ⊤, _root_.trivial, ⟨Iso.refl _⟩⟩

/-- On the empty space every sheaf of abelian groups is a local system. -/
theorem TopCat.Sheaf.isIntegralLocalSystem_of_isEmpty (X : TopCat.{u}) [IsEmpty X]
    (F : X.Sheaf AddCommGrpCat.{u}) : F.IsIntegralLocalSystem :=
  fun x => isEmptyElim x

/-- `N₀ = !![0, 1; 0, 0]` is the monodromy operator of `x ↦ !![1, x; 0, 1] = exp(x N₀)`. -/
theorem MonoidHom.isMonodromyOperator_unipotentRep :
    (MonoidHom.id (Multiplicative ℤ_[2])).IsMonodromyOperator padicUnipotentRep
      !![(0 : ℚ_[2]), 1; 0, 0] := by
  have hsq : (!![(0 : ℚ_[2]), 1; 0, 0]) ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, sq,
        Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons,
        zero_smul, Matrix.tail_cons, one_smul, Matrix.empty_vecMul, add_zero, zero_add,
        Matrix.empty_mul, Equiv.symm_apply_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Pi.zero_apply, Matrix.cons_val_fin_one, Matrix.zero_apply, Fin.mk_one,
        Matrix.cons_val_one]
  refine ⟨⟨2, hsq⟩, 0, fun x _ => ?_⟩
  have h2 : (algebraMap ℚ_[2] ℚ_[2] (x : ℚ_[2]) • !![(0 : ℚ_[2]), 1; 0, 0]) ^ 2 = 0 := by
    rw [smul_pow, hsq, smul_zero]
  rw [IsNilpotent.exp_eq_sum h2]
  ext i j; fin_cases i <;> fin_cases j <;> simp only [padicUnipotentRep, id_apply, coe_mk,
      OneHom.coe_mk, toAdd_ofAdd, Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Algebra.algebraMap_self, RingHom.id_apply,
      Matrix.smul_of, Matrix.smul_cons, smul_eq_mul, mul_zero, mul_one, Matrix.smul_empty,
      Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
      Nat.cast_one, inv_one, pow_zero, one_smul, Nat.factorial_one, pow_one, Matrix.add_apply,
      Matrix.one_apply_eq, add_zero, Fin.mk_one, Matrix.cons_val_one, Nat.reduceAdd, ne_eq,
      zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, zero_add, one_ne_zero]

/-- `N = 0` is not the monodromy operator of the unipotent representation (`N` is unique). -/
theorem MonoidHom.not_isMonodromyOperator_unipotentRep_zero :
    ¬ (MonoidHom.id (Multiplicative ℤ_[2])).IsMonodromyOperator padicUnipotentRep 0 := by
  rintro ⟨-, n, hn⟩
  have h := congrFun (congrFun (hn (((2 : ℕ) : ℤ_[2]) ^ n) dvd_rfl) 0) 1
  simp only [padicUnipotentRep, Nat.cast_ofNat, id_apply, coe_mk, OneHom.coe_mk, toAdd_ofAdd,
      PadicInt.coe_pow, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Algebra.algebraMap_self, RingHom.id_apply,
      smul_zero, IsNilpotent.exp_zero, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      pow_eq_zero_iff', PadicInt.coe_eq_zero, OfNat.ofNat_ne_zero, false_and] at h

/-- Degenerate: along the trivial lift `ι = 1`, `N = 0` is a monodromy operator of every `φ`. -/
theorem MonoidHom.isMonodromyOperator_one_zero {W Λ : Type*} [Group W] [CommRing Λ] [Algebra ℚ Λ]
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℚ_[ℓ] Λ] {d : ℕ} (φ : W →* GL (Fin d) Λ) :
    (1 : Multiplicative ℤ_[ℓ] →* W).IsMonodromyOperator φ 0 :=
  ⟨IsNilpotent.zero, 0, fun x _ => by simp only [one_apply, map_one, Units.val_one, smul_zero,
      IsNilpotent.exp_zero]⟩

/-- The trivial parameter into `L = GL₁` over the trivial group is elliptic: `S_φ = GL₁(ℚ)` is
infinite but central. -/
theorem MonoidHom.isEllipticLParameter_one_glOne :
    (1 : (⊤ : Subgroup (GL (Fin 1) ℚ)) →* Unit).IsEllipticLParameter top_glOne_isZariskiClosed
      (1 : Unit →* Unit) (1 : Unit →* (⊤ : Subgroup (GL (Fin 1) ℚ))) := by
  have : NeZero (Nat.card Unit : ℚ) := ⟨by simp only [Nat.card_eq_fintype_card, Fintype.card_unique,
      Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true]⟩
  refine ⟨⟨continuous_of_discreteTopology, MonoidHom.ext fun _ => rfl⟩, inferInstance, ?_⟩
  rw [MonoidHom.ker_one, inf_top_eq, inf_top_eq, (Subgroup.subgroupOf_eq_top).2]
  · infer_instance
  · intro g _
    refine Subgroup.mem_center_iff.2 fun h => Subtype.ext (Units.ext ?_)
    ext i j
    fin_cases i; fin_cases j
    simp only [Subgroup.coe_mul, Fin.zero_eta, Fin.isValue, Units.val_mul, Matrix.mul_apply,
        Finset.univ_unique, Fin.default_eq_zero, mul_comm, Finset.sum_singleton]

/-- Degenerate, for every field `k` and every `n`: the trivial parameter of the trivial group
into the trivial L-group `L = 1 ⊆ GL_n(k)` is elliptic (`S_φ = 1`, and `kⁿ` with the trivial
action is semisimple). -/
theorem MonoidHom.isEllipticLParameter_one_bot (k : Type*) [Field k] [TopologicalSpace k]
    (n : ℕ) :
    (1 : (⊥ : Subgroup (GL (Fin n) k)) →* Unit).IsEllipticLParameter
      (Subgroup.isZariskiClosed_bot k n) (1 : Unit →* Unit)
      (1 : Unit →* (⊥ : Subgroup (GL (Fin n) k))) := by
  have : NeZero (Nat.card Unit : k) := ⟨by simp only [Nat.card_eq_fintype_card,
      Fintype.card_unique, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true]⟩
  refine ⟨⟨continuous_of_discreteTopology, MonoidHom.ext fun _ => rfl⟩, inferInstance, ?_⟩
  infer_instance

/-- The trivial parameter into `L = G_a ⋊ ℤ/2 ⊆ GL₂(ℚ)` over `p = det` is not elliptic:
`S_φ = Ĝ = G_a` is infinite and `Z(Ĝ)^Γ = Z(L) ∩ Ĝ = 1`. -/
theorem MonoidHom.not_isEllipticLParameter_one_affineSign :
    ¬ (Matrix.GeneralLinearGroup.det.comp affineSignSubgroup.subtype).IsEllipticLParameter
      affineSignSubgroup_isZariskiClosed (1 : Unit →* ℚˣ) (1 : Unit →* affineSignSubgroup) := by
  rintro ⟨-, -, h⟩
  have hs : ratReflection ∈ affineSignSubgroup := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [ratReflection, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
        even_two, Even.neg_pow, one_pow]
  have hu : ∀ t : ℚ, ratUnipotentHom (.ofAdd t) ∈ affineSignSubgroup := fun t => by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [ratUnipotentHom, coe_mk, OneHom.coe_mk, toAdd_ofAdd,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one, one_pow]
  have hbot : Subgroup.center affineSignSubgroup ⊓
      (Matrix.GeneralLinearGroup.det.comp affineSignSubgroup.subtype).ker = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hc, hk⟩ := Subgroup.mem_inf.1 hx
    obtain ⟨g10, g11, -⟩ := x.2
    have hcomm := congrArg (fun x : affineSignSubgroup => ((x : GL (Fin 2) ℚ) :
      Matrix (Fin 2) (Fin 2) ℚ) 0 1) (Subgroup.mem_center_iff.1 hc ⟨ratReflection, hs⟩)
    have hdet := congrArg Units.val (MonoidHom.mem_ker.1 hk)
    simp only [ratReflection, Subgroup.coe_mul, Fin.isValue, Units.val_mul, Matrix.mul_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Fin.sum_univ_two, neg_mul, one_mul, Matrix.cons_val_one, g11, mul_one, add_zero, mul_zero,
        zero_add, coe_comp, Subgroup.coe_subtype, Function.comp_apply,
        Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, g10, sub_zero,
        Units.val_one] at hcomm hdet
    refine Subgroup.mem_bot.2 (Subtype.ext (Units.ext ?_))
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, hdet, OneMemClass.coe_one,
        Units.val_one, Matrix.one_apply_eq, Fin.mk_one, Nat.reduceAdd, ne_eq, zero_ne_one,
        not_false_eq_true, Matrix.one_apply_ne, g10, one_ne_zero, g11]
    linarith
  rw [hbot, Subgroup.bot_subgroupOf] at h
  have hmem : ∀ t : ℚ, (⟨ratUnipotentHom (.ofAdd t), hu t⟩ : affineSignSubgroup) ∈
      Subgroup.centralizer (Set.range (1 : Unit →* affineSignSubgroup)) ⊓
        (Matrix.GeneralLinearGroup.det.comp affineSignSubgroup.subtype).ker := by
    intro t
    refine ⟨Subgroup.mem_centralizer_iff.2 fun g ⟨w, hw⟩ => ?_, MonoidHom.mem_ker.2 (Units.ext ?_)⟩
    · rw [← hw, MonoidHom.one_apply, one_mul, mul_one]
    · simp only [ratUnipotentHom, coe_mk, OneHom.coe_mk, toAdd_ofAdd, coe_comp,
        Subgroup.coe_subtype, Function.comp_apply, Matrix.GeneralLinearGroup.val_det_apply,
        Matrix.det_fin_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one, mul_one, mul_zero, sub_zero, Units.val_one]
  have : Infinite (Subgroup.centralizer (Set.range (1 : Unit →* affineSignSubgroup)) ⊓
      (Matrix.GeneralLinearGroup.det.comp affineSignSubgroup.subtype).ker :
        Subgroup affineSignSubgroup) :=
    Infinite.of_injective (fun t => ⟨_, hmem t⟩) fun s t hst => by
      have := congrArg (fun x => ((x.1.1 : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 1) hst
      simpa only [ratUnipotentHom, coe_mk, OneHom.coe_mk, toAdd_ofAdd, Fin.isValue, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Matrix.cons_val_zero] using this
  exact h.index_ne_zero (by rw [Subgroup.index_bot, Nat.card_eq_zero_of_infinite])

/-- The unipotent parameter `m ↦ !![1, m; 0, 1]` of `ℤ` into `L = G_a ⊆ GL₂(ℚ)` over the trivial
group is not elliptic, and only because it is not semisimple: the line `ℚe₀` has no invariant
complement, while `S_φ = L = Z(L)`. -/
theorem MonoidHom.not_isEllipticLParameter_unipotent :
    ¬ (1 : ratUnipotentHom.range →* Unit).IsEllipticLParameter
      ratUnipotentHom_range_isZariskiClosed (1 : Multiplicative ℤ →* Unit) intUnipotentParam := by
  rintro ⟨-, hss, -⟩
  set ρ : Representation ℚ (Multiplicative ℤ) (Fin 2 → ℚ) :=
    (MonoidHomClass.toMonoidHom (Matrix.toLinAlgEquiv' (R := ℚ) (n := Fin 2))).comp
      ((Units.coeHom (Matrix (Fin 2) (Fin 2) ℚ)).comp
        (ratUnipotentHom.range.subtype.comp intUnipotentParam)) with hρ
  have hρv : ∀ (m : ℤ) (v : Fin 2 → ℚ), ρ (.ofAdd m) v = ![v 0 + m * v 1, v 1] := by
    intro m v
    have hφ : ((intUnipotentParam (.ofAdd m) : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
        !![1, (m : ℚ); 0, 1] := rfl
    ext i; fin_cases i <;> simp only [hρ, coe_comp, coe_coe, Subgroup.coe_subtype,
        Function.comp_apply, Units.coeHom_apply, hφ, Fin.zero_eta, Fin.isValue,
        Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_two, one_mul,
        Matrix.cons_val_one, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, zero_mul, zero_add]
  let V₁ : Subrepresentation ρ := ⟨LinearMap.ker (LinearMap.proj 1), fun g v hv => by
    obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective g
    simp only [Fin.isValue, LinearMap.mem_ker, LinearMap.coe_proj, Function.eval, hρv,
        Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hv ⊢
    exact hv⟩
  obtain ⟨C, hC⟩ := exists_isCompl V₁
  have htop : (Pi.single 1 1 : Fin 2 → ℚ) ∈ (V₁ ⊔ C).toSubmodule := by
    rw [hC.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 htop
  have hz1 : z 1 = 1 := by
    have := congrFun hyz 1
    simp only [Fin.isValue, LinearMap.mem_ker, LinearMap.coe_proj, Function.eval, Pi.add_apply,
        Pi.single_eq_same, V₁] at hy this
    linarith
  have hwC : ρ (.ofAdd 1) z - z ∈ C.toSubmodule :=
    C.toSubmodule.sub_mem (C.apply_mem_toSubmodule _ hz) hz
  have hwV : ρ (.ofAdd 1) z - z ∈ V₁.toSubmodule := by
    simp only [Fin.isValue, hρv, Nat.succ_eq_add_one, Nat.reduceAdd, Int.cast_one, one_mul,
        Matrix.cons_sub, Matrix.vecHead, add_sub_cancel_left, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, sub_self, Matrix.empty_sub_empty, LinearMap.mem_ker,
        LinearMap.coe_proj, Function.eval, Matrix.cons_val_one, Matrix.cons_val_fin_one, V₁]
  have h0 : ρ (.ofAdd 1) z - z ∈ (V₁ ⊓ C).toSubmodule := ⟨hwV, hwC⟩
  rw [hC.inf_eq_bot] at h0
  have := congrFun ((Submodule.mem_bot ℚ).1 h0) 0
  simp only [hρv, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Int.cast_one, hz1, mul_one,
      Pi.sub_apply, Matrix.cons_val_zero, add_sub_cancel_left, Pi.zero_apply, one_ne_zero] at this

/-- The germ at almost all `v ∈ ℕ` of the constant class `[g]` in `ℤ/2`. -/
abbrev constClass (g : Multiplicative (ZMod 2)) :
    Germ (cofinite : Filter ℕ) (ConjClasses (Multiplicative (ZMod 2))) :=
  ↑(ConjClasses.mk g)

/-- One automorphic representation and one motive with the same classes correspond. -/
theorem LanglandsDual.isAutomorphicMotivicCorrespondence_unit :
    LanglandsDual.IsAutomorphicMotivicCorrespondence {()} (fun _ : Unit => constClass 1) {()}
      (fun _ : Unit => constClass 1) (fun _ _ => True) :=
  ⟨fun _ _ => ⟨(), rfl, trivial⟩, fun _ _ => ⟨(), rfl, trivial⟩, fun _ _ _ _ _ => rfl⟩

/-- An automorphic representation with no motive: not a correspondence. -/
theorem LanglandsDual.not_isAutomorphicMotivicCorrespondence_no_motive :
    ¬ LanglandsDual.IsAutomorphicMotivicCorrespondence {()} (fun _ : Unit => constClass 1)
      (∅ : Set Unit) (fun _ : Unit => constClass 1) (fun _ _ => False) := by
  rintro ⟨h, -, -⟩
  obtain ⟨_, hm, -⟩ := h () rfl
  exact hm

/-- Partners with different Frobenius classes at every place: not a correspondence. -/
theorem LanglandsDual.not_isAutomorphicMotivicCorrespondence_mismatch :
    ¬ LanglandsDual.IsAutomorphicMotivicCorrespondence {()} (fun _ : Unit => constClass 1)
      {()} (fun _ : Unit => constClass (Multiplicative.ofAdd 1)) (fun _ _ => True) := by
  rintro ⟨-, -, h⟩
  have h1 := Germ.const_inj.1 (h () rfl () rfl trivial)
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_eq] at h1
  exact absurd h1 (by decide)

