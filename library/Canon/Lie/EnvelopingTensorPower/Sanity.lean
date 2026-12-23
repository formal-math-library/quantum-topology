import Canon.Lie.EnvelopingTensorPower
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Tests for the tensor powers of the universal enveloping algebra

The values of the leg maps, of the coproduct and the counit of `U(g)` and of their versions in one
tensor factor on the elements of `g` placed in a factor; elements placed in disjoint sets of
factors commute; the tensor power with two factors is the tensor square `U(g) ⊗ U(g)`, where the
coproduct of `x` is `x ⊗ 1 + 1 ⊗ x`; the counit on polynomials in an element of `g`, on trivial
representations, and against another character; the coassociativity, the counit laws and the
cocommutativity; the diagonal copy of `g` as the iterated coproduct; the invariants as the
centraliser of the diagonal and as those of a Lie module, with their stability under the structure
maps, the abelian case, the centre of `U(g)` as the case of one factor, the Casimir tensor of the
`2 × 2` matrices as an invariant of the tensor square, and matrix units that are not invariant.
Elements of tensor powers are told apart by a representation of one factor.
-/

namespace UniversalEnvelopingAlgebra

open scoped TensorProduct

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing

/-! ### Extensionality and generation -/

/-- Two algebra homomorphisms out of a tensor power of `U(g)` agree as soon as they agree on
the elements of `g` placed in one factor. -/
theorem algHom_ext_legι {n : ℕ} {S : Type*} [Ring S] [Algebra k S]
    {F G : (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) →ₐ[k] S}
    (h : ∀ (i : Fin n) (x : g), F (legι k g n i x) = G (legι k g n i x)) : F = G := by
  apply PiTensorProduct.algHom_ext
  intro i
  apply hom_ext
  ext x
  exact h i x

/-- The element `legι k g n i x` is the pure tensor with `x` in the factor `i` and `1` in the
other factors. -/
theorem legι_eq_tprod (n : ℕ) (i : Fin n) (x : g) :
    legι k g n i x = PiTensorProduct.tprod k (Pi.mulSingle i (ι k x)) :=
  rfl

/-! ### The homomorphism attached to a partial map of indices -/

/-- The value of `tensorPowerMap` on an element of `g` placed in the factor `j`: the sum of its
copies in the factors that are sent to `j`. -/
theorem tensorPowerMap_on_legι {m n : ℕ} (f : Fin n → Option (Fin m)) (j : Fin m) (x : g) :
    tensorPowerMap k g f (legι k g m j x) =
      ∑ i ∈ Finset.univ.filter (fun i => f i = some j), legι k g n i x := by
  rw [legι_apply, tensorPowerMap]
  erw [PiTensorProduct.liftCommute_single]
  rw [lift_ι_apply, legSum_apply]

/-- `tensorPowerMap` is contravariant in the partial map of indices. -/
theorem tensorPowerMap_comp {l m n : ℕ} (f : Fin m → Option (Fin l))
    (f' : Fin n → Option (Fin m)) :
    (tensorPowerMap k g f').comp (tensorPowerMap k g f) =
      tensorPowerMap k g (fun a => (f' a).bind f) := by
  apply algHom_ext_legι
  intro j x
  rw [AlgHom.comp_apply, tensorPowerMap_on_legι, map_sum, tensorPowerMap_on_legι]
  simp_rw [tensorPowerMap_on_legι, Finset.sum_filter]
  have h1 : ∀ a : Fin m, (if f a = some j then
      ∑ b : Fin n, (if f' b = some a then legι k g n b x else 0) else 0) =
      ∑ b : Fin n, (if f a = some j then (if f' b = some a then legι k g n b x else 0) else 0) := by
    intro a
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases h : f' a with
  | none => simp
  | some i0 =>
    simp only [Option.some.injEq, Option.bind_some]
    rw [Finset.sum_eq_single i0]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp

/-- The identity map of indices gives the identity homomorphism. -/
theorem tensorPowerMap_some (n : ℕ) :
    tensorPowerMap k g (fun a : Fin n => some a) = AlgHom.id k _ := by
  apply algHom_ext_legι
  intro j x
  rw [tensorPowerMap_on_legι, AlgHom.id_apply, Finset.sum_filter]
  simp

/-! ### Leg notation -/

/-- `legs k g e` moves the factor `j` to the factor `e j`. -/
theorem legs_single {m n : ℕ} (e : Fin m ↪ Fin n) (j : Fin m)
    (a : UniversalEnvelopingAlgebra k g) :
    legs k g e (PiTensorProduct.singleAlgHom j a) = PiTensorProduct.singleAlgHom (e j) a := by
  rw [legs]
  erw [PiTensorProduct.liftCommute_single]

/-- `legs k g e` moves an element of `g` in the factor `j` to the factor `e j`. -/
theorem legs_on_legι {m n : ℕ} (e : Fin m ↪ Fin n) (j : Fin m) (x : g) :
    legs k g e (legι k g m j x) = legι k g n (e j) x :=
  legs_single k g e j (ι k x)

/-- Leg notation for the identity embedding does nothing. -/
theorem legs_refl (n : ℕ) : legs k g (Function.Embedding.refl (Fin n)) = AlgHom.id k _ := by
  apply algHom_ext_legι
  intro j x
  rw [legs_on_legι, AlgHom.id_apply, Function.Embedding.refl_apply]

/-- Leg notation is compatible with composition of embeddings. -/
theorem legs_trans {l m n : ℕ} (e : Fin l ↪ Fin m) (e' : Fin m ↪ Fin n) :
    legs k g (e.trans e') = (legs k g e').comp (legs k g e) := by
  apply algHom_ext_legι
  intro j x
  rw [AlgHom.comp_apply, legs_on_legι, legs_on_legι, legs_on_legι,
    Function.Embedding.trans_apply]

/-- With `m = 1`, `n = 2`: the two ways of placing `U(g)` in the tensor square, `a ⊗ 1` and
`1 ⊗ a`. -/
theorem legs_castSuccEmb_legι_zero (x : g) :
    legs k g (Fin.castSuccEmb (n := 1)) (legι k g 1 0 x) = legι k g 2 0 x ∧
      legs k g (Fin.succEmb 1) (legι k g 1 0 x) = legι k g 2 1 x := by
  constructor
  · rw [legs_on_legι]; rfl
  · rw [legs_on_legι]; rfl

/-- With `m = 3`, `n = 4`: under `Fin.succEmb 3` the factors `0, 1, 2` move to `1, 2, 3`. -/
theorem legs_succEmb_legι (x y z : g) :
    legs k g (Fin.succEmb 3) (legι k g 3 0 x * legι k g 3 1 y * legι k g 3 2 z) =
      legι k g 4 1 x * legι k g 4 2 y * legι k g 4 3 z := by
  rw [map_mul, map_mul, legs_on_legι, legs_on_legι, legs_on_legι]
  rfl

/-- Elements placed in disjoint sets of factors commute: for injections `e`, `e'` whose ranges
do not meet, `legs k g e a` and `legs k g e' b` commute.  So `a₁₂` commutes with `b₃₄`. -/
theorem legs_commute_of_disjoint {m m' n : ℕ} (e : Fin m ↪ Fin n) (e' : Fin m' ↪ Fin n)
    (h : ∀ j j', e j ≠ e' j') (a : ⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g)
    (b : ⨂[k] (_ : Fin m'), UniversalEnvelopingAlgebra k g) :
    Commute (legs k g e a) (legs k g e' b) := by
  have h1 : ∀ (j : Fin m) (x : UniversalEnvelopingAlgebra k g),
      legs k g e' b ∈ Subalgebra.centralizer k
        {PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) (e j) x} := by
    intro j x
    refine PiTensorProduct.algHom_mem_of_forall_single (legs k g e') _ (fun j' y => ?_) b
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    rw [legs_single]
    exact (single_commute k g n (h j j') x y).eq
  have h2 : legs k g e a ∈ Subalgebra.centralizer k {legs k g e' b} := by
    refine PiTensorProduct.algHom_mem_of_forall_single (legs k g e) _ (fun j x => ?_) a
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    rw [legs_single]
    have h3 := h1 j x
    rw [Subalgebra.mem_centralizer_iff] at h3
    exact (h3 _ rfl).symm
  rw [Subalgebra.mem_centralizer_iff] at h2
  exact (h2 _ rfl).symm

/-- In four factors, an element placed in the factors `0, 1` commutes with an element placed in
the factors `2, 3`. -/
theorem legs_castLE_commute_legs_natAdd
    (a b : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    Commute (legs k g (Fin.castLEEmb (by norm_num : 2 ≤ 4)) a)
      (legs k g (Fin.natAddEmb 2 : Fin 2 ↪ Fin (2 + 2)) b) := by
  apply legs_commute_of_disjoint
  decide

/-! ### Coproduct and counit -/

/-- The coproduct of an element of `g` is `x ⊗ 1 + 1 ⊗ x`. -/
theorem comul_ι (x : g) : comul k g (ι k x) = legι k g 2 0 x + legι k g 2 1 x := by
  rw [comul, lift_ι_apply, legSum_apply, Fin.sum_univ_two]

/-- The coproduct is the only algebra homomorphism with `x ↦ x ⊗ 1 + 1 ⊗ x` on `g`. -/
theorem eq_comul (F : UniversalEnvelopingAlgebra k g →ₐ[k]
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)
    (h : ∀ x : g, F (ι k x) = legι k g 2 0 x + legι k g 2 1 x) : F = comul k g := by
  apply hom_ext
  ext x
  exact (h x).trans (comul_ι k g x).symm

/-- The coproduct of a product of two elements of `g`:
`Δ(x y) = x y ⊗ 1 + x ⊗ y + y ⊗ x + 1 ⊗ x y`. -/
theorem comul_ι_mul_ι (x y : g) :
    comul k g (ι k x * ι k y) =
      legι k g 2 0 x * legι k g 2 0 y + legι k g 2 0 x * legι k g 2 1 y +
        legι k g 2 0 y * legι k g 2 1 x + legι k g 2 1 x * legι k g 2 1 y := by
  rw [map_mul, comul_ι, comul_ι, add_mul, mul_add, mul_add,
    (legι_commute k g 2 (i := 1) (j := 0) (by decide) x y).eq]
  abel

/-- The counit vanishes on `g`. -/
theorem counit_ι (x : g) : counit k g (ι k x) = 0 := by
  rw [counit, lift_ι_apply, LieHom.zero_apply]

/-- The counit is the only algebra homomorphism to `k` that vanishes on `g`. -/
theorem eq_counit (F : UniversalEnvelopingAlgebra k g →ₐ[k] k) (h : ∀ x : g, F (ι k x) = 0) :
    F = counit k g := by
  apply hom_ext
  ext x
  exact (h x).trans (counit_ι k g x).symm

/-- The counit of a scalar plus a product of elements of `g` is the scalar. -/
theorem counit_algebraMap_add (c : k) (x y : g) :
    counit k g (algebraMap k _ c + ι k x * ι k y) = c := by
  rw [map_add, map_mul, counit_ι, zero_mul, add_zero, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply]

/-- The counit of a polynomial in an element of `g` is its constant coefficient. -/
theorem counit_aeval_ι (x : g) (p : Polynomial k) :
    counit k g (Polynomial.aeval (ι k x) p) = p.coeff 0 := by
  rw [← Polynomial.aeval_algHom_apply, counit_ι, Polynomial.coeff_zero_eq_aeval_zero]

/-- Not every algebra homomorphism `U(g) → k` is the counit: the one that extends a non-zero
character of `g` is different from it. -/
theorem lift_ne_counit (χ : g →ₗ⁅k⁆ k) (hχ : χ ≠ 0) : lift k χ ≠ counit k g := by
  intro h
  apply hχ
  ext x
  have h1 : lift k χ (ι k x) = counit k g (ι k x) := by rw [h]
  rw [lift_ι_apply, counit_ι] at h1
  exact h1

/-- Over the one-dimensional Lie algebra `ℚ` the algebra homomorphism `U(ℚ) → ℚ` that sends
the generator to `1` is not the counit. -/
theorem lift_id_ne_counit : lift ℚ (LieHom.id : ℚ →ₗ⁅ℚ⁆ ℚ) ≠ counit ℚ ℚ := by
  apply lift_ne_counit
  intro h
  have h1 := congrArg (fun f : ℚ →ₗ⁅ℚ⁆ ℚ => f 1) h
  simp at h1

/-- `U(g)` acts on a trivial representation of `g` through the counit. -/
theorem lift_toEnd_eq_counit_smul (M : Type*) [AddCommGroup M] [Module k M] [LieRingModule g M]
    [LieModule k g M] [LieModule.IsTrivial g M] (a : UniversalEnvelopingAlgebra k g) :
    lift k (LieModule.toEnd k g M) a = counit k g a • (1 : Module.End k M) := by
  have h : lift k (LieModule.toEnd k g M) =
      (Algebra.ofId k (Module.End k M)).comp (counit k g) := by
    apply hom_ext
    refine LieHom.ext fun x => ?_
    change lift k (LieModule.toEnd k g M) (ι k x) =
      (Algebra.ofId k (Module.End k M)).comp (counit k g) (ι k x)
    rw [lift_ι_apply, AlgHom.comp_apply, counit_ι, map_zero]
    exact LinearMap.ext fun m => trivial_lie_zero g M x m
  rw [h, AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]

/-- The coproduct is cocommutative: exchanging the two factors does not change it. -/
theorem legs_swap_comp_comul :
    (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).comp (comul k g) = comul k g := by
  apply eq_comul
  intro x
  rw [AlgHom.comp_apply, comul_ι, map_add, legs_on_legι, legs_on_legι, add_comm]
  rfl

/-! ### The coproduct in the tensor square -/

/-- The homomorphism from the tensor power with two factors to the tensor square: `a` placed in
the factor `0` goes to `a ⊗ 1` and `b` placed in the factor `1` to `1 ⊗ b`. -/
noncomputable def toTensorSquare : (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →ₐ[k]
    UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g :=
  PiTensorProduct.liftCommute (ι := Fin 2) (A := fun _ => UniversalEnvelopingAlgebra k g)
    (fun i => if i = 0 then Algebra.TensorProduct.includeLeft
      else Algebra.TensorProduct.includeRight)
    (fun i j hij x y => by
      have h : ∀ a b : UniversalEnvelopingAlgebra k g,
          Commute (a ⊗ₜ[k] (1 : UniversalEnvelopingAlgebra k g))
            ((1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] b) := fun a b => by
        rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one, one_mul]
      by_cases hi : i = 0
      · have hj : j ≠ 0 := fun hj => hij (hi.trans hj.symm)
        rw [if_pos hi, if_neg hj]
        exact h x y
      · have hj : j = 0 := by omega
        rw [if_neg hi, if_pos hj]
        exact (h y x).symm)

theorem toTensorSquare_single_zero (a : UniversalEnvelopingAlgebra k g) :
    toTensorSquare k g (PiTensorProduct.singleAlgHom 0 a) = a ⊗ₜ[k] 1 := by
  unfold toTensorSquare
  erw [PiTensorProduct.liftCommute_single]
  rfl

theorem toTensorSquare_single_one (b : UniversalEnvelopingAlgebra k g) :
    toTensorSquare k g (PiTensorProduct.singleAlgHom 1 b) = 1 ⊗ₜ[k] b := by
  unfold toTensorSquare
  erw [PiTensorProduct.liftCommute_single]
  rfl

/-- The homomorphism from the tensor square to the tensor power with two factors: `a ⊗ b` goes
to `a` placed in the factor `0` times `b` placed in the factor `1`. -/
noncomputable def ofTensorSquare :
    UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g →ₐ[k]
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g :=
  Algebra.TensorProduct.lift
    (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0)
    (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1)
    (fun a b => single_commute k g 2 (by decide) a b)

theorem ofTensorSquare_tmul (a b : UniversalEnvelopingAlgebra k g) :
    ofTensorSquare k g (a ⊗ₜ[k] b) =
      PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0 a *
        PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1 b :=
  Algebra.TensorProduct.lift_tmul _ _ _ a b

/-- The tensor power of `U(g)` with two factors is the tensor square `U(g) ⊗ U(g)`: there is an
isomorphism of algebras that sends `a` placed in the factor `0` to `a ⊗ 1` and `b` placed in the
factor `1` to `1 ⊗ b`, and it carries the coproduct of `x` in `g` to `x ⊗ 1 + 1 ⊗ x`. -/
theorem exists_algEquiv_tensor_comul_ι :
    ∃ e : (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) ≃ₐ[k]
        UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g,
      (∀ a, e (PiTensorProduct.singleAlgHom 0 a) = a ⊗ₜ[k] 1) ∧
      (∀ b, e (PiTensorProduct.singleAlgHom 1 b) = 1 ⊗ₜ[k] b) ∧
      ∀ x : g, e (comul k g (ι k x)) = ι k x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] ι k x := by
  have hFG : (toTensorSquare k g).comp (ofTensorSquare k g) = AlgHom.id k _ := by
    apply Algebra.TensorProduct.ext'
    intro a b
    rw [AlgHom.comp_apply, ofTensorSquare_tmul, map_mul, toTensorSquare_single_zero,
      toTensorSquare_single_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      AlgHom.id_apply]
  have hGF : (ofTensorSquare k g).comp (toTensorSquare k g) = AlgHom.id k _ := by
    apply PiTensorProduct.algHom_ext
    intro i
    refine AlgHom.ext fun a => ?_
    by_cases hi : i = 0
    · subst hi
      rw [AlgHom.comp_apply, AlgHom.comp_apply, toTensorSquare_single_zero, ofTensorSquare_tmul,
        map_one, mul_one, AlgHom.comp_apply, AlgHom.id_apply]
    · obtain rfl : i = 1 := by omega
      rw [AlgHom.comp_apply, AlgHom.comp_apply, toTensorSquare_single_one, ofTensorSquare_tmul,
        map_one, one_mul, AlgHom.comp_apply, AlgHom.id_apply]
  refine ⟨AlgEquiv.ofAlgHom (toTensorSquare k g) (ofTensorSquare k g) hFG hGF,
    toTensorSquare_single_zero k g, toTensorSquare_single_one k g, fun x => ?_⟩
  change toTensorSquare k g (comul k g (ι k x)) = _
  rw [comul_ι, map_add]
  exact congrArg₂ (· + ·) (toTensorSquare_single_zero k g _) (toTensorSquare_single_one k g _)

/-! ### Coproduct and counit in one factor -/

/-- The factors of the `(n + 1)`-st tensor power that `comulAt k g i` collects in the factor `j`:
those with index `a` such that `i.predAbove a = j`. -/
theorem comulAt_legι {n : ℕ} (i j : Fin n) (x : g) :
    comulAt k g i (legι k g n j x) =
      ∑ a ∈ Finset.univ.filter (fun a => i.predAbove a = j), legι k g (n + 1) a x := by
  rw [comulAt, tensorPowerMap_on_legι]
  simp only [Option.some.injEq]

/-- Applying the coproduct in the factor `i`: an element of `g` in the factor `i` goes to itself
in the factor `i` plus itself in the factor `i + 1`. -/
theorem comulAt_legι_self {n : ℕ} (i : Fin n) (x : g) :
    comulAt k g i (legι k g n i x) =
      legι k g (n + 1) i.castSucc x + legι k g (n + 1) i.succ x := by
  rw [comulAt_legι]
  have h : Finset.univ.filter (fun a => i.predAbove a = i) = {i.castSucc, i.succ} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, Fin.predAbove, Fin.lt_def, Fin.val_castSucc,
      Fin.val_succ]
    split_ifs with h1
    · simp only [Fin.val_pred]
      omega
    · simp only [Fin.coe_castPred]
      omega
  rw [h, Finset.sum_pair]
  exact (Fin.castSucc_lt_succ).ne

/-- Applying the coproduct in the factor `i`: the factors before `i` stay. -/
theorem comulAt_legι_of_lt {n : ℕ} {i j : Fin n} (hji : j < i) (x : g) :
    comulAt k g i (legι k g n j x) = legι k g (n + 1) j.castSucc x := by
  rw [comulAt_legι]
  have h : Finset.univ.filter (fun a => i.predAbove a = j) = {j.castSucc} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff, Fin.predAbove, Fin.lt_def, Fin.val_castSucc]
    rw [Fin.lt_def] at hji
    split_ifs with h1
    · simp only [Fin.val_pred]
      omega
    · simp only [Fin.coe_castPred]
  rw [h, Finset.sum_singleton]

/-- Applying the coproduct in the factor `i`: the factors after `i` move up by one. -/
theorem comulAt_legι_of_gt {n : ℕ} {i j : Fin n} (hij : i < j) (x : g) :
    comulAt k g i (legι k g n j x) = legι k g (n + 1) j.succ x := by
  rw [comulAt_legι]
  have h : Finset.univ.filter (fun a => i.predAbove a = j) = {j.succ} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff, Fin.predAbove, Fin.lt_def, Fin.val_castSucc,
      Fin.val_succ]
    rw [Fin.lt_def] at hij
    split_ifs with h1
    · simp only [Fin.val_pred]
      omega
    · simp only [Fin.coe_castPred]
      omega
  rw [h, Finset.sum_singleton]

/-- Applying the counit in the factor `i`: an element of `g` in the factor `i` goes to `0`. -/
theorem counitAt_legι_self {n : ℕ} (i : Fin (n + 1)) (x : g) :
    counitAt k g i (legι k g (n + 1) i x) = 0 := by
  rw [counitAt, tensorPowerMap_on_legι]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [Finset.mem_filter, Option.some.injEq] at ha
  exact absurd ha.2 (Fin.succAbove_ne i a)

/-- Applying the counit in the factor `i`: the other factors keep their order. -/
theorem counitAt_legι_succAbove {n : ℕ} (i : Fin (n + 1)) (a : Fin n) (x : g) :
    counitAt k g i (legι k g (n + 1) (i.succAbove a) x) = legι k g n a x := by
  rw [counitAt, tensorPowerMap_on_legι]
  have h : Finset.univ.filter (fun b => some (i.succAbove b) = some (i.succAbove a)) = {a} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Option.some.injEq]
    exact Fin.succAbove_right_inj
  rw [h, Finset.sum_singleton]

/-- The value of `Fin.predAbove` as a natural number. -/
theorem val_predAbove {n : ℕ} (i : Fin n) (a : Fin (n + 1)) :
    ((i.predAbove a : Fin n) : ℕ) = if (i : ℕ) < a then (a : ℕ) - 1 else a := by
  unfold Fin.predAbove
  simp only [Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl

/-- The value of `Fin.succAbove` as a natural number. -/
theorem val_succAbove {n : ℕ} (i : Fin (n + 1)) (a : Fin n) :
    ((i.succAbove a : Fin (n + 1)) : ℕ) = if (a : ℕ) < i then (a : ℕ) else a + 1 := by
  unfold Fin.succAbove
  simp only [Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl

/-- The embedding of the two indices `0, 1` as the adjacent indices `i, i + 1`. -/
def adjacentEmb {n : ℕ} (i : Fin n) : Fin 2 ↪ Fin (n + 1) where
  toFun a := if a = 0 then i.castSucc else i.succ
  inj' := by
    intro a b hab
    have h : (i.castSucc : Fin (n + 1)) ≠ i.succ := (Fin.castSucc_lt_succ).ne
    fin_cases a <;> fin_cases b <;> simp_all

/-- `comulAt k g i` is the coproduct applied in the factor `i`: on the factor `i` it is the
coproduct of `U(g)`, placed in the factors `i` and `i + 1`. -/
theorem comulAt_single_self {n : ℕ} (i : Fin n) (a : UniversalEnvelopingAlgebra k g) :
    comulAt k g i (PiTensorProduct.singleAlgHom i a) =
      legs k g (adjacentEmb i) (comul k g a) := by
  have h : (comulAt k g i).comp (PiTensorProduct.singleAlgHom i) =
      (legs k g (adjacentEmb i)).comp (comul k g) := by
    apply hom_ext
    ext x
    change comulAt k g i (legι k g n i x) = legs k g (adjacentEmb i) (comul k g (ι k x))
    rw [comulAt_legι_self, comul_ι, map_add, legs_on_legι, legs_on_legι]
    rfl
  exact DFunLike.congr_fun h a

/-- `comulAt k g i` is the identity on the factors before `i`. -/
theorem comulAt_single_of_lt {n : ℕ} {i j : Fin n} (hji : j < i)
    (a : UniversalEnvelopingAlgebra k g) :
    comulAt k g i (PiTensorProduct.singleAlgHom j a) =
      PiTensorProduct.singleAlgHom j.castSucc a := by
  have h : (comulAt k g i).comp (PiTensorProduct.singleAlgHom j) =
      PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin (n + 1) => UniversalEnvelopingAlgebra k g) j.castSucc := by
    apply hom_ext
    ext x
    exact comulAt_legι_of_lt k g hji x
  exact DFunLike.congr_fun h a

/-- `comulAt k g i` moves the factors after `i` up by one. -/
theorem comulAt_single_of_gt {n : ℕ} {i j : Fin n} (hij : i < j)
    (a : UniversalEnvelopingAlgebra k g) :
    comulAt k g i (PiTensorProduct.singleAlgHom j a) =
      PiTensorProduct.singleAlgHom j.succ a := by
  have h : (comulAt k g i).comp (PiTensorProduct.singleAlgHom j) =
      PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin (n + 1) => UniversalEnvelopingAlgebra k g) j.succ := by
    apply hom_ext
    ext x
    exact comulAt_legι_of_gt k g hij x
  exact DFunLike.congr_fun h a

/-- On the first tensor power, `comulAt k g 0` is the coproduct of `U(g)`. -/
theorem comulAt_zero_single (a : UniversalEnvelopingAlgebra k g) :
    comulAt k g (0 : Fin 1) (PiTensorProduct.singleAlgHom 0 a) = comul k g a := by
  have h : (comulAt k g (0 : Fin 1)).comp (PiTensorProduct.singleAlgHom 0) = comul k g := by
    apply eq_comul
    intro x
    exact comulAt_legι_self k g 0 x
  exact DFunLike.congr_fun h a

/-- `counitAt k g i` is the counit applied in the factor `i`: on the factor `i` it is the counit
of `U(g)`. -/
theorem counitAt_single_self {n : ℕ} (i : Fin (n + 1)) (a : UniversalEnvelopingAlgebra k g) :
    counitAt k g i (PiTensorProduct.singleAlgHom i a) = algebraMap k _ (counit k g a) := by
  have h : (counitAt k g i).comp (PiTensorProduct.singleAlgHom i) =
      (Algebra.ofId k _).comp (counit k g) := by
    apply hom_ext
    ext x
    change counitAt k g i (legι k g (n + 1) i x) = algebraMap k _ (counit k g (ι k x))
    rw [counitAt_legι_self, counit_ι, map_zero]
  exact DFunLike.congr_fun h a

/-- `counitAt k g i` keeps the factors other than `i`, in their order. -/
theorem counitAt_single_succAbove {n : ℕ} (i : Fin (n + 1)) (j : Fin n)
    (a : UniversalEnvelopingAlgebra k g) :
    counitAt k g i (PiTensorProduct.singleAlgHom (i.succAbove j) a) =
      PiTensorProduct.singleAlgHom j a := by
  have h : (counitAt k g i).comp (PiTensorProduct.singleAlgHom (i.succAbove j)) =
      PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) j := by
    apply hom_ext
    ext x
    exact counitAt_legι_succAbove k g i j x
  exact DFunLike.congr_fun h a

/-- Two coproducts in a row, first in the factor `i` and then in a later factor, can be applied
in the other order (the coassociativity of the coproduct is the case `i = j`). -/
theorem comulAt_succ_comp_comulAt {n : ℕ} {i j : Fin n} (hij : i ≤ j) :
    (comulAt k g j.succ).comp (comulAt k g i) =
      (comulAt k g i.castSucc).comp (comulAt k g j) := by
  rw [comulAt, comulAt, comulAt, comulAt, tensorPowerMap_comp, tensorPowerMap_comp]
  congr 1
  funext a
  simp only [Option.bind_some, Option.some.injEq]
  rw [Fin.le_def] at hij
  simp only [Fin.ext_iff, val_predAbove, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

/-- The coproduct of `U(g)` is coassociative: `(Δ ⊗ id) ∘ Δ = (id ⊗ Δ) ∘ Δ`. -/
theorem comulAt_zero_comp_comul :
    (comulAt k g 0).comp (comul k g) = (comulAt k g 1).comp (comul k g) := by
  apply hom_ext
  ext x
  change comulAt k g 0 (comul k g (ι k x)) = comulAt k g 1 (comul k g (ι k x))
  rw [comul_ι, map_add, map_add, comulAt_legι_self, comulAt_legι_self,
    comulAt_legι_of_gt k g (i := 0) (j := 1) (by decide),
    comulAt_legι_of_lt k g (i := 1) (j := 0) (by decide), add_assoc]
  rfl

/-- The counit law: the counit in the factor `i`, after the coproduct in the factor `i`, is the
identity. -/
theorem counitAt_castSucc_comp_comulAt {n : ℕ} (i : Fin n) :
    (counitAt k g i.castSucc).comp (comulAt k g i) = AlgHom.id k _ := by
  rw [counitAt, comulAt, tensorPowerMap_comp, ← tensorPowerMap_some]
  congr 1
  funext a
  simp only [Option.bind_some, Option.some.injEq]
  exact Fin.predAbove_succAbove i a

/-- The counit law: the counit in the factor `i + 1`, after the coproduct in the factor `i`, is
the identity. -/
theorem counitAt_succ_comp_comulAt {n : ℕ} (i : Fin n) :
    (counitAt k g i.succ).comp (comulAt k g i) = AlgHom.id k _ := by
  rw [counitAt, comulAt, tensorPowerMap_comp, ← tensorPowerMap_some]
  congr 1
  funext a
  simp only [Option.bind_some, Option.some.injEq]
  simp only [Fin.ext_iff, val_predAbove, val_succAbove, Fin.val_succ]
  split_ifs <;> omega

/-- The counit laws of `U(g)`: `(ε ⊗ id) ∘ Δ` and `(id ⊗ ε) ∘ Δ` are the inclusion of `U(g)` as
the only factor of the first tensor power. -/
theorem counitAt_comp_comul :
    (counitAt k g 0).comp (comul k g) = PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 1 => UniversalEnvelopingAlgebra k g) 0 ∧
      (counitAt k g 1).comp (comul k g) = PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 1 => UniversalEnvelopingAlgebra k g) 0 := by
  constructor
  · apply hom_ext
    ext x
    change counitAt k g 0 (comul k g (ι k x)) = legι k g 1 0 x
    rw [comul_ι, map_add, counitAt_legι_self, zero_add]
    exact counitAt_legι_succAbove k g 0 0 x
  · apply hom_ext
    ext x
    change counitAt k g 1 (comul k g (ι k x)) = legι k g 1 0 x
    rw [comul_ι, map_add, counitAt_legι_self, add_zero]
    exact counitAt_legι_succAbove k g 1 0 x

/-- The counit vanishes on every primitive element of `U(g)`: if `Δ a = a ⊗ 1 + 1 ⊗ a`, then
`ε a = 0`. -/
theorem counit_eq_zero_of_comul_eq (a : UniversalEnvelopingAlgebra k g)
    (ha : comul k g a =
      PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0 a +
        PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1 a) :
    counit k g a = 0 := by
  have h := congrArg (counitAt k g 0) ha
  have h1 : counitAt k g 0 (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1 a) =
      PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 1 => UniversalEnvelopingAlgebra k g) 0 a :=
    counitAt_single_succAbove k g 0 0 a
  rw [map_add, counitAt_single_self, h1, ← AlgHom.comp_apply, (counitAt_comp_comul k g).1,
    right_eq_add] at h
  have h2 := congrArg (PiTensorProduct.liftCommute
    (fun _ : Fin 1 => counit k g) (fun i j hij => absurd (Subsingleton.elim i j) hij)) h
  rwa [AlgHom.commutes, map_zero] at h2

/-! ### The structure maps of the tensor square and cube on products -/

/-- On the tensor square, `comulAt k g 0` is `Δ ⊗ id` and `comulAt k g 1` is `id ⊗ Δ`:
`x ⊗ y` goes to `Δ x ⊗ y`, respectively to `x ⊗ Δ y`. -/
theorem comulAt_legι_mul_legι (x y : g) :
    comulAt k g (0 : Fin 2) (legι k g 2 0 x * legι k g 2 1 y) =
        (legι k g 3 0 x + legι k g 3 1 x) * legι k g 3 2 y ∧
      comulAt k g (1 : Fin 2) (legι k g 2 0 x * legι k g 2 1 y) =
        legι k g 3 0 x * (legι k g 3 1 y + legι k g 3 2 y) := by
  constructor
  · rw [map_mul, comulAt_legι_self, comulAt_legι_of_gt k g (i := 0) (j := 1) (by decide)]
    rfl
  · rw [map_mul, comulAt_legι_self, comulAt_legι_of_lt k g (i := 1) (j := 0) (by decide)]
    rfl

/-- On the tensor cube, `comulAt k g 1` is `id ⊗ Δ ⊗ id`: `x ⊗ y ⊗ z` goes to
`x ⊗ Δ y ⊗ z`. -/
theorem comulAt_one_legι_mul (x y z : g) :
    comulAt k g (1 : Fin 3) (legι k g 3 0 x * legι k g 3 1 y * legι k g 3 2 z) =
      legι k g 4 0 x * (legι k g 4 1 y + legι k g 4 2 y) * legι k g 4 3 z := by
  rw [map_mul, map_mul, comulAt_legι_self, comulAt_legι_of_lt k g (i := 1) (j := 0) (by decide),
    comulAt_legι_of_gt k g (i := 1) (j := 2) (by decide)]
  rfl

/-- On the tensor cube, `counitAt k g 1` is `id ⊗ ε ⊗ id`: `x ⊗ 1 ⊗ z` goes to `x ⊗ z`, and
`x ⊗ y ⊗ z` with `y` in `g` goes to `0`. -/
theorem counitAt_one_legι_mul (x y z : g) :
    counitAt k g (1 : Fin 3) (legι k g 3 0 x * legι k g 3 2 z) =
        legι k g 2 0 x * legι k g 2 1 z ∧
      counitAt k g (1 : Fin 3) (legι k g 3 0 x * legι k g 3 1 y * legι k g 3 2 z) = 0 := by
  constructor
  · rw [map_mul]
    exact congrArg₂ (· * ·) (counitAt_legι_succAbove k g 1 0 x) (counitAt_legι_succAbove k g 1 1 z)
  · rw [map_mul, map_mul, counitAt_legι_self, mul_zero, zero_mul]

/-! ### The diagonal and the invariants -/

/-- The diagonal image of `x` is the sum of the copies of `x` in all the factors. -/
theorem diag_apply (n : ℕ) (x : g) : diag k g n x = ∑ i, legι k g n i x := by
  rw [diag, legSum_apply]

/-- On the tensor square the diagonal image of `x` is the coproduct of `x`. -/
theorem diag_two (x : g) : diag k g 2 x = comul k g (ι k x) := by
  rw [comul, lift_ι_apply, diag]

/-- On the first tensor power the diagonal image of `x` is `x` itself. -/
theorem diag_one (x : g) : diag k g 1 x = legι k g 1 0 x := by
  rw [diag_apply, Fin.sum_univ_one]

/-- The homomorphism attached to a map of indices defined everywhere sends the diagonal to the
diagonal. -/
theorem tensorPowerMap_diag {m n : ℕ} (p : Fin n → Fin m) (x : g) :
    tensorPowerMap k g (fun a => some (p a)) (diag k g m x) = diag k g n x := by
  rw [diag_apply, diag_apply, map_sum]
  simp_rw [tensorPowerMap_on_legι, Finset.sum_filter, Option.some.injEq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- The diagonal image of `x` is the iterated coproduct of `x`: a coproduct in any factor sends
the diagonal of the `n`-th tensor power to that of the `(n + 1)`-st. -/
theorem comulAt_diag {n : ℕ} (i : Fin n) (x : g) :
    comulAt k g i (diag k g n x) = diag k g (n + 1) x :=
  tensorPowerMap_diag k g _ x

/-- A counit in any factor sends the diagonal of the `(n + 1)`-st tensor power to that of the
`n`-th. -/
theorem counitAt_diag {n : ℕ} (i : Fin (n + 1)) (x : g) :
    counitAt k g i (diag k g (n + 1) x) = diag k g n x :=
  tensorPowerMap_diag k g _ x

/-- The diagonal adjoint action on an element of `g` in the factor `i`: the commutator of
`diag k g n x` with `y` in the factor `i` is `⁅x, y⁆` in the factor `i`. -/
theorem diag_mul_legι_sub (n : ℕ) (i : Fin n) (x y : g) :
    diag k g n x * legι k g n i y - legι k g n i y * diag k g n x = legι k g n i ⁅x, y⁆ := by
  rw [diag_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · rw [legι_lie]
  · intro l _ hl
    rw [(legι_commute k g n hl x y).eq, sub_self]
  · simp

/-- An element is invariant when it commutes with the diagonal image of every element of `g`. -/
theorem mem_invariants_iff (n : ℕ) (a : ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) :
    a ∈ invariants k g n ↔ ∀ x : g, diag k g n x * a = a * diag k g n x := by
  rw [invariants, Subalgebra.mem_centralizer_iff]
  constructor
  · intro h x
    exact h _ ⟨x, rfl⟩
  · rintro h _ ⟨x, rfl⟩
    exact h x

/-- The invariants are those of a Lie module, as Mathlib has them, for the action of `g` on the
tensor power by commutators with the diagonal. -/
theorem toSubmodule_invariants (n : ℕ) :
    letI := LieRingModule.compLieHom (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) (diag k g n)
    haveI := LieModule.compLieHom (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) (diag k g n)
    Subalgebra.toSubmodule (invariants k g n) =
      (LieModule.maxTrivSubmodule k g
        (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)).toSubmodule := by
  ext a
  simp only [Subalgebra.mem_toSubmodule, mem_invariants_iff, LieSubmodule.mem_toSubmodule,
    LieModule.mem_maxTrivSubmodule]
  refine forall_congr' fun x => ?_
  rw [LieRingModule.compLieHom_apply, LieRing.of_associative_ring_bracket, sub_eq_zero]

/-- An element of `g` placed in one factor is invariant exactly when the brackets with it,
placed in that factor, vanish. -/
theorem legι_mem_invariants_iff (n : ℕ) (i : Fin n) (y : g) :
    legι k g n i y ∈ invariants k g n ↔ ∀ x : g, legι k g n i ⁅x, y⁆ = 0 := by
  rw [mem_invariants_iff]
  refine forall_congr' fun x => ?_
  rw [← diag_mul_legι_sub, sub_eq_zero]

/-- The coproduct in any factor maps invariants to invariants. -/
theorem comulAt_mem_invariants {n : ℕ} (i : Fin n)
    {a : ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g} (ha : a ∈ invariants k g n) :
    comulAt k g i a ∈ invariants k g (n + 1) := by
  rw [mem_invariants_iff] at ha ⊢
  intro x
  rw [← comulAt_diag k g i x, ← map_mul, ← map_mul, ha x]

/-- The counit in any factor maps invariants to invariants. -/
theorem counitAt_mem_invariants {n : ℕ} (i : Fin (n + 1))
    {a : ⨂[k] (_ : Fin (n + 1)), UniversalEnvelopingAlgebra k g}
    (ha : a ∈ invariants k g (n + 1)) :
    counitAt k g i a ∈ invariants k g n := by
  rw [mem_invariants_iff] at ha ⊢
  intro x
  rw [← counitAt_diag k g i x, ← map_mul, ← map_mul, ha x]

/-- A subalgebra of a tensor power of `U(g)` that contains every element of `U(g)` placed in one
factor is everything. -/
theorem mem_of_forall_single_mem {n : ℕ}
    (C : Subalgebra k (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))
    (h : ∀ (i : Fin n) (a : UniversalEnvelopingAlgebra k g),
      PiTensorProduct.singleAlgHom i a ∈ C)
    (b : ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) : b ∈ C := by
  let φ : ∀ _ : Fin n, UniversalEnvelopingAlgebra k g →ₐ[k] C := fun i =>
    (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) i).codRestrict C (h i)
  have hφ : Pairwise fun i j => ∀ x y, Commute (φ i x) (φ j y) := by
    intro i j hij x y
    exact Subtype.ext (single_commute k g n hij x y).eq
  have hval : C.val.comp (PiTensorProduct.liftCommute φ hφ) = AlgHom.id k _ := by
    apply PiTensorProduct.algHom_ext
    intro i
    refine AlgHom.ext fun a => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, PiTensorProduct.liftCommute_single]
    rfl
  have hb := DFunLike.congr_fun hval b
  rw [AlgHom.comp_apply, AlgHom.id_apply] at hb
  rw [← hb]
  exact (PiTensorProduct.liftCommute φ hφ b).2

/-- A subalgebra of a tensor power of `U(g)` that contains every element of `g` placed in one
factor is everything. -/
theorem mem_of_forall_legι_mem {n : ℕ}
    (C : Subalgebra k (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))
    (h : ∀ (i : Fin n) (x : g), legι k g n i x ∈ C)
    (b : ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) : b ∈ C := by
  apply mem_of_forall_single_mem k g C
  intro i a
  have h1 := lift_mem_of_forall_mem (legSum k g n {i}) C
    (fun x => by rw [legSum_apply, Finset.sum_singleton]; exact h i x) a
  have h2 : lift k (legSum k g n {i}) = PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) i := by
    apply hom_ext
    ext x
    change lift k (legSum k g n {i}) (ι k x) = legι k g n i x
    rw [lift_ι_apply, legSum_apply, Finset.sum_singleton]
  rwa [h2] at h1

/-- For an abelian Lie algebra every element of a tensor power of `U(g)` is invariant. -/
theorem invariants_eq_top_of_abelian (hg : ∀ x y : g, ⁅x, y⁆ = 0) (n : ℕ) :
    invariants k g n = ⊤ := by
  rw [eq_top_iff]
  intro b _
  refine mem_of_forall_legι_mem k g _ (fun i y => ?_) b
  rw [legι_mem_invariants_iff]
  intro x
  rw [hg, map_zero]

/-- On the first tensor power the invariants are the centre: an element of `U(g)` is invariant
exactly when it commutes with all of `U(g)`. -/
theorem single_mem_invariants_one_iff (z : UniversalEnvelopingAlgebra k g) :
    PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 1 => UniversalEnvelopingAlgebra k g) 0 z ∈ invariants k g 1 ↔
      ∀ w : UniversalEnvelopingAlgebra k g, z * w = w * z := by
  constructor
  · intro hz w
    have h1 : ∀ b : ⨂[k] (_ : Fin 1), UniversalEnvelopingAlgebra k g,
        b ∈ Subalgebra.centralizer k {PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 1 => UniversalEnvelopingAlgebra k g) 0 z} := by
      refine mem_of_forall_legι_mem k g _ (fun i x => ?_)
      rw [Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      rw [mem_invariants_iff] at hz
      have := hz x
      rw [diag_one] at this
      rw [Subsingleton.elim i 0]
      exact this.symm
    have h2 := h1 (PiTensorProduct.singleAlgHom 0 w)
    rw [Subalgebra.mem_centralizer_iff] at h2
    have h3 := h2 _ rfl
    rw [← map_mul, ← map_mul] at h3
    have hinj : Function.Injective (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 1 => UniversalEnvelopingAlgebra k g) 0) := by
      have hc : Pairwise fun i j : Fin 1 => ∀ x y : UniversalEnvelopingAlgebra k g,
          Commute (AlgHom.id k (UniversalEnvelopingAlgebra k g) x)
            (AlgHom.id k (UniversalEnvelopingAlgebra k g) y) := by
        intro i j hij
        exact absurd (Subsingleton.elim i j) hij
      refine Function.LeftInverse.injective (g := PiTensorProduct.liftCommute
        (fun _ : Fin 1 => AlgHom.id k (UniversalEnvelopingAlgebra k g)) hc) fun a => ?_
      rw [PiTensorProduct.liftCommute_single, AlgHom.id_apply]
    exact hinj h3
  · intro hz
    rw [mem_invariants_iff]
    intro x
    rw [diag_one, legι_apply, ← map_mul, ← map_mul, hz]

/-- Leg notation maps invariants to invariants: if `a` is invariant in the `m`-th tensor power
then `legs k g e a` is invariant in the `n`-th. -/
theorem legs_mem_invariants {m n : ℕ} (e : Fin m ↪ Fin n)
    {a : ⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g} (ha : a ∈ invariants k g m) :
    legs k g e a ∈ invariants k g n := by
  rw [mem_invariants_iff] at ha ⊢
  intro x
  have h1 : ∀ i : Fin n, i ∉ Finset.univ.map e →
      legι k g n i x * legs k g e a = legs k g e a * legι k g n i x := by
    intro i hi
    have h2 : ∀ b : ⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g,
        b ∈ (Subalgebra.centralizer k {legι k g n i x}).comap (legs k g e) := by
      refine mem_of_forall_single_mem k g _ (fun j c => ?_)
      rw [Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      rw [legs_single]
      refine single_commute k g n (fun hij => hi ?_) _ _
      rw [hij]
      exact Finset.mem_map_of_mem e (Finset.mem_univ j)
    have h3 := h2 a
    rw [Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff] at h3
    exact h3 _ rfl
  have h4 : diag k g n x = legs k g e (diag k g m x) +
      ∑ i ∈ (Finset.univ.map e)ᶜ, legι k g n i x := by
    rw [diag_apply, diag_apply, map_sum, ← Finset.sum_add_sum_compl (Finset.univ.map e),
      Finset.sum_map]
    simp_rw [legs_on_legι]
  rw [h4, add_mul, mul_add, ← map_mul, ← map_mul, ha x, Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => h1 i ?_
  rwa [Finset.mem_compl] at hi

/-- In the tensor square the invariants are the elements that commute with the coproduct of
every element of `U(g)`. -/
theorem mem_invariants_two_iff (a : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    a ∈ invariants k g 2 ↔
      ∀ u : UniversalEnvelopingAlgebra k g, comul k g u * a = a * comul k g u := by
  rw [mem_invariants_iff]
  constructor
  · intro h u
    have hu := lift_mem_of_forall_mem (legSum k g 2 Finset.univ) (Subalgebra.centralizer k {a})
      (fun x => by
        rw [Subalgebra.mem_centralizer_iff]
        rintro _ rfl
        exact (h x).symm) u
    rw [Subalgebra.mem_centralizer_iff] at hu
    exact (hu a rfl).symm
  · intro h x
    rw [diag_two]
    exact h _

/-! ### Examples: separating elements by a representation of one factor -/

/-- The algebra homomorphism from the `n`-th tensor power of `U(g)` to an algebra `S` that is
the representation `ρ` of `g` on the factor `i` and sends the elements of `g` in the other
factors to `0`. -/
noncomputable def factorEval {S : Type*} [Ring S] [Algebra k S] (ρ : g →ₗ⁅k⁆ S) (n : ℕ)
    (i : Fin n) : (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) →ₐ[k] S :=
  PiTensorProduct.liftCommute
    (fun j => lift k (if j = i then ρ else 0))
    (fun j j' hjj' a b => lift_commute _ _ (fun x y => by
      by_cases h : j = i
      · have h' : j' ≠ i := fun h' => hjj' (h.trans h'.symm)
        rw [if_neg h', LieHom.zero_apply]
        exact Commute.zero_right _
      · rw [if_neg h, LieHom.zero_apply]
        exact Commute.zero_left _) a b)

/-- The value of `factorEval` on an element of `g` placed in one factor. -/
theorem factorEval_legι {S : Type*} [Ring S] [Algebra k S] (ρ : g →ₗ⁅k⁆ S) (n : ℕ)
    (i j : Fin n) (x : g) :
    factorEval k g ρ n i (legι k g n j x) = if j = i then ρ x else 0 := by
  rw [legι_apply, factorEval]
  erw [PiTensorProduct.liftCommute_single]
  rw [lift_ι_apply]
  split_ifs <;> rfl

/-- The value of `factorEval` on the diagonal image of an element of `g`. -/
theorem factorEval_diag {S : Type*} [Ring S] [Algebra k S] (ρ : g →ₗ⁅k⁆ S) (n : ℕ)
    (i : Fin n) (x : g) : factorEval k g ρ n i (diag k g n x) = ρ x := by
  rw [diag_apply, map_sum]
  simp_rw [factorEval_legι]
  rw [Finset.sum_ite_eq']
  simp

/-- For the Lie algebra of `2 × 2` rational matrices, the matrix unit `E₀₁` placed in the factor
`0` of the tensor square is not invariant: its image under the defining representation of the
factor `0` does not commute with that of the diagonal image of `E₁₀`. -/
theorem legι_zero_single_notMem_invariants :
    legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 0 (Matrix.single 0 1 1) ∉
      invariants ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 := by
  intro h
  rw [mem_invariants_iff] at h
  have h1 := congrArg (factorEval ℚ (Matrix (Fin 2) (Fin 2) ℚ) LieHom.id 2 0)
    (h (Matrix.single 1 0 1))
  rw [map_mul, map_mul, factorEval_diag, factorEval_legι, if_pos rfl, LieHom.id_apply,
    LieHom.id_apply] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp [Matrix.mul_apply, Matrix.single_apply] at h2

/-- The same with the matrix unit in the factor `1`: invariance is tested on all the factors. -/
theorem legι_one_single_notMem_invariants :
    legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 1 (Matrix.single 0 1 1) ∉
      invariants ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 := by
  intro h
  rw [mem_invariants_iff] at h
  have h1 := congrArg (factorEval ℚ (Matrix (Fin 2) (Fin 2) ℚ) LieHom.id 2 1)
    (h (Matrix.single 1 0 1))
  rw [map_mul, map_mul, factorEval_diag, factorEval_legι, if_pos rfl, LieHom.id_apply,
    LieHom.id_apply] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp [Matrix.mul_apply, Matrix.single_apply] at h2

/-- The identity matrix is central in the Lie algebra of `2 × 2` matrices, so placed in a
factor of the tensor square it is invariant. -/
theorem legι_one_mem_invariants :
    legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 0 1 ∈ invariants ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 := by
  rw [legι_mem_invariants_iff]
  intro x
  rw [LieRing.of_associative_ring_bracket, mul_one, one_mul, sub_self, map_zero]

/-- In the tensor square of `U(g)` for the one-dimensional Lie algebra `g = ℚ`, the elements
`x ⊗ 1` and `1 ⊗ x` differ, so the two ways of placing `U(g)` in the tensor square differ. -/
theorem legs_castSuccEmb_ne_legs_succEmb :
    legs ℚ ℚ (Fin.castSuccEmb (n := 1)) (legι ℚ ℚ 1 0 1) ≠
      legs ℚ ℚ (Fin.succEmb 1) (legι ℚ ℚ 1 0 1) := by
  intro h
  have h1 := congrArg (factorEval ℚ ℚ LieHom.id 2 0) h
  rw [legs_on_legι, legs_on_legι, factorEval_legι, factorEval_legι] at h1
  simp at h1

/-- For `g = ℚ` the coproduct of `x = 1` is not `x ⊗ 1`, and the diagonal image of `x` in the
tensor square is not `0`. -/
theorem comul_ι_ne_legι :
    comul ℚ ℚ (ι ℚ 1) ≠ legι ℚ ℚ 2 0 1 ∧ diag ℚ ℚ 2 1 ≠ 0 := by
  constructor
  · intro h
    have h1 := congrArg (factorEval ℚ ℚ LieHom.id 2 1) h
    rw [comul_ι, map_add, factorEval_legι, factorEval_legι] at h1
    simp at h1
  · intro h
    have h1 := congrArg (factorEval ℚ ℚ LieHom.id 2 1) h
    rw [factorEval_diag, map_zero] at h1
    simp at h1

/-- For `g = ℚ` the coproducts in the two factors of the tensor square differ, and so do the
counits in the two factors. -/
theorem comulAt_zero_ne_comulAt_one :
    comulAt ℚ ℚ (0 : Fin 2) ≠ comulAt ℚ ℚ 1 ∧ counitAt ℚ ℚ (0 : Fin 2) ≠ counitAt ℚ ℚ 1 := by
  constructor
  · intro h
    have h1 := congrArg (factorEval ℚ ℚ LieHom.id 3 1) (DFunLike.congr_fun h (legι ℚ ℚ 2 0 1))
    rw [comulAt_legι_self, comulAt_legι_of_lt ℚ ℚ (i := 1) (j := 0) (by decide), map_add,
      factorEval_legι, factorEval_legι] at h1
    simp at h1
  · intro h
    have h1 := congrArg (factorEval ℚ ℚ LieHom.id 1 0) (DFunLike.congr_fun h (legι ℚ ℚ 2 0 1))
    rw [counitAt_legι_self] at h1
    have h2 : (legι ℚ ℚ 2 0 (1 : ℚ)) = legι ℚ ℚ 2 ((1 : Fin 2).succAbove 0) 1 := rfl
    rw [h2, counitAt_legι_succAbove, factorEval_legι, map_zero] at h1
    simp at h1

/-- The diagonal adjoint action on a product of two elements of `g` placed in factors: the
commutator with `diag k g n x` is a derivation. -/
theorem diag_mul_legι_mul_legι_sub (n : ℕ) (i j : Fin n) (x y w : g) :
    diag k g n x * (legι k g n i y * legι k g n j w) -
        legι k g n i y * legι k g n j w * diag k g n x =
      legι k g n i ⁅x, y⁆ * legι k g n j w + legι k g n i y * legι k g n j ⁅x, w⁆ := by
  rw [← diag_mul_legι_sub, ← diag_mul_legι_sub]
  simp only [sub_mul, mul_sub, mul_assoc]
  abel

/-- The Casimir tensor of the Lie algebra of `2 × 2` rational matrices, the sum of the
`E_ij ⊗ E_ji` over the matrix units, placed in the tensor square of its enveloping algebra, is
invariant. -/
theorem casimir_mem_invariants :
    (∑ i : Fin 2, ∑ j : Fin 2, legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 0 (Matrix.single i j 1) *
        legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 1 (Matrix.single j i 1)) ∈
      invariants ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 := by
  rw [mem_invariants_iff]
  intro x
  rw [← sub_eq_zero, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, diag_mul_legι_mul_legι_sub]
  induction x using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq =>
    have h := congrArg₂ (· + ·) hp hq
    simp only [add_zero] at h
    rw [← h]
    simp only [add_lie, map_add, add_mul, mul_add, Finset.sum_add_distrib]
    abel
  | h_std_basis a b c =>
    have hc : Matrix.single a b c = c • Matrix.single a b (1 : ℚ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hc]
    simp only [smul_lie, map_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, ← Finset.smul_sum]
    refine smul_eq_zero_of_right c ?_
    simp only [LieRing.of_associative_ring_bracket, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp [mul_sub, sub_mul] <;> abel

end UniversalEnvelopingAlgebra
