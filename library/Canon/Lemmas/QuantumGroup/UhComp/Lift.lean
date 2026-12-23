/-
The universal property of the h-adic quantum group with a parameter for each component, and its
defining relations.
-/
import Canon.QuantumGroup.UhComp
import Canon.QuantumGroup.UhLift
import Canon.Lemmas.Hadic.PowerSeries

/-!
# The universal property of `UhComp.ofSeries`

The algebra `QuantumGroup.UhComp.ofSeries k C t` is separated and complete for the `h`-adic
topology, and it is universal among the separated and complete `k⟦X⟧`-algebras that contain elements
`e i`, `f i`, `h i` subject to the Drinfeld–Jimbo relations, those of the node `i` at the parameter
of the component of `i`.  The statements and proofs are those of `Canon.QuantumGroup.UhLift` for
`QuantumGroup.UhB`.

## Main definitions

* `QuantumGroup.UhComp.ofSeries.liftEquiv`, `QuantumGroup.UhComp.ofSeries.lift`: the universal
  property.
* `QuantumGroup.UhComp.ofSeries.cartan`: the elements `P(H_i)`.

## Main statements

* `QuantumGroup.UhComp.ofSeries.instIsAdicComplete`, `QuantumGroup.UhComp.instIsAdicComplete`:
  the algebras `UhComp.ofSeries k C t` and `UhComp k C B` are separated and complete.
* `QuantumGroup.UhComp.ofSeries.hom_ext`: homomorphisms to separated algebras are determined by the
  generators.
* `QuantumGroup.UhComp.ofSeries.H_mul_E_sub`, `QuantumGroup.UhComp.ofSeries.E_mul_F_sub`,
  `QuantumGroup.UhComp.ofSeries.qSerre_E`, …: the defining relations.
-/

namespace QuantumGroup

open PowerSeries

variable {I : Type*}

namespace UhComp.ofSeries

section Lift

variable (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : C.Component → k⟦X⟧)

theorem mk_X : mk k C t (X : UhB.Pre k I) = (X : k⟦X⟧) • (1 : ofSeries k C t) := by
  rw [Algebra.smul_def, mul_one]
  change _ = mk k C t (UhB.preScalar k X)
  rw [UhB.preScalar, map_X]

theorem mk_eq_zero_iff {p : UhB.Pre k I} : mk k C t p = 0 ↔ p ∈ ideal k C t :=
  Hadic.mk'_eq_zero_iff (ideal k C t)

theorem mk_preScalar_mul (r : k⟦X⟧) (p : UhB.Pre k I) :
    mk k C t (UhB.preScalar k r * p) = r • mk k C t p := by
  rw [Algebra.smul_def, map_mul]
  rfl

/-- The algebra `UhComp.ofSeries k C t` is separated and complete for the `h`-adic topology. -/
instance instIsAdicComplete : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (ofSeries k C t) :=
  Hadic.isAdicComplete_of_surjective (X : k⟦X⟧) (relators k C t) (mk k C t)
    (mk_surjective k C t) (mk_X k C t) fun _ => mk_eq_zero_iff k C t

/-- The algebra `UhComp k C B` of an invariant form is separated and complete for the `h`-adic
topology, being the algebra of the family of the constants of the form. -/
instance _root_.QuantumGroup.UhComp.instIsAdicComplete
    (B : {B : I → I → k // (∀ i j, B i j = B j i) ∧ (∀ i j, 2 * B i j = B i i * C.cartan i j) ∧
      ∀ i, IsUnit (B i i)}) : IsAdicComplete (Ideal.span {(X : k⟦X⟧)})
          (UhComp k C B) :=
  ofSeries.instIsAdicComplete k C (C.formConstant k B)

/-- The defining relators vanish in the algebra `UhComp.ofSeries k C t`. -/
theorem mk_eq_zero_of_mem_relators {r : UhB.Pre k I} (hr : r ∈ relators k C t) :
    mk k C t r = 0 :=
  (mk_eq_zero_iff k C t).2 ((TwoSidedIdeal.mem_iInf _).2 fun _ =>
    TwoSidedIdeal.mem_sup_left (TwoSidedIdeal.subset_span hr))

variable {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

variable {k C t}

/-- Two algebra homomorphisms from the algebra `UhComp.ofSeries k C t` to a separated `k⟦X⟧`-algebra
that agree on the generators `E i`, `F i`, `H i` are equal. -/
theorem hom_ext {B' : Type*} [Ring B'] [Algebra k⟦X⟧ B'] [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B']
    {φ ψ : ofSeries k C t →ₐ[k⟦X⟧] B'} (hE : ∀ i, φ (E k C t i) = ψ (E k C t i))
    (hF : ∀ i, φ (F k C t i) = ψ (F k C t i)) (hH : ∀ i, φ (H k C t i) = ψ (H k C t i)) :
    φ = ψ := by
  have hX : ∀ χ : ofSeries k C t →ₐ[k⟦X⟧] B',
      ((χ : ofSeries k C t →+* B').comp (mk k C t)) (X : UhB.Pre k I) = (X : k⟦X⟧) • (1 : B') :=
      fun χ => by
    rw [RingHom.comp_apply, mk_X, RingHom.coe_coe, map_smul, map_one]
  have hS : ∀ (χ : ofSeries k C t →ₐ[k⟦X⟧] B') (c : k),
      χ (mk k C t (PowerSeries.C (algebraMap k (FreeAlgebra k (I ⊕ I ⊕ I)) c))) =
        algebraMap k⟦X⟧ B' (PowerSeries.C c) :=
    fun χ c => by
      have h1 : mk k C t (PowerSeries.C (algebraMap k (FreeAlgebra k (I ⊕ I ⊕ I)) c)) =
          algebraMap k⟦X⟧ (ofSeries k C t) (PowerSeries.C c) := by
        change _ = mk k C t (UhB.preScalar k (PowerSeries.C c))
        rw [UhB.preScalar, PowerSeries.map_C]
      rw [h1, AlgHom.commutes]
  have key : (φ : ofSeries k C t →+* B').comp (mk k C t) =
      (ψ : ofSeries k C t →+* B').comp (mk k C t) := by
    refine Hadic.ringHom_ext_of_C_of_isHausdorff (X : k⟦X⟧) _ _ (hX φ) (hX ψ) fun a => ?_
    simp only [RingHom.comp_apply, RingHom.coe_coe]
    induction a using FreeAlgebra.induction with
    | grade0 c => rw [hS, hS]
    | grade1 x =>
      rcases x with i | i | i
      · exact hE i
      · exact hF i
      · exact hH i
    | mul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  refine AlgHom.ext fun x => ?_
  obtain ⟨p, rfl⟩ := mk_surjective k C t x
  exact congrArg (fun g : UhB.Pre k I →+* B' => g p) key

/-- An algebra homomorphism from the algebra `UhComp.ofSeries k C t` to a separated and complete
algebra is the evaluation of the ambient ring at the images of the generators. -/
theorem algHom_mk (φ : ofSeries k C t →ₐ[k⟦X⟧] B) (p : UhB.Pre k I) :
    φ (mk k C t p) = UhB.preEval k (fun i => φ (E k C t i)) (fun i => φ (F k C t i))
      (fun i => φ (H k C t i)) p := by
  have key : (φ : ofSeries k C t →+* B).comp (mk k C t) =
      UhB.preEval k (fun i => φ (E k C t i)) (fun i => φ (F k C t i)) fun i => φ (H k C t i) := by
    refine Hadic.ringHom_ext_of_C_of_isHausdorff (X : k⟦X⟧) _ _ ?_ (UhB.preEval_X _ _ _) fun a => ?_
    · rw [RingHom.comp_apply, mk_X, RingHom.coe_coe, map_smul, map_one]
    · rw [UhB.preEval, Hadic.seriesEval_C]
      simp only [RingHom.comp_apply, RingHom.coe_coe]
      induction a using FreeAlgebra.induction with
      | grade0 c =>
        have h1 : mk k C t (PowerSeries.C (algebraMap k (FreeAlgebra k (I ⊕ I ⊕ I)) c)) =
            algebraMap k⟦X⟧ (ofSeries k C t) (PowerSeries.C c) := by
          change _ = mk k C t (UhB.preScalar k (PowerSeries.C c))
          rw [UhB.preScalar, PowerSeries.map_C]
        rw [h1, AlgHom.commutes, UhB.genHom_algebraMap]
      | grade1 x =>
        rw [UhB.genHom_ι]
        rcases x with i | i | i <;> rfl
      | mul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  exact congrArg (fun g : UhB.Pre k I →+* B => g p) key

/-- The images of the generators under an algebra homomorphism from the algebra
`UhComp.ofSeries k C t` to a separated and complete algebra are elements on which the evaluation of
every defining relator vanishes. -/
theorem preEval_algHom_eq_zero (φ : ofSeries k C t →ₐ[k⟦X⟧] B) :
    ∀ r ∈ relators k C t, UhB.preEval k (fun i => φ (E k C t i)) (fun i => φ (F k C t i))
      (fun i => φ (H k C t i)) r = 0 := fun r hr => by
  rw [← algHom_mk, mk_eq_zero_of_mem_relators k C t hr, map_zero]

variable (k C t)

/-- The universal property of the algebra `UhComp.ofSeries k C t` as a bijection: the triples of
families `e`, `f`, `h` of elements of a separated and complete `k⟦X⟧`-algebra `B` on which the
evaluation of every defining relator vanishes correspond to the algebra homomorphisms
`φ : UhComp.ofSeries k C t → B`.  The triple `(e, f, h)` goes to the homomorphism induced by the
evaluation of the ambient ring at it, and `φ` comes from the triple of the families `φ (E i)`,
`φ (F i)`, `φ (H i)`. -/
noncomputable def liftEquiv :
    {p : (I → B) × (I → B) × (I → B) //
        ∀ r ∈ relators k C t, UhB.preEval k p.1 p.2.1 p.2.2 r = 0} ≃
      (ofSeries k C t →ₐ[k⟦X⟧] B) where
  toFun p :=
    { (ideal k C t).ringCon.lift (UhB.preEval k p.1.1 p.1.2.1 p.1.2.2) (fun x y hxy => by
        rw [RingCon.ker_apply, ← sub_eq_zero, ← map_sub]
        exact Hadic.eq_zero_of_mem_iInf_span_sup (X : k⟦X⟧) (relators k C t) _
          (UhB.preEval_X _ _ _) p.2 _ ((TwoSidedIdeal.rel_iff _ _ _).1 hxy)) with
      commutes' := fun r => UhB.preEval_preScalar _ _ _ r }
  invFun φ := ⟨(fun i => φ (E k C t i), fun i => φ (F k C t i), fun i => φ (H k C t i)),
    preEval_algHom_eq_zero φ⟩
  left_inv p := Subtype.ext (Prod.ext (funext fun i => UhB.preEval_preE _ _ _ i)
    (Prod.ext (funext fun i => UhB.preEval_preF _ _ _ i) (funext fun i => UhB.preEval_preH _ _ _
        i)))
  right_inv φ := hom_ext (fun i => UhB.preEval_preE _ _ _ i) (fun i => UhB.preEval_preF _ _ _ i)
    fun i => UhB.preEval_preH _ _ _ i

/-- The universal property of the algebra `UhComp.ofSeries k C t`: elements `e i`, `f i`, `h i` of a
separated and complete `k⟦X⟧`-algebra `B` on which the evaluation of every defining relator vanishes
determine an algebra homomorphism `UhComp.ofSeries k C t → B` sending `E i`, `F i`, `H i` to them.
-/
noncomputable def lift (e f h : I → B)
    (hrel : ∀ r ∈ relators k C t, UhB.preEval k e f h r = 0) : ofSeries k C t →ₐ[k⟦X⟧] B :=
  liftEquiv k C t ⟨(e, f, h), hrel⟩

variable {k C t}

@[simp]
theorem lift_E (e f h : I → B) (hrel : ∀ r ∈ relators k C t, UhB.preEval k e f h r = 0) (i : I) :
    lift k C t e f h hrel (E k C t i) = e i :=
  UhB.preEval_preE e f h i

@[simp]
theorem lift_F (e f h : I → B) (hrel : ∀ r ∈ relators k C t, UhB.preEval k e f h r = 0) (i : I) :
    lift k C t e f h hrel (F k C t i) = f i :=
  UhB.preEval_preF e f h i

@[simp]
theorem lift_H (e f h : I → B) (hrel : ∀ r ∈ relators k C t, UhB.preEval k e f h r = 0) (i : I) :
    lift k C t e f h hrel (H k C t i) = h i :=
  UhB.preEval_preH e f h i

/-- The evaluation of every defining relator vanishes as soon as the elements `e i`, `f i`, `h i` of
`B` satisfy the Drinfeld–Jimbo relations. -/
theorem preEval_eq_zero_of_relations (e f h : I → B)
    (hhh : ∀ i j, h i * h j = h j * h i)
    (hhe : ∀ i j, h i * e j - e j * h i = C.cartan i j • e j)
    (hhf : ∀ i j, h i * f j - f j * h i = -(C.cartan i j • f j))
    (hef : ∀ i, e i * f i - f i * e i = UhB.cartanEval k (h i) (UhB.cartanSeries k (C.d i • t
        (C.component i))))
    (hef' : ∀ i j, i ≠ j → e i * f j = f j * e i)
    (hse : ∀ i j, i ≠ j → qSerre k⟦X⟧ (UhB.q k (t (C.component i)) ^ C.d i) (C.serreExp i j) (e i)
        (e j) = 0)
    (hsf : ∀ i j, i ≠ j → qSerre k⟦X⟧ (UhB.q k (t (C.component i)) ^ C.d i) (C.serreExp i j) (f i)
        (f j) = 0) :
    ∀ r ∈ relators k C t, UhB.preEval k e f h r = 0 := by
  rintro r ((((((⟨i, j, rfl⟩ | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, rfl⟩) | ⟨i, j, hij, rfl⟩) |
    ⟨i, j, hij, rfl⟩) | ⟨i, j, hij, rfl⟩)
  · simp [hhh i j]
  · simp [hhe i j]
  · simp [hhf i j]
  · simp [hef i]
  · simp [hef' i j hij]
  · rw [UhB.preEval_preSerre, UhB.preEval_preE, UhB.preEval_preE, hse i j hij]
  · rw [UhB.preEval_preSerre, UhB.preEval_preF, UhB.preEval_preF, hsf i j hij]

end Lift

section Relations

variable (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : C.Component → k⟦X⟧)

/-- The element `P(H_i)` of the algebra `UhComp.ofSeries k C t`, for a power series `P` in `X` whose
coefficients are polynomials in one variable `T` over `k`: the class of the series obtained by
substituting `H_i` for `T` in every coefficient. -/
noncomputable def cartan (i : I) : (Polynomial k)⟦X⟧ →+* ofSeries k C t :=
  (mk k C t).comp (UhB.preCartan k i)

theorem K_val (i : I) : (K k C t i : ofSeries k C t) =
    cartan k C t i ((exp (Polynomial k)).subst (UhB.cartanArg k (C.d i • t (C.component i)))) :=
  rfl

theorem K_inv_val (i : I) : ((K k C t i)⁻¹ : (ofSeries k C t)ˣ) =
    cartan k C t i ((exp (Polynomial k)).subst (-UhB.cartanArg k (C.d i • t (C.component i)))) :=
  rfl

theorem H_mul_H (i j : I) : H k C t i * H k C t j = H k C t j * H k C t i := by
  rw [← sub_eq_zero]
  have h := mk_eq_zero_of_mem_relators k C t (r := UhB.preH k i * UhB.preH k j - UhB.preH k j *
      UhB.preH k i)
    (Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl ⟨i, j, rfl⟩)
  simp only [map_sub, map_mul] at h
  exact h

theorem H_mul_E_sub (i j : I) :
    H k C t i * E k C t j - E k C t j * H k C t i = C.cartan i j • E k C t j := by
  rw [← sub_eq_zero]
  have h := mk_eq_zero_of_mem_relators k C t
    (r := UhB.preH k i * UhB.preE k j - UhB.preE k j * UhB.preH k i - C.cartan i j • UhB.preE k j)
    (Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨i, j, rfl⟩)
  simp only [map_sub, map_mul, map_zsmul] at h
  exact h

theorem H_mul_F_sub (i j : I) :
    H k C t i * F k C t j - F k C t j * H k C t i = -(C.cartan i j • F k C t j) := by
  rw [← sub_eq_zero, sub_neg_eq_add]
  have h := mk_eq_zero_of_mem_relators k C t
    (r := UhB.preH k i * UhB.preF k j - UhB.preF k j * UhB.preH k i + C.cartan i j • UhB.preF k j)
    (Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨i, j, rfl⟩)
  simp only [map_sub, map_add, map_mul, map_zsmul] at h
  exact h

theorem E_mul_F_sub (i : I) :
    E k C t i * F k C t i - F k C t i * E k C t i =
      cartan k C t i (UhB.cartanSeries k (C.d i • t (C.component i))) := by
  rw [← sub_eq_zero]
  have h := mk_eq_zero_of_mem_relators k C t
    (r := UhB.preE k i * UhB.preF k i - UhB.preF k i * UhB.preE k i - UhB.preCartan k i
        (UhB.cartanSeries k (C.d i • t (C.component i))))
    (Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨i, rfl⟩)
  simp only [map_sub, map_mul] at h
  exact h

theorem E_mul_F_of_ne {i j : I} (hij : i ≠ j) :
    E k C t i * F k C t j = F k C t j * E k C t i := by
  rw [← sub_eq_zero]
  have h := mk_eq_zero_of_mem_relators k C t (r := UhB.preE k i * UhB.preF k j - UhB.preF k j *
      UhB.preE k i)
    (Or.inl <| Or.inl <| Or.inr ⟨i, j, hij, rfl⟩)
  simp only [map_sub, map_mul] at h
  exact h

theorem mk_preSerre (i j : I) (x y : UhB.Pre k I) :
    mk k C t (UhB.preSerre k (t (C.component i)) C i j x y) =
      qSerre k⟦X⟧ (UhB.q k (t (C.component i)) ^ C.d i) (C.serreExp i j) (mk k C t x) (mk k C t y)
          := by
  rw [UhB.preSerre, qSerre, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mk_preScalar_mul, map_mul, map_mul, map_pow, map_pow]

theorem qSerre_E {i j : I} (hij : i ≠ j) :
    qSerre k⟦X⟧ (UhB.q k (t (C.component i)) ^ C.d i) (C.serreExp i j) (E k C t i) (E k C t j) = 0
        := by
  have h := mk_eq_zero_of_mem_relators k C t (r := UhB.preSerre k (t (C.component i)) C i j
      (UhB.preE k i) (UhB.preE k j))
    (Or.inl <| Or.inr ⟨i, j, hij, rfl⟩)
  rwa [mk_preSerre] at h

theorem qSerre_F {i j : I} (hij : i ≠ j) :
    qSerre k⟦X⟧ (UhB.q k (t (C.component i)) ^ C.d i) (C.serreExp i j) (F k C t i) (F k C t j) = 0
        := by
  have h := mk_eq_zero_of_mem_relators k C t (r := UhB.preSerre k (t (C.component i)) C i j
      (UhB.preF k i) (UhB.preF k j))
    (Or.inr ⟨i, j, hij, rfl⟩)
  rwa [mk_preSerre] at h

variable {k C t}

/-- An algebra homomorphism from the algebra `UhComp.ofSeries k C t` to a complete algebra sends
`P(H_i)` to the value of `P` at the image of `H_i`. -/
theorem map_cartan {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] (φ : ofSeries k C t →ₐ[k⟦X⟧] B) (i : I)
    (P : (Polynomial k)⟦X⟧) : φ (cartan k C t i P) = UhB.cartanEval k (φ (H k C t i)) P := by
  have key : (φ : ofSeries k C t →+* B).comp (cartan k C t i) =
      UhB.cartanEval k (φ (H k C t i)) := by
    refine Hadic.ringHom_ext_of_C_of_isHausdorff (X : k⟦X⟧) _ _ ?_ (Hadic.seriesEval_X _ _)
      fun p => ?_
    · rw [RingHom.comp_apply, cartan, RingHom.comp_apply, UhB.preCartan, map_X, mk_X,
        RingHom.coe_coe, map_smul, map_one]
    · rw [UhB.cartanEval, Hadic.seriesEval_C]
      have h2 : ((φ : ofSeries k C t →+* B).comp (cartan k C t i)).comp (PowerSeries.C) =
          UhB.polyHom k (φ (H k C t i)) := by
        refine Polynomial.ringHom_ext (fun c => ?_) ?_
        · simp only [RingHom.comp_apply, cartan, UhB.preCartan, PowerSeries.map_C, UhB.polyHom_C]
          have h1 : mk k C t (PowerSeries.C ((Polynomial.aeval
              (FreeAlgebra.ι k (Sum.inr (Sum.inr i) : I ⊕ I ⊕ I))).toRingHom (Polynomial.C c))) =
              algebraMap k⟦X⟧ (ofSeries k C t) (PowerSeries.C c) := by
            change _ = mk k C t (UhB.preScalar k (PowerSeries.C c))
            rw [UhB.preScalar, PowerSeries.map_C]
            simp [Polynomial.aeval_C]
          rw [h1, RingHom.coe_coe, AlgHom.commutes]
        · simp only [RingHom.comp_apply, cartan, UhB.preCartan, PowerSeries.map_C, UhB.polyHom_X]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
          rfl
      exact congrArg (fun g : Polynomial k →+* B => g p) h2
  exact congrArg (fun g : (Polynomial k)⟦X⟧ →+* B => g P) key

/-- The element `P(H_i)` is the value of the series `P` at `H_i`. -/
theorem cartan_eq_cartanEval (i : I) (P : (Polynomial k)⟦X⟧) :
    cartan k C t i P = UhB.cartanEval k (H k C t i) P :=
  map_cartan (AlgHom.id k⟦X⟧ (ofSeries k C t)) i P

end Relations


end UhComp.ofSeries

end QuantumGroup
