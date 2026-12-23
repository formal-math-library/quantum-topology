import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Simple modules over a finite product of rings

A simple module over a finite product `∀ i, B i` of rings is a simple module over exactly one
factor `B i`, on which the product acts through its `i`-th projection. Hence the isomorphism
classes of simple modules over the product are the disjoint union of the isomorphism classes of
simple modules over the factors (`ModuleCat.exists_equiv_sigma_simple`).
-/

universe u

open CategoryTheory

namespace ModuleCat

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ι → Type u} [∀ i, Ring (B i)]

section Idempotents

variable {M : Type u} [AddCommGroup M] [Module (∀ i, B i) M]

omit [Fintype ι] in
/-- Multiplying by the `i`-th idempotent of a product keeps the `i`-th coordinate only. -/
theorem mul_single_one (b : ∀ i, B i) (i : ι) :
    b * Pi.single i 1 = Pi.single i (b i) := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [Pi.mul_apply, Pi.single_eq_same, Pi.single_eq_same, mul_one]
  · rw [Pi.mul_apply, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, mul_zero]

omit [Fintype ι] in
/-- The idempotents of a product are central. -/
theorem single_one_mul (b : ∀ i, B i) (i : ι) :
    Pi.single i 1 * b = Pi.single i (b i) := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [Pi.mul_apply, Pi.single_eq_same, Pi.single_eq_same, one_mul]
  · rw [Pi.mul_apply, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, zero_mul]

/-- On a simple module over a finite product of rings one of the idempotents `e_i` acts as the
identity. -/
theorem exists_single_one_smul [IsSimpleModule (∀ i, B i) M] :
    ∃ i, ∀ m : M, (Pi.single i 1 : ∀ i, B i) • m = m := by
  have hM : Nontrivial M := IsSimpleModule.nontrivial (∀ i, B i) M
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  obtain ⟨i, hi⟩ : ∃ i, (Pi.single i 1 : ∀ i, B i) • m₀ ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine hm₀ ?_
    rw [← one_smul (∀ i, B i) m₀, ← Finset.univ_sum_single (1 : ∀ i, B i),
      Finset.sum_smul]
    exact Finset.sum_eq_zero fun i _ => hall i
  let f : M →ₗ[∀ i, B i] M :=
    { toFun := fun m => (Pi.single i 1 : ∀ i, B i) • m
      map_add' := smul_add _
      map_smul' := fun b m => by
        rw [RingHom.id_apply, ← mul_smul, ← mul_smul, single_one_mul, mul_single_one] }
  have hf : Function.Injective f :=
    f.injective_or_eq_zero.resolve_right fun h => hi (by
      have h0 : f m₀ = 0 := by rw [h, LinearMap.zero_apply]
      exact h0)
  refine ⟨i, fun m => hf ?_⟩
  have hidem : (Pi.single i 1 : ∀ i, B i) • (Pi.single i 1 : ∀ i, B i) • m =
      (Pi.single i 1 : ∀ i, B i) • m := by
    rw [← mul_smul, mul_single_one, Pi.single_eq_same]
  exact hidem

omit [Fintype ι] in
/-- If the idempotent `e_i` acts as the identity, the product acts through its `i`-th
coordinate. -/
theorem smul_eq_single_smul {i : ι} (h : ∀ m : M, (Pi.single i 1 : ∀ i, B i) • m = m)
    (b : ∀ i, B i) (m : M) : b • m = (Pi.single i (b i) : ∀ i, B i) • m := by
  conv_lhs => rw [← h m]
  rw [← mul_smul, mul_single_one]

/-- The action of the factor `B i` on a module over the product on which the idempotent `e_i`
acts as the identity. -/
@[reducible]
def moduleOfSingle (i : ι) (h : ∀ m : M, (Pi.single i 1 : ∀ i, B i) • m = m) :
    Module (B i) M where
  smul c m := (Pi.single i c : ∀ i, B i) • m
  one_smul := h
  mul_smul c d m := by
    show (Pi.single i (c * d) : ∀ i, B i) • m =
      (Pi.single i c : ∀ i, B i) • (Pi.single i d : ∀ i, B i) • m
    rw [Pi.single_mul, mul_smul]
  smul_zero c := smul_zero _
  smul_add c := smul_add _
  add_smul c d m := by
    show (Pi.single i (c + d) : ∀ i, B i) • m = _
    rw [Pi.single_add, add_smul]
    rfl
  zero_smul m := by
    show (Pi.single i (0 : B i) : ∀ i, B i) • m = 0
    rw [Pi.single_zero, zero_smul]

end Idempotents

/-- The projection of a product of rings to a factor is surjective. -/
instance ringHomSurjective_evalRingHom (i : ι) : RingHomSurjective (Pi.evalRingHom B i) :=
  ⟨fun c => ⟨Pi.single i c, Pi.single_eq_same i c⟩⟩

omit [Fintype ι] in
/-- A simple module over a factor `B i` is a simple module over the product, acting through its
`i`-th projection. -/
theorem isSimpleModule_restrictScalars_evalRingHom (i : ι) (N : ModuleCat.{u} (B i))
    [hN : IsSimpleModule (B i) N] :
    IsSimpleModule (∀ i, B i) ((restrictScalars (Pi.evalRingHom B i)).obj N) :=
  (LinearMap.isSimpleModule_iff_of_bijective (σ := Pi.evalRingHom B i)
    (M := (restrictScalars (Pi.evalRingHom B i)).obj N) (N := N)
    { toFun := fun n => n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } Function.bijective_id).2 hN

variable (B) in
/-- **Simple modules over a finite product of rings.** The isomorphism classes of simple modules
over `∀ i, B i` are the disjoint union of the isomorphism classes of simple modules over the
factors: the class of a simple `B i`-module goes to its class as a module over the product, which
acts through the `i`-th projection. -/
theorem exists_equiv_sigma_simple :
    ∃ e : (Σ i, Quotient (isIsomorphicSetoid (ObjectProperty.FullSubcategory
        (C := ModuleCat.{u} (B i)) fun M => IsSimpleModule (B i) M))) ≃
      Quotient (isIsomorphicSetoid (ObjectProperty.FullSubcategory
        (C := ModuleCat.{u} (∀ i, B i)) fun M => IsSimpleModule (∀ i, B i) M)),
      ∀ (i : ι) (N : ObjectProperty.FullSubcategory
          (C := ModuleCat.{u} (B i)) fun M => IsSimpleModule (B i) M),
        ∃ hN : IsSimpleModule (∀ i, B i) ((restrictScalars (Pi.evalRingHom B i)).obj N.obj),
          e ⟨i, Quotient.mk _ N⟩ = Quotient.mk _ ⟨_, hN⟩ := by
  classical
  -- the map on representatives
  let res : ∀ i, (ObjectProperty.FullSubcategory
      (C := ModuleCat.{u} (B i)) fun M => IsSimpleModule (B i) M) →
      ObjectProperty.FullSubcategory
        (C := ModuleCat.{u} (∀ i, B i)) fun M => IsSimpleModule (∀ i, B i) M :=
    fun i N => ⟨(restrictScalars (Pi.evalRingHom B i)).obj N.obj,
      isSimpleModule_restrictScalars_evalRingHom (hN := N.property) i N.obj⟩
  let φ : (Σ i, Quotient (isIsomorphicSetoid (ObjectProperty.FullSubcategory
      (C := ModuleCat.{u} (B i)) fun M => IsSimpleModule (B i) M))) →
      Quotient (isIsomorphicSetoid (ObjectProperty.FullSubcategory
        (C := ModuleCat.{u} (∀ i, B i)) fun M => IsSimpleModule (∀ i, B i) M)) :=
    fun x => Quotient.lift (fun N => Quotient.mk _ (res x.1 N)) (by
      rintro N N' ⟨a⟩
      exact Quotient.sound ⟨ObjectProperty.isoMk _
        ((restrictScalars (Pi.evalRingHom B x.1)).mapIso ((ObjectProperty.ι _).mapIso a))⟩) x.2
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨i, x⟩ ⟨j, y⟩ hxy
      induction x using Quotient.inductionOn with
      | _ N =>
        induction y using Quotient.inductionOn with
        | _ N' =>
          obtain ⟨a⟩ := Quotient.exact hxy
          let e : (restrictScalars (Pi.evalRingHom B i)).obj N.obj ≃ₗ[∀ i, B i]
              (restrictScalars (Pi.evalRingHom B j)).obj N'.obj :=
            ((ObjectProperty.ι _).mapIso a).toLinearEquiv
          have hij : i = j := by
            by_contra hne
            have hNs : IsSimpleModule (B i) N.obj := N.property
            have hN : Nontrivial N.obj := IsSimpleModule.nontrivial (B i) N.obj
            obtain ⟨n, hn⟩ := exists_ne (0 : N.obj)
            let n' : (restrictScalars (Pi.evalRingHom B i)).obj N.obj := n
            have h1 : (Pi.single i 1 : ∀ i, B i) • n' = n' := by
              rw [restrictScalars.smul_def, Pi.evalRingHom_apply, Pi.single_eq_same]
              exact one_smul _ _
            have h2 : (Pi.single i 1 : ∀ i, B i) • e n' = 0 := by
              rw [restrictScalars.smul_def, Pi.evalRingHom_apply,
                Pi.single_eq_of_ne (Ne.symm hne)]
              exact zero_smul _ _
            have h3 : e n' = 0 := by rw [← h2, ← map_smul, h1]
            exact hn (e.map_eq_zero_iff.1 h3)
          subst hij
          refine congrArg (Sigma.mk i) (Quotient.sound ⟨ObjectProperty.isoMk _
            (LinearEquiv.toModuleIso
              { toFun := e
                invFun := e.symm
                left_inv := e.left_inv
                right_inv := e.right_inv
                map_add' := e.map_add
                map_smul' := fun c n => ?_ })⟩)
          have h := e.map_smul (Pi.single i c)
            (show (restrictScalars (Pi.evalRingHom B i)).obj N.obj from n)
          rw [restrictScalars.smul_def, restrictScalars.smul_def, Pi.evalRingHom_apply,
            Pi.single_eq_same] at h
          exact h
    · intro y
      induction y using Quotient.inductionOn with
      | _ M =>
        have hM : IsSimpleModule (∀ i, B i) M.obj := M.property
        obtain ⟨i, hi⟩ := exists_single_one_smul (B := B) (M := M.obj)
        let inst : Module (B i) M.obj := moduleOfSingle i hi
        have hs : IsSimpleModule (B i) M.obj :=
          (LinearMap.isSimpleModule_iff_of_bijective (σ := Pi.evalRingHom B i)
            (M := M.obj) (N := M.obj)
            { toFun := fun n => n
              map_add' := fun _ _ => rfl
              map_smul' := fun b m => smul_eq_single_smul hi b m } Function.bijective_id).1 hM
        let eqv : (restrictScalars (Pi.evalRingHom B i)).obj (ModuleCat.of (B i) M.obj)
            ≃ₗ[∀ i, B i] M.obj :=
          { toFun := fun n => n
            invFun := fun n => n
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun b m => (smul_eq_single_smul hi b m).symm }
        exact ⟨⟨i, Quotient.mk _ ⟨ModuleCat.of (B i) M.obj, hs⟩⟩, Quotient.sound
          ⟨ObjectProperty.isoMk _ (LinearEquiv.toModuleIso eqv)⟩⟩
  exact ⟨Equiv.ofBijective φ hφ, fun i N => ⟨_, rfl⟩⟩

section RingEquiv

variable {R S : Type u} [Ring R] [Ring S]

/-- A simple module stays simple when the scalars are restricted along an isomorphism of
rings. -/
theorem isSimpleModule_restrictScalars_ringEquiv (e : R ≃+* S) (N : ModuleCat.{u} S)
    [hN : IsSimpleModule S N] :
    IsSimpleModule R ((restrictScalars e.toRingHom).obj N) :=
  haveI : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  (LinearMap.isSimpleModule_iff_of_bijective (σ := e.toRingHom)
    (M := (restrictScalars e.toRingHom).obj N) (N := N)
    { toFun := fun n => n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } Function.bijective_id).2 hN

/-- Isomorphic rings have the same isomorphism classes of simple modules: restriction of
scalars along the isomorphism is a bijection on classes. -/
theorem exists_equiv_simple_of_ringEquiv (e : R ≃+* S) :
    ∃ f : Quotient (isIsomorphicSetoid (ObjectProperty.FullSubcategory
        (C := ModuleCat.{u} S) fun M => IsSimpleModule S M)) ≃
      Quotient (isIsomorphicSetoid (ObjectProperty.FullSubcategory
        (C := ModuleCat.{u} R) fun M => IsSimpleModule R M)),
      ∀ N : ObjectProperty.FullSubcategory (C := ModuleCat.{u} S) fun M => IsSimpleModule S M,
        ∃ hN : IsSimpleModule R ((restrictScalars e.toRingHom).obj N.obj),
          f (Quotient.mk _ N) = Quotient.mk _ ⟨_, hN⟩ := by
  let res : ∀ {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S),
      (ObjectProperty.FullSubcategory (C := ModuleCat.{u} S) fun M => IsSimpleModule S M) →
      ObjectProperty.FullSubcategory (C := ModuleCat.{u} R) fun M => IsSimpleModule R M :=
    fun e N => ⟨(restrictScalars e.toRingHom).obj N.obj,
      isSimpleModule_restrictScalars_ringEquiv (hN := N.property) e N.obj⟩
  let φ : ∀ {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S),
      Quotient (isIsomorphicSetoid (ObjectProperty.FullSubcategory
        (C := ModuleCat.{u} S) fun M => IsSimpleModule S M)) →
      Quotient (isIsomorphicSetoid (ObjectProperty.FullSubcategory
        (C := ModuleCat.{u} R) fun M => IsSimpleModule R M)) :=
    fun e => Quotient.lift (fun N => Quotient.mk _ (res e N)) (by
      rintro N N' ⟨a⟩
      exact Quotient.sound ⟨ObjectProperty.isoMk _
        ((restrictScalars e.toRingHom).mapIso ((ObjectProperty.ι _).mapIso a))⟩)
  have key : ∀ {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S)
      (x : Quotient (isIsomorphicSetoid (ObjectProperty.FullSubcategory
        (C := ModuleCat.{u} S) fun M => IsSimpleModule S M))), φ e.symm (φ e x) = x := by
    intro R S _ _ e x
    induction x using Quotient.inductionOn with
    | _ N =>
      let eqv : (restrictScalars e.symm.toRingHom).obj
          ((restrictScalars e.toRingHom).obj N.obj) ≃ₗ[S] N.obj :=
        { toFun := fun n => n
          invFun := fun n => n
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun b m => by
            show (e.toRingHom (e.symm.toRingHom b)) • (show N.obj from m) =
              b • (show N.obj from m)
            rw [RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
              RingEquiv.coe_toRingHom, RingEquiv.coe_toRingHom,
              RingEquiv.apply_symm_apply] }
      exact Quotient.sound ⟨ObjectProperty.isoMk _ (LinearEquiv.toModuleIso eqv)⟩
  exact ⟨⟨φ e, φ e.symm, key e, fun x => by simpa using key e.symm x⟩,
    fun N => ⟨_, rfl⟩⟩

end RingEquiv

end ModuleCat
