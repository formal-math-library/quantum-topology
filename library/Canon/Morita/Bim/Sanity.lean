import Canon.Morita.Bim
import Canon.Lemmas.Morita.Alg2
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the bicategory `Bim` of rings and bimodules

The objects of `Bim` are the rings, and the ring with two elements is one of them.  An abelian
group with commuting actions of a ring `R` on the left and of a ring `S` on the right is a
1-morphism from `R` to `S`, and the 2-morphisms are exactly the additive maps that commute with
both actions.  The identity 1-morphism of `R` is `R` with its two multiplications, the composite
of two 1-morphisms is the tensor product over the middle ring with its universal property, and
the constraints are the canonical maps on pure tensors.  The 2-morphisms of the identity
1-morphism of `R` are the multiplications by the central elements of `R`: there are exactly two
of them for the ring with two elements, and on the product of two copies of the integers the
exchange of the factors is additive and is not one of them.  A
1-morphism from the integers to the integers is an abelian group, and every 1-morphism from the
ring with two elements to the ring with three elements is zero.
-/

namespace Morita.BimSanity

open CategoryTheory Bicategory MulOpposite Bimodule

attribute [local instance 10000] Morita.BimoduleCat.instModule

/-- Some 1-morphism of `Bim` has a non-zero element `x` with `x + x = 0`: the ring with two
elements is an object, so the objects are all the rings and not only the algebras over a field
of characteristic zero. -/
theorem exists_two_torsion : ∃ (A B : Bim) (M : A ⟶ B) (x : M.carrier), x ≠ 0 ∧ x + x = 0 :=
  ⟨Bim.of (ZMod 2), Bim.of (ZMod 2), 𝟙 _, (1 : ZMod 2), show (1 : ZMod 2) ≠ 0 by decide,
    show (1 : ZMod 2) + 1 = 0 by decide⟩

/-- Every object of `Bim` is the object of a ring. -/
theorem exists_eq_of (A : Bim) : ∃ (R : Type) (_ : Ring R), A = Bim.of R := by
  cases A with
  | mk R =>
    rename_i hR hA
    exact ⟨R, hR, congrArg (fun h : Algebra ℤ R => (@Alg2.mk ℤ _ R hR h : Bim))
      (Subsingleton.elim _ _)⟩

section

variable (R S T U : Type) [Ring R] [Ring S] [Ring T] [Ring U]

/-- An abelian group `X` with a left action of `R` and a right action of `S` that commute is a
1-morphism from `R` to `S`. -/
theorem exists_hom_of_module (X : Type) [AddCommGroup X] [Module R X] [Module Sᵐᵒᵖ X]
    [SMulCommClass R Sᵐᵒᵖ X] :
    ∃ (M : Bim.of R ⟶ Bim.of S) (e : M.carrier ≃+ X),
      (∀ (r : R) (x : M.carrier), e (M.str.lsmul r x) = r • e x) ∧
        ∀ (s : S) (x : M.carrier), e (M.str.rsmul (op s) x) = op s • e x :=
  ⟨BimoduleCat.of ⟨Algebra.lsmul ℤ ℤ X, Algebra.lsmul ℤ ℤ X, fun r s x => smul_comm r s x⟩,
    AddEquiv.refl X, fun _ _ => rfl, fun _ _ => rfl⟩

variable {R S T U}

/-- The 2-morphisms between two 1-morphisms from `R` to `S` are the additive maps that commute
with the left actions of `R` and with the right actions of `S`. -/
theorem exists_hom₂_iff {M N : Bim.of R ⟶ Bim.of S} (f : M.carrier →+ N.carrier) :
    (∃ g : M ⟶ N, ∀ x, g x = f x) ↔
      (∀ (r : R) (x : M.carrier), f (M.str.lsmul r x) = N.str.lsmul r (f x)) ∧
        ∀ (s : Sᵐᵒᵖ) (x : M.carrier), f (M.str.rsmul s x) = N.str.rsmul s (f x) := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨fun r x => ?_, fun s x => ?_⟩
    · rw [← hg, ← hg]
      exact BimoduleCat.Hom.map_lsmul g r x
    · rw [← hg, ← hg]
      exact BimoduleCat.Hom.map_rsmul g s x
  · rintro ⟨hl, hr⟩
    exact ⟨BimoduleCat.Hom.mk' ⟨⟨f, f.map_add⟩, fun n x => by
      simpa using map_intCast_smul f ℤ ℤ n x⟩ ⟨hl, hr⟩, fun _ => rfl⟩

/-- Two 2-morphisms with the same values are equal. -/
theorem hom₂_ext {M N : Bim.of R ⟶ Bim.of S} {f g : M ⟶ N} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- The identity 1-morphism of `R` is `R` with left and right multiplication. -/
theorem id_lsmul_rsmul (a b x : R) :
    (𝟙 (Bim.of R) : Bim.of R ⟶ Bim.of R).str.lsmul a
      ((𝟙 (Bim.of R) : Bim.of R ⟶ Bim.of R).str.rsmul (op b) x) = a * x * b :=
  (mul_assoc a x b).symm

/-- In the composite of two 1-morphisms the middle ring moves across the tensor sign, and the
outer rings act on the outer factors. -/
theorem comp_tmul (M : Bim.of R ⟶ Bim.of S) (N : Bim.of S ⟶ Bim.of T) (r : R) (s : S) (t : T)
    (x : M.carrier) (y : N.carrier) :
    tmul M.str N.str (M.str.rsmul (op s) x) y = tmul M.str N.str x (N.str.lsmul s y) ∧
      (M ≫ N).str.lsmul r ((M ≫ N).str.rsmul (op t) (tmul M.str N.str x y)) =
        tmul M.str N.str (M.str.lsmul r x) (N.str.rsmul (op t) y) :=
  ⟨tmul_rsmul s x y, rfl⟩

/-- The composite of two 1-morphisms is their tensor product over the middle ring: an additive
map in each variable that is balanced over the middle ring factors in exactly one way through
the pure tensors. -/
theorem existsUnique_comp_lift (M : Bim.of R ⟶ Bim.of S) (N : Bim.of S ⟶ Bim.of T) (Q : Type)
    [AddCommGroup Q] (φ : M.carrier →+ N.carrier →+ Q)
    (hφ : ∀ (s : S) (x : M.carrier) (y : N.carrier),
      φ (M.str.rsmul (op s) x) y = φ x (N.str.lsmul s y)) :
    ∃! ψ : (M ≫ N).carrier →+ Q, ∀ x y, ψ (tmul M.str N.str x y) = φ x y := by
  refine ⟨(Tensor.lift (LinearMap.mk₂ ℤ (fun x y => φ x y) (fun x x' y => by simp)
    (fun n x y => by simpa using map_intCast_smul (φ.flip y) ℤ ℤ n x) (fun x y y' => by simp)
    (fun n x y => by simpa using map_intCast_smul (φ x) ℤ ℤ n y)) hφ).toAddMonoidHom,
    fun _ _ => rfl, fun ψ hψ => ?_⟩
  refine AddMonoidHom.ext fun z => ?_
  induction z using Tensor.induction_on with
  | zero => simp only [map_zero]
  | tmul x y => exact hψ x y
  | add z w hz hw => simp only [map_add, hz, hw]

/-- The left unit constraint is `a ⊗ x ↦ a · x` and the right one is `x ⊗ b ↦ x · b`. -/
theorem unitors_hom_tmul (M : Bim.of R ⟶ Bim.of S) (a : R) (b : S) (x : M.carrier) :
    (λ_ M).hom (tmul (𝟙 (Bim.of R) : Bim.of R ⟶ Bim.of R).str M.str a x) = M.str.lsmul a x ∧
      (ρ_ M).hom (tmul M.str (𝟙 (Bim.of S) : Bim.of S ⟶ Bim.of S).str x b) =
        M.str.rsmul (op b) x :=
  ⟨rfl, rfl⟩

/-- The associativity constraint is `(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)`. -/
theorem associator_hom_tmul (M : Bim.of R ⟶ Bim.of S) (N : Bim.of S ⟶ Bim.of T)
    (P : Bim.of T ⟶ Bim.of U) (x : M.carrier) (y : N.carrier) (z : P.carrier) :
    (α_ M N P).hom (tmul (M ≫ N).str P.str (tmul M.str N.str x y) z) =
      tmul M.str (N ≫ P).str x (tmul N.str P.str y z) :=
  rfl

/-- A 2-morphism `f` from the identity 1-morphism of `R` to itself is the multiplication by
`f 1`, and `f 1` is central. -/
theorem end_id (f : (𝟙 (Bim.of R) : Bim.of R ⟶ Bim.of R) ⟶ 𝟙 (Bim.of R)) :
    f (1 : R) ∈ Subring.center R ∧ ∀ x : R, f x = f (1 : R) * x := by
  have hl : ∀ a x : R, f (a * x) = a * f x := fun a x => BimoduleCat.Hom.map_lsmul f a x
  have hr : ∀ b x : R, f (x * b) = f x * b := fun b x => BimoduleCat.Hom.map_rsmul f (op b) x
  refine ⟨Subring.mem_center_iff.2 fun b => ?_, fun x => ?_⟩
  · rw [← hl, ← hr, mul_one, one_mul]
  · rw [← hr, one_mul]

/-- Every central element `z` of `R` is the value at `1` of a 2-morphism from the identity
1-morphism of `R` to itself: these 2-morphisms are the centre of `R`. -/
theorem exists_end_id (z : R) (hz : z ∈ Subring.center R) :
    ∃ f : (𝟙 (Bim.of R) : Bim.of R ⟶ Bim.of R) ⟶ 𝟙 (Bim.of R), f (1 : R) = z := by
  rw [Subring.mem_center_iff] at hz
  refine ⟨BimoduleCat.Hom.mk' (LinearMap.mulLeft ℤ z) ⟨fun a x => ?_, fun b x => ?_⟩,
    mul_one z⟩
  · change z * (a * x) = a * (z * x)
    rw [← mul_assoc, ← hz a, mul_assoc]
  · change z * (x * b.unop) = z * x * b.unop
    rw [mul_assoc]

end

/-- The identity 1-morphism of some object of `Bim` has exactly two 2-morphisms to itself: for
the ring with two elements they are its two elements, all central.  Over a field of
characteristic zero no algebra has this property. -/
theorem exists_card_end_id_eq_two : ∃ A : Bim, Nat.card ((𝟙 A : A ⟶ A) ⟶ 𝟙 A) = 2 := by
  refine ⟨Bim.of (ZMod 2), ?_⟩
  have hb : Function.Bijective
      (fun f : (𝟙 (Bim.of (ZMod 2)) : Bim.of (ZMod 2) ⟶ Bim.of (ZMod 2)) ⟶ 𝟙 (Bim.of (ZMod 2)) =>
        f (1 : ZMod 2)) := by
    refine ⟨fun f g h => hom₂_ext fun x => ?_, fun z => ?_⟩
    · rw [(end_id f).2 x, (end_id g).2 x]
      exact congrArg (fun y : ZMod 2 => y * (x : ZMod 2)) h
    · exact exists_end_id (R := ZMod 2) z
        (Subring.mem_center_iff.2 fun g : ZMod 2 => mul_comm g (z : ZMod 2))
  rw [Nat.card_congr (Equiv.ofBijective _ hb)]
  exact Nat.card_zmod 2

/-- The exchange of the two factors of the product of two copies of the integers is additive
and is not a 2-morphism of the identity 1-morphism: it does not commute with the actions. -/
theorem not_exists_end_id_swap :
    ¬ ∃ f : (𝟙 (Bim.of (ℤ × ℤ)) : Bim.of (ℤ × ℤ) ⟶ Bim.of (ℤ × ℤ)) ⟶ 𝟙 (Bim.of (ℤ × ℤ)),
      ∀ x : ℤ × ℤ, f x = x.swap := by
  rintro ⟨f, hf⟩
  have h := (end_id f).2 (1, 0)
  rw [hf, hf] at h
  exact absurd (congrArg Prod.fst h) (by decide)

/-- On a 1-morphism from the integers to the integers both actions are the multiplication by
integers of its abelian group: such a 1-morphism is an abelian group. -/
theorem end_int_lsmul_rsmul (M : Bim.of ℤ ⟶ Bim.of ℤ) (n : ℤ) (x : M.carrier) :
    M.str.lsmul n x = n • x ∧ M.str.rsmul (op n) x = n • x := by
  have h₁ : M.str.lsmul n = (n : Module.End ℤ M.carrier) := by
    simp
  have e : ((n : ℤ) : ℤᵐᵒᵖ) = op n := by
    rw [← MulOpposite.op_intCast, Int.cast_id]
  have h₂ : M.str.rsmul (op n) = (n : Module.End ℤ M.carrier) := by
    rw [← e, map_intCast]
  rw [h₁, h₂]
  exact ⟨Module.End.intCast_apply n x, Module.End.intCast_apply n x⟩

/-- Every 1-morphism from the ring with two elements to the ring with three elements is zero:
the 1-morphisms are bimodules, on which both rings act. -/
theorem eq_zero_of_hom_zmod_two_zmod_three (M : Bim.of (ZMod 2) ⟶ Bim.of (ZMod 3))
    (x : M.carrier) : x = 0 := by
  have h2 : (2 : ℤ) • x = 0 := by
    have h := map_intCast M.str.lsmul 2
    rw [show ((2 : ℤ) : ZMod 2) = 0 by decide, map_zero] at h
    rw [← Module.End.intCast_apply (R := ℤ) 2 x, ← h]
    rfl
  have h3 : (3 : ℤ) • x = 0 := by
    have h := map_intCast M.str.rsmul 3
    rw [show ((3 : ℤ) : (ZMod 3)ᵐᵒᵖ) = 0 by decide, map_zero] at h
    rw [← Module.End.intCast_apply (R := ℤ) 3 x, ← h]
    rfl
  have h : x = (3 : ℤ) • x - (2 : ℤ) • x := by
    rw [sub_eq_add_neg, ← sub_zsmul]
    norm_num
  rw [h, h2, h3, sub_zero]

end Morita.BimSanity
