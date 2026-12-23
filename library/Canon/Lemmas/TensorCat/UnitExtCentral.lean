/-
The classes `a ⊗ id` are graded-central in the self-extensions of an object.
-/
import Canon.Lemmas.RingTheory.ExtAlgebra.Interchange
import Canon.Lemmas.Algebra.Homology.ExtAlgebraFunctorial
import Canon.TensorCat.UnitExt

/-!
# The image of the Ext algebra of the unit object is graded-central

In an abelian monoidal category with exact tensor product and enough projectives the classes
`a ⊗ id_X`, for `a` in `Ext^i(1, 1)`, commute with every class `v` in `Ext^j(X, Y)` up to
`(-1) ^ (i * j)`, by the interchange law; on the unit object `a ⊗ id` is `a` itself.

## Main results

* `TensorCat.unitExtAction_mul_of`: the image of `φ_X` is graded-central.
* `TensorCat.unitExtAction_unit`: `φ_1` is the identity.
* `TensorCat.unit_of_mul_of_comm`: `Ext^•(1, 1)` is graded-commutative.
-/

noncomputable section

universe w t v u

open CategoryTheory MonoidalCategory Abelian Limits

namespace TensorCat

section Exact

variable (k : Type t) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasExt.{w} C]
  [EnoughProjectives C] [∀ X : C, PreservesFiniteLimits (tensorRight X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [∀ X : C, PreservesFiniteLimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]

omit [MonoidalLinear k C] in
/-- A class tensored on the right commutes with the class of a short exact sequence tensored on
the left up to the sign of the degree. -/
theorem mapExactFunctor_comp_tensorLeft_extClass {S : ShortComplex C} (hS : S.ShortExact) {i : ℕ}
    {X Y : C} (α : Ext X Y i) :
    (α.mapExactFunctor (tensorRight S.X₃)).comp (hS.map_of_exact (tensorLeft Y)).extClass rfl =
      (-1 : k) ^ i • (hS.map_of_exact (tensorLeft X)).extClass.comp
        (α.mapExactFunctor (tensorRight S.X₁)) (add_comm 1 i) := by
  induction i generalizing X with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 α
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, pow_zero, one_smul]
    exact (ShortComplex.ShortExact.extClass_naturality (hS.map_of_exact (tensorLeft X))
      (hS.map_of_exact (tensorLeft Y))
      { τ₁ := f ▷ S.X₁
        τ₂ := f ▷ S.X₂
        τ₃ := f ▷ S.X₃
        comm₁₂ := (whisker_exchange f S.f).symm
        comm₂₃ := (whisker_exchange f S.g).symm }).symm
  | succ i ih =>
    obtain ⟨L, P, f, g, w, hT, α', -, rfl⟩ := Ext.exists_extClass_comp α
    have key : ∀ {T : ShortComplex C} (hT : T.ShortExact) (β : Ext T.X₁ Y i),
        ((hT.extClass.comp β (add_comm 1 i)).mapExactFunctor (tensorRight S.X₃)).comp
            (hS.map_of_exact (tensorLeft Y)).extClass rfl =
          (-1 : k) ^ (i + 1) • (hS.map_of_exact (tensorLeft T.X₃)).extClass.comp
              ((hT.extClass.comp β (add_comm 1 i)).mapExactFunctor (tensorRight S.X₁))
              (add_comm 1 (i + 1)) := by
      intro T hT β
      have hsq : (hT.extClass.mapExactFunctor (tensorRight S.X₃)).comp
            (hS.map_of_exact (tensorLeft T.X₁)).extClass (rfl : 1 + 1 = 2) =
          -(hS.map_of_exact (tensorLeft T.X₃)).extClass.comp
            (hT.extClass.mapExactFunctor (tensorRight S.X₁)) (rfl : 1 + 1 = 2) := by
        rw [Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass]
        exact ShortComplex.ShortExact.extClass_comp_extClass_eq_neg
          (r₁ := S.map (tensorLeft T.X₁)) (r₂ := S.map (tensorLeft T.X₂))
          (r₃ := S.map (tensorLeft T.X₃))
          { τ₁ := T.f ▷ S.X₁
            τ₂ := T.f ▷ S.X₂
            τ₃ := T.f ▷ S.X₃
            comm₁₂ := (whisker_exchange T.f S.f).symm
            comm₂₃ := (whisker_exchange T.f S.g).symm }
          { τ₁ := T.g ▷ S.X₁
            τ₂ := T.g ▷ S.X₂
            τ₃ := T.g ▷ S.X₃
            comm₁₂ := (whisker_exchange T.g S.f).symm
            comm₂₃ := (whisker_exchange T.g S.g).symm }
          (hS.map_of_exact _) (hS.map_of_exact _) (hS.map_of_exact _)
          (T.map (tensorRight S.X₁)).zero (T.map (tensorRight S.X₂)).zero
          (T.map (tensorRight S.X₃)).zero
          (hT.map_of_exact (tensorRight S.X₁)) (hT.map_of_exact (tensorRight S.X₃))
      rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, pow_succ, mul_neg, mul_one]
      exact Bialgebra.comp_square (ih β) hsq
    exact key hT α'

/-- The classes `a ⊗ id` commute with every class up to the sign of the degrees. -/
theorem mapToComponent_tensorRight_comp_comm {i : ℕ} (a : Ext (𝟙_ C) (𝟙_ C) i) {j : ℕ} {X Y : C}
    (v : Ext X Y j) :
    (ExtAlgebra.mapToComponent k (tensorRight X) (λ_ X) i a).comp v rfl =
      (-1 : k) ^ (i * j) • v.comp
        (ExtAlgebra.mapToComponent k (tensorRight Y) (λ_ Y) i a) (add_comm j i) := by
  simp only [ExtAlgebra.mapToComponent_apply]
  induction j generalizing X with
  | zero =>
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective X Y).2 v
    have hτ : (a.mapExactFunctor (tensorRight X)).comp (Ext.mk₀ (𝟙_ C ◁ g)) (add_zero i) =
        (Ext.mk₀ (𝟙_ C ◁ g)).comp (a.mapExactFunctor (tensorRight Y)) (zero_add i) :=
      Ext.mapExactFunctor_natTrans (F := tensorRight X) (G := tensorRight Y)
        { app := fun W => W ◁ g, naturality := fun _ _ f => (whisker_exchange f g).symm } a
    rw [mul_zero, pow_zero, one_smul]
    calc ((Ext.mk₀ (λ_ X).inv).comp ((a.mapExactFunctor (tensorRight X)).comp
            (Ext.mk₀ (λ_ X).hom) (add_zero i)) (zero_add i)).comp (Ext.mk₀ g) (add_zero i)
        = (Ext.mk₀ (λ_ X).inv).comp ((a.mapExactFunctor (tensorRight X)).comp
            (Ext.mk₀ ((λ_ X).hom ≫ g)) (add_zero i)) (zero_add i) := by
          rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
            Ext.mk₀_comp_mk₀]
      _ = (Ext.mk₀ (λ_ X).inv).comp (((a.mapExactFunctor (tensorRight X)).comp
            (Ext.mk₀ (𝟙_ C ◁ g)) (add_zero i)).comp (Ext.mk₀ (λ_ Y).hom) (add_zero i))
              (zero_add i) := by
          rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, leftUnitor_naturality]
      _ = (Ext.mk₀ ((λ_ X).inv ≫ 𝟙_ C ◁ g)).comp ((a.mapExactFunctor (tensorRight Y)).comp
            (Ext.mk₀ (λ_ Y).hom) (add_zero i)) (zero_add i) := by
          rw [hτ, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc]
      _ = _ := by
          rw [← leftUnitor_inv_naturality, Ext.mk₀_comp_mk₀_assoc]
  | succ j ih =>
    obtain ⟨L, P, f, g, w, hS, v', -, rfl⟩ := Ext.exists_extClass_comp v
    have key : ∀ {S : ShortComplex C} (hS : S.ShortExact) (β : Ext S.X₁ Y j),
        ((Ext.mk₀ (λ_ S.X₃).inv).comp
              ((a.mapExactFunctor (tensorRight S.X₃)).comp
                (Ext.mk₀ (λ_ S.X₃).hom) (add_zero i)) (zero_add i)).comp
            (hS.extClass.comp β (add_comm 1 j)) rfl =
          (-1 : k) ^ (i * (j + 1)) • (hS.extClass.comp β (add_comm 1 j)).comp
            ((Ext.mk₀ (λ_ Y).inv).comp
              ((a.mapExactFunctor (tensorRight Y)).comp
                (Ext.mk₀ (λ_ Y).hom) (add_zero i)) (zero_add i))
            (add_comm (j + 1) i) := by
      intro S hS β
      have h₁ : (hS.map_of_exact (tensorLeft (𝟙_ C))).extClass.comp
            (Ext.mk₀ (λ_ S.X₁).hom) (add_zero 1) =
          (Ext.mk₀ (λ_ S.X₃).hom).comp hS.extClass (zero_add 1) :=
        ShortComplex.ShortExact.extClass_naturality (hS.map_of_exact (tensorLeft (𝟙_ C))) hS
          { τ₁ := (λ_ S.X₁).hom
            τ₂ := (λ_ S.X₂).hom
            τ₃ := (λ_ S.X₃).hom
            comm₁₂ := (leftUnitor_naturality S.f).symm
            comm₂₃ := (leftUnitor_naturality S.g).symm }
      have h₃ : ((Ext.mk₀ (λ_ S.X₃).inv).comp
              ((a.mapExactFunctor (tensorRight S.X₃)).comp
                (Ext.mk₀ (λ_ S.X₃).hom) (add_zero i)) (zero_add i)).comp
            hS.extClass rfl =
          (-1 : k) ^ i • hS.extClass.comp
            ((Ext.mk₀ (λ_ S.X₁).inv).comp
              ((a.mapExactFunctor (tensorRight S.X₁)).comp
                (Ext.mk₀ (λ_ S.X₁).hom) (add_zero i)) (zero_add i))
            (add_comm 1 i) :=
        Bialgebra.conj_square _ _ h₁ (mapExactFunctor_comp_tensorLeft_extClass k hS a)
      rw [← Ext.comp_assoc (a₁ := i) (a₂ := 1) (a₃ := j) (a₁₂ := i + 1) (a₂₃ := j + 1)
          (a := i + (j + 1)) _ _ _ rfl (add_comm 1 j) (by lia), h₃, Ext.smul_comp,
        Ext.comp_assoc (a₁ := 1) (a₂ := i) (a₃ := j) (a₁₂ := i + 1) (a₂₃ := i + j)
          (a := i + (j + 1)) _ _ _ (add_comm 1 i) rfl (by lia), ih β, Ext.comp_smul, smul_smul,
        ← pow_add, ← Ext.comp_assoc (a₁ := 1) (a₂ := j) (a₃ := i) (a₁₂ := j + 1)
          (a₂₃ := i + j) (a := i + (j + 1)) _ _ _ (add_comm 1 j) (add_comm j i) (by lia),
        Nat.mul_succ, add_comm i (i * j)]
    exact key hS v'

end Exact

section Multitensor

variable (k : Type t) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C] [HasExt.{w} C]

omit [MonoidalCategory C] in
/-- Two names of the degree of a composite give the same element of the Yoneda algebra. -/
theorem extAlgebra_of_comp_congr {X Z : C} {p q n n' : ℕ} (f : Ext X Z p) (g : Ext Z X q)
    (h : p + q = n) (h' : p + q = n') :
    ExtAlgebra.of n (f.comp g h) = ExtAlgebra.of n' (f.comp g h') := by
  subst h
  subst h'
  rfl

include k in
omit [HasExt.{w} C] in
/-- In a multitensor category the tensor product with a fixed object on the left is exact. -/
theorem preservesFiniteLimits_and_colimits_tensorLeft (X : C) :
    PreservesFiniteLimits (tensorLeft X) ∧ PreservesFiniteColimits (tensorLeft X) := by
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  exact ⟨preservesFiniteLimits_tensorLeft_of_hasRightDual X,
    preservesFiniteColimits_tensorLeft_of_hasLeftDual X⟩

variable [EnoughProjectives C]

/-- **The image of the Ext algebra of the unit object in `Ext^•(X, X)` is graded-central.** -/
theorem unitExtAction_mul_of (X : C) {i j : ℕ} (a : Ext (𝟙_ C) (𝟙_ C) i) (v : Ext X X j) :
    unitExtAction k X (ExtAlgebra.of i a) * ExtAlgebra.of j v =
      (-1 : k) ^ (i * j) • (ExtAlgebra.of j v * unitExtAction k X (ExtAlgebra.of i a)) := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have := fun X : C => (preservesFiniteLimits_and_colimits_tensorRight k X).1
  have := fun X : C => (preservesFiniteLimits_and_colimits_tensorRight k X).2
  have := fun X : C => (preservesFiniteLimits_and_colimits_tensorLeft k X).1
  have := fun X : C => (preservesFiniteLimits_and_colimits_tensorLeft k X).2
  rw [show unitExtAction k X (ExtAlgebra.of i a) = ExtAlgebra.of i
      (ExtAlgebra.mapToComponent k (tensorRight X) (λ_ X) i a) from
        ExtAlgebra.mapTo_of k (tensorRight X) (λ_ X) i a,
    ExtAlgebra.of_mul_of, ExtAlgebra.of_mul_of,
    extAlgebra_of_comp_congr _ _ (add_comm i j) rfl, mapToComponent_tensorRight_comp_comm]
  rw [show ∀ (n : ℕ) (r : k) (f : Ext X X n), ExtAlgebra.of n (r • f) = r • ExtAlgebra.of n f from
    fun n r f => DirectSum.of_smul k n r f, smul_smul, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_smul]

/-- On the unit object `φ` is the identity. -/
theorem unitExtAction_unit :
    unitExtAction k (𝟙_ C) = AlgHom.id k (ExtAlgebra (𝟙_ C)) := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have := (preservesFiniteLimits_and_colimits_tensorRight k (𝟙_ C)).1
  have := (preservesFiniteLimits_and_colimits_tensorRight k (𝟙_ C)).2
  refine ExtAlgebra.algHom_ext k fun n a => ?_
  refine (ExtAlgebra.mapTo_of k (tensorRight (𝟙_ C)) (λ_ (𝟙_ C)) n a).trans ?_
  have h := Ext.mapExactFunctor_natTrans (rightUnitorNatIso C).hom a
  rw [Ext.mapExactFunctor_id] at h
  refine congrArg (ExtAlgebra.of n) ?_
  rw [unitors_equal]
  refine (congrArg (fun z => (Ext.mk₀ (λ_ (𝟙_ C)).inv).comp z (zero_add n)) h).trans ?_
  rw [Ext.mk₀_comp_mk₀_assoc, rightUnitorNatIso_hom_app, ← unitors_equal, Iso.inv_hom_id,
    Ext.mk₀_id_comp]

/-- **The Ext algebra of the unit object is graded-commutative.** -/
theorem unit_of_mul_of_comm {i j : ℕ} (a : Ext (𝟙_ C) (𝟙_ C) i) (b : Ext (𝟙_ C) (𝟙_ C) j) :
    ExtAlgebra.of i a * ExtAlgebra.of j b =
      (-1 : k) ^ (i * j) • (ExtAlgebra.of j b * ExtAlgebra.of i a) := by
  have h := unitExtAction_mul_of k (𝟙_ C) a b
  rwa [unitExtAction_unit, AlgHom.id_apply] at h

end Multitensor

end TensorCat

end
