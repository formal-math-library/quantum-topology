import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Orbit
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.GroupOperators
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Equivariant objects of linear categories

An affine group acts on an algebra `B` and, compatibly, on an object of a linear category on which
`B` acts: the category contains the functions on the group with values in this object, and those on
the square of the group.  The values of such an object under linear functors are comodules.

## Main definitions and results

* `SatakeTheory.MainEquivalence.EquivariantObject`: equivariant objects.
* `SatakeTheory.MainEquivalence.EquivariantObject.action`: the action of `B` on their values.
* `SatakeTheory.MainEquivalence.EquivariantObject.exists_operators`: functionals on the functions on
  the group act on the object.
-/

noncomputable section

universe u w

open CategoryTheory Limits TensorProduct Coalgebra
open ClassicalLanglands.BunG.TwoChartTorsor (orbitAction valueAtOne)

namespace SatakeTheory.MainEquivalence

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]

/-- A map between objects on which algebras act is *semilinear* over a map of the algebras. -/
def IsSemilinear {A A' : Type*} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A'] {X X' : C}
    (f : X ⟶ X') (φ : A →ₐ[k] A') (α : A →ₐ[k] End X) (α' : A' →ₐ[k] End X') : Prop :=
  ∀ a, (α a).asHom ≫ f = f ≫ (α' (φ a)).asHom

/-- The object `X'` is a *free extension* of `X` along `f` if it is the sum of the multiples of `f`
by a basis of `H`. -/
def IsFreeExtension {X X' : C} (f : X ⟶ X') (s : H →ₐ[k] End X') : Prop :=
  ∀ (J : Type u) (b : Module.Basis J k H),
    Nonempty (IsColimit (Cofan.mk X' fun j => f ≫ (s (b j)).asHom))

/-- A free extension of `X` consists of the functions on the group with values in `X`. -/
theorem IsFreeExtension.isFunctionObject {X X' : C} {f : X ⟶ X'} {s : H →ₐ[k] End X'}
    (h : IsFreeExtension f s) : IsFunctionObject f s := by
  intro Z φ
  let b := Module.Free.chooseBasis k H
  obtain ⟨hb⟩ := h _ b
  have key (g : X' ⟶ Z) : (∀ x, f ≫ (s x).asHom ≫ g = φ x) ↔
      ∀ j, (f ≫ (s (b j)).asHom) ≫ g = φ (b j) := by
    refine ⟨fun h j => (Category.assoc _ _ _).trans (h _), fun h => ?_⟩
    have e : Linear.leftComp k Z f ∘ₗ Linear.rightComp k X' g ∘ₗ s.toLinearMap = φ :=
      b.ext fun j => (Category.assoc _ _ _).symm.trans (h j)
    exact LinearMap.congr_fun e
  simp only [key]
  exact ⟨Cofan.IsColimit.desc hb fun j => φ (b j), Cofan.IsColimit.fac hb _,
    fun g hg => Cofan.IsColimit.hom_ext hb _ _ fun j =>
      (hg j).trans (Cofan.IsColimit.fac hb (fun j => φ (b j)) j).symm⟩

/-- **Equivariant objects** of a linear category.  The group with functions `H` acts on the algebra
`B` by `ρ`, and compatibly on an object with an action of `B`. -/
structure EquivariantObject (ρ : B →ₐ[k] B ⊗[k] H) (C : Type*) [Category* C] [Preadditive C]
    [Linear k C] where
  /-- The object. -/
  obj : C
  /-- The functions on the group with values in the object. -/
  functions : C
  /-- The functions on the square of the group with values in the object. -/
  functions₂ : C
  /-- The action of `B` on the object. -/
  scalar : B →ₐ[k] End obj
  /-- The action of the functions on the group. -/
  scalar₁ : B ⊗[k] H →ₐ[k] End functions
  /-- The action of the functions on the square of the group. -/
  scalar₂ : (B ⊗[k] H) ⊗[k] H →ₐ[k] End functions₂
  /-- The constant functions. -/
  const : obj ⟶ functions
  /-- The action of the group. -/
  act : obj ⟶ functions
  /-- Functions of the first variable. -/
  const₁ : functions ⟶ functions₂
  /-- The action of the second variable on functions of the first. -/
  act₁ : functions ⟶ functions₂
  /-- Functions of the product. -/
  mul : functions ⟶ functions₂
  /-- The value at the unit element. -/
  one : functions ⟶ obj
  const_semilinear : IsSemilinear const Algebra.TensorProduct.includeLeft scalar scalar₁
  act_semilinear : IsSemilinear act ρ scalar scalar₁
  const₁_semilinear : IsSemilinear const₁
    (Algebra.TensorProduct.includeLeft : B ⊗[k] H →ₐ[k] (B ⊗[k] H) ⊗[k] H) scalar₁ scalar₂
  act₁_semilinear : IsSemilinear act₁ (Algebra.TensorProduct.map ρ (AlgHom.id k H)) scalar₁ scalar₂
  mul_semilinear : IsSemilinear mul ((orbitAction (k := k) H B).restrictScalars k) scalar₁ scalar₂
  one_semilinear : IsSemilinear one ((valueAtOne (k := k) H B).restrictScalars k) scalar₁ scalar
  const_act₁ : const ≫ act₁ = act ≫ const₁
  const_mul : const ≫ mul = const ≫ const₁
  act_act₁ : act ≫ act₁ = act ≫ mul
  const_one : const ≫ one = 𝟙 _
  act_one : act ≫ one = 𝟙 _
  isFreeExtension : IsFreeExtension const (scalar₁.comp Algebra.TensorProduct.includeRight)
  isFreeExtension₁ : IsFreeExtension const₁ (scalar₂.comp Algebra.TensorProduct.includeRight)

namespace EquivariantObject

variable {ρ : B →ₐ[k] B ⊗[k] H} (X : EquivariantObject ρ C)

/-- The action of `B` on a value of an equivariant object. -/
def action (G : C ⥤ ModuleCat.{w} k) [G.Additive] [G.Linear k] :
    B →ₐ[k] Module.End k (G.obj X.obj) where
  toFun b := (G.map (X.scalar b).asHom).hom
  map_one' := by rw [map_one]; exact congrArg ModuleCat.Hom.hom (G.map_id _)
  map_mul' b b' := by rw [map_mul]; exact congrArg ModuleCat.Hom.hom (G.map_comp _ _)
  map_zero' := by rw [map_zero]; exact congrArg ModuleCat.Hom.hom (G.map_zero _ _)
  map_add' b b' := by rw [map_add]; exact congrArg ModuleCat.Hom.hom G.map_add
  commutes' c := by
    rw [AlgHom.commutes]
    exact (congrArg ModuleCat.Hom.hom (G.map_smul c (𝟙 X.obj))).trans (by rw [G.map_id]; rfl)

/-- **The operators of an equivariant object**: functionals on the functions on the group act. -/
theorem exists_operators : ∃ T : (H →ₗ[k] k) →ₗ[k] (X.obj ⟶ X.obj),
    (∀ ξ, ∃ κ : X.functions ⟶ X.obj,
      (∀ h, X.const ≫ (X.scalar₁ (1 ⊗ₜ h)).asHom ≫ κ = ξ h • 𝟙 _) ∧ T ξ = X.act ≫ κ) ∧
      T counit = 𝟙 _ ∧ ∀ ξ η, T ξ ≫ T η =
        T (LinearMap.mul' k k ∘ₗ TensorProduct.map η ξ ∘ₗ comul) := by
  let t : H ⊗[k] H →ₐ[k] End X.functions₂ := X.scalar₂.comp
    (Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id k H))
  have ht (h : H) : t (1 ⊗ₜ h) = X.scalar₂ (1 ⊗ₜ h) := by simp [t, Algebra.TensorProduct.one_def]
  have hd (z : H ⊗[k] H) : (Algebra.TensorProduct.assoc k k k B H H).symm (1 ⊗ₜ z) =
      Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id k H) z := by
    induction z with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => rw [tmul_add, map_add, hx, hy, map_add]
  refine MainEquivalence.exists_operators (s := X.scalar₁.comp Algebra.TensorProduct.includeRight)
    (t := t) X.isFreeExtension.isFunctionObject ?_ (fun h => X.const₁_semilinear _) (fun h => ?_)
    X.const_act₁ (fun h => ?_) X.const_mul X.act_act₁ (fun h => ?_) X.const_one X.act_one
  · have : t.comp Algebra.TensorProduct.includeRight =
      X.scalar₂.comp Algebra.TensorProduct.includeRight := AlgHom.ext ht
    exact this ▸ X.isFreeExtension₁.isFunctionObject
  · refine (X.act₁_semilinear (1 ⊗ₜ h)).trans
      (congrArg (fun z : End X.functions₂ => X.act₁ ≫ z.asHom) ?_)
    rw [ht]
    simp
  · exact (X.mul_semilinear (1 ⊗ₜ h)).trans
      (congrArg (fun z => X.mul ≫ (X.scalar₂ z).asHom) (hd (comul h)))
  · have h₁ : valueAtOne (k := k) H B (1 ⊗ₜ h) = algebraMap k B (counit h) := by
      simp [valueAtOne, Algebra.algebraMap_eq_smul_one]
    refine (X.one_semilinear (1 ⊗ₜ h)).trans
      ((congrArg (fun z => X.one ≫ (X.scalar z).asHom) h₁).trans ?_)
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact (Linear.comp_smul _ _ _ _ _ _).trans (congrArg (_ • ·) (Category.comp_id _))

/-- The operators of an equivariant object compose as the functionals do. -/
theorem comp_operators {T : (H →ₗ[k] k) →ₗ[k] (X.obj ⟶ X.obj)}
    (hT : ∀ ξ, ∃ κ : X.functions ⟶ X.obj,
      (∀ h, X.const ≫ (X.scalar₁ (1 ⊗ₜ h)).asHom ≫ κ = ξ h • 𝟙 _) ∧ T ξ = X.act ≫ κ) :
    T counit = 𝟙 _ ∧ ∀ ξ η, T ξ ≫ T η =
      T (LinearMap.mul' k k ∘ₗ TensorProduct.map η ξ ∘ₗ comul) := by
  obtain ⟨T', hT', h⟩ := X.exists_operators
  obtain rfl : T = T' := LinearMap.ext fun ξ => by
    obtain ⟨κ, hκ, e⟩ := hT ξ
    obtain ⟨κ', hκ', e'⟩ := hT' ξ
    rw [e, e', (X.isFreeExtension.isFunctionObject _ (ξ.smulRight (𝟙 X.obj))).unique hκ hκ']
  exact h

end EquivariantObject

end SatakeTheory.MainEquivalence
