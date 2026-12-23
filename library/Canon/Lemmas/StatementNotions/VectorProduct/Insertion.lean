import Canon.Lemmas.ComplementaryLemmas.GroupCoinvariants.TwoVariables
import Canon.TensorCat.RelativeDeligne

/-!
# Insertion of vectors into a balanced functor

Let a monoidal category `A` act on the vector spaces from the right and on `N` from the left, and
let `F` be a balanced functor of a vector space and an object of `N`. A vector `x` of `k ⊙ᵣ a`
gives a map `F (k, n) ⟶ F (k, a ⊙ₗ n)`: apply `F` to the vector and move `a` to the second variable.
These maps are natural in `n` and in `a`, linear in `x` and multiplicative.
-/

noncomputable section

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

namespace StatementNotions.VectorProduct

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  [MonoidalRightAction A (ModuleCat.{u} k)]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

section

variable (F : TensorCat.BalancedFunctor k A (ModuleCat.{u} k) N L)

/-- The balancing is natural in the vector space. -/
@[reassoc]
theorem map_actionHomLeft_balancing {V V' : ModuleCat.{u} k} (f : V ⟶ V') (a : A) (n : N) :
    (F.functor.map (f ⊵ᵣ a)).app n ≫ (F.balancing V' a n).hom =
      (F.balancing V a n).hom ≫ (F.functor.map f).app (a ⊙ₗ n) := by
  simpa using F.balancing_naturality f (𝟙 a) (𝟙 n)

/-- The balancing is natural in the acting object. -/
theorem map_actionHomRight_balancing (V : ModuleCat.{u} k) {a a' : A} (g : a ⟶ a') (n : N) :
    (F.functor.map (V ⊴ᵣ g)).app n ≫ (F.balancing V a' n).hom =
      (F.balancing V a n).hom ≫ (F.functor.obj V).map (g ⊵ₗ n) := by
  simpa using F.balancing_naturality (𝟙 V) g (𝟙 n)

/-- The balancing is natural in the object of `N`. -/
theorem map_balancing (V : ModuleCat.{u} k) (a : A) {n n' : N} (h : n ⟶ n') :
    (F.functor.obj (V ⊙ᵣ a)).map h ≫ (F.balancing V a n').hom =
      (F.balancing V a n).hom ≫ (F.functor.obj V).map (a ⊴ₗ h) := by
  simpa using F.balancing_naturality (𝟙 V) (𝟙 a) h

/-- The functor `n ↦ F (k, n)`. -/
abbrev atField : N ⥤ L :=
  F.functor.obj (ModuleCat.of k k)

/-- The map `F (k, n) ⟶ F (k, a ⊙ₗ n)` given by a vector of `k ⊙ᵣ a`. -/
def insertion {a : A} (x : ModuleCat.of k k ⟶ ModuleCat.of k k ⊙ᵣ a) (n : N) :
    (atField F).obj n ⟶ (atField F).obj (a ⊙ₗ n) :=
  (F.functor.map x).app n ≫ (F.balancing _ a n).hom

/-- The insertion is natural in the object of `N`. -/
@[reassoc]
theorem map_insertion {a : A} (x : ModuleCat.of k k ⟶ ModuleCat.of k k ⊙ᵣ a) {n n' : N}
    (g : n ⟶ n') : (atField F).map g ≫ insertion F x n' =
      insertion F x n ≫ (atField F).map (a ⊴ₗ g) := by
  rw [insertion, insertion, Category.assoc, ← map_balancing, NatTrans.naturality_assoc]

/-- The insertion is natural in the acting object. -/
theorem insertion_comp {a a' : A} (x : ModuleCat.of k k ⟶ ModuleCat.of k k ⊙ᵣ a)
    (f : a ⟶ a') (n : N) : insertion F (x ≫ ModuleCat.of k k ⊴ᵣ f) n =
      insertion F x n ≫ (atField F).map (f ⊵ₗ n) := by
  rw [insertion, insertion, Category.assoc, ← map_actionHomRight_balancing, Functor.map_comp,
    NatTrans.comp_app, Category.assoc]

/-- The insertion of one vector after the other is the insertion of their product. -/
theorem insertion_insertion {a b : A} (x : ModuleCat.of k k ⟶ ModuleCat.of k k ⊙ᵣ a)
    (y : ModuleCat.of k k ⟶ ModuleCat.of k k ⊙ᵣ b) (n : N) :
    insertion F x n ≫ insertion F y (a ⊙ₗ n) =
      insertion F (x ≫ y ⊵ᵣ a ≫ (αᵣ (ModuleCat.of k k) b a).inv) n ≫
        (atField F).map (αₗ b a n).hom := by
  have h := F.pentagon (ModuleCat.of k k) b a n
  have h' : (F.functor.map (αᵣ (ModuleCat.of k k) b a).inv).app n ≫
      (F.functor.map (αᵣ (ModuleCat.of k k) b a).hom).app n = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      NatTrans.id_app]
  simp only [insertion, Category.assoc, Functor.map_comp, NatTrans.comp_app]
  rw [← h, reassoc_of% h', map_actionHomLeft_balancing_assoc]

/-- The insertion of the unit is inverse to the action of the unit. -/
theorem insertion_unit (n : N) : insertion F (ρᵣ[A] (ModuleCat.of k k)).inv n ≫
    (atField F).map (λₗ n).hom = 𝟙 _ := by
  rw [insertion, Category.assoc, F.triangle, ← NatTrans.comp_app, ← Functor.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, NatTrans.id_app]

/-- The insertion is linear in the vector. -/
def insertionLinear (a : A) (n : N) : (ModuleCat.of k k ⟶ ModuleCat.of k k ⊙ᵣ a) →ₗ[k]
    ((atField F).obj n ⟶ (atField F).obj (a ⊙ₗ n)) where
  toFun x := insertion F x n
  map_add' x y := by
    have := (F.isRightExactBilinear.2 n).1
    have h : (F.functor.map (x + y)).app n = (F.functor.map x).app n + (F.functor.map y).app n :=
      (F.functor.flip.obj n).map_add
    rw [insertion, h, Preadditive.add_comp]
    rfl
  map_smul' c x := by
    have := (F.isRightExactBilinear.2 n).1
    have := (F.isRightExactBilinear.2 n).2.1
    have h : (F.functor.map (c • x)).app n = c • (F.functor.map x).app n :=
      (F.functor.flip.obj n).map_smul c x
    rw [insertion, h, Linear.smul_comp]
    rfl

variable {F} in
/-- Balanced transformations commute with the insertions. -/
theorem insertion_hom {F' : TensorCat.BalancedFunctor k A (ModuleCat.{u} k) N L} (θ : F ⟶ F')
    {a : A} (x : ModuleCat.of k k ⟶ ModuleCat.of k k ⊙ᵣ a) (n : N) :
    insertion F x n ≫ (θ.natTrans.app (ModuleCat.of k k)).app (a ⊙ₗ n) =
      (θ.natTrans.app (ModuleCat.of k k)).app n ≫ insertion F' x n := by
  have h := congrArg (fun t => t.app n) (θ.natTrans.naturality x)
  simp only [NatTrans.comp_app] at h
  rw [insertion, insertion, Category.assoc, θ.comm, reassoc_of% h]

end

end StatementNotions.VectorProduct
