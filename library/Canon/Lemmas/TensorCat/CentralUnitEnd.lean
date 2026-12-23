/-
Central endomorphisms of the unit object of a monoidal category: their action on module
categories, on Deligne tensor products and on relative Deligne tensor products.
-/
import Canon.Lemmas.TensorCat.DeligneGenerators
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.TensorCat.RelativeDeligne
import Canon.TensorCat.TC.Product
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Central endomorphisms of the unit object

An endomorphism `r` of the unit object of a monoidal category `C` acts on every object `x`,
on the left through `x ≅ 𝟙 ⊗ x` and on the right through `x ≅ x ⊗ 𝟙`; it is central when the
two actions agree. The central endomorphisms of the unit are the centre of `C`.

* `TensorCat.unitLeftMul`, `TensorCat.unitRightMul`, `TensorCat.IsCentralUnitEnd`: the two
  actions and centrality; `TensorCat.unitEndMap` takes an endomorphism of the unit through a
  monoidal functor.
* `TensorCat.FinTensorCat.Product.isCentralUnitEnd`: in a Deligne tensor product of finite
  tensor categories, a pair of central endomorphisms gives a central endomorphism.
* `TensorCat.unitActMul`: the action on an object of a right module category.
* `TensorCat.IsRelativeDeligneProduct.exists_natTrans_unitActMul`: a central endomorphism of
  the unit of `C` acts on a relative Deligne tensor product over `C`, by a natural
  endomorphism of the identity functor.
* `TensorCat.IsRelativeDeligneProduct.surjective_algebraMap_of_unitEnd`: if a field
  extension `K` of the ground field `k` maps to the centre of `C`, and a relative Deligne
  tensor product over `C` has a nonzero object whose only endomorphisms are the scalars of
  `k`, then `K = k`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

section

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The endomorphism of an object `x` of a monoidal category by which an endomorphism `r` of
the unit object acts on the left: `x ≅ 𝟙 ⊗ x → 𝟙 ⊗ x ≅ x`. -/
def unitLeftMul (r : 𝟙_ C ⟶ 𝟙_ C) (x : C) : x ⟶ x :=
  (λ_ x).inv ≫ r ▷ x ≫ (λ_ x).hom

/-- The endomorphism of an object `x` of a monoidal category by which an endomorphism `r` of
the unit object acts on the right: `x ≅ x ⊗ 𝟙 → x ⊗ 𝟙 ≅ x`. -/
def unitRightMul (r : 𝟙_ C ⟶ 𝟙_ C) (x : C) : x ⟶ x :=
  (ρ_ x).inv ≫ x ◁ r ≫ (ρ_ x).hom

/-- An endomorphism of the unit object of a monoidal category is central when it acts in the
same way on the left and on the right of every object. -/
def IsCentralUnitEnd (r : 𝟙_ C ⟶ 𝟙_ C) : Prop :=
  ∀ x : C, unitLeftMul r x = unitRightMul r x

@[reassoc]
theorem unitLeftMul_naturality (r : 𝟙_ C ⟶ 𝟙_ C) {x y : C} (f : x ⟶ y) :
    unitLeftMul r x ≫ f = f ≫ unitLeftMul r y := by
  simp only [unitLeftMul, Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

@[reassoc]
theorem unitRightMul_naturality (r : 𝟙_ C ⟶ 𝟙_ C) {x y : C} (f : x ⟶ y) :
    unitRightMul r x ≫ f = f ≫ unitRightMul r y := by
  simp only [unitRightMul, Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]

/-- The identity of the unit object is central. -/
theorem isCentralUnitEnd_id : IsCentralUnitEnd (𝟙 (𝟙_ C)) := fun x => by
  simp [unitLeftMul, unitRightMul]

/-- In a linear monoidal category the scalar multiples of the identity of the unit object
are central. -/
theorem isCentralUnitEnd_smul_id {R : Type*} [Semiring R] [Preadditive C] [Linear R C]
    [MonoidalPreadditive C] [MonoidalLinear R C] (a : R) :
    IsCentralUnitEnd (a • 𝟙 (𝟙_ C)) := fun x => by
  simp [unitLeftMul, unitRightMul]

end

section Functor

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal]

/-- The endomorphism of the unit object of `D` that a monoidal functor `F : C ⥤ D` makes of
an endomorphism of the unit object of `C`. -/
def unitEndMap (s : 𝟙_ C ⟶ 𝟙_ C) : 𝟙_ D ⟶ 𝟙_ D :=
  ε F ≫ F.map s ≫ η F

theorem unitEndMap_id : unitEndMap F (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ D) := by
  simp [unitEndMap]

theorem unitEndMap_comp (s s' : 𝟙_ C ⟶ 𝟙_ C) :
    unitEndMap F (s ≫ s') = unitEndMap F s ≫ unitEndMap F s' := by
  simp [unitEndMap]

theorem unitLeftMul_unitEndMap (s : 𝟙_ C ⟶ 𝟙_ C) (x : C) :
    unitLeftMul (unitEndMap F s) (F.obj x) = F.map (unitLeftMul s x) := by
  simp only [unitLeftMul, unitEndMap, Functor.map_comp, Functor.Monoidal.map_leftUnitor,
    Functor.Monoidal.map_leftUnitor_inv, comp_whiskerRight, Category.assoc]
  rw [← μ_natural_left_assoc, Functor.Monoidal.μ_δ_assoc]

theorem unitRightMul_unitEndMap (s : 𝟙_ C ⟶ 𝟙_ C) (x : C) :
    unitRightMul (unitEndMap F s) (F.obj x) = F.map (unitRightMul s x) := by
  simp only [unitRightMul, unitEndMap, Functor.map_comp, Functor.Monoidal.map_rightUnitor,
    Functor.Monoidal.map_rightUnitor_inv, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← μ_natural_right_assoc, Functor.Monoidal.μ_δ_assoc]

end Functor

section Deligne

universe w v u

variable {k : Type w} [Field k]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- Two natural transformations between right exact linear functors out of a Deligne tensor
product are equal as soon as their components at the objects `m ⊠ n` are. -/
theorem IsDeligneTensorProduct.natTrans_ext {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {H H' : P ⥤ L}
    (hH : IsRightExactLinear k H) (hH' : IsRightExactLinear k H') {γ γ' : H ⟶ H'}
    (h : ∀ (m : M) (n : N), γ.app ((T.obj m).obj n) = γ'.app ((T.obj m).obj n)) : γ = γ' := by
  obtain ⟨ab, hab⟩ := hL
  subst hab
  have hE := hT.isEquivalence L
  let a : (⟨H, hH⟩ : (rightExactLinear k P L).FullSubcategory) ⟶ ⟨H', hH'⟩ :=
    ObjectProperty.homMk γ
  let a' : (⟨H, hH⟩ : (rightExactLinear k P L).FullSubcategory) ⟶ ⟨H', hH'⟩ :=
    ObjectProperty.homMk γ'
  have e : (postcompBilinear k L T hT.isRightExactBilinear).map a =
      (postcompBilinear k L T hT.isRightExactBilinear).map a' := by
    apply ObjectProperty.hom_ext
    ext m n
    exact h m n
  exact congrArg (fun t => t.hom)
    ((postcompBilinear k L T hT.isRightExactBilinear).map_injective e)

variable {C D E : FinTensorCat.{w, v, u} k}

/-- In a product of finite tensor categories, the endomorphism of the unit object made of
central endomorphisms of the unit objects of the two factors is central. -/
theorem FinTensorCat.Product.isCentralUnitEnd (T : FinTensorCat.Product C D E)
    {s : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier} {t : 𝟙_ D.carrier ⟶ 𝟙_ D.carrier}
    (hs : IsCentralUnitEnd s) (ht : IsCentralUnitEnd t) :
    IsCentralUnitEnd (unitEndMap T.functor (Prod.mkHom s t)) := by
  intro x
  let l : 𝟭 E.carrier ⟶ 𝟭 E.carrier :=
    { app := fun x => unitLeftMul (unitEndMap T.functor (Prod.mkHom s t)) x
      naturality := fun _ _ f => (unitLeftMul_naturality _ f).symm }
  let r : 𝟭 E.carrier ⟶ 𝟭 E.carrier :=
    { app := fun x => unitRightMul (unitEndMap T.functor (Prod.mkHom s t)) x
      naturality := fun _ _ f => (unitRightMul_naturality _ f).symm }
  have h : l = r := T.isDeligneTensorProduct.natTrans_ext E.isFiniteAbelian.abelian
    isRightExactLinear_id isRightExactLinear_id (fun c d => by
      change unitLeftMul (unitEndMap T.functor (Prod.mkHom s t)) (T.functor.obj (c, d)) =
        unitRightMul (unitEndMap T.functor (Prod.mkHom s t)) (T.functor.obj (c, d))
      rw [unitLeftMul_unitEndMap, unitRightMul_unitEndMap]
      congr 1
      exact Prod.ext (hs c) (ht d))
  exact congrArg (fun t => t.app x) h

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- In a product of finite tensor categories, the map from the endomorphisms of the unit
object of the first factor to those of the unit object of the product takes `s - c • 𝟙` to
the image of `s` minus `c • 𝟙`. -/
theorem FinTensorCat.Product.unitEndMap_sub_smul_left (T : FinTensorCat.Product C D E)
    (s : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier) (c : k) :
    unitEndMap T.functor (Prod.mkHom (s - c • 𝟙 _) (𝟙 (𝟙_ D.carrier))) =
      unitEndMap T.functor (Prod.mkHom s (𝟙 (𝟙_ D.carrier))) - c • 𝟙 _ := by
  have hA := (T.isDeligneTensorProduct.isRightExactBilinear.2 (𝟙_ D.carrier)).1
  have hL := (T.isDeligneTensorProduct.isRightExactBilinear.2 (𝟙_ D.carrier)).2.1
  have h : T.functor.map (Prod.mkHom (s - c • 𝟙 _) (𝟙 (𝟙_ D.carrier))) =
      T.functor.map (Prod.mkHom s (𝟙 (𝟙_ D.carrier))) -
        c • 𝟙 (T.functor.obj (𝟙_ (C.carrier × D.carrier))) := by
    have h1 := ((Functor.curry.obj T.functor).flip.obj (𝟙_ D.carrier)).map_sub
      (f := s) (g := c • 𝟙 _)
    have h2 := ((Functor.curry.obj T.functor).flip.obj (𝟙_ D.carrier)).map_smul
      c (𝟙 (𝟙_ C.carrier))
    rw [h2, CategoryTheory.Functor.map_id] at h1
    exact h1
  simp only [unitEndMap, h, Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Functor.Monoidal.ε_η]

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- In a product of finite tensor categories, the map from the endomorphisms of the unit
object of the second factor to those of the unit object of the product takes `t - c • 𝟙` to
the image of `t` minus `c • 𝟙`. -/
theorem FinTensorCat.Product.unitEndMap_sub_smul_right (T : FinTensorCat.Product C D E)
    (t : 𝟙_ D.carrier ⟶ 𝟙_ D.carrier) (c : k) :
    unitEndMap T.functor (Prod.mkHom (𝟙 (𝟙_ C.carrier)) (t - c • 𝟙 _)) =
      unitEndMap T.functor (Prod.mkHom (𝟙 (𝟙_ C.carrier)) t) - c • 𝟙 _ := by
  have hA := (T.isDeligneTensorProduct.isRightExactBilinear.1 (𝟙_ C.carrier)).1
  have hL := (T.isDeligneTensorProduct.isRightExactBilinear.1 (𝟙_ C.carrier)).2.1
  have h : T.functor.map (Prod.mkHom (𝟙 (𝟙_ C.carrier)) (t - c • 𝟙 _)) =
      T.functor.map (Prod.mkHom (𝟙 (𝟙_ C.carrier)) t) -
        c • 𝟙 (T.functor.obj (𝟙_ (C.carrier × D.carrier))) := by
    have h1 := ((Functor.curry.obj T.functor).obj (𝟙_ C.carrier)).map_sub
      (f := t) (g := c • 𝟙 _)
    have h2 := ((Functor.curry.obj T.functor).obj (𝟙_ C.carrier)).map_smul
      c (𝟙 (𝟙_ D.carrier))
    rw [h2, CategoryTheory.Functor.map_id] at h1
    exact h1
  simp only [unitEndMap, h, Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Functor.Monoidal.ε_η]

end Deligne

section Action

variable {C : Type*} [Category C] [MonoidalCategory C] {M : Type*} [Category M]
  [MonoidalRightAction C M]

/-- The endomorphism of an object `m` of a right module category by which an endomorphism
`r` of the unit object of the acting category acts: `m ≅ m ⊙ᵣ 𝟙 → m ⊙ᵣ 𝟙 ≅ m`. -/
def unitActMul (r : 𝟙_ C ⟶ 𝟙_ C) (m : M) : m ⟶ m :=
  (ρᵣ m).inv ≫ m ⊴ᵣ r ≫ (ρᵣ m).hom

@[reassoc]
theorem unitActMul_naturality (r : 𝟙_ C ⟶ 𝟙_ C) {m m' : M} (f : m ⟶ m') :
    unitActMul r m ≫ f = f ≫ unitActMul r m' := by
  simp only [unitActMul, Category.assoc]
  rw [MonoidalRightAction.actionUnitIso_hom_naturality,
    MonoidalRightAction.action_exchange_assoc,
    MonoidalRightAction.actionUnitIso_inv_naturality_assoc]

theorem unitActMul_id (m : M) : unitActMul (𝟙 (𝟙_ C)) m = 𝟙 m := by
  simp [unitActMul]

theorem unitActMul_comp (r r' : 𝟙_ C ⟶ 𝟙_ C) (m : M) :
    unitActMul (r ≫ r') m = unitActMul r m ≫ unitActMul r' m := by
  simp [unitActMul, MonoidalRightAction.actionHomRight_comp]

theorem unitActMul_actionObj (r : 𝟙_ C ⟶ 𝟙_ C) (m : M) (x : C) :
    unitActMul r (m ⊙ᵣ x) = m ⊴ᵣ unitRightMul r x := by
  rw [← cancel_epi (m ⊴ᵣ (ρ_ x).hom), ← MonoidalRightAction.actionHomRight_comp]
  simp only [unitRightMul, Iso.hom_inv_id_assoc, MonoidalRightAction.actionHomRight_comp,
    MonoidalRightAction.whiskerRight_actionHomLeft, MonoidalRightAction.actionHom_rightUnitor,
    unitActMul, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

theorem unitActMul_actionHomLeft (r : 𝟙_ C ⟶ 𝟙_ C) (m : M) (x : C) :
    unitActMul r m ⊵ᵣ x = m ⊴ᵣ unitLeftMul r x := by
  rw [← cancel_epi (m ⊴ᵣ (λ_ x).hom), ← MonoidalRightAction.actionHomRight_comp]
  simp only [unitLeftMul, Iso.hom_inv_id_assoc, MonoidalRightAction.actionHomRight_comp,
    MonoidalRightAction.actionHomRight_whiskerRight, MonoidalRightAction.actionHom_leftUnitor,
    unitActMul, Category.assoc, Iso.inv_hom_id_assoc,
    ← MonoidalRightAction.comp_actionHomLeft, Iso.hom_inv_id_assoc]

/-- A central endomorphism of the unit object acts on `m ⊙ᵣ x` as it acts on `m`. -/
theorem IsCentralUnitEnd.unitActMul_actionObj {r : 𝟙_ C ⟶ 𝟙_ C} (hr : IsCentralUnitEnd r)
    (m : M) (x : C) : unitActMul r (m ⊙ᵣ x) = unitActMul r m ⊵ᵣ x := by
  rw [TensorCat.unitActMul_actionObj, unitActMul_actionHomLeft, hr x]

/-- When the action `m ⊙ᵣ -` is additive and linear, `r - c • 𝟙` acts on `m` as `r` does,
minus `c • 𝟙`. -/
theorem unitActMul_sub_smul {R : Type*} [Semiring R] [Preadditive C] [Linear R C]
    [Preadditive M] [Linear R M] (m : M)
    [((MonoidalRightAction.curriedAction C M).flip.obj m).Additive]
    [Functor.Linear R ((MonoidalRightAction.curriedAction C M).flip.obj m)]
    (r : 𝟙_ C ⟶ 𝟙_ C) (c : R) :
    unitActMul (r - c • 𝟙 _) m = unitActMul r m - c • 𝟙 m := by
  have h1 := ((MonoidalRightAction.curriedAction C M).flip.obj m).map_sub
    (f := r) (g := c • 𝟙 _)
  have h2 := ((MonoidalRightAction.curriedAction C M).flip.obj m).map_smul c (𝟙 (𝟙_ C))
  rw [h2, CategoryTheory.Functor.map_id] at h1
  have h : m ⊴ᵣ (r - c • 𝟙 _) = m ⊴ᵣ r - c • 𝟙 (m ⊙ᵣ 𝟙_ C) := h1
  simp only [unitActMul, h, Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]

end Action

section Relative

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A central endomorphism `r` of the unit object of a monoidal category `C` acts on a
relative Deligne tensor product over `C`: there is a natural endomorphism of the identity
functor whose component at `m ⊠ n` is the action of `r` on `m`. By
`IsRelativeDeligneProduct.natTrans_ext` there is only one. -/
theorem IsRelativeDeligneProduct.exists_natTrans_unitActMul {b : BalancedFunctor k C M N P}
    (hb : IsRelativeDeligneProduct k b) {r : 𝟙_ C ⟶ 𝟙_ C} (hr : IsCentralUnitEnd r) :
    ∃ θ : 𝟭 P ⟶ 𝟭 P, ∀ (m : M) (n : N),
      θ.app ((b.functor.obj m).obj n) = (b.functor.map (unitActMul r m)).app n := by
  obtain ⟨ab, hab⟩ := hb.abelian
  subst hab
  have := hb.isEquivalence P
  let X : (rightExactLinear k P P).FullSubcategory := ⟨𝟭 P, isRightExactLinear_id⟩
  let τ : b.functor ⟶ b.functor :=
    { app := fun m => b.functor.map (unitActMul r m)
      naturality := fun m m' f => by
        rw [← b.functor.map_comp, ← b.functor.map_comp, unitActMul_naturality] }
  let φ : (b.postcompFunctor P).obj X ⟶ (b.postcompFunctor P).obj X :=
    { natTrans := Functor.whiskerRight τ ((Functor.whiskeringRight N P P).obj (𝟭 P))
      comm := fun m c n => by
        have h := b.balancing_naturality (unitActMul r m) (𝟙 c) (𝟙 n)
        rw [MonoidalRightAction.actionHom_id, ← hr.unitActMul_actionObj] at h
        change (b.balancing m c n).hom ≫ (b.functor.map (unitActMul r m)).app (c ⊙ₗ n) =
          (b.functor.map (unitActMul r (m ⊙ᵣ c))).app n ≫ (b.balancing m c n).hom
        simpa using h.symm }
  refine ⟨((b.postcompFunctor P).preimage φ).hom, fun m n => ?_⟩
  have h := (b.postcompFunctor P).map_preimage φ
  exact congrArg (fun t : (b.postcompFunctor P).obj X ⟶ (b.postcompFunctor P).obj X =>
    (t.natTrans.app m).app n) h

/-- Let `P` be a relative Deligne tensor product over a linear monoidal category `C`, and
let a field extension `K` of the ground field `k` map to the central endomorphisms of the
unit object of `C`, compatibly with the unit, the products and the scalars of `k`. If `P`
has a nonzero object all of whose endomorphisms are scalars of `k`, then `K = k`: every
element of `K` acts on that object by a scalar of `k`, and an element that acts by zero is
zero, because a nonzero element acts invertibly. -/
theorem IsRelativeDeligneProduct.surjective_algebraMap_of_unitEnd {K : Type*} [Field K]
    [Algebra k K] [Preadditive C] [Linear k C] {b : BalancedFunctor k C M N P}
    (hb : IsRelativeDeligneProduct k b)
    (hM : ∀ m : M, IsRightExactLinear k ((MonoidalRightAction.curriedAction C M).flip.obj m))
    (ι : K → (𝟙_ C ⟶ 𝟙_ C)) (hι : ∀ a, IsCentralUnitEnd (ι a)) (h1 : ι 1 = 𝟙 _)
    (hmul : ∀ a a', ι (a * a') = ι a ≫ ι a')
    (hsub : ∀ (a : K) (c : k), ι (a - algebraMap k K c) = ι a - c • 𝟙 _) {z : P}
    (hz : ∀ f : z ⟶ z, ∃ c : k, f = c • 𝟙 z) (hz0 : 𝟙 z ≠ 0) :
    Function.Surjective (algebraMap k K) := by
  intro a
  obtain ⟨θ, hθ⟩ := hb.exists_natTrans_unitActMul (hι a)
  obtain ⟨c, hc⟩ := hz (θ.app z)
  refine ⟨c, ?_⟩
  by_contra hne
  have ha' : a - algebraMap k K c ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  obtain ⟨θ', hθ'⟩ := hb.exists_natTrans_unitActMul (hι (a - algebraMap k K c)⁻¹)
  have hψ : (θ - c • 𝟙 (𝟭 P)) ≫ θ' = 𝟙 (𝟭 P) :=
    hb.natTrans_ext hb.abelian isRightExactLinear_id isRightExactLinear_id (fun m n => by
      have hA := (b.isRightExactBilinear.2 n).1
      have hL := (b.isRightExactBilinear.2 n).2.1
      have hA' := (hM m).1
      have hL' := (hM m).2.1
      have e1 : (b.functor.map (unitActMul (ι a) m)).app n - c • 𝟙 _ =
          (b.functor.map (unitActMul (ι (a - algebraMap k K c)) m)).app n := by
        have h1 := (b.functor.flip.obj n).map_sub (f := unitActMul (ι a) m) (g := c • 𝟙 m)
        have h2 := (b.functor.flip.obj n).map_smul c (𝟙 m)
        rw [h2, CategoryTheory.Functor.map_id] at h1
        rw [hsub, unitActMul_sub_smul]
        exact h1.symm
      have e2 : (b.functor.map (unitActMul (ι (a - algebraMap k K c)) m)).app n ≫
          (b.functor.map (unitActMul (ι (a - algebraMap k K c)⁻¹) m)).app n = 𝟙 _ := by
        rw [← NatTrans.comp_app, ← b.functor.map_comp, ← unitActMul_comp, ← hmul,
          mul_inv_cancel₀ ha', h1, unitActMul_id, b.functor.map_id]
        rfl
      simp only [NatTrans.comp_app, NatTrans.app_sub, NatTrans.app_smul, NatTrans.id_app,
        hθ, hθ']
      exact (congrArg (fun t => t ≫ _) e1).trans e2)
  apply hz0
  have h := congrArg (fun t => t.app z) hψ
  simp only [NatTrans.comp_app, NatTrans.app_sub, NatTrans.app_smul, NatTrans.id_app,
    Functor.id_obj, hc, sub_self, Limits.zero_comp] at h
  exact h.symm

end Relative

end TensorCat
