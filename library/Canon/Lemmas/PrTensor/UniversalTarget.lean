/-
Balanced functors that are universal for the functors to one category.
-/
import Canon.Lemmas.PrTensor.Bimodule

/-!
# Balanced functors that are universal for one target

A relative tensor product `U : M × N → Q` is universal for the functors to all categories of its
setting: locally presentable categories for the relative Deligne–Kelly tensor product, finite
categories for the relative Deligne tensor product. What one category `L` sees of this is a property
of its own, which has the same form in both settings.

* `PrTensor.IsUniversalFor U L`: composition with `U` is an equivalence from cocontinuous linear
  functors `Q ⥤ L` to cocontinuous balanced functors `M × N → L`.
* `PrTensor.IsUniversalFor.extend`, `PrTensor.IsUniversalFor.extendIso`: the functor `Q ⥤ L` that a
  balanced functor induces, and its values at the objects `U (m, n)`.
* `PrTensor.IsUniversalFor.natTrans_ext`, `PrTensor.IsUniversalFor.natIso`: natural transformations
  are determined by their values at the objects `U (m, n)`, and balanced families of isomorphisms at
  these objects extend to natural isomorphisms.
* `PrTensor.IsRelativeDeligneKellyProduct.isUniversalFor`: relative Deligne–Kelly tensor products
  are universal for every locally presentable category.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {B : Type (u + 1)} [Category.{u} B] [MonoidalCategory B]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  {U : TensorCat.BalancedFunctor k B M N Q}

/-- The balanced functor `U : M × N → Q` is *universal for functors to* `L`: it is cocontinuous and
linear in each variable, and composition with it is an equivalence from the category of cocontinuous
linear functors `Q ⥤ L` to the category of cocontinuous balanced functors `M × N → L`. This is the
universal property of the relative tensor product of `M` and `N` for the one category `L`. -/
def IsUniversalFor (U : TensorCat.BalancedFunctor k B M N Q) (L : Type (u + 1)) [Category.{u} L]
    [Preadditive L] [Linear k L] : Prop :=
  ∃ hU : IsCocontinuousBilinear k U.functor, (postcompBalanced k L U hU).IsEquivalence

namespace IsUniversalFor

/-- A universal balanced functor is cocontinuous and `k`-linear in each variable. -/
theorem isCocontinuousBilinear (hU : IsUniversalFor U L) : IsCocontinuousBilinear k U.functor :=
  hU.choose

/-- Composition with a universal balanced functor is an equivalence. -/
theorem isEquivalence (hU : IsUniversalFor U L) :
    (postcompBalanced k L U hU.isCocontinuousBilinear).IsEquivalence :=
  hU.choose_spec

end IsUniversalFor

/-- A relative Deligne–Kelly tensor product is universal for every locally presentable category. -/
theorem IsRelativeDeligneKellyProduct.isUniversalFor (hU : IsRelativeDeligneKellyProduct k U)
    [IsLocallyPresentable.{u} L] : IsUniversalFor U L :=
  Exists.intro hU.isCocontinuousBilinear (hU.isEquivalence L)

namespace IsUniversalFor

section Extend

variable (hU : IsUniversalFor U L)

/-- The cocontinuous linear functor `Q ⥤ L` that a cocontinuous balanced functor `M × N → L`
*induces*, as a functor of the balanced functor: an inverse of composition with `U`. -/
noncomputable def extend : (cocontinuousBalanced k B M N L).FullSubcategory ⥤ Q ⥤ L :=
  haveI := hU.isEquivalence
  (postcompBalanced k L U hU.isCocontinuousBilinear).inv ⋙ (cocontinuousLinear k Q L).ι

/-- The induced functor is cocontinuous and linear. -/
theorem isCocontinuousLinear_extend (G : (cocontinuousBalanced k B M N L).FullSubcategory) :
    IsCocontinuousLinear k (hU.extend.obj G) :=
  haveI := hU.isEquivalence
  ((postcompBalanced k L U hU.isCocontinuousBilinear).inv.obj G).property

/-- The functor that `G` induces has the value `G (m, n)` at `U (m, n)`. -/
noncomputable def extendIso (G : (cocontinuousBalanced k B M N L).FullSubcategory) (m : M) (n : N) :
    (hU.extend.obj G).obj ((U.functor.obj m).obj n) ≅ (G.obj.functor.obj m).obj n :=
  haveI := hU.isEquivalence
  ((TensorCat.BalancedFunctor.functorIso ((cocontinuousBalanced k B M N L).ι.mapIso
    ((postcompBalanced k L U hU.isCocontinuousBilinear).asEquivalence.counitIso.app G))).app m).app n

/-- The values of the induced functor are natural in the balanced functor. -/
@[reassoc]
theorem extendIso_naturality {G G' : (cocontinuousBalanced k B M N L).FullSubcategory} (η : G ⟶ G')
    (m : M) (n : N) :
    (hU.extend.map η).app ((U.functor.obj m).obj n) ≫ (hU.extendIso G' m n).hom =
      (hU.extendIso G m n).hom ≫ (η.hom.natTrans.app m).app n := by
  have := hU.isEquivalence
  exact congrArg (fun t => (t.hom.natTrans.app m).app n)
    ((postcompBalanced k L U hU.isCocontinuousBilinear).asEquivalence.counitIso.hom.naturality η)

/-- The values of the induced functor are natural in the first variable. -/
@[reassoc]
theorem extendIso_naturality_left (G : (cocontinuousBalanced k B M N L).FullSubcategory)
    {m m' : M} (f : m ⟶ m') (n : N) :
    (hU.extend.obj G).map ((U.functor.map f).app n) ≫ (hU.extendIso G m' n).hom =
      (hU.extendIso G m n).hom ≫ (G.obj.functor.map f).app n :=
  have := hU.isEquivalence
  congrArg (fun t => t.app n) (((postcompBalanced k L U
    hU.isCocontinuousBilinear).asEquivalence.counitIso.hom.app G).hom.natTrans.naturality f)

/-- The values of the induced functor are natural in the second variable. -/
@[reassoc]
theorem extendIso_naturality_right (G : (cocontinuousBalanced k B M N L).FullSubcategory)
    (m : M) {n n' : N} (g : n ⟶ n') :
    (hU.extend.obj G).map ((U.functor.obj m).map g) ≫ (hU.extendIso G m n').hom =
      (hU.extendIso G m n).hom ≫ (G.obj.functor.obj m).map g :=
  have := hU.isEquivalence
  (((postcompBalanced k L U
    hU.isCocontinuousBilinear).asEquivalence.counitIso.hom.app G).hom.natTrans.app m).naturality g

/-- The values of the induced functor take the balancing of `U` to that of the given functor. -/
@[reassoc]
theorem extendIso_balancing (G : (cocontinuousBalanced k B M N L).FullSubcategory)
    (m : M) (b : B) (n : N) :
    (hU.extend.obj G).map (U.balancing m b n).hom ≫ (hU.extendIso G m (b ⊙ₗ n)).hom =
      (hU.extendIso G (m ⊙ᵣ b) n).hom ≫ (G.obj.balancing m b n).hom :=
  have := hU.isEquivalence
  ((postcompBalanced k L U
    hU.isCocontinuousBilinear).asEquivalence.counitIso.hom.app G).hom.comm m b n

end Extend

/-- The objects `U (m, n)` detect natural transformations: two transformations between cocontinuous
linear functors that agree on these objects are equal. -/
theorem natTrans_ext (hU : IsUniversalFor U L) {G G' : Q ⥤ L} (hG : IsCocontinuousLinear k G)
    (hG' : IsCocontinuousLinear k G') (θ θ' : G ⟶ G')
    (h : ∀ (m : M) (n : N),
      θ.app ((U.functor.obj m).obj n) = θ'.app ((U.functor.obj m).obj n)) : θ = θ' := by
  have := hU.isEquivalence
  let Φ := postcompBalanced k L U hU.isCocontinuousBilinear
  let a : (⟨G, hG⟩ : (cocontinuousLinear k Q L).FullSubcategory) ⟶ ⟨G', hG'⟩ :=
    ObjectProperty.homMk θ
  let a' : (⟨G, hG⟩ : (cocontinuousLinear k Q L).FullSubcategory) ⟶ ⟨G', hG'⟩ :=
    ObjectProperty.homMk θ'
  have e : Φ.map a = Φ.map a' := by
    apply ObjectProperty.hom_ext
    apply TensorCat.BalancedFunctor.Hom.ext
    ext m n
    exact h m n
  exact congrArg (fun t => t.hom) (Φ.map_injective e)

/-- A natural balanced family `θ` of isomorphisms at the objects `U (m, n)` extends to exactly one
natural isomorphism of cocontinuous linear functors. -/
theorem existsUnique_natIso (hU : IsUniversalFor U L) {G G' : Q ⥤ L} (hG : IsCocontinuousLinear k G)
    (hG' : IsCocontinuousLinear k G')
    (θ : ∀ (m : M) (n : N), G.obj ((U.functor.obj m).obj n) ≅ G'.obj ((U.functor.obj m).obj n))
    (h₁ : ∀ (m : M) ⦃n n' : N⦄ (g : n ⟶ n'), G.map ((U.functor.obj m).map g) ≫ (θ m n').hom =
      (θ m n).hom ≫ G'.map ((U.functor.obj m).map g))
    (h₂ : ∀ ⦃m m' : M⦄ (f : m ⟶ m') (n : N), G.map ((U.functor.map f).app n) ≫ (θ m' n).hom =
      (θ m n).hom ≫ G'.map ((U.functor.map f).app n))
    (h₃ : ∀ (m : M) (b : B) (n : N), G.map (U.balancing m b n).hom ≫ (θ m (b ⊙ₗ n)).hom =
      (θ (m ⊙ᵣ b) n).hom ≫ G'.map (U.balancing m b n).hom) :
    ∃! e : G ≅ G', ∀ (m : M) (n : N), e.hom.app ((U.functor.obj m).obj n) = (θ m n).hom := by
  have := hU.isEquivalence
  let Φ := postcompBalanced k L U hU.isCocontinuousBilinear
  let t : U.postcomp G hG.isRightExactLinear ≅ U.postcomp G' hG'.isRightExactLinear :=
    TensorCat.BalancedFunctor.isoMk (NatIso.ofComponents
      (fun m => NatIso.ofComponents (θ m) fun g => h₁ m g) fun f => NatTrans.ext (funext (h₂ f))) h₃
  let e : (⟨G, hG⟩ : (cocontinuousLinear k Q L).FullSubcategory) ≅ ⟨G', hG'⟩ :=
    Φ.preimageIso (ObjectProperty.isoMk _ t)
  have he : ∀ (m : M) (n : N), e.hom.hom.app ((U.functor.obj m).obj n) = (θ m n).hom := fun m n =>
    congrArg (fun t => (t.hom.natTrans.app m).app n)
      (Φ.map_preimage (X := ⟨G, hG⟩) (Y := ⟨G', hG'⟩) (ObjectProperty.isoMk _ t).hom)
  exact ⟨(cocontinuousLinear k Q L).ι.mapIso e, he, fun e' he' => Iso.ext
    (hU.natTrans_ext hG hG' _ _ fun m n => (he' m n).trans (he m n).symm)⟩

end IsUniversalFor

end PrTensor
