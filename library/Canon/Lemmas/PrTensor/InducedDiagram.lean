/-
Lemmas on diagrams of bimodule functors induced on composites of bimodule categories.
-/
import Canon.Lemmas.PrTensor.InducedFunctorUnique
import Mathlib.CategoryTheory.SingleObj

/-!
# Diagrams induced on composites: comparison of two induced functors

* `PrTensorLemmas.exists_bimoduleFunctor_iso_of_isInducedFunctorIso`: two families of
  isomorphisms that exhibit two bimodule functors as induced by the same pair, out of a
  relative Deligne–Kelly tensor product, give an isomorphism of bimodule functors with
  prescribed components at the objects `m ⊠ n`.
* `PrTensorLemmas.exists_isInducedFunctorIso_of_iso`: isomorphisms that exhibit a bimodule
  functor as induced are carried along an isomorphism of bimodule functors.
* `PrTensorLemmas.isCocontinuousLinear_bimodCatHom`: the underlying functor of a 2-morphism
  of the Morita theory of tensor categories is cocontinuous and linear.
* `PrTensorLemmas.bimodCatHom_ext_of_composite`: 3-morphisms out of a composite of bimodule
  categories are determined by their components at the objects `m ⊠ n`.
* `PrTensor.BimodCatB.scalarDiagram M f`: the scalars `f z` as a diagram of 3-endomorphisms
  of the identity 2-morphism of a bimodule category `M`, indexed by a monoid.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

section general

variable {k : Type u} [Field k]
variable {A B C : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} B]
  [MonoidalCategory B] [Category.{u} C] [MonoidalCategory C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [TensorCat.BimoduleCategory A B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [TensorCat.BimoduleCategory B C N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [TensorCat.BimoduleCategory A C P]
variable {M' : Type (u + 1)} [Category.{u} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction A M'] [MonoidalRightAction B M'] [TensorCat.BimoduleCategory A B M']
variable {N' : Type (u + 1)} [Category.{u} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction B N'] [MonoidalRightAction C N'] [TensorCat.BimoduleCategory B C N']
variable {P' : Type (u + 1)} [Category.{u} P'] [Preadditive P'] [Linear k P']
  [MonoidalLeftAction A P'] [MonoidalRightAction C P'] [TensorCat.BimoduleCategory A C P']
variable {b : TensorCat.BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (b.functor.obj m) C]
  {b' : TensorCat.BalancedFunctor k B M' N' P'}
  [∀ n : N', Functor.LeftLinear (b'.functor.flip.obj n) A]
  [∀ m : M', Functor.RightLinear (b'.functor.obj m) C]
  {F : TensorCat.BimoduleFunctor k A B M M'} {G : TensorCat.BimoduleFunctor k B C N N'}
  {H H' : TensorCat.BimoduleFunctor k A C P P'}

/-- Two families of isomorphisms `e m n : H (b (m, n)) ≅ b' (F m, G n)` and
`e' m n : H' (b (m, n)) ≅ b' (F m, G n)` that exhibit `H` and `H'` as induced by the same
pair of bimodule functors, out of a relative Deligne–Kelly tensor product `b`, give an
isomorphism of bimodule functors `H ≅ H'` with components `(e m n).hom ≫ (e' m n).inv` at
the objects `b (m, n)`, in the presentable setting. -/
theorem exists_bimoduleFunctor_iso_of_isInducedFunctorIso
    (hb : IsRelativeDeligneKellyProduct k b) [IsLocallyPresentable.{u} P']
    (hH : IsCocontinuousLinear k H.toFunctor) (hH' : IsCocontinuousLinear k H'.toFunctor)
    (hPl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hPr : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hP'l : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P').obj a))
    (hP'r : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P').obj c))
    {e : ∀ (m : M) (n : N), H.toFunctor.obj ((b.functor.obj m).obj n) ≅
      (b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
    {e' : ∀ (m : M) (n : N), H'.toFunctor.obj ((b.functor.obj m).obj n) ≅
      (b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
    (he : TensorCat.IsInducedFunctorIso b b' F G H e)
    (he' : TensorCat.IsInducedFunctorIso b b' F G H' e') :
    ∃ η : H ≅ H', ∀ (m : M) (n : N),
      η.hom.1.app ((b.functor.obj m).obj n) = (e m n).hom ≫ (e' m n).inv := by
  obtain ⟨φ, hφ⟩ := exists_natTrans_of_isInducedFunctorIso hb hH hH' he he'
  obtain ⟨ψ, hψ⟩ := exists_natTrans_of_isInducedFunctorIso hb hH' hH he' he
  have hφψ : φ ≫ ψ = 𝟙 H.toFunctor :=
    hb.natTrans_ext hH hH _ _ fun m n => by
      rw [NatTrans.comp_app, hφ, hψ, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
        NatTrans.id_app]
  have hψφ : ψ ≫ φ = 𝟙 H'.toFunctor :=
    hb.natTrans_ext hH' hH' _ _ fun m n => by
      rw [NatTrans.comp_app, hφ, hψ, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
        NatTrans.id_app]
  let η : H ⟶ H' :=
    ⟨φ, δₗ_comp_actionHomRight_of_isInducedFunctorIso hb hH hH' hPl hP'l he he' φ hφ,
      δᵣ_comp_actionHomLeft_of_isInducedFunctorIso hb hH hH' hPr hP'r he he' φ hφ⟩
  have hη : IsIso η := TensorCat.BimoduleFunctor.isIso_of_isIso_val η ⟨ψ, hφψ, hψφ⟩
  exact ⟨asIso η, hφ⟩

/-- Isomorphisms that exhibit a bimodule functor `H` as induced by `(F, G)` give, along an
isomorphism of bimodule functors `η : H ≅ H'`, isomorphisms that exhibit `H'` as induced by
`(F, G)`: the components of the inverse of `η` at the objects `b (m, n)` followed by the
given isomorphisms. -/
theorem exists_isInducedFunctorIso_of_iso (η : H ≅ H')
    {e : ∀ (m : M) (n : N), H.toFunctor.obj ((b.functor.obj m).obj n) ≅
      (b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
    (h : TensorCat.IsInducedFunctorIso b b' F G H e) :
    ∃ e' : ∀ (m : M) (n : N), H'.toFunctor.obj ((b.functor.obj m).obj n) ≅
        (b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n),
      TensorCat.IsInducedFunctorIso b b' F G H' e' ∧ ∀ (m : M) (n : N),
        (e' m n).hom = η.inv.1.app ((b.functor.obj m).obj n) ≫ (e m n).hom := by
  obtain ⟨hnat, hbal, hl, hr⟩ := h
  have hinv : ∀ p : P, η.inv.1.app p ≫ η.hom.1.app p = 𝟙 _ := fun p =>
    congrArg (fun t : H' ⟶ H' => t.1.app p) η.inv_hom_id
  have hhom : ∀ p : P, η.hom.1.app p ≫ η.inv.1.app p = 𝟙 _ := fun p =>
    congrArg (fun t : H ⟶ H => t.1.app p) η.hom_inv_id
  let ι : ∀ p : P, H'.toFunctor.obj p ≅ H.toFunctor.obj p := fun p =>
    ⟨η.inv.1.app p, η.hom.1.app p, hinv p, hhom p⟩
  refine ⟨fun m n => ι ((b.functor.obj m).obj n) ≪≫ e m n, ⟨?_, ?_, ?_, ?_⟩, fun m n => rfl⟩
  · intro m m' n n' f g
    have h1 := η.inv.1.naturality ((b.functor.map f).app n ≫ (b.functor.obj m').map g)
    change H'.toFunctor.map ((b.functor.map f).app n ≫ (b.functor.obj m').map g) ≫
        η.inv.1.app ((b.functor.obj m').obj n') ≫ (e m' n').hom =
      (η.inv.1.app ((b.functor.obj m).obj n) ≫ (e m n).hom) ≫
        (b'.functor.map (F.toFunctor.map f)).app (G.toFunctor.obj n) ≫
          (b'.functor.obj (F.toFunctor.obj m')).map (G.toFunctor.map g)
    rw [reassoc_of% h1, hnat f g, Category.assoc]
  · intro m β n
    have h1 := η.inv.1.naturality (b.balancing m β n).hom
    change H'.toFunctor.map (b.balancing m β n).hom ≫
        (η.inv.1.app ((b.functor.obj m).obj (β ⊙ₗ n)) ≫ (e m (β ⊙ₗ n)).hom) ≫
          (b'.functor.obj (F.toFunctor.obj m)).map (δₗ G.toFunctor β n) =
      (η.inv.1.app ((b.functor.obj (m ⊙ᵣ β)).obj n) ≫ (e (m ⊙ᵣ β) n).hom) ≫
        (b'.functor.map (δᵣ F.toFunctor m β)).app (G.toFunctor.obj n) ≫
          (b'.balancing (F.toFunctor.obj m) β (G.toFunctor.obj n)).hom
    rw [Category.assoc, reassoc_of% h1, hbal m β n, Category.assoc]
  · intro a m n
    have h1 := η.inv.1.naturality (δₗ (b.functor.flip.obj n) a m)
    have h2 := η.inv.2.1 a ((b.functor.obj m).obj n)
    change H'.toFunctor.map (δₗ (b.functor.flip.obj n) a m) ≫
        δₗ H'.toFunctor a ((b.functor.obj m).obj n) ≫
          (a ⊴ₗ (η.inv.1.app ((b.functor.obj m).obj n) ≫ (e m n).hom)) =
      (η.inv.1.app ((b.functor.obj (a ⊙ₗ m)).obj n) ≫ (e (a ⊙ₗ m) n).hom) ≫
        (b'.functor.map (δₗ F.toFunctor a m)).app (G.toFunctor.obj n) ≫
          δₗ (b'.functor.flip.obj (G.toFunctor.obj n)) a (F.toFunctor.obj m)
    rw [MonoidalLeftAction.actionHomRight_comp, reassoc_of% h2, Category.assoc, ← hl a m n]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun t => t ≫ δₗ H.toFunctor a ((b.functor.obj m).obj n) ≫
        (a ⊴ₗ (e m n).hom)) h1).trans (Category.assoc _ _ _))
  · intro m n c
    have h1 := η.inv.1.naturality (δᵣ (b.functor.obj m) n c)
    have h2 := η.inv.2.2 ((b.functor.obj m).obj n) c
    change H'.toFunctor.map (δᵣ (b.functor.obj m) n c) ≫
        δᵣ H'.toFunctor ((b.functor.obj m).obj n) c ≫
          ((η.inv.1.app ((b.functor.obj m).obj n) ≫ (e m n).hom) ⊵ᵣ c) =
      (η.inv.1.app ((b.functor.obj m).obj (n ⊙ᵣ c)) ≫ (e m (n ⊙ᵣ c)).hom) ≫
        (b'.functor.obj (F.toFunctor.obj m)).map (δᵣ G.toFunctor n c) ≫
          δᵣ (b'.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj n) c
    rw [MonoidalRightAction.comp_actionHomLeft, reassoc_of% h2, Category.assoc, ← hr m n c]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun t => t ≫ δᵣ H.toFunctor ((b.functor.obj m).obj n) c ≫
        ((e m n).hom ⊵ᵣ c)) h1).trans (Category.assoc _ _ _))

end general

section bimodule

variable {k : Type u} [Field k] {A B C : TensCat k} {M M' : BimodCatB A B}
  {N N' : BimodCatB B C} {Q Q' : BimodCatB A C}

/-- The underlying functor of a cocontinuous bimodule functor is cocontinuous and linear. -/
theorem isCocontinuousLinear_bimodCatHom (H : Q ⟶ Q') :
    IsCocontinuousLinear k H.toBimoduleFunctor.toFunctor :=
  ⟨H.toBimoduleFunctor.isRightExactLinear.1, H.toBimoduleFunctor.isRightExactLinear.2.1,
    H.preservesColimits⟩

/-- Bimodule transformations between cocontinuous bimodule functors out of a composite of
bimodule categories are determined by their components at the objects `m ⊠ n`. -/
theorem bimodCatHom_ext_of_composite (c : BimodCatB.Composite M N Q) {H H' : Q ⟶ Q'}
    (γ γ' : H ⟶ H')
    (h : ∀ (m : M.carrier) (n : N.carrier),
      γ.1.app ((c.functor.functor.obj m).obj n) = γ'.1.app ((c.functor.functor.obj m).obj n)) :
    γ = γ' := by
  have := Q'.isLocallyPresentable
  exact TensorCat.BimoduleFunctor.hom_ext
    (c.isRelativeDeligneKellyProduct.natTrans_ext (isCocontinuousLinear_bimodCatHom H)
      (isCocontinuousLinear_bimodCatHom H') _ _ h)

/-- Two families of isomorphisms that exhibit the cocontinuous bimodule functors `H` and
`H'` as induced on composites by the same pair `F`, `G` give an isomorphism `H ≅ H'` of
2-morphisms with components `(e m n).hom ≫ (e' m n).inv` at the objects `m ⊠ n`. -/
theorem exists_bimodCatHom_iso_of_isInducedFunctorIso (c : BimodCatB.Composite M N Q)
    (c' : BimodCatB.Composite M' N' Q') {F : M ⟶ M'} {G : N ⟶ N'} {H H' : Q ⟶ Q'}
    {e : ∀ (m : M.carrier) (n : N.carrier),
      H.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F.toBimoduleFunctor.toFunctor.obj m)).obj
          (G.toBimoduleFunctor.toFunctor.obj n)}
    {e' : ∀ (m : M.carrier) (n : N.carrier),
      H'.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F.toBimoduleFunctor.toFunctor.obj m)).obj
          (G.toBimoduleFunctor.toFunctor.obj n)}
    (he : TensorCat.IsInducedFunctorIso c.functor c'.functor F.toBimoduleFunctor
      G.toBimoduleFunctor H.toBimoduleFunctor e)
    (he' : TensorCat.IsInducedFunctorIso c.functor c'.functor F.toBimoduleFunctor
      G.toBimoduleFunctor H'.toBimoduleFunctor e') :
    ∃ η : H ≅ H', ∀ (m : M.carrier) (n : N.carrier),
      η.hom.1.app ((c.functor.functor.obj m).obj n) = (e m n).hom ≫ (e' m n).inv := by
  have := Q'.isLocallyPresentable
  obtain ⟨η, hη⟩ := exists_bimoduleFunctor_iso_of_isInducedFunctorIso
    c.isRelativeDeligneKellyProduct (isCocontinuousLinear_bimodCatHom H)
    (isCocontinuousLinear_bimodCatHom H') Q.leftAction_bilinear.1 Q.rightAction_bilinear.1
    Q'.leftAction_bilinear.1 Q'.rightAction_bilinear.1 he he'
  exact ⟨⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩, hη⟩

end bimodule

end PrTensorLemmas

namespace PrTensor.BimodCatB

open CategoryTheory

universe u

variable {k : Type u} [Field k] {A B : TensCat k}

/-- The scalars as a diagram: for a morphism `f` from a monoid `G` to the multiplicative
monoid of `k`, the functor from the category with one object and the elements of `G` as
morphisms that sends `z` to the scalar `f z`, a 3-endomorphism of the identity 2-morphism of
the bimodule category `M`. -/
def scalarDiagram (M : BimodCatB A B) {G : Type*} [Monoid G] (f : G →* k) :
    SingleObj G ⥤ (M ⟶ M) where
  obj _ := 𝟙 M
  map z := scalar M (f z)
  map_id _ := (congrArg (scalar M) f.map_one).trans (scalar_one M)
  map_comp z z' := by
    change scalar M (f (z' * z)) = scalar M (f z) ≫ scalar M (f z')
    rw [map_mul, mul_comm, scalar_mul]

end PrTensor.BimodCatB
