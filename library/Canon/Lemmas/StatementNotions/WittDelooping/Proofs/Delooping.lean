import Canon.Lemmas.StatementNotions.WittDelooping.Proofs.LoopGroups
import Canon.Lemmas.StatementNotions.WittDelooping.Proofs.ProductLoops

/-!
# The delooping of a category with a product

The classifying space of a category with a weak product is the space of loops of another superspace,
the bar construction.  The composition of loops is the product of objects.  So the classes of maps
to the category form groups, and the bar construction is a delooping of them.

## Main definitions

* `StatementNotions.ProductDelooping`: deloopings whose sum is a product of objects.

## Main results

* `StatementNotions.ProductDelooping.exists_add_eq`: the product determines the sum.
* `StatementNotions.WeakProduct.exists_productDelooping`: categories with a weak product have one.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion FurtherProofs
open Superspace (toMapSpace)

noncomputable section

namespace StatementNotions

variable {C D : Type 1} [SmallCategory C] [SmallCategory D] {θ : IdInvolution C}
  {η : IdInvolution D} {F : D × D ⥤ D} (hF : ∀ X, F.map ((η.prod η).app X) = η.app (F.obj X))

/-- A delooping of the classes of maps to a category `D`, for which the sum is the product `F` of
objects of `D`. -/
structure ProductDelooping (h : Superspace.{0}ᵒᵖ ⥤ AddCommGrpCat.{1}) extends Delooping h where
  /-- The space of degree five is connected. -/
  connected : Subsingleton (SSet.π₀ space.X)
  /-- The objects of `D` as loops. -/
  toLoops : η.superspace ⟶ loopSuperspace zero
  /-- The loops are the category `D`. -/
  isEquivariantWeakEquivalence_toLoops : IsEquivariantWeakEquivalence toLoops
  /-- The product of two objects is the composition of their loops. -/
  toLoops_product :
    autEquiv zero _ (SSet.π₀.mk (toMapSpace (η.prodFst η ≫ toLoops))) *
        autEquiv zero _ (SSet.π₀.mk (toMapSpace (η.prodSnd η ≫ toLoops))) =
      autEquiv zero _ (SSet.π₀.mk (toMapSpace (IdInvolution.superspaceMap F hF ≫ toLoops)))

variable {hF}

/-- **The product determines the sum**: the sum of classes is given by a map `m` on the loops that
restricts to the product of objects. -/
theorem ProductDelooping.exists_add_eq {h : Superspace.{0}ᵒᵖ ⥤ AddCommGrpCat.{1}}
    (W : ProductDelooping hF h) : ∃ m : (Superspace.mapSpace
        ((loopSuperspace W.zero).prod (loopSuperspace W.zero)) (loopSuperspace W.zero)) _⦋0⦌,
      combineMaps m (toMapSpace (η.prodFst η ≫ W.toLoops)) (toMapSpace (η.prodSnd η ≫ W.toLoops)) =
          SSet.π₀.mk (toMapSpace (IdInvolution.superspaceMap F hF ≫ W.toLoops)) ∧
      ∀ {X : Superspace.{0}} a b, (W.classesIso.inv.app (op X) (SSet.π₀.mk a) +
          W.classesIso.inv.app (op X) (SSet.π₀.mk b) : h.obj (op X)) =
        W.classesIso.inv.app (op X) (combineMaps m a b) := by
  obtain ⟨m, hm⟩ := exists_loopMul W.zero
  exact ⟨m, (autEquiv W.zero _).injective ((hm _ _).trans W.toLoops_product), fun {X} a b =>
    (map_add (W.loops X).symm (.ofMul (autEquiv W.zero _ (SSet.π₀.mk a)))
      (.ofMul (autEquiv W.zero _ (SSet.π₀.mk b)))).symm.trans
        (congrArg (fun c => (W.loops X).symm (.ofMul c)) (hm a b).symm)⟩

/-- The bar construction is connected. -/
instance (M : (ActionSimplex BZTwo.{1}.X)ᵒᵖ ⥤ MonCat.{1}) :
    Subsingleton (SSet.π₀ (barSpace M).X) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
  refine congrArg SSet.π₀.mk (functor_singleObj_ext fun {i j} f => ?_)
  obtain rfl := Subsingleton.elim (α := Fin 1) i j
  obtain rfl := Subsingleton.elim f (𝟙 i)
  exact Eq.trans (b := (1 : M.obj _)) (CategoryTheory.Functor.map_id a i)
    (CategoryTheory.Functor.map_id b i).symm

/-- **A category with a product has a delooping**, if a functor `ι` to a category with a weak
product is an equivalence of classifying spaces and carries products to weak products, up to a
natural map.  The delooping is the bar construction of the weak product. -/
theorem WeakProduct.exists_productDelooping (P : WeakProduct θ) {ι : D ⥤ C}
    (hι : ∀ X, ι.map (η.app X) = θ.app (ι.obj X)) (hι' : IsWeakEquivalence (nerveMap ι))
    (α : ι.prod ι ⋙ P.product ⟶ F ⋙ ι) :
    ∃ (h : Superspace.{0}ᵒᵖ ⥤ AddCommGrpCat.{1}) (W : ProductDelooping hF h)
      (γ : barSpace P.monoid ⟶ W.space), IsEquivariantWeakEquivalence γ := by
  obtain ⟨R, r, hR, hr⟩ := ActionSimplex.exists_functor_mod_anodyneExtensions BZTwo.{1}.X
  have := hR (barSpace P.monoid)
  let γ : barSpace P.monoid ⟶ R.obj (barSpace P.monoid) := r.app _
  have hγ : IsEquivariantWeakEquivalence γ := .of_anodyneExtensions (hr _)
  let p : (η.prod η).superspace ⟶ (θ.prod θ).superspace :=
    IdInvolution.superspaceMap (ι.prod ι) fun X => Prod.ext (hι X.1) (hι X.2)
  refine ⟨_, ⟨loopDelooping _ fun _ => P.aut_constMap_comm hγ,
    hγ.bijective_mapπ₀.surjective.subsingleton, IdInvolution.superspaceMap ι hι ≫ P.toLoops γ,
    IsWeakEquivalence.comp hι' (P.isEquivariantWeakEquivalence_toLoops hγ),
    (P.loopClass_mul γ p).trans (congrArg (autEquiv _ _) ?_)⟩, γ, hγ⟩
  exact IdInvolution.homotopic_superspaceMap α
    (fun X => (congrArg P.product.map (Prod.ext (hι X.1) (hι X.2))).trans (P.product_map_app _ _))
    (fun X => (congrArg ι.map (hF X)).trans (hι _)) (P.toLoops γ)

end StatementNotions
