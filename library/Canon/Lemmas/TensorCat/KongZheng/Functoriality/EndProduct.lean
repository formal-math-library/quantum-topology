/-
The product of two categories of bimodule endofunctors into the endofunctors of a composite.
-/
import Canon.Lemmas.TensorCat.InducedFunctorExistence
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.InducedHom
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.TensorCat.FinBimodEnd

/-!
# The product of endofunctor categories

For a composite `c` presenting `P` as `M ⊠_B N`, a pair of bimodule endofunctors `F` of `M` and
`G` of `N` induces an endofunctor of `P`.

* `TensorCat.FinBimodCat.Composite.endProd c F G`: a choice of it, with the isomorphisms
  `endProdIso` to `F m ⊠ G n`.
* `TensorCat.FinBimodCat.Composite.endProdMap c α β`: the transformation induced by a pair of
  transformations; it is the only one with the components `α m ⊠ β n` (`endHom_ext`).
* `TensorCat.FinBimodCat.Composite.endProdFunctor c`: the bifunctor
  `Fun_{A|B}(M, M) × Fun_{B|C}(N, N) ⥤ Fun_{A|C}(P, P)`.
-/

noncomputable section

namespace TensorCat.FinBimodCat.Composite

open CategoryTheory MonoidalCategory BalancedFunctor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B}
  {N : FinBimodCat k B C} {P : FinBimodCat k A C} (c : Composite M N P)

/-- A pair of endofunctors induces one. -/
theorem exists_endProd (F : M ⟶ M) (G : N ⟶ N) : ∃ H : P ⟶ P, c.IsInduced c F G H :=
  c.isRelativeDeligneProduct.exists_isInducedFunctor P.isFiniteAbelian.abelian
    c.isBimoduleBalanced c.isBimoduleBalanced P.leftAction_bilinear.1
    P.rightAction_bilinear.1 P.leftAction_bilinear.1 P.rightAction_bilinear.1 F G

/-- The endofunctor of `P` induced by `F` and `G`. -/
def endProd (F : M ⟶ M) (G : N ⟶ N) : P ⟶ P :=
  (c.exists_endProd F G).choose

/-- The isomorphisms `(F ⊠ G) (m ⊠ n) ≅ F m ⊠ G n`. -/
def endProdIso (F : M ⟶ M) (G : N ⟶ N) (m : M.carrier) (n : N.carrier) :
    (c.endProd F G).toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n) :=
  (c.exists_endProd F G).choose_spec.choose m n

/-- The comparison of the product of two endofunctors is an induced isomorphism. -/
theorem isInducedIso_endProdIso (F : M ⟶ M) (G : N ⟶ N) :
    c.IsInducedIso c F G (c.endProd F G) (c.endProdIso F G) :=
  (c.exists_endProd F G).choose_spec.choose_spec

/-- Transformations out of an endofunctor of `P` are determined at the objects `m ⊠ n`. -/
theorem endHom_ext {H H' : P ⟶ P} {γ γ' : H ⟶ H'}
    (h : ∀ (m : M.carrier) (n : N.carrier), γ.1.app ((c.functor.functor.obj m).obj n) =
      γ'.1.app ((c.functor.functor.obj m).obj n)) : γ = γ' :=
  BimoduleFunctor.hom_ext (c.isRelativeDeligneProduct.natTrans_ext P.isFiniteAbelian.abelian
    H.isRightExactLinear H'.isRightExactLinear h)

/-- A transformation that is invertible at the objects `m ⊠ n` is invertible. -/
theorem endHom_isIso {H H' : P ⟶ P} (γ : H ⟶ H')
    (h : ∀ (m : M.carrier) (n : N.carrier),
      IsIso (γ.1.app ((c.functor.functor.obj m).obj n))) : IsIso γ :=
  BimoduleFunctor.isIso_of_isIso_val γ (c.isRelativeDeligneProduct.isIso_of_isIso_app
    P.isFiniteAbelian.abelian H.isRightExactLinear H'.isRightExactLinear γ.1 h)

variable {F F' F'' : M ⟶ M} {G G' G'' : N ⟶ N}

/-- The component `α m ⊠ β n` of a pair of transformations. -/
def pairFamily (α : F ⟶ F') (β : G ⟶ G') (m : M.carrier) (n : N.carrier) :
    (c.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n) ⟶
      (c.functor.functor.obj (F'.toFunctor.obj m)).obj (G'.toFunctor.obj n) :=
  (c.functor.functor.map (α.1.app m)).app (G.toFunctor.obj n) ≫
    (c.functor.functor.obj (F'.toFunctor.obj m)).map (β.1.app n)

/-- A pair of morphisms of endofunctors gives a balanced family. -/
theorem isBalancedFamily_pairFamily (α : F ⟶ F') (β : G ⟶ G') :
    c.functor.IsBalancedFamily F.toFunctor F'.toFunctor G.toFunctor G'.toFunctor
      (c.pairFamily α β) := by
  refine ⟨fun {m m'} s n => ?_, fun m {n n'} s => ?_, fun m d n => ?_⟩
  · simp only [pairFamily, Category.assoc]
    rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, α.1.naturality, Functor.map_comp,
      NatTrans.comp_app, Category.assoc, NatTrans.naturality]
  · simp only [pairFamily, Category.assoc]
    rw [NatTrans.naturality_assoc, ← Functor.map_comp, β.1.naturality, Functor.map_comp]
  · simp only [pairFamily, Category.assoc]
    rw [NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp, ← α.2.2 m d]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [NatTrans.naturality_assoc, c.functor.balancing_naturality_right,
      reassoc_of% (c.functor.balancing_naturality_left (α.1.app m) d (G.toFunctor.obj n)),
      ← Functor.map_comp, ← Functor.map_comp, ← β.2.1 d n,
      Functor.LeftLinear.μₗ_comp_δₗ_assoc]

/-- A pair of morphisms of endofunctors gives a family compatible with the outer actions. -/
theorem isOuterCompatible_pairFamily (α : F ⟶ F') (β : G ⟶ G') :
    c.functor.IsOuterCompatible (A := A.carrier) (C := C.carrier) F.toFunctor F'.toFunctor
      G.toFunctor G'.toFunctor (c.pairFamily α β) := by
  obtain ⟨h1, h2, -, -, -⟩ := c.isBimoduleBalanced
  refine ⟨fun a m n => ?_, fun m n x => ?_⟩
  · simp only [pairFamily, Category.assoc, MonoidalLeftAction.actionHomRight_comp]
    rw [NatTrans.naturality_assoc, h1, ← NatTrans.comp_app_assoc, ← Functor.map_comp, ← α.2.1 a m]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    exact congrArg (_ ≫ ·)
      (δₗ_naturality_right_assoc (c.functor.functor.flip.obj _) a (α.1.app m) _)
  · simp only [pairFamily, Category.assoc, MonoidalRightAction.comp_actionHomLeft]
    rw [← Functor.map_comp_assoc, ← β.2.2 n x]
    simp only [Functor.map_comp, Category.assoc]
    rw [δᵣ_naturality_left, ← NatTrans.naturality_assoc, reassoc_of% h2]

/-- The transformation induced by a pair of transformations. -/
def endProdMap (α : F ⟶ F') (β : G ⟶ G') : c.endProd F G ⟶ c.endProd F' G' :=
  ((c.isInducedIso_endProdIso F G).existsUnique_hom (c.isInducedIso_endProdIso F' G')
    (c.isBalancedFamily_pairFamily α β) (c.isOuterCompatible_pairFamily α β)).choose

/-- The product of two morphisms at a universal object is their pair, between the comparisons. -/
@[reassoc (attr := simp)]
theorem endProdMap_app (α : F ⟶ F') (β : G ⟶ G') (m : M.carrier) (n : N.carrier) :
    (c.endProdMap α β).1.app ((c.functor.functor.obj m).obj n) =
      (c.endProdIso F G m n).hom ≫
        (c.functor.functor.map (α.1.app m)).app (G.toFunctor.obj n) ≫
          (c.functor.functor.obj (F'.toFunctor.obj m)).map (β.1.app n) ≫
            (c.endProdIso F' G' m n).inv := by
  have h := ((c.isInducedIso_endProdIso F G).existsUnique_hom (c.isInducedIso_endProdIso F' G')
    (c.isBalancedFamily_pairFamily α β) (c.isOuterCompatible_pairFamily α β)).choose_spec.1 m n
  rw [Iso.inv_comp_eq, ← Iso.eq_comp_inv] at h
  rw [endProdMap, h]
  simp only [pairFamily, Category.assoc]

/-- The product of two identities is the identity. -/
theorem endProdMap_id (F : M ⟶ M) (G : N ⟶ N) : c.endProdMap (𝟙 F) (𝟙 G) = 𝟙 _ :=
  c.endHom_ext fun m n => by
    change _ = 𝟙 ((c.endProd F G).toFunctor.obj _)
    rw [endProdMap_app, show (𝟙 F : F ⟶ F).1.app m = 𝟙 _ from rfl,
      show (𝟙 G : G ⟶ G).1.app n = 𝟙 _ from rfl]
    simp

/-- The product of morphisms respects composition. -/
theorem endProdMap_comp (α : F ⟶ F') (α' : F' ⟶ F'') (β : G ⟶ G') (β' : G' ⟶ G'') :
    c.endProdMap (α ≫ α') (β ≫ β') = c.endProdMap α β ≫ c.endProdMap α' β' :=
  c.endHom_ext fun m n => by
    change _ = (c.endProdMap α β).1.app _ ≫ (c.endProdMap α' β').1.app _
    simp only [endProdMap_app, Category.assoc, Iso.inv_hom_id_assoc]
    rw [show (α ≫ α').1.app m = α.1.app m ≫ α'.1.app m from rfl,
      show (β ≫ β').1.app n = β.1.app n ≫ β'.1.app n from rfl]
    simp

/-- The bifunctor of induced endofunctors. -/
def endProdHom : (M ⟶ M) ⥤ (N ⟶ N) ⥤ (P ⟶ P) where
  obj F :=
    { obj := fun G => c.endProd F G
      map := fun β => c.endProdMap (𝟙 F) β
      map_id := fun _ => c.endProdMap_id _ _
      map_comp := fun β β' => by rw [← endProdMap_comp, Category.id_comp] }
  map α :=
    { app := fun G => c.endProdMap α (𝟙 G)
      naturality := fun G G' β => by
        change c.endProdMap _ _ ≫ c.endProdMap _ _ = c.endProdMap _ _ ≫ c.endProdMap _ _
        rw [← endProdMap_comp, ← endProdMap_comp]
        simp }
  map_id F := NatTrans.ext (funext fun _ => c.endProdMap_id _ _)
  map_comp α α' := NatTrans.ext (funext fun G => by
    change c.endProdMap _ _ = c.endProdMap _ _ ≫ c.endProdMap _ _
    rw [← endProdMap_comp, Category.id_comp])

/-- The bifunctor on the monoidal categories with `F ⊗ G = F ∘ G`. -/
def endProdFunctor : M.endCat ⥤ N.endCat ⥤ P.endCat :=
  endCat.toHom M ⋙ c.endProdHom ⋙ (Functor.whiskeringLeft _ _ _).obj (endCat.toHom N) ⋙
    (Functor.whiskeringRight _ _ _).obj (mopFunctor (EndMonoidal P))

section Linear

/-- The product of morphisms is additive in the first one. -/
theorem endProdMap_add_left (α α' : F ⟶ F') (β : G ⟶ G') :
    c.endProdMap (α + α') β = c.endProdMap α β + c.endProdMap α' β :=
  c.endHom_ext fun m n => by
    have := fun n => (c.functor.isRightExactBilinear.2 n).1
    rw [add₂_val_app]
    simp only [endProdMap_app, add₂_val_app]
    rw [show (c.functor.functor.map (α.1.app m + α'.1.app m)).app (G.toFunctor.obj n) = _ from
      (c.functor.functor.flip.obj (G.toFunctor.obj n)).map_add]
    simp

/-- The product of morphisms is additive in the second one. -/
theorem endProdMap_add_right (α : F ⟶ F') (β β' : G ⟶ G') :
    c.endProdMap α (β + β') = c.endProdMap α β + c.endProdMap α β' :=
  c.endHom_ext fun m n => by
    have := fun m => (c.functor.isRightExactBilinear.1 m).1
    rw [add₂_val_app]
    simp only [endProdMap_app, add₂_val_app]
    simp [Functor.map_add]

/-- The product of morphisms is linear in the first one. -/
theorem endProdMap_smul_left (r : k) (α : F ⟶ F') (β : G ⟶ G') :
    c.endProdMap (r • α) β = r • c.endProdMap α β :=
  c.endHom_ext fun m n => by
    have := fun n => (c.functor.isRightExactBilinear.2 n).2.1
    rw [smul₂_val_app]
    simp only [endProdMap_app, smul₂_val_app]
    rw [show (c.functor.functor.map (r • α.1.app m)).app (G.toFunctor.obj n) = _ from
      (c.functor.functor.flip.obj (G.toFunctor.obj n)).map_smul r (α.1.app m)]
    simp

/-- The product of morphisms is linear in the second one. -/
theorem endProdMap_smul_right (r : k) (α : F ⟶ F') (β : G ⟶ G') :
    c.endProdMap α (r • β) = r • c.endProdMap α β :=
  c.endHom_ext fun m n => by
    have := fun m => (c.functor.isRightExactBilinear.1 m).2.1
    rw [smul₂_val_app]
    simp only [endProdMap_app, smul₂_val_app]
    simp [Functor.map_smul]

/-- The bifunctor is right exact bilinear when the endofunctor categories are semisimple. -/
theorem isRightExactBilinear_endProdFunctor [IsLocallyFinite k M.endCat]
    [IsLocallyFinite k N.endCat] [IsLocallyFinite k P.endCat] [IsSemisimple M.endCat]
    [IsSemisimple N.endCat] : IsRightExactBilinear k c.endProdFunctor := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · have : (c.endProdFunctor.obj x).Additive := ⟨fun {_ _ f g} =>
      congrArg (mopFunctor (EndMonoidal P)).map (c.endProdMap_add_right _ f.unmop g.unmop)⟩
    exact ⟨this, ⟨fun f r =>
      congrArg (mopFunctor (EndMonoidal P)).map (c.endProdMap_smul_right r _ f.unmop)⟩,
      preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _⟩
  · have : (c.endProdFunctor.flip.obj y).Additive := ⟨fun {_ _ f g} =>
      congrArg (mopFunctor (EndMonoidal P)).map (c.endProdMap_add_left f.unmop g.unmop _)⟩
    exact ⟨this, ⟨fun f r =>
      congrArg (mopFunctor (EndMonoidal P)).map (c.endProdMap_smul_left r f.unmop _)⟩,
      preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _⟩

end Linear

end TensorCat.FinBimodCat.Composite
