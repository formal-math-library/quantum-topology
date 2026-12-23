import Canon.Bridge.Proofs.HigherCat.Completion.Extension
import Canon.HigherCat.RowsAmbient
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Values of chains of maps to a power of a row

A point of the `Γ`-object of all maps into the powers of a family of rows is a chain of maps from
the shape of its multi-index.  This shape does not depend on the length of the chain.  So a face of
the chain is a simplex of maps from the shape of every multi-index with the same other entries.

## Main definitions and results

* `PrTensor.shapeMaps`: the maps from the shape of a multi-index to a power of a row.
* `PrTensor.toGammaSpace_rowsAmbient_map`: the `Γ`-object of all maps consists of the chains in
  them.
* `PrTensor.pointChain`: the chain of a point.
* `PrTensor.chainValue`: its faces, over another multi-index.
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory Opposite Simplicial InfinityCat HigherCat HigherCat.Bridge

namespace PrTensor

variable {m n : ℕ}

/-- The direction of the chains of maps. -/
abbrev chainIndex (n m : ℕ) : Fin (n + 1 + m) :=
  Fin.castAdd m (Fin.last n)

/-- The maps from the shape of a multi-index to the simplicial set containing a power of a row. -/
def shapeMaps (𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) (n : ℕ) :
    Canon.SegalGamma × (Canon.MultiSimplex (n + 1 + m))ᵒᵖ ⥤ SSet.{u} :=
  Functor.prod'
      (Functor.prod (fromCanonGamma ⋙ gammaUnder.{u}.rightOp) ((dropFunctor (n + 1) m).op ⋙ 𝒱) ⋙
        Functor.uncurry.obj MonoidalClosed.internalHom ⋙ tensorRight (NDelta.{u} n))
      (CategoryTheory.Prod.snd _ _ ⋙
        (takeFunctor (n + 1) m ⋙ initFunctor n ⋙ NDelta.overFunctor.{u} n).op) ⋙
    Functor.uncurry.obj MonoidalClosed.internalHom.flip

variable {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {p q r : Canon.SegalGamma × (Canon.MultiSimplex (n + 1 + m))ᵒᵖ}

/-- The restriction of the maps, written out. -/
theorem shapeMaps_map (φ : p ⟶ q) : (shapeMaps 𝒱 n).map φ =
    (ihom _).map (((MonoidalClosed.pre (gammaUnder.{u}.map (fromCanonGamma.map φ.1).op)).app _ ≫
        (ihom _).map (𝒱.map ((dropFunctor (n + 1) m).map φ.2.unop).op)) ▷ NDelta.{u} n) ≫
      (MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map ((initFunctor n).map
        ((takeFunctor (n + 1) m).map φ.2.unop)))).app _ :=
  rfl

/-- The restriction of the maps does not depend on the direction of the chains. -/
theorem shapeMaps_map_congr {φ ψ : p ⟶ q} (h₁ : φ.1 = ψ.1)
    (h₂ : ∀ l, l ≠ chainIndex n m → φ.2.unop l = ψ.2.unop l) :
    (shapeMaps 𝒱 n).map φ = (shapeMaps 𝒱 n).map ψ := by
  have e₁ : (initFunctor n).map ((takeFunctor (n + 1) m).map φ.2.unop) =
      (initFunctor n).map ((takeFunctor (n + 1) m).map ψ.2.unop) :=
    funext fun l => h₂ _ fun h => (Fin.castSucc_lt_last l).ne (Fin.castAdd_injective _ _ h)
  have e₂ : (dropFunctor (n + 1) m).map φ.2.unop = (dropFunctor (n + 1) m).map ψ.2.unop :=
    funext fun l => h₂ _ fun h => absurd (congrArg Fin.val h) (by simp; omega)
  rw [shapeMaps_map, shapeMaps_map, h₁, e₁, e₂]

/-- Restrictions of chains of maps, one variable after the other or all at once. -/
theorem map_pre_eq {D D' O O' G G' V V' : SSet.{u}} (N : SSet.{u}) (δ : D' ⟶ D) (θ : O' ⟶ O)
    (α : G' ⟶ G) (φ : V ⟶ V') :
    (ihom D).map ((ihom O).map ((MonoidalClosed.pre α).app V ▷ N)) ≫
        ((ihom D).map ((ihom O).map ((ihom G').map φ ▷ N)) ≫
          ((ihom D).map ((MonoidalClosed.pre θ).app _) ≫ (MonoidalClosed.pre δ).app _)) =
      (ihom D).map ((ihom O).map (((MonoidalClosed.pre α).app V ≫ (ihom G').map φ) ▷ N) ≫
        (MonoidalClosed.pre θ).app _) ≫ (MonoidalClosed.pre δ).app _ := by
  simp only [Functor.map_comp, comp_whiskerRight, Category.assoc]

/-- The `Γ`-object of all maps into the powers of the rows consists of the chains of maps from the
shapes. -/
theorem toGammaSpace_rowsAmbient_map (φ : p ⟶ q) : (toGammaSpace (rowsAmbient 𝒱 n)).map φ =
    (ihom (SSet.stdSimplex.{u}.obj (p.2.unop (chainIndex n m)))).map ((shapeMaps 𝒱 n).map φ) ≫
      (MonoidalClosed.pre (SSet.stdSimplex.{u}.map (φ.2.unop (chainIndex n m)))).app
        ((shapeMaps 𝒱 n).obj q) :=
  map_pre_eq _ _ _ _ _

/-- A map of maps, restricted on both sides. -/
theorem homVertexEquiv_symm_map_pre {D D' A B : SSet.{u}} (δ : D' ⟶ D) (h : A ⟶ B)
    (y : ((ihom D).obj A) _⦋0⦌) :
    (homVertexEquiv D' B).symm (((ihom D).map h ≫ (MonoidalClosed.pre δ).app B).app _ y) =
      δ ≫ (homVertexEquiv D A).symm y ≫ h := by
  rw [NatTrans.comp_app_apply, InfinityCat.homVertexEquiv_symm_pre_app, homVertexEquiv_symm_map_app]

/-- The chain of maps of a point. -/
def pointChain (y : ((toGammaSpace (rowsAmbient 𝒱 n)).obj p) _⦋0⦌) :
    SSet.stdSimplex.{u}.obj (p.2.unop (chainIndex n m)) ⟶ (shapeMaps 𝒱 n).obj p :=
  (homVertexEquiv (SSet.stdSimplex.obj (p.2.unop (chainIndex n m))) ((shapeMaps 𝒱 n).obj p)).symm y

/-- The chain of a point is natural. -/
theorem pointChain_map (φ : p ⟶ q) (y : ((toGammaSpace (rowsAmbient 𝒱 n)).obj p) _⦋0⦌) :
    pointChain (((toGammaSpace (rowsAmbient 𝒱 n)).map φ).app _ y) =
      SSet.stdSimplex.{u}.map (φ.2.unop (chainIndex n m)) ≫ pointChain y ≫
        (shapeMaps 𝒱 n).map φ := by
  rw [toGammaSpace_rowsAmbient_map]
  exact homVertexEquiv_symm_map_pre _ _ _

variable (y : ((toGammaSpace (rowsAmbient 𝒱 n)).obj p) _⦋0⦌) {j : SimplexCategory}

/-- The face `a` of the chain of a point, restricted along `ψ`. -/
def chainValue (a : j ⟶ p.2.unop (chainIndex n m)) (ψ : p ⟶ q) :
    ((shapeMaps 𝒱 n).obj q).obj (op j) :=
  (pointChain y ≫ (shapeMaps 𝒱 n).map ψ).app (op j) (SSet.stdSimplex.objEquiv.symm a)

/-- Faces do not depend on the restriction in the direction of the chains. -/
theorem chainValue_congr {a b : j ⟶ p.2.unop (chainIndex n m)} (h : a = b) {φ ψ : p ⟶ q}
    (h₁ : φ.1 = ψ.1) (h₂ : ∀ l, l ≠ chainIndex n m → φ.2.unop l = ψ.2.unop l) :
    chainValue y a φ = chainValue y b ψ := by
  rw [h, chainValue, chainValue, shapeMaps_map_congr h₁ h₂]

/-- The faces of a restricted chain. -/
theorem chainValue_map (φ : p ⟶ q) (a : j ⟶ q.2.unop (chainIndex n m)) (ψ : q ⟶ r) :
    chainValue (((toGammaSpace (rowsAmbient 𝒱 n)).map φ).app _ y) a ψ =
      chainValue y (a ≫ φ.2.unop _) (φ ≫ ψ) := by
  rw [chainValue, pointChain_map, chainValue, Functor.map_comp]
  rfl

/-- The faces of a face. -/
theorem map_chainValue {j' : SimplexCategory} (g : j' ⟶ j) (a : j ⟶ p.2.unop (chainIndex n m))
    (ψ : p ⟶ q) :
    ((shapeMaps 𝒱 n).obj q).map g.op (chainValue y a ψ) = chainValue y (g ≫ a) ψ :=
  (NatTrans.naturality_apply _ g.op _).symm

/-- The restrictions of a face. -/
theorem app_chainValue (a : j ⟶ p.2.unop (chainIndex n m)) (ψ : p ⟶ q) (χ : q ⟶ r) :
    ((shapeMaps 𝒱 n).map χ).app _ (chainValue y a ψ) = chainValue y a (ψ ≫ χ) := by
  rw [chainValue, chainValue, Functor.map_comp]
  rfl

end PrTensor
