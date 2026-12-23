import Canon.Lemmas.PrTensor.Proofs.StrictModel.ChainValues
import Canon.Lemmas.PrTensor.Proofs.StrictModel.SimplexMaps

/-!
# Chains of maps from points

A natural family of functions on the points of a `Γ`-object, with values in the chains of maps to
the powers of a row, gives maps on the simplices in the direction of the chains.  These induce a
natural family on the completion of the `Γ`-object in this direction.

## Main definitions and results

* `PrTensor.chainFamily`: the maps on the simplices in the direction of the chains.
* `PrTensor.ambientTrans`: the family on the completion.
* `PrTensor.conj_chainFamily_selfSimplex`: on the points themselves it is the given family.
-/

universe u a

noncomputable section

open CategoryTheory Opposite Simplicial InfinityCat HigherCat HigherCat.Bridge
open Canon.MultiSimplicialSpace (directionFunctor directionFunctor_obj_of_ne directionVertices
  directionFunctor_obj_self directionFunctor_map_self directionFunctor_map_of_ne
  directionVerticesMap directionFunctors directionFunctors_map_app_self selfSimplex)
open BraidedDualizability.BrTensModel.Small (UHom UTrans)

namespace PrTensor

section Directions

variable {N : ℕ} {i l : Fin N} {K K' : Canon.MultiSimplex N}

/-- A multi-index, with another value put in a coordinate. -/
def intoDirection (i : Fin N) (K : Canon.MultiSimplex N) (j : SimplexCategory) :
    K ⟶ (directionFunctor i K).obj j :=
  fun l => if h : l = i then SimplexCategory.const _ _ 0
    else eqToHom (directionFunctor_obj_of_ne h j).symm

/-- A multi-index is not changed in the other coordinates. -/
theorem intoDirection_of_ne (h : l ≠ i) {j : SimplexCategory} :
    intoDirection i K j l = eqToHom (directionFunctor_obj_of_ne h j).symm :=
  dif_neg h

/-- A map of multi-indices, with another value put in a coordinate, in the other coordinates. -/
theorem directionFunctors_map_app_of_ne (h : l ≠ i) (u : K ⟶ K') (j : SimplexCategory) :
    ((directionFunctors i).map u).app j l = eqToHom (directionFunctor_obj_of_ne h j) ≫ u l ≫
      eqToHom (directionFunctor_obj_of_ne h j).symm :=
  dif_neg h

end Directions

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {P : Canon.GammaSpace.{a} (n + 1 + m)}
  (f : ∀ p, (P.obj p) _⦋0⦌ → ((toGammaSpace (rowsAmbient 𝒱 n)).obj p) _⦋0⦌)
  (hf : ∀ ⦃p q : Canon.SegalGamma × (Canon.MultiSimplex (n + 1 + m))ᵒᵖ⦄ (φ : p ⟶ q)
    (x : (P.obj p) _⦋0⦌), f q ((P.map φ).app _ x) =
      ((toGammaSpace (rowsAmbient 𝒱 n)).map φ).app _ (f p x))
  {γ γ' : Canon.SegalGamma} {K K' : Canon.MultiSimplex (n + 1 + m)}

/-- The maps that the simplices in the direction of the chains give. -/
def chainFamily (γ : Canon.SegalGamma) (K : Canon.MultiSimplex (n + 1 + m)) :
    UHom ((directionVertices (chainIndex n m) (P.levels.obj γ)).obj (op K))
      ((shapeMaps 𝒱 n).obj (γ, op K)) where
  app j x := chainValue (p := (γ, op ((directionFunctor (chainIndex n m) K).obj j.unop)))
    (f (γ, op ((directionFunctor (chainIndex n m) K).obj j.unop)) x)
    (eqToHom (directionFunctor_obj_self _).symm)
    (q := (γ, op K)) (𝟙 γ, (intoDirection (chainIndex n m) K j.unop).op)
  naturality {j j'} g x := by
    refine (congrArg (fun y => chainValue y _ _) (hf (p := (γ, op _)) (q := (γ, op _))
      (𝟙 γ, ((directionFunctor (chainIndex n m) K).map g.unop).op) x)).trans
      ((chainValue_map _ _ _ _).trans ((chainValue_congr _ ?_ ?_ ?_).trans
        (map_chainValue _ g.unop _ _).symm))
    · refine (congrArg (_ ≫ ·) (directionFunctor_map_self g.unop)).trans ?_
      simp
    · exact Category.comp_id _
    · intro l hl
      refine (congrArg₂ (· ≫ ·) (intoDirection_of_ne hl)
        (directionFunctor_map_of_ne hl g.unop)).trans (Eq.trans ?_ (intoDirection_of_ne hl).symm)
      simp

/-- The maps are natural in the multi-index. -/
theorem chainFamily_commutes_index (u : K' ⟶ K) :
    (chainFamily f hf γ K).Commutes (chainFamily f hf γ K')
      ((directionVertices (chainIndex n m) (P.levels.obj γ)).map u.op)
      ((shapeMaps 𝒱 n).map (X := (γ, op K)) (Y := (γ, op K')) (𝟙 γ, u.op)) := by
  intro j x
  refine (congrArg (fun y => chainValue y _ _) (hf (p := (γ, op _)) (q := (γ, op _))
    (𝟙 γ, (((directionFunctors (chainIndex n m)).map u).app j.unop).op) x)).trans
      ((chainValue_map _ _ _ _).trans ((chainValue_congr _ ?_ ?_ ?_).trans
        (app_chainValue _ _ _ _).symm))
  · exact (congrArg (_ ≫ ·) (directionFunctors_map_app_self u j.unop)).trans (eqToHom_trans _ _)
  · rfl
  · intro l hl
    refine (congrArg₂ (· ≫ ·) (intoDirection_of_ne hl)
      (directionFunctors_map_app_of_ne hl u _)).trans
        (Eq.trans ?_ (congrArg (u l ≫ ·) (intoDirection_of_ne hl).symm))
    exact (eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)

/-- The maps are natural in the finite set. -/
theorem chainFamily_commutes_gamma (g : γ ⟶ γ') :
    (chainFamily f hf γ K).Commutes (chainFamily f hf γ' K)
      ((directionVerticesMap (chainIndex n m) (P.levels.map g)).app (op K))
      ((shapeMaps 𝒱 n).map (X := (γ, op K)) (Y := (γ', op K)) (g, 𝟙 _)) := by
  intro j x
  refine (congrArg (fun y => chainValue y _ _) (hf (p := (γ, op _)) (q := (γ', op _))
    (g, 𝟙 _) x)).trans ((chainValue_map _ _ _ _).trans ((chainValue_congr _ ?_ ?_ ?_).trans
      (app_chainValue _ _ _ _).symm))
  · exact Category.comp_id (obj := SimplexCategory) _
  · exact (Category.comp_id (obj := Canon.SegalGamma) g).trans (Category.id_comp _).symm
  · intro l hl
    exact (Category.comp_id (obj := SimplexCategory) _).trans (Category.id_comp _).symm

/-- The family of chains of maps on the completion in the direction of the chains. -/
def ambientTrans : UTrans (Canon.GammaSpace.classify (chainIndex n m) P)
    (toGammaSpace (rowsAmbient 𝒱 n)) where
  app p :=
    { app := fun r s => ((chainFamily f hf p.1 p.2.unop).maps (p.2.unop (chainIndex n m))).app r s.1
      naturality := fun g s =>
        ((chainFamily f hf p.1 p.2.unop).maps (p.2.unop (chainIndex n m))).naturality g s.1 }
  natural {p q} φ := by
    obtain ⟨γ, ⟨K⟩⟩ := p
    obtain ⟨γ', ⟨K'⟩⟩ := q
    obtain ⟨g, u⟩ := φ
    intro r s
    have h := ((chainFamily_commutes_gamma f hf (K := K) g).maps (K (chainIndex n m))).comp
      (((chainFamily_commutes_index f hf u.unop).maps (K (chainIndex n m))).comp
        ((chainFamily f hf γ' K').commutes_pre (u.unop (chainIndex n m)))) r s.1
    have e : (shapeMaps 𝒱 n).map (X := (γ, op K)) (Y := (γ', op K')) (g, u) =
        (shapeMaps 𝒱 n).map (X := (γ, op K)) (Y := (γ', op K)) (g, 𝟙 _) ≫
          (shapeMaps 𝒱 n).map (X := (γ', op K)) (Y := (γ', op K')) (𝟙 _, u) := by
      rw [← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
    rw [toGammaSpace_rowsAmbient_map, e, (ihom _).map_comp, Category.assoc]
    exact h

/-- A point, read as a simplex in the direction of the chains, gives its chain. -/
theorem conj_chainFamily_selfSimplex (x : (P.obj (γ, op K)) _⦋0⦌) :
    (UHom.simplex (K (chainIndex n m))).conj (chainFamily f hf γ K)
        (selfSimplex (X := P.levels.obj γ) (chainIndex n m) x) = pointChain (f (γ, op K) x) := by
  refine SSet.yonedaEquiv.injective ((UHom.yonedaEquiv_conj _ _ _).trans ?_)
  refine (congrArg ((chainFamily f hf γ K).app _) (Equiv.apply_symm_apply _ _)).trans ?_
  refine (congrArg (fun y => chainValue y _ _) (hf (p := (γ, op K)) (q := (γ, op _))
    (𝟙 γ, (Canon.GammaSpace.directionSelf (chainIndex n m) K).op) x)).trans
      ((chainValue_map _ _ _ _).trans
        ((chainValue_congr _ (b := 𝟙 _) ?_ (ψ := 𝟙 (γ, op K)) ?_ ?_).trans ?_))
  · exact (congrArg (_ ≫ ·) (dif_pos rfl)).trans (eqToHom_trans _ _)
  · exact Category.comp_id (obj := Canon.SegalGamma) _
  · intro l hl
    exact (congrArg₂ (· ≫ ·) (intoDirection_of_ne hl) (dif_neg hl)).trans (eqToHom_trans _ _)
  · rw [chainValue, CategoryTheory.Functor.map_id, Category.comp_id]
    rfl

end PrTensor
