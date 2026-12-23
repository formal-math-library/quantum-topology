/-
An isomorphism of balanced functors from an isomorphism of their restrictions to generators.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedData
import Canon.Lemmas.TensorCat.Dual.RexDense
import Canon.Lemmas.TensorCat.Dual.RexParameter
import Canon.Lemmas.TensorCat.LineatorGenerators

/-!
# Isomorphisms of balanced functors on generators

Two `W`-balanced functors on `M × N` are compared on generators: functors `V : Y ⥤ M` and
`V' : Y' ⥤ N` that are dense for right exact functors and commute with the actions through
a dense monoidal functor `U : X ⥤ W`.

* `TensorCat.BalancedFunctor.balancingNatTrans`: the balancing of a balanced functor as a
  natural transformation of functors of three variables.
* `TensorCat.BalancedFunctor.exists_iso_of_restrictData`: an isomorphism between the
  restrictions of two balanced functors to the generators is the restriction of an
  isomorphism of balanced functors, when the action of `W` on `M` is right exact linear in
  each variable.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k]
  {X : Type u} [Category.{v} X] [MonoidalCategory X]
  {W : Type u} [Category.{v} W] [MonoidalCategory W]
  {Y : Type u} [Category.{v} Y] [MonoidalRightAction X Y]
  {Y' : Type u} [Category.{v} Y'] [MonoidalLeftAction X Y']
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction W M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction W N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
  {U : X ⥤ W} [U.Monoidal] {V : Y ⥤ M} {V' : Y' ⥤ N}

/-- The balancing of a balanced functor `F` as a natural transformation of functors of three
variables, from `(m, w, n) ↦ F (m ⊙ᵣ w, n)` to `(m, w, n) ↦ F (m, w ⊙ₗ n)`. -/
@[simps]
def BalancedFunctor.balancingNatTrans (F : BalancedFunctor k W M N L) :
    bifunctorComp₁₂ (MonoidalRightAction.curriedAction W M).flip F.functor ⟶
      bifunctorComp₂₃ F.functor (MonoidalLeftAction.curriedAction W N) where
  app m :=
    { app := fun w =>
        { app := fun n => (F.balancing m w n).hom
          naturality := fun n n' h => by
            have := F.balancing_naturality (𝟙 m) (𝟙 w) h
            simp only [MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft,
              CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
              MonoidalLeftAction.id_actionHom] at this
            exact this }
      naturality := fun w w' g => by
        ext n
        have := F.balancing_naturality (𝟙 m) g (𝟙 n)
        simp only [MonoidalRightAction.id_actionHom, CategoryTheory.Functor.map_id,
          Category.id_comp, NatTrans.id_app, MonoidalLeftAction.actionHom_id] at this
        exact this }
  naturality m m' f := by
    ext w n
    have := F.balancing_naturality f (𝟙 w) (𝟙 n)
    simp only [MonoidalRightAction.actionHom_id, CategoryTheory.Functor.map_id,
      Category.id_comp, MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHomLeft,
      Category.comp_id] at this
    exact this

variable [Preadditive W] [Linear k W]

/-- Two balanced functors on `M × N` whose restrictions to generators are isomorphic are
isomorphic, by an isomorphism that restricts to the given one: the generators are the
objects in the images of functors `V : Y ⥤ M` and `V' : Y' ⥤ N` that are dense for right
exact functors and commute with the actions through a dense monoidal functor `U : X ⥤ W`,
and the action of `W` on `M` is right exact linear in each variable. -/
theorem BalancedFunctor.exists_iso_of_restrictData
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›)
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction W M))
    (hU : IsRexDense k U) (hV : IsRexDense k V) (hV' : IsRexDense k V')
    (r : RightLinearOver U V) (l : LeftLinearOver U V') (G₁ G₂ : BalancedFunctor k W M N L)
    (e : (G₁.restrictData r l).Iso (G₂.restrictData r l)) :
    ∃ φ : G₁ ≅ G₂, ∀ (y : Y) (y' : Y'),
      (φ.hom.natTrans.app (V.obj y)).app (V'.obj y') = (e.iso y y').hom := by
  obtain ⟨γ, hγ⟩ := hV.exists_natIso₂ hV' hL G₁.isRightExactBilinear G₂.isRightExactBilinear
    (fun y y' => e.iso y y') (fun f y' => e.naturality_left f y')
    (fun y _ _ g => e.naturality_right y g)
  have hγ' : ∀ (y : Y) (y' : Y'),
      (e.iso y y').hom = (γ.hom.app (V.obj y)).app (V'.obj y') := fun y y' => (hγ y y').symm
  have hM' : IsRightExactBilinear k (MonoidalRightAction.curriedAction W M).flip :=
    ⟨hM.2, hM.1⟩
  have key : G₁.balancingNatTrans ≫
        (bifunctorComp₂₃Functor.map γ.hom).app (MonoidalLeftAction.curriedAction W N) =
      (bifunctorComp₁₂Functor.obj (MonoidalRightAction.curriedAction W M).flip).map γ.hom ≫
        G₂.balancingNatTrans := by
    refine hV.natTrans_ext₃ hU hV' (hM'.bifunctorComp₁₂ G₁.isRightExactBilinear)
      fun y x y' => ?_
    change (G₁.balancing (V.obj y) (U.obj x) (V'.obj y')).hom ≫
        (γ.hom.app (V.obj y)).app (U.obj x ⊙ₗ V'.obj y') =
      (γ.hom.app (V.obj y ⊙ᵣ U.obj x)).app (V'.obj y') ≫
        (G₂.balancing (V.obj y) (U.obj x) (V'.obj y')).hom
    have h := e.comm y x y'
    rw [restrictData_balancing_hom, restrictData_balancing_hom, hγ', hγ'] at h
    dsimp only [restrictData_functor_obj_obj] at h
    have n₁ : (G₁.functor.obj (V.obj y)).map (l.iso x y').inv ≫
          (γ.hom.app (V.obj y)).app (V'.obj (x ⊙ₗ y')) =
        (γ.hom.app (V.obj y)).app (U.obj x ⊙ₗ V'.obj y') ≫
          (G₂.functor.obj (V.obj y)).map (l.iso x y').inv :=
      (γ.hom.app (V.obj y)).naturality (l.iso x y').inv
    have n₂ : (G₁.functor.map (r.iso y x).hom).app (V'.obj y') ≫
          (γ.hom.app (V.obj y ⊙ᵣ U.obj x)).app (V'.obj y') =
        (γ.hom.app (V.obj (y ⊙ᵣ x))).app (V'.obj y') ≫
          (G₂.functor.map (r.iso y x).hom).app (V'.obj y') :=
      congrArg (fun t => t.app (V'.obj y')) (γ.hom.naturality (r.iso y x).hom)
    rw [← cancel_epi ((G₁.functor.mapIso (r.iso y x)).app (V'.obj y')).hom,
      ← cancel_mono ((G₂.functor.obj (V.obj y)).mapIso (l.iso x y').symm).hom]
    simp only [Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Category.assoc] at h ⊢
    rw [← n₁, reassoc_of% n₂, h]
  refine ⟨isoMk γ fun m w n => ?_, fun y y' => hγ y y'⟩
  exact congrArg (fun t => ((t.app m).app w).app n) key

end TensorCat
