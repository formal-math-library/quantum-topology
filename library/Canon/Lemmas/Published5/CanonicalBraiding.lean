/-
The de-equivariantization of a braided category through the canonical functor.
-/
import Canon.Lemmas.Published5.ModuleInvariants
import Canon.Lemmas.TensorCat.Gauging.BraidingDetermines
import Canon.Lemmas.TensorCat.Gauging.FreeEquivariantRep
import Canon.Published5.FreeEquivariantBraided

/-!
# The de-equivariantization through the canonical functor

Let `ι` be a braided tensor functor from the representations of a finite group `G` to a braided
category `D`.  The de-equivariantization `D_G` is the braided `G`-crossed category whose
equivariantization is `D`.  Its objects are the modules over the functions on `G`, and its degrees
and its crossed braiding are the only ones for which the canonical functor from `D` to the
equivariant modules is braided.

## Main results

* `Published5.isDeEquivariantization_iff_braided`: this characterization.
-/

noncomputable section

universe v₁ u₁ u

namespace Published5

open CategoryTheory MonoidalCategory TensorCat
open TensorCat.Gauging (braidedViaCenter centralFunctorOfBraided)
open Functor.LaxMonoidal

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection
  braidedViaCenter

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [IsIdempotentComplete D]
  [BraidedCategory D] [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  {ι : Rep.FinDim k G ⥤ D} [ι.Braided]

/-- **`D_G` is the braided `G`-crossed category whose equivariantization is `D`.**  Let `S` be a
braided `G`-crossed structure on the modules over the algebra `A` of functions on `G`, with the
translations as action of `G`, and let `b` be the braiding of the equivariant modules that it
induces.  Then `S` is the structure of the de-equivariantization exactly when the canonical functor
`X ↦ A ⊗ X` from `D` to the equivariant modules is braided.

If the order of `G` is invertible, this functor is an equivalence
(`Published5.full_freeEquivariant`, `Published5.faithful_freeEquivariant`,
`Published5.essSurj_freeEquivariant`). -/
theorem isDeEquivariantization_iff_braided {hι : IsTensorFunctor k ι}
    {S : BraidedGCrossed k G (Mod D (centralFunctorOfBraided ι).regularAlgebra.X)}
    (hS : S.action = (centralFunctorOfBraided ι).deEquivAction)
    {b : BraidedCategory (Equivariant (centralFunctorOfBraided ι).deEquivAction)}
    (hb : S.IsEquivariantBraiding (hS ▸ b)) :
    @IsDeEquivariantization k _ G _ _ D _ _ _ _ _
        ((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D) _ _ _ _ hι S ↔
      ∀ X Y : D, μ (freeEquivariant (centralFunctorOfBraided ι)).toFunctor X Y ≫
          (freeEquivariantFunctor (centralFunctorOfBraided ι)).map (β_ X Y).hom =
        (b.braiding _ _).hom ≫ μ (freeEquivariant (centralFunctorOfBraided ι)).toFunctor Y X := by
  refine ⟨fun h X Y => freeEquivariant_braiding h hb X Y, fun h => ?_⟩
  classical
  let := Fintype.ofFinite G
  have := hι.additive
  have := hι.linear
  let T := centralFunctorOfBraided ι
  have hD := isDeEquivariantization_deEquivCrossed hι
  have hD' := isEquivariantBraiding_deEquivBraided hι
  let V : Rep.FinDim k G := (Rep.FinDim.regularAlgebraMon k G).X
  let e (g : G) : V.obj.V := (Pi.single g (1 : k) : G → k)
  have hm := Gauging.isUnitMultiple_freeVec ι V
  suffices hSD : S = deEquivCrossed hι from hSD ▸ hD
  refine BraidedGCrossed.eq_of_equivariantBraiding (T := T.deEquivAction)
    (P := fun X => ∃ Z, X = (freeEquivariantFunctor T).obj Z) hS hD.action_eq hb hD' ?_ ?_
    (Y := (freeEquivariantFunctor T).obj (ι.obj V)) ⟨_, rfl⟩
    (i := fun g => Gauging.freeVec ι V (e g)) (p := fun g => hm.desc
      ((LinearMap.toSpanSingleton k _ (𝟙 _)).comp (LinearMap.proj g : (G → k) →ₗ[k] k))) ?_ ?_
  · rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩
    exact (cancel_mono (μ (freeEquivariant T).toFunctor Y X)).1
      ((h X Y).symm.trans (freeEquivariant_braiding hD hD' X Y))
  · intro W
    have hs := Separable.isSeparability_map (T.toFunctor ⋙ Center.forget D)
      (isSeparability_regularSep k G)
    exact ⟨_, ⟨W.X, rfl⟩, ⟨{
      i := Mod.Hom.mk' (Separable.sepSec T.regularAlgebra.X _ W.X) (Separable.smul_sepSec _ _ _ hs)
      r := Mod.Hom.mk' (ModObj.smul (M := T.regularAlgebra.X) (X := W.X))
        ((Category.assoc _ _ _).trans ((congrArg ((α_ _ _ W.X).inv ≫ ·)
          (ModObj.mul_smul (M := T.regularAlgebra.X) W.X)).trans (Iso.inv_hom_id_assoc _ _)))
      retract := Mod.hom_ext _ _ (Separable.sepSec_smul _ _ _ hs.1) }⟩⟩
  · intro g
    have h1 : ((freeEquivariantFunctor T).obj (ι.obj V)).u g =
        Gauging.freeTranslate T g (ι.obj V) := Iso.ext (Mod.hom_ext _ _ (by
      change (T.regularTranslation g).hom ▷ _ = (T.regularTranslation g⁻¹⁻¹).hom ▷ _
      rw [inv_inv]))
    rw [h1]
    refine (Gauging.freeVec_equivariant ι V g (e 1)).trans (congrArg (Gauging.freeVec ι V) ?_)
    change (fun x => (Pi.single 1 (1 : k) : G → k) (g⁻¹ * x)) = Pi.single g (1 : k)
    funext x
    simp only [Pi.single_apply, inv_mul_eq_one, eq_comm]
  · intro g h
    refine (hm.fac _ (e g)).trans ?_
    change (Pi.single g (1 : k) : G → k) h • 𝟙 (𝟙_ (Mod D T.regularAlgebra.X)) = _
    by_cases hg : g = h
    · rw [if_pos hg, hg, Pi.single_eq_same]
      exact one_smul k _
    · rw [if_neg hg, Pi.single_eq_of_ne (Ne.symm hg)]
      exact zero_smul k _

end Published5

end
