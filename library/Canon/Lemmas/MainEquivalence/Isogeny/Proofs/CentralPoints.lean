import Canon.Lemmas.LanglandsTheory.SignDescent.Proofs.PlusTrivial
import Canon.Lemmas.MainEquivalence.Centre.Proofs.HalfTwistedCentre

/-!
# Central points along maps of groups

A central point of a group acts on induced bundles as its image does. So inverse images of
half-twisted crystals commute with the actions of central points. If a universal arrow compares two
functors, then what a central point fixes after the first one, its image fixes after the second one.

## Main results

* `SatakeTheory.MainEquivalence.bunStackMap_map_centralHom_of_comp_eq`: induced bundles.
* `SatakeTheory.MainEquivalence.map_centralAction_app_pullHalfTwisted`: inverse images of crystals.
* `SatakeTheory.MainEquivalence.app_comp_map_eq_of_isUniversalArrowTo`: maps that are fixed.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  DerivedGeometry LanglandsStatement SSet LanglandsTheory.BunPicard AlgebraicGeometry.SchemeTorsor
open scoped MonObj

namespace SatakeTheory.MainEquivalence

/-- **What an element of the centre fixes** after a functor, its image fixes after a second functor,
if a universal arrow compares the functors. -/
theorem app_comp_map_eq_of_isUniversalArrowTo {A₁ A₂ S₁ S₂ : Type*} [Category* A₁] [Category* A₂]
    [Category* S₁] [Category* S₂] {e₁ : S₁ ⥤ A₁} {e₂ : S₂ ⥤ A₂} {q : S₁ ⥤ S₂} {p : A₂ ⥤ A₁}
    (v : e₁ ⟶ q ⋙ e₂ ⋙ p) {U N : S₁} (hv : p.IsUniversalArrowTo (v.app U)) {β₁ : CatCenter A₁}
    {β₂ : CatCenter A₂} (hβ : ∀ M, p.map (β₂.app M) = β₁.app (p.obj M)) {a : U ⟶ N}
    (ha : β₁.app (e₁.obj U) ≫ e₁.map a = e₁.map a) {M : S₂} (t : q.obj N ⟶ M) :
    β₂.app (e₂.obj (q.obj U)) ≫ e₂.map (q.map a ≫ t) = e₂.map (q.map a ≫ t) := by
  refine (hv _).1 ?_
  have h₁ : v.app U ≫ p.map (e₂.map (q.map a)) = e₁.map a ≫ v.app N := (v.naturality a).symm
  have h₂ : β₁.app (e₁.obj U) ≫ v.app U = v.app U ≫ β₁.app (p.obj (e₂.obj (q.obj U))) :=
    (β₁.naturality (v.app U)).symm
  have h₃ : v.app U ≫ β₁.app (p.obj (e₂.obj (q.obj U))) ≫ p.map (e₂.map (q.map a)) =
      v.app U ≫ p.map (e₂.map (q.map a)) := by
    rw [← Category.assoc, ← h₂, Category.assoc, h₁, ← Category.assoc, ha]
  dsimp only
  rw [p.map_comp, hβ, e₂.map_comp, p.map_comp, ← Category.assoc (β₁.app _),
    ← Category.assoc (v.app U), h₃, Category.assoc]

section Bundles

variable {k : CommRingCat.{u}} {X F G F' G' : Over (Spec k)} [GrpObj G] [GrpObj G'] {j : F ⟶ G}
  (hj : SchemeTorsor.IsCentralPoint j) {j' : F' ⟶ G'} (hj' : SchemeTorsor.IsCentralPoint j')
  {π : G ⟶ G'} [IsMonHom π] [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]

/-- Central points act on induced bundles as their images do. -/
theorem bunStackMap_map_centralHom_of_comp_eq {z : 𝟙_ (Over (Spec k)) ⟶ F}
    {z' : 𝟙_ (Over (Spec k)) ⟶ F'} (h : z ≫ j ≫ π = z' ≫ j') (A : BunPoint X G) :
    (bunStackMap X π).map (centralHom hj z A) = centralHom hj' z' ((bunStackMap X π).obj A) := by
  refine BunPoint.Hom.ext rfl (congrArg MapOver.hom (eq_inducedMapOver (π := π)
    (centralHom hj z A).torsor (θ := (centralHom hj' z' ((bunStackMap X π).obj A)).torsor)
      ?_).symm)
  change _ ≫ lift (𝟙 _) ((inducedAlong π A.torsor).proj ≫ toUnit _ ≫ z' ≫ j') ≫
      (inducedAlong π A.torsor).act =
    (lift (𝟙 _) (A.torsor.proj ≫ toUnit _ ≫ z ≫ j) ≫ A.torsor.act) ≫ _
  rw [Category.assoc, act_toInducedAlong, comp_lift_assoc, comp_lift_assoc, lift_fst_assoc,
    lift_snd_assoc, ← h, toInducedAlong_proj_assoc, Category.id_comp, Category.comp_id]
  simp only [Category.assoc]

end Bundles

section Crystals

variable {k : Type u} [Field k] [CharZero k]

/-- Elements of the centre that correspond act on inverse images of crystals in the same way. -/
theorem map_crystalCentre_app_pullHalfTwisted {X Y : ClassicalPrestack k} {L : StackLine X}
    {M : StackLine Y} {F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory} (e : M.Iso (L.pullback F))
    {β : lineStabiliser M} {β' : lineStabiliser L}
    (h : ∀ b, F.map (β.1.1.app b) = β'.1.1.app (F.obj b))
    (N : StableHomotopy (isStableCategory_halfTwisted L)) :
    (pullHalfTwisted F e).map ((crystalCentre L β').app N) =
      (crystalCentre M β).app ((pullHalfTwisted F e).obj N) := by
  have := (Prestack.isStableCategory_qcoh (squareRootGerbe M).deRham).quasicategory
  have := (Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
  have h' : (pullHalfTwisted F e ⋙ ofHalfTwisted M).map ((crystalCentre L β').app N) =
      ((squareRootGerbe M).hoCentre (rootCentre M β)).app
        ((pullHalfTwisted F e ⋙ ofHalfTwisted M).obj N) := by
    rw [pullHalfTwisted_comp_ofHalfTwisted]
    exact (congrArg (CoarseFunctor.hoPull _).map (map_crystalCentre_app β' N)).trans
      (LanglandsTheory.sheafPullback_map_hoCentre_app (squareRootGerbeMap F e) (rootCentre M β)
        (rootCentre L β') (fun P ↦ SquareRootPoint.Hom.ext (h P.point) rfl)
          ((ofHalfTwisted L).obj N))
  exact (ofHalfTwisted M).map_injective (h'.trans (map_crystalCentre_app _ _).symm)

variable {X F G F' G' : Over (Spec (CommRingCat.of k))} [GrpObj F] [GrpObj G] [GrpObj F']
  [GrpObj G'] {j : F ⟶ G} [IsMonHom j] (hj : SchemeTorsor.IsCentralPoint j) {j' : F' ⟶ G'}
  [IsMonHom j'] (hj' : SchemeTorsor.IsCentralPoint j') {π : G ⟶ G'} [IsMonHom π]
  [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]
  {L : StackLine (bunStack X G)} {L' : StackLine (bunStack X G')}

/-- **Inverse images of crystals** commute with the actions of central points. -/
theorem map_centralAction_app_pullHalfTwisted (hL : ∀ z, bunCentre hj z ∈ lineStabiliser L)
    (hL' : ∀ z, bunCentre hj' z ∈ lineStabiliser L') (e : L.Iso (L'.pullback (bunStackMap X π)))
    {z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F} {z' : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F'}
    (h : z ≫ j ≫ π = z' ≫ j') (N : StableHomotopy (isStableCategory_halfTwisted L')) :
    (pullHalfTwisted (bunStackMap X π) e).map ((centralAction hj' hL' z').app N) =
      (centralAction hj hL z).app ((pullHalfTwisted (bunStackMap X π) e).obj N) :=
  map_crystalCentre_app_pullHalfTwisted e (β := (bunCentre hj).codRestrict _ hL z)
    (β' := (bunCentre hj').codRestrict _ hL' z')
    (fun b ↦ bunStackMap_map_centralHom_of_comp_eq hj hj' h b) N

end Crystals

end SatakeTheory.MainEquivalence

end
