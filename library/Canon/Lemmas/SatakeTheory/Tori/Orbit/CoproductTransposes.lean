import Canon.Lemmas.CategoryTheory.CounitOfGenerators
import Canon.Lemmas.CategoryTheory.Monoidal.BaseChange
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Coproducts of transposed arrows

Let a monoidal functor `F` with right adjoint `G` satisfy the projection formula, and let an
object `Z` with an arrow `c : F Z ⟶ Y` of invertible transpose be a coproduct of copies of the
unit.  Then `G (F N ⊗ Y)` is a coproduct of copies of `N`, the arrows being the transposes of
those that the arrows of `Z` give.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `SatakeTheory.nonempty_isColimit_homEquiv_whiskerLeft`: the coproduct.
-/

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory

/-- A coproduct of copies of one object, read through isomorphisms. -/
theorem nonempty_isColimit_cofan_comp {C : Type*} [Category* C] {ι : Type*} {X X' Z Z' : C}
    (e : X' ≅ X) (i : Z ≅ Z') {u : ι → (X ⟶ Z)} (hu : Nonempty (IsColimit (Cofan.mk Z u))) :
    Nonempty (IsColimit (Cofan.mk Z' fun a => e.hom ≫ u a ≫ i.hom)) := by
  obtain ⟨h⟩ := hu
  have hd {A : C} (f : ι → (X ⟶ A)) (a : ι) : u a ≫ Cofan.IsColimit.desc h f = f a :=
    Cofan.IsColimit.fac h f a
  refine ⟨Cofan.IsColimit.mk _
    (fun s => i.inv ≫ Cofan.IsColimit.desc h fun a => e.inv ≫ s.inj a) (fun s a => ?_)
      fun s m hm => ?_⟩
  · simp [hd]
  · rw [Iso.eq_inv_comp]
    refine Cofan.IsColimit.hom_ext h _ _ fun a => (cancel_epi e.hom).1 ?_
    simpa [hd] using hm a

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C} (adj : F ⊣ G)

/-- **The transposes of an object tensored with a coproduct of units form a coproduct.** -/
theorem nonempty_isColimit_homEquiv_whiskerLeft {ι : Type*} {Z : C} {Y : D} (c : F.obj Z ⟶ Y)
    [IsIso (adj.homEquiv _ _ c)] (N : C) [IsIso (adj.projectionMap N Y)]
    [PreservesColimitsOfShape (Discrete ι) (tensorLeft N)] {u : ι → (𝟙_ C ⟶ Z)}
    (hu : Nonempty (IsColimit (Cofan.mk Z u))) :
    Nonempty (IsColimit (Cofan.mk (G.obj (F.obj N ⊗ Y)) fun a =>
      adj.homEquiv N _ ((ρ_ (F.obj N)).inv ≫ F.obj N ◁ (ε F ≫ F.map (u a) ≫ c)))) := by
  obtain ⟨h⟩ := hu
  have h' := isColimitCofanMkObjOfIsColimit (tensorLeft N) (fun _ : ι => 𝟙_ C) u h
  have key := nonempty_isColimit_cofan_comp (ρ_ N).symm
    (asIso (N ◁ adj.homEquiv _ _ c ≫ adj.projectionMap N Y)) ⟨h'⟩
  refine (congrArg (fun v => Nonempty (IsColimit (Cofan.mk _ v))) (funext fun a => ?_)).mp key
  change (ρ_ N).inv ≫ N ◁ u a ≫ N ◁ adj.homEquiv _ _ c ≫ adj.projectionMap N Y = _
  rw [Adjunction.projectionMap, ← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left,
    ← adj.homEquiv_naturality_left]
  refine congrArg (adj.homEquiv N _) ?_
  have hc : F.map (adj.homEquiv Z Y c) ≫ adj.counit.app Y = c :=
    (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv Z Y).symm_apply_apply c)
  rw [← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp, hc, ← δ_natural_right_assoc,
    Functor.Monoidal.map_rightUnitor_inv]
  simp

section Square

variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
  {P : A ⥤ B} {F' : B ⥤ D} {Q : A ⥤ C} [P.Monoidal] [F'.Monoidal] [Q.Monoidal]
  (e : Q ⋙ F ≅ P ⋙ F') [NatTrans.IsMonoidal e.hom] {R : B ⥤ A} (adj' : P ⊣ R)

/-- **Coproducts of units along a square.**  If the transposes of arrows out of the unit form a
coproduct, then so do those of their images tensored with an object, when base change and the
projection formula hold. -/
theorem nonempty_isColimit_homEquiv_square {ι : Type*} {Y : B}
    [IsIso (Adjunction.exchangeMap adj' adj e.hom Y)] (N : C)
    [IsIso (adj.projectionMap N (F'.obj Y))]
    [PreservesColimitsOfShape (Discrete ι) (tensorLeft N)]
    [PreservesColimitsOfShape (Discrete ι) Q] {v : ι → (𝟙_ B ⟶ Y)}
    (hv : Nonempty (IsColimit (Cofan.mk (R.obj Y) fun a => adj'.homEquiv _ _ (η P ≫ v a)))) :
    Nonempty (IsColimit (Cofan.mk (G.obj (F.obj N ⊗ F'.obj Y)) fun a =>
      adj.homEquiv N _ ((ρ_ (F.obj N)).inv ≫ F.obj N ◁ (ε F' ≫ F'.map (v a))))) := by
  obtain ⟨h⟩ := hv
  have h' := nonempty_isColimit_cofan_comp (Functor.Monoidal.εIso Q) (Iso.refl _)
    ⟨isColimitCofanMkObjOfIsColimit Q (fun _ : ι => 𝟙_ A) _ h⟩
  have : IsIso (adj.homEquiv (Q.obj (R.obj Y)) (F'.obj Y)
      (e.hom.app (R.obj Y) ≫ F'.map (adj'.counit.app Y))) :=
    inferInstanceAs (IsIso (Adjunction.exchangeMap adj' adj e.hom Y))
  have key := nonempty_isColimit_homEquiv_whiskerLeft adj (Y := F'.obj Y)
    (e.hom.app (R.obj Y) ≫ F'.map (adj'.counit.app Y)) N h'
  refine (congrArg (fun v => Nonempty (IsColimit (Cofan.mk _ v))) (funext fun a => ?_)).mp key
  refine congrArg (fun t => adj.homEquiv N _ ((ρ_ (F.obj N)).inv ≫ F.obj N ◁ t)) ?_
  have hv : P.map (adj'.homEquiv _ _ (η P ≫ v a)) ≫ adj'.counit.app Y = η P ≫ v a :=
    (adj'.homEquiv_counit _ _ _).symm.trans ((adj'.homEquiv _ _).symm_apply_apply _)
  have hu : (ε F ≫ F.map (ε Q)) ≫ e.hom.app (𝟙_ A) = ε F' ≫ F'.map (ε P) :=
    NatTrans.IsMonoidal.unit (τ := e.hom)
  have hn := e.hom.naturality (adj'.homEquiv _ _ (η P ≫ v a))
  change F.map (Q.map _) ≫ e.hom.app _ = e.hom.app _ ≫ F'.map (P.map _) at hn
  change ε F ≫ F.map (ε Q ≫ Q.map _ ≫ 𝟙 _) ≫ _ = _
  rw [Category.comp_id, Functor.map_comp, Category.assoc, reassoc_of% hn, ← Functor.map_comp, hv,
    ← Category.assoc, ← Category.assoc, hu]
  simp

end Square

end SatakeTheory
