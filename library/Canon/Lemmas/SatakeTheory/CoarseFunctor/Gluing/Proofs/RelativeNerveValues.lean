import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre
import Canon.Lemmas.SatakeTheory.Tori.Orbit.FamilyValues
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.Rescale

/-!
# Sections of a relative nerve with isomorphic values

Let `F` be a diagram of infinity-categories.  Two coCartesian sections of its relative nerve are
equivalent as soon as their values are isomorphic in the homotopy categories, compatibly with the
maps of the diagram, and the mapping spaces between these values are discrete.

See more: Lurie, *Higher topos theory*, 3.2.5.

## Main results

* `SatakeTheory.CoarseFunctor.areNaturallyEquivalentOver_of_values`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.Monadicity
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)
open Export (relativeNerve)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Arrows

/-- A square commutes if it does for other names of its arrows. -/
theorem comp_eq_comp_of_arrowMk_eq {C : Type*} [Category* C] {X Y Z W X' Y' Z' W' : C} {f : X ⟶ Y}
    {g : Y ⟶ W} {h : X ⟶ Z} {k : Z ⟶ W} {f' : X' ⟶ Y'} {g' : Y' ⟶ W'} {h' : X' ⟶ Z'}
    {k' : Z' ⟶ W'} (hf : Arrow.mk f = Arrow.mk f') (hg : Arrow.mk g = Arrow.mk g')
    (hh : Arrow.mk h = Arrow.mk h') (hk : Arrow.mk k = Arrow.mk k') (w : f' ≫ g' = h' ≫ k') :
    f ≫ g = h ≫ k := by
  cases hf
  cases hg
  cases hh
  cases hk
  exact w

/-- Isomorphisms of objects give one of functors whose arrows are those of transformations. -/
theorem exists_iso_of_arrowMk_eq {J C : Type*} [Category* J] [Category* C] {Y Y' : J ⥤ C}
    {𝒜 : J → Type*} [∀ j, Category* (𝒜 j)] {V : ∀ j, 𝒜 j ⥤ C} {U : ∀ {i j : J}, (i ⟶ j) → 𝒜 i ⥤ C}
    (τ : ∀ {i j : J} (f : i ⟶ j), V i ⟶ U f) {a a' : ∀ j, 𝒜 j}
    (h : ∀ {i j : J} (f : i ⟶ j), Arrow.mk (Y.map f) = Arrow.mk ((τ f).app (a i)))
    (h' : ∀ {i j : J} (f : i ⟶ j), Arrow.mk (Y'.map f) = Arrow.mk ((τ f).app (a' i)))
    (e : ∀ j, a j ≅ a' j) (he : ∀ {i j : J} (f : i ⟶ j),
      Arrow.mk ((U f).map (e i).hom) = Arrow.mk ((V j).map (e j).hom)) :
    ∃ α : Y ≅ Y', ∀ j, Arrow.mk (α.hom.app j) = Arrow.mk ((V j).map (e j).hom) := by
  have hY (j : J) : Y.obj j = (V j).obj (a j) := congrArg (fun f : Arrow C => f.left) (h (𝟙 j))
  have hY' (j : J) : Y'.obj j = (V j).obj (a' j) := congrArg (fun f : Arrow C => f.left) (h' (𝟙 j))
  have key : ∀ {A A' B B' : C} (p : A = A') (q : B = B') (g : A' ⟶ B'),
      Arrow.mk (eqToHom p ≫ g ≫ eqToHom q.symm) = Arrow.mk g := by
    rintro A _ B _ rfl rfl g
    exact congrArg Arrow.mk ((Category.id_comp _).trans (Category.comp_id _))
  let α (j : J) : Y.obj j ≅ Y'.obj j :=
    eqToIso (hY j) ≪≫ (V j).mapIso (e j) ≪≫ eqToIso (hY' j).symm
  have hα (j : J) : Arrow.mk (α j).hom = Arrow.mk ((V j).map (e j).hom) := key (hY j) (hY' j) _
  exact ⟨NatIso.ofComponents α fun {i j} f => comp_eq_comp_of_arrowMk_eq (h f)
    ((hα j).trans (he f).symm) (hα i) (h' f) ((τ f).naturality (e i).hom).symm, hα⟩

end Arrows

section Values

variable {J : Type u} [SmallCategory J] {F : J ⥤ SSet.{u}} (hF : ∀ j, Quasicategory (F.obj j))
  [Quasicategory (relativeNerve F)] {y y' : nerve J ⟶ relativeNerve F}
  (hy : y ≫ Export.relativeNerve.proj F = 𝟙 _) (hy' : y' ≫ Export.relativeNerve.proj F = 𝟙 _)
  (hc : ∀ e, IsCoCartesianEdge (Export.relativeNerve.proj F) (y.app _ e))
  (hc' : ∀ e, IsCoCartesianEdge (Export.relativeNerve.proj F) (y'.app _ e))
  {a a' : ∀ j, F.obj j _⦋0⦌} (ha : ∀ j, y.app _ (objVertex j) = (valueIncl F j).app _ (a j))
  (ha' : ∀ j, y'.app _ (objVertex j) = (valueIncl F j).app _ (a' j))
  (h : ∀ {i j : J} (f : i ⟶ j), Arrow.mk ((nerveHoFunctor y).map f) =
    Arrow.mk ((InfinityCat.SegalFibration.homotopyHo (pushHom F f) (ι₀_pushHom f)
      (ι₁_pushHom f)).app (HomotopyCategory.mk (a i))))
  (h' : ∀ {i j : J} (f : i ⟶ j), Arrow.mk ((nerveHoFunctor y').map f) =
    Arrow.mk ((InfinityCat.SegalFibration.homotopyHo (pushHom F f) (ι₀_pushHom f)
      (ι₁_pushHom f)).app (HomotopyCategory.mk (a' i))))
  (hfill : ∀ j, ∀ x ∈ ({a j, a' j} : Set _), ∀ z ∈ ({a j, a' j} : Set _), ∀ (n : ℕ)
    (β : (∂Δ[n + 2] : SSet.{u}) ⟶ (F.obj j).mapSpace x z),
      ∃ σ : Δ[n + 2] ⟶ (F.obj j).mapSpace x z, ∂Δ[n + 2].ι ≫ σ = β)
  (e : ∀ j, HomotopyCategory.mk (V := (truncation 2).obj (F.obj j)) (a j) ≅
    HomotopyCategory.mk (V := (truncation 2).obj (F.obj j)) (a' j))
  (he : ∀ {i j : J} (f : i ⟶ j), Arrow.mk ((mapHo (F.map f)).map (e i).hom) = Arrow.mk (e j).hom)

include hF hy hy' hc hc' ha ha' h h' hfill e he

/-- **Sections of a relative nerve with isomorphic values** are equivalent. -/
theorem areNaturallyEquivalentOver_of_values :
    AreNaturallyEquivalentOver (Export.relativeNerve.proj F) y y' := by
  obtain ⟨α, hα⟩ := exists_iso_of_arrowMk_eq (V := fun j => mapHo (valueIncl F j))
    (fun f => InfinityCat.SegalFibration.homotopyHo (pushHom F f) (ι₀_pushHom f) (ι₁_pushHom f))
    h h' e fun {i j} f => by
      rw [SegalFibration.mapHo_comp]
      exact congrArg (mapHo (valueIncl F j)).mapArrow.obj (he f)
  refine areNaturallyEquivalentOver_of_nerveHoFunctor_iso _
    {d | ∃ σ ∈ ({y, y'} : Set _), ∃ s, σ.app (op ⦋0⦌) s = d} ?_ hy hy'
    (fun s => ⟨_, Or.inl rfl, s, rfl⟩) (fun s => ⟨_, Or.inr rfl, s, rfl⟩) α fun j => ?_
  · rintro _ ⟨σ, hσ, s, rfl⟩ _ ⟨σ', hσ', s', rfl⟩ n β
    obtain ⟨j, rfl⟩ : ∃ j, objVertex j = s' := ⟨_, ComposableArrows.ext₀ rfl⟩
    have key (σ) (hσ : σ ∈ ({y, y'} : Set _)) : ∃ x ∈ ({a j, a' j} : Set _),
        (valueIncl F j).app _ x = σ.app _ (objVertex j) ∧
          σ ≫ Export.relativeNerve.proj F ≫ 𝟙 _ = 𝟙 _ ∧
            ∀ e, IsCoCartesianEdge (Export.relativeNerve.proj F ≫ 𝟙 _) (σ.app _ e) := by
      rw [Category.comp_id]
      obtain rfl | rfl := hσ
      exacts [⟨_, Or.inl rfl, (ha j).symm, hy, hc⟩, ⟨_, Or.inr rfl, (ha' j).symm, hy', hc'⟩]
    obtain ⟨x, hx, hxσ, hσq, hσc⟩ := key σ hσ
    obtain ⟨z, hz, hzσ, -⟩ := key σ' hσ'
    have h (n : ℕ) := exists_filler_mapSpace_app (fibreValueIso F (𝟙 (nerve J)) j).hom
      (hfill j x hx z hz n)
    have hs {n : ℕ} (x : (nerve J) _⦋n⦌) :
        (Export.relativeNerve.proj F ≫ 𝟙 _).app _ (σ.app _ x) = x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hσq _) x
    revert β
    rw [← hzσ]
    refine exists_filler_mapSpace_of_fibre (isCoCartesianFibration_proj_comp hF (𝟙 (nerve J)))
      (s := objVertex j) ((fibreValueIso F (𝟙 (nerve J)) j).hom.app _ z)
      (fun m => ⟨(fibreValueIso F (𝟙 (nerve J)) j).hom.app _ x, Edge.mk (σ.app _ m.edge) ?_ ?_,
        hs _, hσc _, h⟩) n
    · rw [← δ_naturality_apply, m.src_eq, hs]
    · rw [← δ_naturality_apply, m.tgt_eq]
      exact hxσ.symm
  · obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq (e j).hom
    refine isHomLift_of_arrowMk_eq ?_
    refine (congrArg (indexFunctor _).mapArrow.obj (hα j)).trans ?_
    have h : (Export.relativeNerve.proj F).app _ (ε.map (valueIncl F j)).edge =
        ComposableArrows.mk₁ (𝟙 j) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (valueIncl_proj j) _) ε.edge).trans
        (ComposableArrows.ext₁ rfl rfl
          ((Category.id_comp _).trans (Category.comp_id _)).symm)
    rw [← hε]
    refine (congrArg (fun φ => Arrow.mk ((indexFunctor _).map φ))
      (Truncated.mapHomotopyCategory_homMk _ _)).trans ?_
    refine (congrArg Arrow.mk (indexFunctor_map _ (ε.map (valueIncl F j)))).trans ?_
    exact ComposableArrows.arrowEquiv.symm.injective ((mk₁_arrowBelow _ _).trans h)

end Values

end SatakeTheory.CoarseFunctor

end
