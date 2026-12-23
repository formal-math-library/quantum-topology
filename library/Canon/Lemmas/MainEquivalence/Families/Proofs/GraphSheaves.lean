import Canon.Lemmas.MainEquivalence.Families.GraphActions
import Canon.Lemmas.MainEquivalence.Families.Proofs.PerfectFamilies

/-!
# Direct images along graphs

Let `σ : S ⟶ W` be a map and `N` the direct image of the structure sheaf along its graph, a sheaf on
`S × W`. The direct image of `N` on `W` is that of the structure sheaf along `σ`, and the functions
on `S` act on it as on the structure sheaf.

## Main results

* `SatakeTheory.CoarseFunctor.exists_graph_iso`
* `SatakeTheory.CoarseFunctor.nonempty_graph_comp_iso`: composites with a map from `W`.
-/

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {S W : Prestack k}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftPullback
  isTriangulated_pullbackColourMap linearColours monoidalLinearColours linear_pullbackColourMap

variable {R : Type u} [CommRing R] [Algebra k R] {σ : S ⟶ W}
  {Γ : ColoursQCoh hm S ⥤ ColoursQCoh hm (prod S W)}
  (adj : pullbackColourMap hm (prod.lift (𝟙 S) σ) ⊣ Γ)

include adj

/-- **Functions on the base act on the direct image along a graph** as on the sheaf. -/
theorem fstAction_app_graph (ρ : R →ₐ[k] End (𝟙_ (ColoursQCoh hm S))) (r : R) :
    (fstAction ρ W r).app (Γ.obj (𝟙_ _)) = Γ.map (ρ r) := by
  have : (pullbackColourMap hm (𝟙 S)).IsEquivalence :=
    isEquivalence_pullbackColourMap hm (𝟙 S) (isEquivalence_of_isIso (𝟙 S.points))
  have h₁ := mapUnit_mapUnit (pullbackColourMap hm (prod.fst S W))
    (pullbackColourMapOfEq hm (Prestack.prod.lift_fst (𝟙 S) σ)).inv (ρ r)
  have h₂ := mapUnit_eq_self (pullbackColourMapOfEq hm (Category.id_comp (𝟙 S))).inv (ρ r)
  refine (unitScalar_rightAdjoint adj _ _).trans (congrArg Γ.map ?_)
  refine (congrArg (fun a => unitScalar a _) (h₁.trans h₂)).trans ?_
  exact (unitScalar_of_iso (Iso.refl _) _).trans (by simp)

/-- **The direct image of a graph** on the second factor. -/
theorem exists_graph_iso {G : ColoursQCoh hm (prod S W) ⥤ ColoursQCoh hm W}
    (adj' : pullbackColourMap hm (prod.snd S W) ⊣ G)
    {Q : StableHomotopy (isStableCategory_qcoh S) ⥤ StableHomotopy (isStableCategory_qcoh W)}
    (adjQ : hoPull σ ⊣ Q) (i : (toColours hm S).obj (unitObject S) ≅ 𝟙_ _)
    {φ : R → End (unitObject S)} {ρ : R →ₐ[k] End (𝟙_ (ColoursQCoh hm S))}
    (h : ∀ r, (toColours hm S).map (φ r) ≫ i.hom = i.hom ≫ ρ r) :
    ∃ κ : (toColours hm W).inv.obj (G.obj (Γ.obj (𝟙_ _))) ≅ Q.obj (unitObject S), ∀ r,
      (toColours hm W).inv.map (G.map ((fstAction ρ W r).app (Γ.obj (𝟙_ _)))) ≫ κ.hom =
        κ.hom ≫ Q.map (φ r) := by
  let a : pullbackColourMap hm σ ⊣ Γ ⋙ G := (adj'.comp adj).ofNatIsoLeft
    (pullbackColourMapOfEq hm (Prestack.prod.lift_snd (𝟙 S) σ)).symm
  obtain ⟨κ, hκ⟩ := CategoryTheory.Adjunction.exists_iso_of_square
    (E := (toColours hm W).asEquivalence) (E' := (toColours hm S).asEquivalence) adjQ a
    (toColoursPull hm σ) i
  refine ⟨κ, fun r => ?_⟩
  rw [fstAction_app_graph adj]
  exact hκ _ _ (h r)

/-- **The direct image of a graph** along a map of the second factor is that of the graph of the
composite. -/
theorem nonempty_graph_comp_iso {Y : Prestack k} (i : W ⟶ Y)
    {G : ColoursQCoh hm (prod S W) ⥤ ColoursQCoh hm (prod S Y)}
    (adj₁ : pullbackColourMap hm (prod.map (𝟙 S) i) ⊣ G)
    {G' : ColoursQCoh hm S ⥤ ColoursQCoh hm (prod S Y)}
    (adj₂ : pullbackColourMap hm (prod.lift (𝟙 S) (σ ≫ i)) ⊣ G') : Nonempty (Γ ⋙ G ≅ G') := by
  have h : Prestack.prod.lift (𝟙 S) σ ≫ Prestack.prod.map (𝟙 S) i =
      Prestack.prod.lift (𝟙 S) (σ ≫ i) := by
    refine Prestack.prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.map_fst, ← Category.assoc, prod.lift_fst, prod.lift_fst,
        Category.comp_id]
    · rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.lift_snd, prod.lift_snd]
  exact ⟨((adj₁.comp adj).ofNatIsoLeft (pullbackColourMapOfEq hm h).symm).rightAdjointUniq adj₂⟩

end SatakeTheory.CoarseFunctor

end
