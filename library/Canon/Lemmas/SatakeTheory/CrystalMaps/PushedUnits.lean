import Canon.Lemmas.CategoryTheory.Monoidal.BaseChange

/-!
# Pushforward of a pullback

Let a monoidal functor `F` with right adjoint `G` satisfy the projection formula and base change
along a square of monoidal functors, as the pullback to a product with `Y`.  Then `G (F N)` is `N`
tensored with the image of the right adjoint at the unit of `Y`, and the unit of the adjunction at
`N` is `N` tensored with the image of the transpose at the unit.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `SatakeTheory.exists_iso_tensor_pushedUnit`: the isomorphism.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C} (adj : F ⊣ G)

/-- Projection maps on arrows out of the unit. -/
theorem whiskerLeft_comp_projectionMap {Z : C} {Y : D} (u : 𝟙_ C ⟶ Z) (c : F.obj Z ⟶ Y) (N : C) :
    (ρ_ N).inv ≫ N ◁ (u ≫ adj.homEquiv _ _ c) ≫ adj.projectionMap N Y =
      adj.homEquiv N _ ((ρ_ (F.obj N)).inv ≫ F.obj N ◁ (ε F ≫ F.map u ≫ c)) := by
  rw [Adjunction.projectionMap, ← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
  refine congrArg (adj.homEquiv N _) ?_
  have hc : F.map (adj.homEquiv Z Y c) ≫ adj.counit.app Y = c :=
    (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv Z Y).symm_apply_apply c)
  rw [← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp, Functor.map_comp,
    Category.assoc, hc, Functor.Monoidal.map_rightUnitor_inv]
  simp

variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
  {P : A ⥤ B} {F' : B ⥤ D} {Q : A ⥤ C} [P.Monoidal] [F'.Monoidal] [Q.Monoidal]
  (e : Q ⋙ F ≅ P ⋙ F') [NatTrans.IsMonoidal e.hom] {R : B ⥤ A} (adj' : P ⊣ R)

/-- Exchange maps on transposes of arrows out of the unit. -/
theorem map_homEquiv_comp_exchange {Y : B} (v : 𝟙_ B ⟶ Y) :
    ε F ≫ F.map (ε Q ≫ Q.map (adj'.homEquiv _ _ (η P ≫ v))) ≫ e.hom.app (R.obj Y) ≫
      F'.map (adj'.counit.app Y) = ε F' ≫ F'.map v := by
  have hv : P.map (adj'.homEquiv _ _ (η P ≫ v)) ≫ adj'.counit.app Y = η P ≫ v :=
    (adj'.homEquiv_counit _ _ _).symm.trans ((adj'.homEquiv _ _).symm_apply_apply _)
  have hu : (ε F ≫ F.map (ε Q)) ≫ e.hom.app (𝟙_ A) = ε F' ≫ F'.map (ε P) :=
    NatTrans.IsMonoidal.unit (τ := e.hom)
  have hn := e.hom.naturality (adj'.homEquiv _ _ (η P ≫ v))
  change F.map (Q.map _) ≫ e.hom.app _ = e.hom.app _ ≫ F'.map (P.map _) at hn
  rw [Functor.map_comp, Category.assoc, reassoc_of% hn, ← Functor.map_comp, hv, ← Category.assoc,
    ← Category.assoc, hu]
  simp

/-- **Pushforward of a pullback** is the tensor product with the pushforward of the unit. -/
theorem exists_iso_tensor_pushedUnit
    [IsIso (Adjunction.exchangeMap adj' adj e.hom (P.obj (𝟙_ A)))] (N : C)
    [IsIso (adj.projectionMap N (F'.obj (P.obj (𝟙_ A))))] :
    ∃ j : N ⊗ Q.obj (R.obj (P.obj (𝟙_ A))) ≅ G.obj (F.obj N),
      (ρ_ N).inv ≫ N ◁ (ε Q ≫ Q.map (adj'.unit.app (𝟙_ A))) ≫ j.hom = adj.unit.app N := by
  let i : F'.obj (P.obj (𝟙_ A)) ≅ 𝟙_ D := (Functor.Monoidal.εIso (P ⋙ F')).symm
  refine ⟨whiskerLeftIso N (asIso (Adjunction.exchangeMap adj' adj e.hom (P.obj (𝟙_ A)))) ≪≫
    asIso (adj.projectionMap N (F'.obj (P.obj (𝟙_ A)))) ≪≫
      G.mapIso (whiskerLeftIso (F.obj N) i ≪≫ ρ_ (F.obj N)), ?_⟩
  have h := map_homEquiv_comp_exchange e adj' (ε P)
  rw [Functor.Monoidal.η_ε, adj'.homEquiv_id] at h
  have h' := (whiskerLeft_comp_projectionMap adj (ε Q ≫ Q.map (adj'.unit.app (𝟙_ A)))
    (e.hom.app _ ≫ F'.map (adj'.counit.app (P.obj (𝟙_ A)))) N).trans
      (congrArg (fun t => adj.homEquiv N _ ((ρ_ (F.obj N)).inv ≫ F.obj N ◁ t)) h)
  calc
    _ = ((ρ_ N).inv ≫ N ◁ ((ε Q ≫ Q.map (adj'.unit.app (𝟙_ A))) ≫
        Adjunction.exchangeMap adj' adj e.hom (P.obj (𝟙_ A))) ≫
          adj.projectionMap N (F'.obj (P.obj (𝟙_ A)))) ≫
            G.map (F.obj N ◁ i.hom ≫ (ρ_ (F.obj N)).hom) := by
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rfl
    _ = adj.homEquiv N _ ((ρ_ (F.obj N)).inv ≫ F.obj N ◁ (ε F' ≫ F'.map (ε P))) ≫
          G.map (F.obj N ◁ i.hom ≫ (ρ_ (F.obj N)).hom) := congrArg (· ≫ _) h'
    _ = _ := by
      rw [← adj.homEquiv_naturality_right, ← adj.homEquiv_id, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc,
        show (ε F' ≫ F'.map (ε P)) ≫ i.hom = 𝟙 _ from
          (Functor.Monoidal.εIso (P ⋙ F')).hom_inv_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

/-- **Bijectivity of a pullback** on the arrows between two objects. -/
theorem bijective_map_of_bijective_tensor
    [IsIso (Adjunction.exchangeMap adj' adj e.hom (P.obj (𝟙_ A)))] {M N : C}
    [IsIso (adj.projectionMap N (F'.obj (P.obj (𝟙_ A))))]
    (h : Function.Bijective fun f : M ⟶ N ⊗ Q.obj (𝟙_ A) =>
      f ≫ N ◁ Q.map (adj'.unit.app (𝟙_ A))) :
    Function.Bijective (F.map : (M ⟶ N) → (F.obj M ⟶ F.obj N)) := by
  obtain ⟨j, hj⟩ := exists_iso_tensor_pushedUnit adj e adj' N
  let i : N ≅ N ⊗ Q.obj (𝟙_ A) := (ρ_ N).symm ≪≫ whiskerLeftIso N (Functor.Monoidal.εIso Q)
  rw [← Function.Bijective.of_comp_iff' (adj.homEquiv M (F.obj N)).bijective]
  have key : adj.homEquiv M (F.obj N) ∘ F.map = Iso.homCongr (Iso.refl M) j ∘
      (fun f : M ⟶ N ⊗ Q.obj (𝟙_ A) => f ≫ N ◁ Q.map (adj'.unit.app (𝟙_ A))) ∘
        Iso.homCongr (Iso.refl M) i := by
    funext f
    have hf : adj.homEquiv M (F.obj N) (F.map f) = f ≫ adj.unit.app N := by
      rw [adj.homEquiv_unit, adj.unit_naturality]
    simp only [Function.comp_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp, hf, ← hj]
    simp [i]
  rw [key]
  exact (Equiv.bijective _).comp (h.comp (Equiv.bijective _))

end SatakeTheory
