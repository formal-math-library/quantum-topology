import Canon.CobordismLurie.RecursiveAdjoints.Proofs.HomStep

/-!
# Higher cells of the underlying fold Segal space

The morphisms of higher degree of the underlying fold Segal space of an uple space are, up to
paths, morphisms of the underlying fold Segal spaces of its spaces of arrows, and this is compatible
with the natural maps to the uple space and to its spaces of arrows.

## Main results

* `HigherCat.Bridge.exists_homSpace_cell_underlyingSegal`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open CobordismLow.DimensionTwo.DualPart CobordismLurie.RecursiveAdjoints

namespace HigherCat.Bridge

/-- The cells of the level of edges are the cells one dimension up, naturally. -/
theorem eqToHom_comp_cellsMap {N j : ℕ} (hj : 0 < j) {X Y : NUpleSimplicialSpace.{u} (N + 1)}
    (φ : X ⟶ Y) :
    eqToHom (cells_curry_one X hj) ≫ cellsMap (j + 1) φ =
      cellsMap j ((NUpleSimplicialSpace.curryMap φ).app (op ⦋1⦌)) ≫
        eqToHom (cells_curry_one Y hj) := by
  let c (F : SimplexCategory × SimplexCategory ⥤ (Fin (N + 1) → SimplexCategory))
      (Z : NUpleSimplicialSpace.{u} (N + 1)) : SimplicialObject (SimplicialObject SSet.{u}) :=
    Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ F.op ⋙ Z)
  have key : ∀ {F G : SimplexCategory × SimplexCategory ⥤ (Fin (N + 1) → SimplexCategory)}
      (h : F = G) (hX : c F X = c G X) (hY : c F Y = c G Y),
      eqToHom hX ≫ Functor.curry.map (Functor.whiskerLeft _ (Functor.whiskerLeft G.op φ)) =
        Functor.curry.map (Functor.whiskerLeft _ (Functor.whiskerLeft F.op φ)) ≫ eqToHom hY := by
    rintro F _ rfl _ _
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact key (cellIndexFunctor_cons_one hj) (cells_curry_one X hj) (cells_curry_one Y hj)

/-- The space of arrows goes to the level of edges through the step in the first direction. -/
theorem homToRestrict_comp_restrictObjectsι {N : ℕ} (X : NUpleSimplicialSpace.{u} (N + 1))
    (a b : X.Obj) :
    homToRestrict X a b ≫ ((restrictObjectsι N).app X.curry).app (op ⦋1⦌) =
      hoPullbackFunctor.fst _ _ := by
  refine NatTrans.ext (funext fun k => ?_)
  rw [NatTrans.comp_app, restrictObjectsι_app_app_app]
  refine Eq.trans (congrArg (· ≫ _) (Category.comp_id _)) ?_
  exact (hoPullback.map_fst _ _ _
    (congrArg (fun t => t.app k)
      ((lift_map_comp_pairToVertexPowers X).trans (Category.id_comp _).symm))
    (congrArg (fun t => t.app k) (lift_objPoint_comp_pairToVertexPowers X a b))).trans
      (Category.comp_id _)

/-- A map into a value of `R` is carried along a transformation that factors through `R`. -/
theorem map_comp_inv_app_comp_app {C D : Type*} [Category* C] [Category* D] {R S T : C ⥤ D}
    {F : D ⥤ D} {ε : F ⟶ 𝟭 D} {ι : R ⟶ S} (e : T ≅ R ⋙ F) {φ : T ⟶ S}
    (he : φ = e.hom ≫ Functor.whiskerLeft R ε ≫ ι) {a : C} {Z : D} (t : Z ⟶ R.obj a) :
    (F.map t ≫ e.inv.app a) ≫ φ.app a = ε.app Z ≫ t ≫ ι.app a := by
  simp [he]

/-- Let the levels of `U` in the first direction be the values of a functor `F` on the levels of the
step, and let every component of such a value come from a space of arrows.  Then so does every
component of the higher cells of `U`. -/
theorem exists_homSpace_cell {N j : ℕ} (hj : 0 < j) {X U : NUpleSimplicialSpace.{u} (N + 1)}
    {η : U ⟶ X} {F : NUpleSimplicialSpace.{u} N ⥤ NUpleSimplicialSpace.{u} N} {ε : F ⟶ 𝟭 _}
    (e : (splitFirst N).obj U ≅ (restrictObjects N).obj ((splitFirst N).obj X) ⋙ F)
    (he : (splitFirst N).map η =
      e.hom ≫ Functor.whiskerLeft _ ε ≫ (restrictObjectsι N).app ((splitFirst N).obj X))
    (H : ∀ (k) (p : ((F.obj (((restrictObjects N).obj X.curry).obj (op ⦋1⦌))).obj k) _⦋0⦌),
      ∃ (a b : X.Obj) (z : ((F.obj (X.homSpace a b)).obj k) _⦋0⦌),
        SSet.π₀.mk (((F.map (homToRestrict X a b)).app k).app (op ⦋0⦌) z) = SSet.π₀.mk p)
    (f : levelPoint (U.cells (j + 1)) 1) :
    ∃ (a b : X.Obj) (Φ : (F.obj (X.homSpace a b)).cells j ⟶ U.cells (j + 1))
      (g : levelPoint ((F.obj (X.homSpace a b)).cells j) 1),
      Φ ≫ cellsMap (j + 1) η = cellsMap j (ε.app (X.homSpace a b)) ≫
          cellsMap j (hoPullbackFunctor.fst _ _) ≫ eqToHom (cells_curry_one X hj) ∧
      SSet.π₀.mk (mapPoint Φ g) = SSet.π₀.mk f := by
  let E := eqToIso (cells_curry_one U hj)
  let f' := mapPoint E.inv f
  obtain ⟨a, b, g, hg⟩ := H _ (mapPoint (cellsMap j (e.hom.app (op ⦋1⦌))) f')
  have h (σ : F.obj (X.homSpace a b) ⟶ U.curry.obj (op ⦋1⦌))
      (hσ : σ ≫ (NUpleSimplicialSpace.curryMap η).app (op ⦋1⦌) =
        ε.app (X.homSpace a b) ≫ hoPullbackFunctor.fst _ _) :
      (cellsMap j σ ≫ E.hom) ≫ cellsMap (j + 1) η = cellsMap j (ε.app (X.homSpace a b)) ≫
        cellsMap j (hoPullbackFunctor.fst _ _) ≫ eqToHom (cells_curry_one X hj) := by
    rw [Category.assoc, eqToIso.hom, eqToHom_comp_cellsMap hj]
    exact congrArg (fun t => cellsMap j t ≫ eqToHom (cells_curry_one X hj)) hσ
  refine ⟨a, b, cellsMap j (F.map (homToRestrict X a b) ≫ e.inv.app (op ⦋1⦌)) ≫ E.hom, g,
    h _ ?_, ?_⟩
  · exact (map_comp_inv_app_comp_app e he (homToRestrict X a b)).trans
      (congrArg (ε.app (X.homSpace a b) ≫ ·) (homToRestrict_comp_restrictObjectsι X a b))
  · have key : ∀ {A B : SimplicialObject (SimplicialObject SSet.{u})} {i : B ⟶ A} {h : A ⟶ B}
        (_ : h ≫ i = 𝟙 A) (x : levelPoint A 1), mapPoint i (mapPoint h x) = x :=
      fun w x => congrArg (fun t => mapPoint t x) w
    refine (π₀_mapPoint_eq (cellsMap j (e.inv.app (op ⦋1⦌)) ≫ E.hom) hg).trans
      (congrArg SSet.π₀.mk ?_)
    have h₁ : cellsMap j (e.hom.app (op ⦋1⦌)) ≫ cellsMap j (e.inv.app (op ⦋1⦌)) = 𝟙 _ :=
      congrArg (cellsMap j) (e.hom_inv_id_app (op ⦋1⦌))
    exact (congrArg (mapPoint E.hom) (key h₁ f')).trans (key E.inv_hom_id f)

/-- **The higher morphisms of the underlying fold Segal space** are, up to paths, morphisms of the
underlying fold Segal spaces of the spaces of arrows. -/
theorem exists_homSpace_cell_underlyingSegal {N j : ℕ} (hj : 0 < j)
    (X : NUpleSimplicialSpace.{u} (N + 2)) (hX : ∀ k, SSet.KanComplex (X.obj k))
    (f : levelPoint (((underlyingSegal (N + 2)).obj X).cells (j + 1)) 1) :
    ∃ (a b : X.Obj) (Φ : ((underlyingSegal (N + 1)).obj (X.homSpace a b)).cells j ⟶
        ((underlyingSegal (N + 2)).obj X).cells (j + 1))
      (g : levelPoint (((underlyingSegal (N + 1)).obj (X.homSpace a b)).cells j) 1),
      Φ ≫ cellsMap (j + 1) ((underlyingSegalCounit (N + 2)).app X) =
        cellsMap j ((underlyingSegalCounit (N + 1)).app (X.homSpace a b)) ≫
          cellsMap j (hoPullbackFunctor.fst _ _) ≫ eqToHom (cells_curry_one X hj) ∧
      SSet.π₀.mk (mapPoint Φ g) = SSet.π₀.mk f := by
  obtain ⟨e, he⟩ := exists_iso_splitFirst_map_underlyingSegalCounit N X
  exact exists_homSpace_cell hj e he (exists_π₀_eq_underlyingSegal_map_homToRestrict X hX) f

end HigherCat.Bridge
