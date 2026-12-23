import Canon.Lemmas.HigherCat.Proofs.HomSpaceCells
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ArrowCells
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.UnderlyingTransfer
import Canon.Lemmas.Supplements.PresentableMorita.Duals.SegalFamily

/-!
# Adjoints of one morphism of the underlying n-fold Segal space

Let an n-uple Segal space be complete in the direction that composes the 2-cells.  Then a morphism
of the underlying n-fold Segal space has an adjoint when its image in the n-uple space has one.

## Main results

* `HigherCat.Bridge.isSide_cells_underlyingSegal`
* `Supplements.exists_unitCounitCellOf_underlyingSegal`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral CobordismGeneral.Values CobordismLurie.RecursiveAdjoints
open CobordismLow.DimensionTwo.DualPart Published3.Links.FibreAdjoints

namespace HigherCat.Bridge

/-- An edge with pinned ends is a side of an adjunction when the edge under it is one. -/
theorem isSide_pinned {Y : SimplicialObject (SimplicialObject SSet.{u})}
    (hrows : ∀ a, IsCompleteSegalSpace (Y.obj a))
    (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) {i j : Fin 5}
    (hij : i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 3) {c : levelPoint (pinned Y) 1}
    (h : IsSide Y i j (mapPoint (pinnedι Y) c)) : IsSide (pinned Y) i j c := by
  obtain ⟨z, hz, e⟩ := h
  have hr := fun a => (hrows a).1
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨ω, a, b, _, _, η, ε, hω, -, hd⟩ :=
      Algebras.exists_pinned_adjunction_left hr hcols (hrows _) hz c e.symm
    exact ⟨ω, (isPinned_pinned hr hcols).isAdjunctionCell_of_isTriangleData a b η ε hd, hω⟩
  · obtain ⟨ω, a, b, _, _, η, ε, -, hω, hd⟩ :=
      exists_pinned_adjunction hr hcols (hrows _) hz c e.symm
    exact ⟨ω, (isPinned_pinned hr hcols).isAdjunctionCell_of_isTriangleData a b η ε hd, hω⟩

/-- A 1-morphism of the underlying n-fold Segal space is a side of an adjunction when its image
is. -/
theorem isSide_cells_one_underlyingSegal {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : ∀ k, SSet.KanComplex (X.obj k)) (hrows : ∀ a, IsCompleteSegalSpace ((X.cells 1).obj a))
    (hcols : ∀ b, IsSegalSpace (X.cells 1 ⋙ (evaluation _ _).obj b)) {i j : Fin 5}
    (hij : i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 3)
    (g : levelPoint (((underlyingSegal (n + 2)).obj X).cells 1) 1)
    (h : IsSide (X.cells 1) i j
      (mapPoint (cellsMap 1 ((underlyingSegalCounit (n + 2)).app X)) g)) :
    IsSide (((underlyingSegal (n + 2)).obj X).cells 1) i j g := by
  obtain ⟨Ψ, hΨ, eΨ⟩ := exists_cellsPlace_underlyingSegal X hX
  have kS : ∀ a k, SSet.KanComplex ((((splitFirst (n + 1)).obj X).obj a).obj k) := fun a κ =>
    hX (op ((consFunctor (n + 1)).obj (Opposite.unop a, Opposite.unop κ)))
  obtain ⟨p, -, hp⟩ := exists_pinnedRestrict_lift ((splitFirst (n + 1)).obj X) kS (mapPoint Ψ g) _
    rfl
  let φ := cellsPlace X
  let r := pinnedRestrict ((splitFirst (n + 1)).obj X)
  have e₁ : pinnedMap φ.hom ≫ r ≫
      (onePlaceEach n).map ((restrictObjectsι (n + 1)).app _) ≫ φ.inv = pinnedι (X.cells 1) := by
    rw [reassoc_of% pinnedRestrict_comp_restrictObjectsι,
      reassoc_of% pinnedMap_comp_pinnedι φ.hom, φ.hom_inv_id, Category.comp_id]
  have e₂ : Ψ ≫ (onePlaceEach n).map ((restrictObjectsι (n + 1)).app _) ≫ φ.inv =
      cellsMap 1 ((underlyingSegalCounit (n + 2)).app X) := by
    rw [reassoc_of% eΨ, φ.hom_inv_id, Category.comp_id]
  have e₃ : pinnedMap φ.inv ≫ pinnedMap φ.hom ≫ r = r := by
    rw [← Category.assoc, pinnedMap_comp, φ.inv_hom_id, pinnedMap_id, Category.id_comp]
  let p' := mapPoint (pinnedMap φ.inv) p
  have hp' : SSet.π₀.mk (mapPoint (pinnedMap φ.hom ≫ r) p') = SSet.π₀.mk (mapPoint Ψ g) :=
    (congrArg (fun t => SSet.π₀.mk (mapPoint t p)) e₃).trans hp
  have key : IsSide (pinned (X.cells 1)) i j p' := by
    refine isSide_pinned hrows hcols hij ?_
    obtain ⟨ω, hω, e⟩ := h
    refine ⟨ω, hω, e.trans ?_⟩
    rw [← e₁, ← e₂]
    exact (π₀_mapPoint_eq ((onePlaceEach n).map ((restrictObjectsι (n + 1)).app _) ≫ φ.inv)
      hp').symm
  refine .of_map Ψ (fun _ _ => kanComplex_underlyingSegal_obj (n + 2) _ hX _)
    (fun a _ => kanComplex_restrictObjects_obj_obj _ kS a _) hΨ ?_
  obtain ⟨ω, hω, e⟩ := key.map (pinnedMap φ.hom ≫ r)
  exact ⟨ω, hω, e.trans hp'⟩

/-- **Adjoints in the underlying n-fold Segal space**: for an n-uple Segal space that is complete in
the direction `j` a `j`-morphism of the underlying n-fold Segal space is a side of an adjunction
when its image is one. -/
theorem isSide_cells_underlyingSegal {j : ℕ} (hj : 0 < j) : ∀ {N : ℕ}
    {X : NUpleSimplicialSpace.{u} N}, IsNUpleSegal X → ∀ hN : j < N, SatisfiesCSS X ⟨j, hN⟩ →
      ∀ {i l : Fin 5}, (i = 1 ∧ l = 2 ∨ i = 2 ∧ l = 3) →
        ∀ f : levelPoint (((underlyingSegal N).obj X).cells j) 1,
          IsSide (X.cells j) i l (mapPoint (cellsMap j ((underlyingSegalCounit N).app X)) f) →
            IsSide (((underlyingSegal N).obj X).cells j) i l f := by
  induction j with
  | zero => exact absurd hj (lt_irrefl 0)
  | succ j ih =>
    intro N X hX hN hc i l hil f h
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ N by omega)
    have kX : ∀ k, SSet.KanComplex (X.obj k) := fun k => hX.kanComplex_obj 0 k.unop
    rcases Nat.eq_zero_or_pos j with rfl | h₀
    · exact isSide_cells_one_underlyingSegal kX (DualPart.isCompleteSegalSpace_cells_row hN hc)
        (hX.isSegalSpace_cells_column one_pos hN) hil f h
    obtain ⟨a, b, Φ, g, e, hg⟩ := exists_homSpace_cell_underlyingSegal h₀ X kX f
    have e' : mapPoint (cellsMap (j + 1) ((underlyingSegalCounit (N + 2)).app X)) (mapPoint Φ g) =
        mapPoint (cellsMap j (hoPullbackFunctor.fst _ _) ≫ eqToHom (cells_curry_one X h₀))
          (mapPoint (cellsMap j ((underlyingSegalCounit (N + 1)).app (X.homSpace a b))) g) :=
      congrArg (fun t => mapPoint t g) e
    obtain ⟨ω, hω, eω⟩ := h
    obtain ⟨ω, hω, eω⟩ := (ih h₀ (isNUpleSegal_homSpace hX a b) (by omega)
      (SatisfiesCSS.hoPullbackFunctor _ _ (hc.curry_obj ⦋1⦌)
        ((hc.curry_obj ⦋0⦌).tensor (hc.curry_obj ⦋0⦌)) (satisfiesCSS_const_point _)) hil g
        (isSide_homSpace_of_fst hX h₀ (by omega) hc hil (isSide_of_iso (eqToIso
          (cells_curry_one X h₀)) ⟨ω, hω, eω.trans ((π₀_mapPoint_eq _ hg).symm.trans
            (congrArg SSet.π₀.mk e'))⟩))).map Φ
    exact ⟨ω, hω, eω.trans hg⟩

end HigherCat.Bridge

namespace Supplements

open HigherCat Bridge

/-- An `n`-morphism of the underlying fold Segal space has a right adjoint when its image in the
simplicial infinity-category of the `n`-morphisms has one. -/
theorem exists_unitCounitCellOf_underlyingSegal {n : ℕ} (hn : 0 < n)
    {Y : NUpleSimplicialSpace.{u} (n + 1)} (hY : IsNUpleSegal Y)
    (hc : SatisfiesCSS Y (Fin.last n)) (e : chains (lastFamily Y) ⟶ Y.cells n)
    (he : ∀ x : lastFamily Y _⦋1⦌ _⦋0⦌, mapPoint e (chainPoint x) = x)
    (f : levelPoint (((underlyingSegal (n + 1)).obj Y).cells n) 1)
    (hf : HasRightAdjointArrow (Φ := lastFamily Y)
      (mapPoint (cellsMap n ((underlyingSegalCounit (n + 1)).app Y)) f)) :
    ∃ (ω : levelPoint (((underlyingSegal (n + 1)).obj Y).cells n) 4)
      (η ε : HoArrow (((underlyingSegal (n + 1)).obj Y).cells n _⦋1⦌)),
      UnitCounitCellOf (((underlyingSegal (n + 1)).obj Y).cells n) ω η ε ∧
        SSet.π₀.mk (edgeOf (((underlyingSegal (n + 1)).obj Y).cells n) ω 1 2) = SSet.π₀.mk f := by
  obtain ⟨ω, η, ε, h, -, -, h'⟩ := hf
  have hs := IsSide.map e ⟨ω, (unitCounitCell_iff_exists_unitCounitCellOf ω).2 ⟨η, ε, h⟩, h'⟩
  rw [he] at hs
  obtain ⟨ω, hω, h'⟩ :=
    isSide_cells_underlyingSegal hn hY (by omega) hc (.inl ⟨rfl, rfl⟩) f hs
  obtain ⟨η, ε, h⟩ := (unitCounitCell_iff_exists_unitCounitCellOf ω).1 hω
  exact ⟨ω, η, ε, h, h'⟩

end Supplements
