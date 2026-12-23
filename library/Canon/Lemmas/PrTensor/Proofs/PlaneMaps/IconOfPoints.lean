import Canon.Lemmas.PrTensor.Proofs.PlaneMaps.PlaneTrans
import Canon.Lemmas.PrTensor.Proofs.PlaneMaps.ShortGrids

/-!
# Icons from morphisms of maps of points of planes

The functor from the morphisms of planes and their icons to the maps of points is fully faithful: a
morphism between the maps of points of two morphisms of planes comes from exactly one icon.

## Main results

* `BraidedDualizability.BrTensModel.PlaneTrans.fullyFaithfulOfHom`: the functor is fully faithful.
-/

universe u

open CategoryTheory ComparisonTheorems.TCPresentation

noncomputable section

namespace BraidedDualizability.BrTensModel.PlaneTrans

open TensModel

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A B : Plane k P Q}

section

variable {D D' : Collage k P} {G G' : CollageHom D D'}

/-- Compatibility with composites follows after identifying the composite. -/
theorem μ_comm_of_iso {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X : D.Cell i j h} {Y : D.Cell j l h'}
    {V : D.Cell i l (h.trans h')} (c : D.mul h h' X Y ≅ V)
    (a : (G.app i j h).obj X ⟶ (G'.app i j h).obj X)
    (b : (G.app j l h').obj Y ⟶ (G'.app j l h').obj Y)
    {m : (G.app i l _).obj (D.mul h h' X Y) ⟶ (G'.app i l _).obj (D.mul h h' X Y)}
    {n : (G.app i l _).obj V ⟶ (G'.app i l _).obj V}
    (hn : (G.app i l _).map c.hom ≫ n = m ≫ (G'.app i l _).map c.hom)
    (hc : ((G.μ h h' X Y).hom ≫ (G.app i l _).map c.hom) ≫ n =
      D'.mulHom h h' a b ≫ (G'.μ h h' X Y).hom ≫ (G'.app i l _).map c.hom) :
    (G.μ h h' X Y).hom ≫ m = D'.mulHom h h' a b ≫ (G'.μ h h' X Y).hom := by
  rwa [Category.assoc, hn, ← Category.assoc, ← Category.assoc, cancel_mono] at hc

/-- Compatibility with units follows after identifying the unit. -/
theorem ε_comm_of_iso {i : P} {V : D.Cell i i le_rfl} (c : D.unit i ≅ V)
    {m : (G.app i i _).obj (D.unit i) ⟶ (G'.app i i _).obj (D.unit i)}
    {n : (G.app i i _).obj V ⟶ (G'.app i i _).obj V}
    (hn : (G.app i i _).map c.hom ≫ n = m ≫ (G'.app i i _).map c.hom)
    (hc : ((G.ε i).hom ≫ (G.app i i _).map c.hom) ≫ n =
      (G'.ε i).hom ≫ (G'.app i i _).map c.hom) : (G.ε i).hom ≫ m = (G'.ε i).hom := by
  rwa [Category.assoc, hn, ← Category.assoc, cancel_mono] at hc

end

section

variable {G G' : PlaneHom A B} (α : (ofHom A B).obj G ⟶ (ofHom A B).obj G')

/-- There is a morphism between the images of a cell that is the one of the images of points. -/
theorem exists_iconApp {i j : P} (h : i ≤ j) {p q : Q} (g : p ≤ q) (X : A.Cell i j h p q g) :
    ∃ m : (G.box g h).obj X ⟶ (G'.box g h).obj X,
      ∀ (e : PlanePoint (A.restrict (chainPair h) (chainPair g)))
        (f : e.cell 0 1 zero_le_one 0 1 zero_le_one ⟶ X), (G.box g h).map f ≫ m =
          ((α.app (chainPair h) (chainPair g)).app e).box zero_le_one zero_le_one ≫
            (G'.box g h).map f := by
  obtain ⟨e₀, he⟩ := PlanePoint.exists_spine_eq (A := A.restrict (chainPair h) (chainPair g))
    (Fin.cons (Fin.cons X finZeroElim) finZeroElim)
  obtain rfl : e₀.cell 0 1 zero_le_one 0 1 zero_le_one = X := congrFun (congrFun he 0) 0
  refine ⟨((α.app (chainPair h) (chainPair g)).app e₀).box zero_le_one zero_le_one, fun e f => ?_⟩
  obtain ⟨u, hu⟩ := (PlanePoint.spine _).map_surjective (show (PlanePoint.spine _).obj e ⟶
    (PlanePoint.spine _).obj e₀ from Fin.cons (Fin.cons f finZeroElim) finZeroElim)
  obtain rfl : u.box zero_le_one zero_le_one = f := congrFun (congrFun hu 0) 0
  exact congrArg (fun v => PlanePoint.Hom.box v zero_le_one zero_le_one)
    ((α.app (chainPair h) (chainPair g)).naturality u)

/-- The morphism between the images of a cell. -/
def iconApp {i j : P} (h : i ≤ j) {p q : Q} (g : p ≤ q) (X : A.Cell i j h p q g) :
    (G.box g h).obj X ⟶ (G'.box g h).obj X :=
  (exists_iconApp α h g X).choose

/-- The morphism between the images of a cell is the one that every point with a morphism to the
cell gives. -/
theorem iconApp_spec {i j : P} (h : i ≤ j) {p q : Q} (g : p ≤ q) (X : A.Cell i j h p q g)
    (e : PlanePoint (A.restrict (chainPair h) (chainPair g)))
    (f : e.cell 0 1 zero_le_one 0 1 zero_le_one ⟶ X) :
    (G.box g h).map f ≫ iconApp α h g X =
      ((α.app (chainPair h) (chainPair g)).app e).box zero_le_one zero_le_one ≫
        (G'.box g h).map f :=
  (exists_iconApp α h g X).choose_spec e f

/-- The morphisms between the images of cells are the cells of those between images of points. -/
theorem iconApp_cell {r s : ℕ} (x : Fin (r + 1) →o P) (y : Fin (s + 1) →o Q)
    (e : PlanePoint (A.restrict x y)) {a b : Fin (r + 1)} (h : a ≤ b) {p q : Fin (s + 1)}
    (g : p ≤ q) : (((α.app x y).app e).app p q g).app a b h =
      iconApp α (x.monotone h) (y.monotone g) (e.cell a b h p q g) := by
  have key : ∀ (x : Fin 2 →o P) (y : Fin 2 →o Q) (e : PlanePoint (A.restrict x y)),
      (((α.app x y).app e).app 0 1 zero_le_one).app 0 1 zero_le_one =
        iconApp α (x.monotone zero_le_one) (y.monotone zero_le_one)
          (e.cell 0 1 zero_le_one 0 1 zero_le_one) := by
    intro x y e
    obtain ⟨i, j, h, rfl⟩ := exists_eq_chainPair x
    obtain ⟨p, q, g, rfl⟩ := exists_eq_chainPair y
    have e₁ := iconApp_spec α h g _ e (𝟙 _)
    exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
      ((G'.box g h).map_id _)).symm.trans (e₁.symm.trans ((congrArg (· ≫ _)
        ((G.box g h).map_id _)).trans (Category.id_comp _))))
  have e₂ := congrArg (fun v => PlanePoint.Hom.box v zero_le_one zero_le_one)
    (α.restrict_comm x y (chainPair h) (chainPair g) e)
  exact (Category.comp_id _).symm.trans (e₂.trans ((Category.id_comp _).trans
    (key (x.comp (chainPair h)) (y.comp (chainPair g))
      ((restrictChains A x y (chainPair h) (chainPair g)).obj e))))

/-- The morphisms between the images of cells are natural. -/
theorem iconApp_naturality {i j : P} (h : i ≤ j) {p q : Q} (g : p ≤ q) {X Y : A.Cell i j h p q g}
    (f : X ⟶ Y) :
    (G.box g h).map f ≫ iconApp α h g Y = iconApp α h g X ≫ (G'.box g h).map f := by
  obtain ⟨e, he⟩ := PlanePoint.exists_spine_eq (A := A.restrict (chainPair h) (chainPair g))
    (Fin.cons (Fin.cons X finZeroElim) finZeroElim)
  obtain rfl : e.cell 0 1 zero_le_one 0 1 zero_le_one = X := congrFun (congrFun he 0) 0
  exact (iconApp_spec α h g Y e f).trans
    (congrArg (· ≫ _) (iconApp_cell α _ _ e zero_le_one zero_le_one))

/-- The icon of a morphism between the maps of points of two morphisms of planes. -/
def toIcon : G ⟶ G' where
  app p q g :=
    { app i j h :=
        { app := iconApp α h g
          naturality _ _ := iconApp_naturality α h g }
      μ_comm h h' X Y := by
        obtain ⟨e, he⟩ := PlanePoint.exists_spine_eq
          (A := A.restrict (chainTriple h h') (chainPair g))
          (Fin.cons (Fin.cons X (Fin.cons Y finZeroElim)) finZeroElim)
        obtain rfl : e.cell 0 1 zero_le_one_three 0 1 zero_le_one = X := congrFun (congrFun he 0) 0
        obtain rfl : e.cell 1 2 one_le_two_three 0 1 zero_le_one = Y := congrFun (congrFun he 0) 1
        have e₁ := (((α.app _ _).app e).app 0 1 zero_le_one).comp_comm zero_le_one_three
          one_le_two_three
        rw [iconApp_cell, iconApp_cell, iconApp_cell] at e₁
        exact (μ_comm_of_iso (G := G.row p q g) (G' := G'.row p q g) h h'
          ((e.row 0 1 zero_le_one).compIso zero_le_one_three one_le_two_three) _ _
          (iconApp_naturality α _ _ _) e₁).trans (Category.assoc _ _ _)
      ε_comm i := by
        obtain ⟨e, -⟩ := PlanePoint.exists_spine_eq
          (A := A.restrict (OrderHom.const (Fin 1) i) (chainPair g))
          (Fin.cons finZeroElim finZeroElim)
        have e₁ := (((α.app _ _).app e).app 0 1 zero_le_one).unit_comm 0
        rw [iconApp_cell] at e₁
        exact ε_comm_of_iso (G := G.row p q g) (G' := G'.row p q g)
          ((e.row 0 1 zero_le_one).unitIso 0) (iconApp_naturality α _ _ _) e₁ }
  vμ_comm {p q l} g g' {i j} h X Y := by
    obtain ⟨e, he⟩ := PlanePoint.exists_spine_eq
      (A := A.restrict (chainPair h) (chainTriple g g'))
      (Fin.cons (Fin.cons X finZeroElim) (Fin.cons (Fin.cons Y finZeroElim) finZeroElim))
    obtain rfl : e.cell 0 1 zero_le_one 0 1 zero_le_one_three = X := congrFun (congrFun he 0) 0
    obtain rfl : e.cell 0 1 zero_le_one 1 2 one_le_two_three = Y := congrFun (congrFun he 1) 0
    have e₁ := ((α.app _ _).app e).vcomp_comm zero_le_one_three one_le_two_three zero_le_one
    rw [iconApp_cell, iconApp_cell, iconApp_cell] at e₁
    exact μ_comm_of_iso (G := G.col i j h) (G' := G'.col i j h) g g'
      (e.vcompIso zero_le_one_three one_le_two_three zero_le_one) _ _
      (iconApp_naturality α _ _ _) e₁
  vε_comm p i j h := by
    obtain ⟨e, -⟩ := PlanePoint.exists_spine_eq
      (A := A.restrict (chainPair h) (OrderHom.const (Fin 1) p)) finZeroElim
    have e₁ := ((α.app _ _).app e).vunit_comm 0 zero_le_one
    rw [iconApp_cell] at e₁
    exact ε_comm_of_iso (G := G.col i j h) (G' := G'.col i j h) (e.vunitIso 0 zero_le_one)
      (iconApp_naturality α _ _ _) e₁

end

variable (A B) in
/-- The functor from the morphisms of planes to the maps of points is fully faithful. -/
def fullyFaithfulOfHom : (ofHom A B).FullyFaithful where
  preimage α := toIcon α
  map_preimage α := Hom.ext (by
    funext r s x y
    ext e : 2
    exact PlanePoint.hom_ext fun _ _ g _ _ h => (iconApp_cell α x y e h g).symm)
  preimage_map {G G'} η := by
    refine PlaneHom.Icon.ext (funext fun p => funext fun q => funext fun g =>
      CollageHom.Icon.ext (funext fun i => funext fun j => funext fun h => ?_))
    ext X
    obtain ⟨e, he⟩ := PlanePoint.exists_spine_eq (A := A.restrict (chainPair h) (chainPair g))
      (Fin.cons (Fin.cons X finZeroElim) finZeroElim)
    obtain rfl : e.cell 0 1 zero_le_one 0 1 zero_le_one = X := congrFun (congrFun he 0) 0
    exact (iconApp_cell ((ofHom A B).map η) (chainPair h) (chainPair g) e zero_le_one
      zero_le_one).symm

end BraidedDualizability.BrTensModel.PlaneTrans
