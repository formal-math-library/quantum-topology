import Canon.Lemmas.CobordismProgram.Realization.Homotopy
import Canon.Lemmas.SatakeTheory.IndCompletion.HomotopyEquivalence

/-!
# Geometric realisation preserves homotopy equivalences

The realisation of a simplicial object `X` in simplicial sets is the coend of the products
`Xₙ × Δⁿ`, which is the diagonal of `X`.  It is a simplicial functor, so it carries the homotopy
equivalences of the simplicial category of simplicial objects to homotopy equivalences.  The
topological realisation of a homotopy equivalence is one of spaces, and the singular simplicial
set of a homotopy equivalence of spaces is one of simplicial sets.

## Main definitions

* `diagonal`: the diagonal of a simplicial object in simplicial sets.
* `diagonalFunctor`: the diagonal as a simplicial functor.

## Main results

* `existsUnique_diagonalLeg_comp`: the diagonal is the coend.
* `isHomotopyEquivalence_diagonalMap`: it preserves homotopy equivalences.
* `isHomotopyEquiv_toTop_map`, `isHomotopyEquivalence_toSSet_map`: the same for spaces.
-/

universe v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory

namespace SatakeTheory.HomotopyEquivalence

/-- The diagonal of a simplicial object in simplicial sets. -/
def diagonal (X : SimplicialObject SSet.{v}) : SSet.{v} where
  obj c := (X.obj c).obj c
  map φ := (X.obj _).map φ ≫ (X.map φ).app _
  map_id c := by simp
  map_comp φ ψ := by simp

/-- The map of diagonals given by a map of simplicial objects. -/
def diagonalMap {X Y : SimplicialObject SSet.{v}} (f : X ⟶ Y) : diagonal X ⟶ diagonal Y where
  app c := (f.app c).app c
  naturality c d φ := by
    change ((X.obj c).map φ ≫ (X.map φ).app d) ≫ _ = _ ≫ (Y.obj c).map φ ≫ (Y.map φ).app d
    rw [Category.assoc, ← NatTrans.comp_app, f.naturality, NatTrans.comp_app,
      ← Category.assoc, ← Category.assoc, (f.app c).naturality]

/-- The diagonal is a simplicial functor. -/
def diagonalFunctor : EnrichedFunctor SSet.{v} (SimplicialObject SSet.{v}) SSet.{v} where
  obj := diagonal
  map X Y :=
    { app := fun a ↦ TypeCat.ofHom fun (e : Functor.HomObj X Y (coyoneda.obj (op a))) ↦
        show Functor.HomObj (diagonal X) (diagonal Y) (coyoneda.obj (op a)) from
        { app := fun c α ↦ (e.app c α).app c
          naturality := fun {c d} φ α ↦ by
            have h := NatTrans.congr_app (e.naturality φ α) d
            change ((X.obj c).map φ ≫ (X.map φ).app d) ≫ _ = _ ≫ (Y.obj c).map φ ≫ (Y.map φ).app d
            rw [Category.assoc]
            refine (congrArg ((X.obj c).map φ ≫ ·) h).trans ?_
            rw [NatTrans.comp_app, ← Category.assoc, ← Category.assoc, (e.app c α).naturality] }
      naturality := fun _ _ _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- On morphisms the simplicial functor is the map of diagonals. -/
theorem mapHom_diagonalFunctor {X Y : SimplicialObject SSet.{v}} (f : X ⟶ Y) :
    mapHom diagonalFunctor f = diagonalMap f :=
  rfl

/-- The legs `Xₙ × Δⁿ ⟶ |X|` of the diagonal as a coend. -/
def diagonalLeg (X : SimplicialObject SSet.{v}) (n : SimplexCategory) :
    X.obj (op n) ⊗ SSet.stdSimplex.obj n ⟶ diagonal X where
  app c := TypeCat.ofHom fun x ↦ (X.map (SSet.stdSimplex.objEquiv x.2).op).app c x.1
  naturality c d φ := by
    ext x
    change (X.map ((SSet.stdSimplex.objEquiv x.2).op ≫ φ)).app d ((X.obj (op n)).map φ x.1) =
      (X.map φ).app d ((X.obj c).map φ ((X.map (SSet.stdSimplex.objEquiv x.2).op).app c x.1))
    rw [X.map_comp, ← NatTrans.naturality_apply]
    rfl

/-- The legs of the diagonal agree on `Xₙ × Δᵐ` for every `m ⟶ n`. -/
theorem diagonalLeg_wedge (X : SimplicialObject SSet.{v}) {m n : SimplexCategory} (θ : m ⟶ n) :
    X.map θ.op ▷ SSet.stdSimplex.obj m ≫ diagonalLeg X m =
      X.obj (op n) ◁ SSet.stdSimplex.map θ ≫ diagonalLeg X n := by
  ext c x
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (X.map_comp θ.op (SSet.stdSimplex.objEquiv x.2).op) c) x.1).symm

/-- The diagonal is the geometric realisation of a simplicial object in simplicial sets: it is
the coend of the products `Xₙ × Δⁿ`. -/
theorem existsUnique_diagonalLeg_comp (X : SimplicialObject SSet.{v}) {Z : SSet.{v}}
    (φ : ∀ n : SimplexCategory, X.obj (op n) ⊗ SSet.stdSimplex.obj n ⟶ Z)
    (hφ : ∀ {m n : SimplexCategory} (θ : m ⟶ n),
      X.map θ.op ▷ SSet.stdSimplex.obj m ≫ φ m = X.obj (op n) ◁ SSet.stdSimplex.map θ ≫ φ n) :
    ∃! d : diagonal X ⟶ Z, ∀ n, diagonalLeg X n ≫ d = φ n := by
  have key (n c) (x : (X.obj (op n) ⊗ SSet.stdSimplex.obj n).obj c) :
      (φ c.unop).app c (((X.map (SSet.stdSimplex.objEquiv x.2).op).app c x.1,
        SSet.stdSimplex.objEquiv.symm (𝟙 _)) : (X.obj c ⊗ SSet.stdSimplex.obj c.unop).obj c) =
        (φ n).app c x := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (hφ (SSet.stdSimplex.objEquiv x.2)) c) ((x.1, SSet.stdSimplex.objEquiv.symm (𝟙 _)) :
        (X.obj (op n) ⊗ SSet.stdSimplex.obj c.unop).obj c)).trans ?_
    refine congrArg ((φ n).app c) (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective ?_))
    change 𝟙 _ ≫ SSet.stdSimplex.objEquiv x.2 = _
    exact Category.id_comp _
  refine ⟨{ app := fun c ↦ TypeCat.ofHom fun x ↦ (φ c.unop).app c
              ((x, SSet.stdSimplex.objEquiv.symm (𝟙 _)) :
                (X.obj c ⊗ SSet.stdSimplex.obj c.unop).obj c)
            naturality := fun c d ψ ↦ ?_ }, fun n ↦ ?_, fun d hd ↦ ?_⟩
  · ext x
    refine Eq.trans ?_ (NatTrans.naturality_apply (φ c.unop) ψ
      ((x, SSet.stdSimplex.objEquiv.symm (𝟙 _)) : (X.obj c ⊗ SSet.stdSimplex.obj c.unop).obj c))
    refine Eq.trans ?_ (key c.unop d _)
    refine congrArg ((φ d.unop).app d) (Prod.ext ?_ rfl)
    change (X.map ψ).app d ((X.obj c).map ψ x) =
      (X.map (ψ.unop ≫ 𝟙 _).op).app d ((X.obj c).map ψ x)
    rw [Category.comp_id]
    rfl
  · ext c x
    exact key n c x
  · ext c x
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (hd c.unop) c)
      ((x, SSet.stdSimplex.objEquiv.symm (𝟙 _)) : (X.obj c ⊗ SSet.stdSimplex.obj c.unop).obj c))
    refine congrArg (d.app c) ?_
    change x = (X.map (𝟙 c)).app c x
    rw [X.map_id]
    rfl

/-- Geometric realisation carries a homotopy equivalence of simplicial objects in simplicial
sets, with homotopies in the simplicial category of simplicial objects, to a homotopy equivalence
of simplicial sets. -/
theorem isHomotopyEquivalence_diagonalMap {X Y : SimplicialObject SSet.{v}} (f : X ⟶ Y)
    (hf : ∃ g : Y ⟶ X, Nonempty (SSet.Edge (homEquiv' X X (f ≫ g)) (homEquiv' X X (𝟙 X))) ∧
      Nonempty (SSet.Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 Y)))) :
    InfinityFoundations.IsHomotopyEquivalence (diagonalMap f) :=
  isHomotopyEquivalence_mapHom diagonalFunctor f hf

/-- The topological realisation of a homotopy equivalence of simplicial sets is a homotopy
equivalence of spaces. -/
theorem isHomotopyEquiv_toTop_map {A B : SSet.{v}} {f : A ⟶ B}
    (hf : InfinityFoundations.IsHomotopyEquivalence f) :
    (SSet.toTop.map f).hom.IsHomotopyEquiv := by
  obtain ⟨g, ⟨H⟩, ⟨K⟩⟩ := hf
  refine ⟨(SSet.toTop.map g).hom, ?_, ?_⟩
  · simpa using CobordismProgram.Realization.homotopic_toTop_map H
  · simpa using CobordismProgram.Realization.homotopic_toTop_map K

/-- The singular simplicial set of a homotopy equivalence of spaces is a homotopy equivalence. -/
theorem isHomotopyEquivalence_toSSet_map {X Y : TopCat.{v}} {f : X ⟶ Y}
    (hf : f.hom.IsHomotopyEquiv) :
    InfinityFoundations.IsHomotopyEquivalence (TopCat.toSSet.map f) := by
  obtain ⟨g, ⟨H⟩, ⟨K⟩⟩ := hf
  refine ⟨TopCat.toSSet.map (TopCat.ofHom g), ⟨?_⟩, ⟨?_⟩⟩
  · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact TopCat.Homotopy.toSSet (f := f ≫ TopCat.ofHom g) (g := 𝟙 X) H
  · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact TopCat.Homotopy.toSSet (f := TopCat.ofHom g ≫ f) (g := 𝟙 Y) K

end SatakeTheory.HomotopyEquivalence
