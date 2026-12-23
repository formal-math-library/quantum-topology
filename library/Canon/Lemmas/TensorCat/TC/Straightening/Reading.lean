import Canon.Lemmas.TensorCat.TC.Straightening.Rows

/-!
# Readings of push-forwards in the finitely cocomplete categories

Let a choice of push-forwards be given in a family of categories.  If these categories are read as
products of finite families of finitely cocomplete linear categories, and the functors of the
push-forwards as functors of several variables between them, then the families form a diagram in the
rows of the symmetric monoidal bicategory of finitely cocomplete linear categories.

## Main definitions

* `TensorCat.RexReading c k`: the readings.
* `TensorCat.RexReading.rowsDiagram`: the diagram in the rows.
-/

universe a p v u w

open CategoryTheory Simplicial SSet Opposite Bicategory
open Published2.DuskinNerve ComparisonTheorems.TCPresentation

namespace TensorCat

variable {Z : SimplexCategoryᵒᵖ ⥤ SSet.{a}} {P : PushData.{a, p, v, u} Z}

/-- A reading of the functors of a choice of push-forwards as 1-cells between finite families of
finitely cocomplete linear categories. -/
structure RexReading (c : P.Cleavage) (k : Type w) [CommRing k] where
  /-- The family at a vertex. -/
  obj (x : (base Z) _⦋0⦌) : RexOp.{w} k
  /-- The 1-cell of an edge. -/
  map {x y : (base Z) _⦋0⦌} (e : Edge x y) : obj x ⟶ obj y
  /-- The product of the family at a vertex is equivalent to the category there. -/
  reading : CatReading c.diagram (fun x => (obj x).total) fun e => (map e).functor
  /-- The 1-cell of a degenerate edge is an identity. -/
  map_id (x : (base Z) _⦋0⦌) : map (.id x) = 𝟙 (obj x)
  /-- It is read as the identity functor. -/
  iso_id (x : (base Z) _⦋0⦌) (X : P.obj x) :
    (reading.iso (.id x)).hom.app X = eqToHom (by
      rw [map_id]
      exact congrArg (reading.app x).obj (c.obj_id x X).symm)
  /-- The maps of the indices are functorial. -/
  index_comp {x y z : (base Z) _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (t : Edge.CompStruct e f g) : (map e).index ≫ (map f).index = (map g).index
  /-- The maps of the indices are constant in the second direction. -/
  index_cell {x y : (base Z) _⦋0⦌} {e e' : Edge x y} (s : Cell e e') :
    (map e).index = (map e').index

namespace RexReading

variable {c : P.Cleavage} {k : Type w} [CommRing k] (R : RexReading c k) {x y z : (base Z) _⦋0⦌}
  {e e' e'' : Edge x y} {f f' : Edge y z} {g g' : Edge x z}

/-- Natural transformations between functors on the product of a family are equal when they are on
the values of the reading. -/
theorem natTrans_ext {D : Type*} [Category* D] {F G : (R.obj x).total ⥤ D} {α β : F ⟶ G}
    (h : ∀ X, α.app ((R.reading.app x).obj X) = β.app ((R.reading.app x).obj X)) : α = β :=
  have := R.reading.isEquivalence x
  ((Functor.whiskeringLeft _ _ D).obj (R.reading.app x)).map_injective
    (NatTrans.ext (funext h))

/-- The natural transformation that is read as that of an edge in the second direction. -/
noncomputable def natTrans (s : Cell e e') : (R.map e).functor ⟶ (R.map e').functor :=
  have := R.reading.isEquivalence x
  ((Functor.whiskeringLeft _ _ (R.obj y).total).obj (R.reading.app x)).preimage
    ((R.reading.iso e).hom ≫ Functor.whiskerRight (c.cell s) (R.reading.app y) ≫
      (R.reading.iso e').inv)

/-- The natural transformation is compatible with the reading. -/
theorem natTrans_app (s : Cell e e') (X : P.obj x) :
    (R.natTrans s).app ((R.reading.app x).obj X) ≫ (R.reading.iso e').hom.app X =
      (R.reading.iso e).hom.app X ≫ (R.reading.app y).map ((c.cell s).app X) := by
  have := R.reading.isEquivalence x
  have h : (R.natTrans s).app ((R.reading.app x).obj X) = _ := congrArg (fun m => NatTrans.app m X)
    (((Functor.whiskeringLeft _ _ (R.obj y).total).obj (R.reading.app x)).map_preimage
      ((R.reading.iso e).hom ≫ Functor.whiskerRight (c.cell s) (R.reading.app y) ≫
        (R.reading.iso e').inv))
  rw [h]
  simp

/-- The diagram of the families and the 1-cells. -/
noncomputable def diagram : Diagram (base Z) (RexOp.{w} k) where
  obj := R.obj
  map := R.map
  comp t := RexOp.isoMk (R.reading.comp t) (R.index_comp t)
  map_id := R.map_id
  comp_idComp e := RexOp.hom₂_ext (NatTrans.ext (funext fun q => by
    refine (R.reading.comp_idComp c.isCoherent (fun x => by rw [R.map_id]; rfl) R.iso_id e q).trans
      (Eq.symm ?_)
    rw [RexOp.comp_natTrans, NatTrans.comp_app, RexOp.eqToHom_natTrans_app]
    exact Category.comp_id _))
  comp_compId e := RexOp.hom₂_ext (NatTrans.ext (funext fun q => by
    refine (R.reading.comp_compId c.isCoherent (fun x => by rw [R.map_id]; rfl) R.iso_id e q).trans
      (Eq.symm ?_)
    rw [RexOp.comp_natTrans, NatTrans.comp_app, RexOp.eqToHom_natTrans_app]
    exact Category.comp_id _))
  comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ := RexOp.hom₂_ext (NatTrans.ext (funext fun q =>
    (R.reading.comp_assoc c.isCoherent t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ q).trans
      (Category.id_comp _).symm))

/-- The natural transformations are compatible with the isomorphisms of the triangles. -/
theorem natTrans_comp {t : Edge.CompStruct e f g} {t' : Edge.CompStruct e' f' g'} (T : Prism t t')
    (q : (R.obj x).total) :
    (((R.map f).functor.map ((R.natTrans T.first).app q)) ≫
        (R.natTrans T.second).app ((R.map e').functor.obj q)) ≫ (R.reading.comp t').hom.app q =
      (R.reading.comp t).hom.app q ≫ (R.natTrans T.third).app q := by
  suffices h : (Functor.whiskerRight (R.natTrans T.first) (R.map f).functor ≫
      Functor.whiskerLeft (R.map e').functor (R.natTrans T.second)) ≫ (R.reading.comp t').hom =
        (R.reading.comp t).hom ≫ R.natTrans T.third by
    simpa using congrArg (fun m => NatTrans.app m q) h
  refine R.natTrans_ext fun X => ?_
  have e₁ := R.reading.comp_hom_app t X
  have e₂ := R.reading.comp_hom_app t' X
  have e₃ := (R.natTrans T.second).naturality ((R.reading.iso e').hom.app X)
  have e₄ := (R.reading.iso f).hom.naturality ((c.cell T.first).app X)
  have e₅ := congrArg (R.map f).functor.map (R.natTrans_app T.first X)
  have e₆ := congrArg (R.reading.app z).map (c.comp_cell T X)
  simp only [Functor.comp_obj, Functor.comp_map, Functor.map_comp] at e₁ e₂ e₃ e₄ e₅ e₆
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.comp_obj]
  rw [← cancel_mono ((R.reading.iso g').hom.app X)]
  simp only [Category.assoc]
  rw [e₂, ← reassoc_of% e₃, reassoc_of% e₅, reassoc_of% (R.natTrans_app T.second),
    reassoc_of% e₄, e₆, R.natTrans_app, reassoc_of% e₁]

/-- The natural transformation of a degenerate edge is the identity. -/
theorem natTrans_id (e : Edge x y) : R.natTrans (.id e.edge) = 𝟙 (R.map e).functor :=
  R.natTrans_ext fun X => by
    rw [← cancel_mono ((R.reading.iso e).hom.app X), R.natTrans_app, c.cell_id]
    simp

/-- The natural transformations of the edges of a triangle in the second direction compose. -/
theorem natTrans_comp_natTrans {s : Cell e e'} {s' : Cell e' e''} {s'' : Cell e e''}
    (T : Edge.CompStruct s s' s'') : R.natTrans s ≫ R.natTrans s' = R.natTrans s'' :=
  R.natTrans_ext fun X => by
    rw [← cancel_mono ((R.reading.iso e'').hom.app X), R.natTrans_app, NatTrans.comp_app,
      Category.assoc, R.natTrans_app, reassoc_of% (R.natTrans_app s), ← Functor.map_comp,
      ← c.cell_comp T]
    rfl

/-- The diagram in the rows of the bicategory of finitely cocomplete linear categories. -/
noncomputable def rowsDiagram : RowsDiagram Z (RexOp.{w} k) where
  toDiagram := R.diagram
  cell s := ⟨R.natTrans s, R.index_cell s⟩
  cell_id e := RexOp.hom₂_ext (R.natTrans_id e)
  cell_comp T := RexOp.hom₂_ext (R.natTrans_comp_natTrans T)
  comp_cell T := RexOp.hom₂_ext (NatTrans.ext (funext fun q => R.natTrans_comp T q))

end RexReading

end TensorCat
