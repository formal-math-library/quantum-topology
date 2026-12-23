/-
The constraints of a plane from classes of points.
-/
import Canon.Lemmas.PrTensor.Proofs.SegalPlanes.Interchange

/-!
# The constraints of a plane from classes of points
-/

noncomputable section

open CategoryTheory Canon

namespace BraidedDualizability.BrTensModel.SegalPlanePoints

open TensModel

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {B : PrePlane k P Q}
  (W : SegalPlanePoints B)

section Definitions

variable {i j l : P} (h : i ≤ j) (h' : j ≤ l) {p q r : Q} (g : p ≤ q) (g' : q ≤ r)

/-- The interchange of the two compositions. -/
def interchange (X : B.Cell i j h p q g) (Y : B.Cell i j h q r g') (X' : B.Cell j l h' p q g)
    (Y' : B.Cell j l h' q r g') :
    (B.row p r (g.trans g')).mul h h' (((B.vcomp g g' i j h).obj X).obj Y)
        (((B.vcomp g g' j l h').obj X').obj Y') ≅
      ((B.vcomp g g' i l (h.trans h')).obj ((B.row p q g).mul h h' X X')).obj
        ((B.row q r g').mul h h' Y Y') :=
  (W.exists_interchange (chain₂ h h') (chain₂ g g') X Y X' Y').choose

/-- The composites along `Q` of the units along `P`. -/
def unitProduct (i : P) : (B.row p r (g.trans g')).unit i ≅
    ((B.vcomp g g' i i le_rfl).obj ((B.row p q g).unit i)).obj ((B.row q r g').unit i) :=
  (W.exists_unitProduct (chain₀ i) (chain₂ g g')).choose

/-- The composites along `P` of the units along `Q`. -/
def vunitComposite (p : Q) : (B.row p p le_rfl).mul h h' (B.vunit p i j h) (B.vunit p j l h') ≅
    B.vunit p i l (h.trans h') :=
  (W.exists_vunitComposite (chain₂ h h') (chain₀ p)).choose

/-- The two kinds of units agree. -/
def unitComparison (i : P) (p : Q) : (B.row p p le_rfl).unit i ≅ B.vunit p i i le_rfl :=
  (W.exists_unitComparison (chain₀ i) (chain₀ p)).choose

end Definitions

variable {W} {m n : ℕ} {x : Fin (m + 1) →o P} {y : Fin (n + 1) →o Q} {w : PrePlanePoint B x y}
  (hw : W.mem w) {s s' s'' : Fin (m + 1)} {u v r : Fin (n + 1)}

include hw

/-- The interchange is compatible with composites of morphisms to the cells of a point. -/
theorem interchange_vstar (h : s ≤ s') (h' : s' ≤ s'') (g : u ≤ v) (g' : v ≤ r)
    {X : B.Cell (x s) (x s') (x.monotone h) (y u) (y v) (y.monotone g)}
    {Y : B.Cell (x s) (x s') (x.monotone h) (y v) (y r) (y.monotone g')}
    {X' : B.Cell (x s') (x s'') (x.monotone h') (y u) (y v) (y.monotone g)}
    {Y' : B.Cell (x s') (x s'') (x.monotone h') (y v) (y r) (y.monotone g')}
    (a : X ⟶ w.cell s s' h u v g) (b : Y ⟶ w.cell s s' h v r g') (a' : X' ⟶ w.cell s' s'' h' u v g)
    (b' : Y' ⟶ w.cell s' s'' h' v r g') :
    (W.interchange _ _ _ _ X Y X' Y').hom ≫
        w.vstar (h.trans h') g g' (w.star h h' g a a') (w.star h h' g' b b') =
      w.star h h' (g.trans g') (w.vstar h g g' a b) (w.vstar h' g g' a' b') := by
  have key (z : Fin 3 →o P) (z' : Fin 3 →o Q) :
      ∀ (X : B.Cell (z 0) (z 1) (z.monotone (by decide)) (z' 0) (z' 1) (z'.monotone (by decide)))
      (Y : B.Cell (z 0) (z 1) (z.monotone (by decide)) (z' 1) (z' 2) (z'.monotone (by decide)))
      (X' : B.Cell (z 1) (z 2) (z.monotone (by decide)) (z' 0) (z' 1) (z'.monotone (by decide)))
      (Y' : B.Cell (z 1) (z 2) (z.monotone (by decide)) (z' 1) (z' 2) (z'.monotone (by decide)))
      (w : PrePlanePoint B z z'), W.mem w → ∀ (a : X ⟶ w.cell 0 1 (by decide) 0 1 (by decide))
        (b : Y ⟶ w.cell 0 1 (by decide) 1 2 (by decide))
        (a' : X' ⟶ w.cell 1 2 (by decide) 0 1 (by decide))
        (b' : Y' ⟶ w.cell 1 2 (by decide) 1 2 (by decide)),
        (W.interchange _ _ _ _ X Y X' Y').hom ≫
            w.vstar _ _ _ (w.star _ _ _ a a') (w.star _ _ _ b b') =
          w.star _ _ _ (w.vstar _ _ _ a b) (w.vstar _ _ _ a' b') := by
    rw [← chain₂_eta z (z.monotone (by decide)) (z.monotone (by decide)),
      ← chain₂_eta z' (z'.monotone (by decide)) (z'.monotone (by decide))]
    exact fun X Y X' Y' => (W.exists_interchange (chain₂ _ _) (chain₂ _ _) X Y X' Y').choose_spec
  exact key (x.comp (chain₂ h h')) (y.comp (chain₂ g g')) X Y X' Y' _ (W.restrict hw _ _) a b a' b'

/-- The composites along `Q` of the units along `P` are compatible with the units of a point. -/
theorem unitProduct_vstar (s : Fin (m + 1)) (g : u ≤ v) (g' : v ≤ r) :
    (W.unitProduct (y.monotone g) (y.monotone g') (x s)).hom ≫
        w.vstar le_rfl g g' ((w.row u v g).unitIso s).hom ((w.row v r g').unitIso s).hom =
      ((w.row u r (g.trans g')).unitIso s).hom := by
  have key (z : Fin 1 →o P) (z' : Fin 3 →o Q) : ∀ w : PrePlanePoint B z z', W.mem w →
      (W.unitProduct (z'.monotone (by decide)) (z'.monotone (by decide)) (z 0)).hom ≫
          w.vstar le_rfl _ _ ((w.row 0 1 (by decide)).unitIso 0).hom
            ((w.row 1 2 (by decide)).unitIso 0).hom =
        ((w.row 0 2 (by decide)).unitIso 0).hom := by
    rw [← chain₀_eta z, ← chain₂_eta z' (z'.monotone (by decide)) (z'.monotone (by decide))]
    exact (W.exists_unitProduct (chain₀ _) (chain₂ _ _)).choose_spec
  exact key (x.comp (chain₀ s)) (y.comp (chain₂ g g')) _ (W.restrict hw _ _)

/-- The composites along `P` of the units along `Q` are compatible with the units of a point. -/
theorem vunitComposite_comp (h : s ≤ s') (h' : s' ≤ s'') (u : Fin (n + 1)) :
    (W.vunitComposite (x.monotone h) (x.monotone h') (y u)).hom ≫
        (w.vunitIso u s s'' (h.trans h')).hom =
      w.star h h' le_rfl (w.vunitIso u s s' h).hom (w.vunitIso u s' s'' h').hom := by
  have key (z : Fin 3 →o P) (z' : Fin 1 →o Q) : ∀ w : PrePlanePoint B z z', W.mem w →
      (W.vunitComposite (z.monotone (by decide)) (z.monotone (by decide)) (z' 0)).hom ≫
          (w.vunitIso 0 0 2 (by decide)).hom =
        w.star _ _ le_rfl (w.vunitIso 0 0 1 (by decide)).hom
          (w.vunitIso 0 1 2 (by decide)).hom := by
    rw [← chain₂_eta z (z.monotone (by decide)) (z.monotone (by decide)), ← chain₀_eta z']
    exact (W.exists_vunitComposite (chain₂ _ _) (chain₀ _)).choose_spec
  exact key (x.comp (chain₂ h h')) (y.comp (chain₀ u)) _ (W.restrict hw _ _)

/-- The comparison of the two kinds of units is compatible with the units of a point. -/
theorem unitComparison_comp (s : Fin (m + 1)) (u : Fin (n + 1)) :
    (W.unitComparison (x s) (y u)).hom ≫ (w.vunitIso u s s le_rfl).hom =
      ((w.row u u le_rfl).unitIso s).hom := by
  have key (z : Fin 1 →o P) (z' : Fin 1 →o Q) : ∀ w : PrePlanePoint B z z', W.mem w →
      (W.unitComparison (z 0) (z' 0)).hom ≫ (w.vunitIso 0 0 0 le_rfl).hom =
        ((w.row 0 0 le_rfl).unitIso 0).hom := by
    rw [← chain₀_eta z, ← chain₀_eta z']
    exact (W.exists_unitComparison (chain₀ _) (chain₀ _)).choose_spec
  exact key (x.comp (chain₀ s)) (y.comp (chain₀ u)) _ (W.restrict hw _ _)

section Collages

variable {s''' : Fin (m + 1)} {r' : Fin (n + 1)}

/-- The associator along `P` is compatible with composites of morphisms to the cells of a point. -/
theorem assoc_star (h : s ≤ s') (h' : s' ≤ s'') (h'' : s'' ≤ s''') (g : u ≤ v)
    {X : B.Cell (x s) (x s') (x.monotone h) (y u) (y v) (y.monotone g)}
    {Y : B.Cell (x s') (x s'') (x.monotone h') (y u) (y v) (y.monotone g)}
    {Z : B.Cell (x s'') (x s''') (x.monotone h'') (y u) (y v) (y.monotone g)}
    (a : X ⟶ w.cell s s' h u v g) (b : Y ⟶ w.cell s' s'' h' u v g)
    (c : Z ⟶ w.cell s'' s''' h'' u v g) :
    ((W.row _ _ _).assoc _ _ _ X Y Z).hom ≫
        w.star h (h'.trans h'') g a (w.star h' h'' g b c) =
      w.star (h.trans h') h'' g (w.star h h' g a b) c :=
  SegalPoints.assoc_star (row_mem hw g) h h' h'' a b c

/-- The left unitor along `P` is compatible with the units of a point. -/
theorem leftUnitor_comp (h : s ≤ s') (g : u ≤ v)
    {X : B.Cell (x s) (x s') (x.monotone h) (y u) (y v) (y.monotone g)}
    (a : X ⟶ w.cell s s' h u v g) : ((W.row _ _ _).leftUnitor _ X).hom ≫ a =
      w.star le_rfl h g ((w.row u v g).unitIso s).hom a :=
  SegalPoints.leftUnitor_comp (row_mem hw g) h a

/-- The right unitor along `P` is compatible with the units of a point. -/
theorem rightUnitor_comp (h : s ≤ s') (g : u ≤ v)
    {X : B.Cell (x s) (x s') (x.monotone h) (y u) (y v) (y.monotone g)}
    (a : X ⟶ w.cell s s' h u v g) : ((W.row _ _ _).rightUnitor _ X).hom ≫ a =
      w.star h le_rfl g a ((w.row u v g).unitIso s').hom :=
  SegalPoints.rightUnitor_comp (row_mem hw g) h a

/-- The associator along `Q` is compatible with composites of morphisms to the cells of a point. -/
theorem vassoc_vstar (h : s ≤ s') (g : u ≤ v) (g' : v ≤ r) (g'' : r ≤ r')
    {X : B.Cell (x s) (x s') (x.monotone h) (y u) (y v) (y.monotone g)}
    {Y : B.Cell (x s) (x s') (x.monotone h) (y v) (y r) (y.monotone g')}
    {Z : B.Cell (x s) (x s') (x.monotone h) (y r) (y r') (y.monotone g'')}
    (a : X ⟶ w.cell s s' h u v g) (b : Y ⟶ w.cell s s' h v r g')
    (c : Z ⟶ w.cell s s' h r r' g'') :
    ((W.col _ _ _).assoc _ _ _ X Y Z).hom ≫
        w.vstar h g (g'.trans g'') a (w.vstar h g' g'' b c) =
      w.vstar h (g.trans g') g'' (w.vstar h g g' a b) c :=
  SegalPoints.assoc_star (col_mem hw h) g g' g'' a b c

/-- The left unitor along `Q` is compatible with the units of a point. -/
theorem vleftUnitor_comp (h : s ≤ s') (g : u ≤ v)
    {X : B.Cell (x s) (x s') (x.monotone h) (y u) (y v) (y.monotone g)}
    (a : X ⟶ w.cell s s' h u v g) : ((W.col _ _ _).leftUnitor _ X).hom ≫ a =
      w.vstar h le_rfl g (w.vunitIso u s s' h).hom a :=
  SegalPoints.leftUnitor_comp (col_mem hw h) g a

/-- The right unitor along `Q` is compatible with the units of a point. -/
theorem vrightUnitor_comp (h : s ≤ s') (g : u ≤ v)
    {X : B.Cell (x s) (x s') (x.monotone h) (y u) (y v) (y.monotone g)}
    (a : X ⟶ w.cell s s' h u v g) : ((W.col _ _ _).rightUnitor _ X).hom ≫ a =
      w.vstar h g le_rfl a (w.vunitIso v s s' h).hom :=
  SegalPoints.rightUnitor_comp (col_mem hw h) g a

end Collages

end BraidedDualizability.BrTensModel.SegalPlanePoints
