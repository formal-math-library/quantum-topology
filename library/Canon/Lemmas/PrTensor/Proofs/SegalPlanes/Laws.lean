/-
The laws of the constraints of a plane from classes of points.
-/
import Canon.Lemmas.PrTensor.Proofs.SegalPlanes.Rules

/-!
# The laws of the constraints of a plane from classes of points
-/

noncomputable section

open CategoryTheory Canon

namespace BraidedDualizability.BrTensModel.SegalPlanePoints

open TensModel PrePlanePoint

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {B : PrePlane k P Q}
  (W : SegalPlanePoints B)

theorem interchange_naturality (x : Fin 3 →o P) (y : Fin 3 →o Q) {h : x 0 ≤ x 1} {h' : x 1 ≤ x 2}
    {g : y 0 ≤ y 1} {g' : y 1 ≤ y 2}
    {X₁ X₂ : B.Cell (x 0) (x 1) h (y 0) (y 1) g} (f : X₁ ⟶ X₂)
    {Y₁ Y₂ : B.Cell (x 0) (x 1) h (y 1) (y 2) g'} (e : Y₁ ⟶ Y₂)
    {X₁' X₂' : B.Cell (x 1) (x 2) h' (y 0) (y 1) g} (f' : X₁' ⟶ X₂')
    {Y₁' Y₂' : B.Cell (x 1) (x 2) h' (y 1) (y 2) g'} (e' : Y₁' ⟶ Y₂') :
    bimap ((B.row _ _ _).comp h h') (bimap (B.vcomp g g' _ _ h) f e)
          (bimap (B.vcomp g g' _ _ h') f' e') ≫ (W.interchange h h' g g' X₂ Y₂ X₂' Y₂').hom =
      (W.interchange h h' g g' X₁ Y₁ X₁' Y₁').hom ≫
        bimap (B.vcomp g g' _ _ (h.trans h')) (bimap ((B.row _ _ _).comp h h') f f')
          (bimap ((B.row _ _ _).comp h h') e e') := by
  obtain ⟨w, hw, ⟨a⟩, ⟨b⟩, ⟨a'⟩, ⟨b'⟩⟩ := W.exists_point_square x y X₂ Y₂ X₂' Y₂'
  rw [← cancel_mono (w.vstar _ _ _ (w.star _ _ _ a.hom a'.hom) (w.star _ _ _ b.hom b'.hom)),
    Category.assoc, Category.assoc, interchange_vstar hw, bimap_star, bimap_vstar, bimap_vstar,
    bimap_vstar, bimap_star, bimap_star, interchange_vstar hw]

theorem interchange_assoc (x : Fin 4 →o P) (y : Fin 3 →o Q) {h : x 0 ≤ x 1} {h' : x 1 ≤ x 2}
    {h'' : x 2 ≤ x 3} {g : y 0 ≤ y 1} {g' : y 1 ≤ y 2}
    (X : B.Cell (x 0) (x 1) h (y 0) (y 1) g) (Y : B.Cell (x 0) (x 1) h (y 1) (y 2) g')
    (X' : B.Cell (x 1) (x 2) h' (y 0) (y 1) g) (Y' : B.Cell (x 1) (x 2) h' (y 1) (y 2) g')
    (X'' : B.Cell (x 2) (x 3) h'' (y 0) (y 1) g) (Y'' : B.Cell (x 2) (x 3) h'' (y 1) (y 2) g') :
    (((B.row _ _ _).comp (h.trans h') h'').map (W.interchange h h' g g' X Y X' Y').hom).app
          (((B.vcomp g g' _ _ h'').obj X'').obj Y'') ≫
        (W.interchange (h.trans h') h'' g g' ((B.row _ _ _).mul h h' X X')
          ((B.row _ _ _).mul h h' Y Y') X'' Y'').hom ≫
          bimap (B.vcomp g g' _ _ ((h.trans h').trans h''))
            ((W.row _ _ _).assoc h h' h'' X X' X'').hom
            ((W.row _ _ _).assoc h h' h'' Y Y' Y'').hom =
      ((W.row _ _ (g.trans g')).assoc h h' h'' _ _ _).hom ≫
        (((B.row _ _ _).comp h (h'.trans h'')).obj (((B.vcomp g g' _ _ h).obj X).obj Y)).map
            (W.interchange h' h'' g g' X' Y' X'' Y'').hom ≫
          (W.interchange h (h'.trans h'') g g' X Y ((B.row _ _ _).mul h' h'' X' X'')
            ((B.row _ _ _).mul h' h'' Y' Y'')).hom := by
  obtain ⟨w, hw, e⟩ := W.exists_point x y fun s u => match s, u with
    | 0, 0 => X
    | 0, 1 => Y
    | 1, 0 => X'
    | 1, 1 => Y'
    | 2, 0 => X''
    | 2, 1 => Y''
  obtain ⟨a⟩ : Nonempty (X ≅ w.cell 0 1 (by decide) 0 1 (by decide)) := e 0 0
  obtain ⟨b⟩ : Nonempty (Y ≅ w.cell 0 1 (by decide) 1 2 (by decide)) := e 0 1
  obtain ⟨a'⟩ : Nonempty (X' ≅ w.cell 1 2 (by decide) 0 1 (by decide)) := e 1 0
  obtain ⟨b'⟩ : Nonempty (Y' ≅ w.cell 1 2 (by decide) 1 2 (by decide)) := e 1 1
  obtain ⟨a''⟩ : Nonempty (X'' ≅ w.cell 2 3 (by decide) 0 1 (by decide)) := e 2 0
  obtain ⟨b''⟩ : Nonempty (Y'' ≅ w.cell 2 3 (by decide) 1 2 (by decide)) := e 2 1
  rw [← cancel_mono (w.vstar _ _ _ (w.star _ _ _ a.hom (w.star _ _ _ a'.hom a''.hom))
    (w.star _ _ _ b.hom (w.star _ _ _ b'.hom b''.hom)))]
  simp only [Category.assoc]
  rw [bimap_vstar, assoc_star hw, assoc_star hw, interchange_vstar hw, interchange_vstar hw,
    map_app_star, map_star, interchange_vstar hw, interchange_vstar hw, assoc_star hw]

theorem interchange_leftUnitor (x : Fin 2 →o P) (y : Fin 3 →o Q) {h : x 0 ≤ x 1} {g : y 0 ≤ y 1}
    {g' : y 1 ≤ y 2} (X : B.Cell (x 0) (x 1) h (y 0) (y 1) g)
    (Y : B.Cell (x 0) (x 1) h (y 1) (y 2) g') :
    (((B.row _ _ _).comp le_rfl h).map (W.unitProduct g g' (x 0)).hom).app
          (((B.vcomp g g' _ _ h).obj X).obj Y) ≫
        (W.interchange le_rfl h g g' ((B.row _ _ _).unit (x 0)) ((B.row _ _ _).unit (x 0))
          X Y).hom ≫
          bimap (B.vcomp g g' _ _ h) ((W.row _ _ _).leftUnitor h X).hom
            ((W.row _ _ _).leftUnitor h Y).hom =
      ((W.row _ _ (g.trans g')).leftUnitor h (((B.vcomp g g' _ _ h).obj X).obj Y)).hom := by
  obtain ⟨w, hw, e⟩ := W.exists_point x y fun s u => match s, u with
    | 0, 0 => X
    | 0, 1 => Y
  obtain ⟨a⟩ : Nonempty (X ≅ w.cell 0 1 (by decide) 0 1 (by decide)) := e 0 0
  obtain ⟨b⟩ : Nonempty (Y ≅ w.cell 0 1 (by decide) 1 2 (by decide)) := e 0 1
  rw [← cancel_mono (w.vstar _ _ _ a.hom b.hom)]
  simp only [Category.assoc]
  rw [bimap_vstar, leftUnitor_comp hw, leftUnitor_comp hw, leftUnitor_comp hw,
    interchange_vstar hw, map_app_star, unitProduct_vstar hw]

theorem interchange_rightUnitor (x : Fin 2 →o P) (y : Fin 3 →o Q) {h : x 0 ≤ x 1} {g : y 0 ≤ y 1}
    {g' : y 1 ≤ y 2} (X : B.Cell (x 0) (x 1) h (y 0) (y 1) g)
    (Y : B.Cell (x 0) (x 1) h (y 1) (y 2) g') :
    (((B.row _ _ _).comp h le_rfl).obj (((B.vcomp g g' _ _ h).obj X).obj Y)).map
          (W.unitProduct g g' (x 1)).hom ≫
        (W.interchange h le_rfl g g' X Y ((B.row _ _ _).unit (x 1))
          ((B.row _ _ _).unit (x 1))).hom ≫
          bimap (B.vcomp g g' _ _ h) ((W.row _ _ _).rightUnitor h X).hom
            ((W.row _ _ _).rightUnitor h Y).hom =
      ((W.row _ _ (g.trans g')).rightUnitor h (((B.vcomp g g' _ _ h).obj X).obj Y)).hom := by
  obtain ⟨w, hw, e⟩ := W.exists_point x y fun s u => match s, u with
    | 0, 0 => X
    | 0, 1 => Y
  obtain ⟨a⟩ : Nonempty (X ≅ w.cell 0 1 (by decide) 0 1 (by decide)) := e 0 0
  obtain ⟨b⟩ : Nonempty (Y ≅ w.cell 0 1 (by decide) 1 2 (by decide)) := e 0 1
  rw [← cancel_mono (w.vstar _ _ _ a.hom b.hom)]
  simp only [Category.assoc]
  rw [bimap_vstar, rightUnitor_comp hw, rightUnitor_comp hw, rightUnitor_comp hw,
    interchange_vstar hw, map_star, unitProduct_vstar hw]

theorem vunitComposite_assoc (x : Fin 4 →o P) (y : Fin 1 →o Q) {h : x 0 ≤ x 1} {h' : x 1 ≤ x 2}
    {h'' : x 2 ≤ x 3} :
    (((B.row _ _ _).comp (h.trans h') h'').map (W.vunitComposite h h' (y 0)).hom).app
          (B.vunit (y 0) _ _ h'') ≫ (W.vunitComposite (h.trans h') h'' (y 0)).hom =
      ((W.row _ _ le_rfl).assoc h h' h'' _ _ _).hom ≫
        (((B.row _ _ _).comp h (h'.trans h'')).obj (B.vunit (y 0) _ _ h)).map
            (W.vunitComposite h' h'' (y 0)).hom ≫
          (W.vunitComposite h (h'.trans h'') (y 0)).hom := by
  obtain ⟨w, hw, -⟩ := W.exists_point x y fun _ u => u.elim0
  rw [← cancel_mono (w.vunitIso 0 0 3 (by decide)).hom]
  simp only [Category.assoc]
  rw [vunitComposite_comp hw (s := 0) (s' := 2) (s'' := 3), map_app_star, vunitComposite_comp hw,
    vunitComposite_comp hw (s := 0) (s' := 1) (s'' := 3), map_star, vunitComposite_comp hw,
    assoc_star hw]
  all_goals decide

theorem vunitComposite_leftUnitor (x : Fin 2 →o P) (y : Fin 1 →o Q) {h : x 0 ≤ x 1} :
    (((B.row _ _ _).comp le_rfl h).map (W.unitComparison (x 0) (y 0)).hom).app
          (B.vunit (y 0) _ _ h) ≫ (W.vunitComposite le_rfl h (y 0)).hom =
      ((W.row _ _ le_rfl).leftUnitor h (B.vunit (y 0) _ _ h)).hom := by
  obtain ⟨w, hw, -⟩ := W.exists_point x y fun _ u => u.elim0
  rw [← cancel_mono (w.vunitIso 0 0 1 (by decide)).hom]
  simp only [Category.assoc]
  rw [vunitComposite_comp hw (s := 0) (s' := 0) (s'' := 1), map_app_star, unitComparison_comp hw,
    leftUnitor_comp hw]

theorem vunitComposite_rightUnitor (x : Fin 2 →o P) (y : Fin 1 →o Q) {h : x 0 ≤ x 1} :
    (((B.row _ _ _).comp h le_rfl).obj (B.vunit (y 0) _ _ h)).map
          (W.unitComparison (x 1) (y 0)).hom ≫ (W.vunitComposite h le_rfl (y 0)).hom =
      ((W.row _ _ le_rfl).rightUnitor h (B.vunit (y 0) _ _ h)).hom := by
  obtain ⟨w, hw, -⟩ := W.exists_point x y fun _ u => u.elim0
  rw [← cancel_mono (w.vunitIso 0 0 1 (by decide)).hom]
  simp only [Category.assoc]
  rw [vunitComposite_comp hw (s := 0) (s' := 1) (s'' := 1), map_star, unitComparison_comp hw,
    rightUnitor_comp hw]

theorem vassoc_comp (x : Fin 3 →o P) (y : Fin 4 →o Q) {h : x 0 ≤ x 1} {h' : x 1 ≤ x 2}
    {g : y 0 ≤ y 1} {g' : y 1 ≤ y 2} {g'' : y 2 ≤ y 3} (X : B.Cell (x 0) (x 1) h (y 0) (y 1) g)
    (Y : B.Cell (x 0) (x 1) h (y 1) (y 2) g') (Z : B.Cell (x 0) (x 1) h (y 2) (y 3) g'')
    (X' : B.Cell (x 1) (x 2) h' (y 0) (y 1) g) (Y' : B.Cell (x 1) (x 2) h' (y 1) (y 2) g')
    (Z' : B.Cell (x 1) (x 2) h' (y 2) (y 3) g'') :
    (W.interchange h h' (g.trans g') g'' (((B.vcomp g g' _ _ h).obj X).obj Y) Z
          (((B.vcomp g g' _ _ h').obj X').obj Y') Z').hom ≫
        bimap (B.vcomp (g.trans g') g'' _ _ (h.trans h'))
            (W.interchange h h' g g' X Y X' Y').hom (𝟙 _) ≫
          ((W.col _ _ (h.trans h')).assoc g g' g'' ((B.row _ _ _).mul h h' X X')
            ((B.row _ _ _).mul h h' Y Y') ((B.row _ _ _).mul h h' Z Z')).hom =
      bimap ((B.row _ _ _).comp h h') ((W.col _ _ _).assoc g g' g'' X Y Z).hom
          ((W.col _ _ _).assoc g g' g'' X' Y' Z').hom ≫
        (W.interchange h h' g (g'.trans g'') X (((B.vcomp g' g'' _ _ h).obj Y).obj Z) X'
          (((B.vcomp g' g'' _ _ h').obj Y').obj Z')).hom ≫
          bimap (B.vcomp g (g'.trans g'') _ _ (h.trans h')) (𝟙 _)
            (W.interchange h h' g' g'' Y Z Y' Z').hom := by
  obtain ⟨w, hw, e⟩ := W.exists_point x y fun s u => match s, u with
    | 0, 0 => X
    | 0, 1 => Y
    | 0, 2 => Z
    | 1, 0 => X'
    | 1, 1 => Y'
    | 1, 2 => Z'
  obtain ⟨a⟩ : Nonempty (X ≅ w.cell 0 1 (by decide) 0 1 (by decide)) := e 0 0
  obtain ⟨b⟩ : Nonempty (Y ≅ w.cell 0 1 (by decide) 1 2 (by decide)) := e 0 1
  obtain ⟨c⟩ : Nonempty (Z ≅ w.cell 0 1 (by decide) 2 3 (by decide)) := e 0 2
  obtain ⟨a'⟩ : Nonempty (X' ≅ w.cell 1 2 (by decide) 0 1 (by decide)) := e 1 0
  obtain ⟨b'⟩ : Nonempty (Y' ≅ w.cell 1 2 (by decide) 1 2 (by decide)) := e 1 1
  obtain ⟨c'⟩ : Nonempty (Z' ≅ w.cell 1 2 (by decide) 2 3 (by decide)) := e 1 2
  rw [← cancel_mono (w.vstar _ _ _ (w.star _ _ _ a.hom a'.hom)
    (w.vstar _ _ _ (w.star _ _ _ b.hom b'.hom) (w.star _ _ _ c.hom c'.hom)))]
  simp only [Category.assoc]
  rw [vassoc_vstar hw, bimap_vstar, Category.id_comp, interchange_vstar hw, interchange_vstar hw,
    bimap_vstar, Category.id_comp, interchange_vstar hw, interchange_vstar hw, bimap_star,
    vassoc_vstar hw, vassoc_vstar hw]

theorem vassoc_unit (x : Fin 1 →o P) (y : Fin 4 →o Q) {g : y 0 ≤ y 1} {g' : y 1 ≤ y 2}
    {g'' : y 2 ≤ y 3} :
    (W.unitProduct (g.trans g') g'' (x 0)).hom ≫
        bimap (B.vcomp (g.trans g') g'' _ _ le_rfl) (W.unitProduct g g' (x 0)).hom (𝟙 _) ≫
          ((W.col (x 0) (x 0) le_rfl).assoc g g' g'' ((B.row _ _ _).unit (x 0))
            ((B.row _ _ _).unit (x 0)) ((B.row _ _ _).unit (x 0))).hom =
      (W.unitProduct g (g'.trans g'') (x 0)).hom ≫
        bimap (B.vcomp g (g'.trans g'') _ _ le_rfl) (𝟙 _) (W.unitProduct g' g'' (x 0)).hom := by
  obtain ⟨w, hw, -⟩ := W.exists_point x y fun s => s.elim0
  rw [← cancel_mono (w.vstar le_rfl _ _ ((w.row 0 1 (by decide)).unitIso 0).hom
    (w.vstar le_rfl _ _ ((w.row 1 2 (by decide)).unitIso 0).hom
      ((w.row 2 3 (by decide)).unitIso 0).hom))]
  simp only [Category.assoc]
  rw [vassoc_vstar hw, bimap_vstar, Category.id_comp, unitProduct_vstar hw, unitProduct_vstar hw,
    bimap_vstar, Category.id_comp, unitProduct_vstar hw, unitProduct_vstar hw]

theorem vleftUnitor_comp' (x : Fin 3 →o P) (y : Fin 2 →o Q) {h : x 0 ≤ x 1} {h' : x 1 ≤ x 2}
    {g : y 0 ≤ y 1} (X : B.Cell (x 0) (x 1) h (y 0) (y 1) g)
    (X' : B.Cell (x 1) (x 2) h' (y 0) (y 1) g) :
    (W.interchange h h' le_rfl g (B.vunit (y 0) _ _ h) X (B.vunit (y 0) _ _ h') X').hom ≫
        bimap (B.vcomp le_rfl g _ _ (h.trans h')) (W.vunitComposite h h' (y 0)).hom (𝟙 _) ≫
          ((W.col _ _ (h.trans h')).leftUnitor g ((B.row _ _ _).mul h h' X X')).hom =
      bimap ((B.row _ _ _).comp h h') ((W.col _ _ _).leftUnitor g X).hom
        ((W.col _ _ _).leftUnitor g X').hom := by
  obtain ⟨w, hw, e⟩ := W.exists_point x y fun s u => match s, u with
    | 0, 0 => X
    | 1, 0 => X'
  obtain ⟨a⟩ : Nonempty (X ≅ w.cell 0 1 (by decide) 0 1 (by decide)) := e 0 0
  obtain ⟨a'⟩ : Nonempty (X' ≅ w.cell 1 2 (by decide) 0 1 (by decide)) := e 1 0
  rw [← cancel_mono (w.star _ _ _ a.hom a'.hom)]
  simp only [Category.assoc]
  rw [vleftUnitor_comp hw, bimap_vstar, Category.id_comp, vunitComposite_comp hw,
    interchange_vstar hw, bimap_star, vleftUnitor_comp hw, vleftUnitor_comp hw]

theorem vrightUnitor_comp' (x : Fin 3 →o P) (y : Fin 2 →o Q) {h : x 0 ≤ x 1} {h' : x 1 ≤ x 2}
    {g : y 0 ≤ y 1} (X : B.Cell (x 0) (x 1) h (y 0) (y 1) g)
    (X' : B.Cell (x 1) (x 2) h' (y 0) (y 1) g) :
    (W.interchange h h' g le_rfl X (B.vunit (y 1) _ _ h) X' (B.vunit (y 1) _ _ h')).hom ≫
        bimap (B.vcomp g le_rfl _ _ (h.trans h')) (𝟙 _) (W.vunitComposite h h' (y 1)).hom ≫
          ((W.col _ _ (h.trans h')).rightUnitor g ((B.row _ _ _).mul h h' X X')).hom =
      bimap ((B.row _ _ _).comp h h') ((W.col _ _ _).rightUnitor g X).hom
        ((W.col _ _ _).rightUnitor g X').hom := by
  obtain ⟨w, hw, e⟩ := W.exists_point x y fun s u => match s, u with
    | 0, 0 => X
    | 1, 0 => X'
  obtain ⟨a⟩ : Nonempty (X ≅ w.cell 0 1 (by decide) 0 1 (by decide)) := e 0 0
  obtain ⟨a'⟩ : Nonempty (X' ≅ w.cell 1 2 (by decide) 0 1 (by decide)) := e 1 0
  rw [← cancel_mono (w.star _ _ _ a.hom a'.hom)]
  simp only [Category.assoc]
  rw [vrightUnitor_comp hw, bimap_vstar, Category.id_comp, vunitComposite_comp hw,
    interchange_vstar hw, bimap_star, vrightUnitor_comp hw, vrightUnitor_comp hw]

theorem vleftUnitor_unit (x : Fin 1 →o P) (y : Fin 2 →o Q) {g : y 0 ≤ y 1} :
    (W.unitProduct le_rfl g (x 0)).hom ≫
        bimap (B.vcomp le_rfl g _ _ le_rfl) (W.unitComparison (x 0) (y 0)).hom (𝟙 _) ≫
          ((W.col (x 0) (x 0) le_rfl).leftUnitor g ((B.row _ _ _).unit (x 0))).hom = 𝟙 _ := by
  obtain ⟨w, hw, -⟩ := W.exists_point x y fun s => s.elim0
  rw [← cancel_mono ((w.row 0 1 (by decide)).unitIso 0).hom]
  simp only [Category.assoc]
  rw [vleftUnitor_comp hw le_rfl, bimap_vstar, Category.id_comp, unitComparison_comp hw,
    unitProduct_vstar hw]

theorem vrightUnitor_unit (x : Fin 1 →o P) (y : Fin 2 →o Q) {g : y 0 ≤ y 1} :
    (W.unitProduct g le_rfl (x 0)).hom ≫
        bimap (B.vcomp g le_rfl _ _ le_rfl) (𝟙 _) (W.unitComparison (x 0) (y 1)).hom ≫
          ((W.col (x 0) (x 0) le_rfl).rightUnitor g ((B.row _ _ _).unit (x 0))).hom = 𝟙 _ := by
  obtain ⟨w, hw, -⟩ := W.exists_point x y fun s => s.elim0
  rw [← cancel_mono ((w.row 0 1 (by decide)).unitIso 0).hom]
  simp only [Category.assoc]
  rw [vrightUnitor_comp hw le_rfl, bimap_vstar, Category.id_comp, unitComparison_comp hw,
    unitProduct_vstar hw]

end BraidedDualizability.BrTensModel.SegalPlanePoints
