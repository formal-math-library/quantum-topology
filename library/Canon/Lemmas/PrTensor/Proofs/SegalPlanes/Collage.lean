/-
The collage of a class of points.
-/
import Canon.Lemmas.PrTensor.Proofs.SegalPlanes.Segal

/-!
# The collage of a class of points
-/

noncomputable section

open CategoryTheory Canon

namespace BraidedDualizability.TensModel.SegalPoints

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {B : PreCollage k P} (W : SegalPoints B)

theorem assoc_naturality (x : Fin 4 →o P) {h : x 0 ≤ x 1} {h' : x 1 ≤ x 2} {h'' : x 2 ≤ x 3}
    {X X' : B.Cell (x 0) (x 1) h} {Y Y' : B.Cell (x 1) (x 2) h'} {Z Z' : B.Cell (x 2) (x 3) h''}
    (f : X ⟶ X') (g : Y ⟶ Y') (e : Z ⟶ Z') :
    bimap (B.comp _ _) (bimap (B.comp _ _) f g) e ≫ (W.assoc h h' h'' X' Y' Z').hom =
      (W.assoc h h' h'' X Y Z).hom ≫ bimap (B.comp _ _) f (bimap (B.comp _ _) g e) := by
  obtain ⟨w, hw, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := W.exists_point₃ x X' Y' Z'
  rw [← cancel_mono (w.star _ _ a.hom (w.star _ _ b.hom c.hom)), Category.assoc, Category.assoc,
    assoc_star hw, PrePoint.bimap_star, PrePoint.bimap_star, PrePoint.bimap_star,
    PrePoint.bimap_star, assoc_star hw]

theorem pentagon (x : Fin 5 →o P) {h : x 0 ≤ x 1} {h' : x 1 ≤ x 2} {h'' : x 2 ≤ x 3}
    {e : x 3 ≤ x 4} (X : B.Cell (x 0) (x 1) h) (Y : B.Cell (x 1) (x 2) h')
    (Z : B.Cell (x 2) (x 3) h'') (V : B.Cell (x 3) (x 4) e) :
    ((B.comp ((h.trans h').trans h'') e).map (W.assoc h h' h'' X Y Z).hom).app V ≫
        (W.assoc h (h'.trans h'') e X (((B.comp h' h'').obj Y).obj Z) V).hom ≫
          ((B.comp h ((h'.trans h'').trans e)).obj X).map (W.assoc h' h'' e Y Z V).hom =
      (W.assoc (h.trans h') h'' e (((B.comp h h').obj X).obj Y) Z V).hom ≫
        (W.assoc h h' (h''.trans e) X Y (((B.comp h'' e).obj Z).obj V)).hom := by
  obtain ⟨w, hw, ⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩⟩ := W.exists_point₄ x X Y Z V
  rw [← cancel_mono (w.star _ _ a.hom (w.star _ _ b.hom (w.star _ _ c.hom d.hom)))]
  simp only [Category.assoc]
  rw [PrePoint.map_star, assoc_star hw, assoc_star hw, PrePoint.map_app_star, assoc_star hw,
    assoc_star hw, assoc_star hw]

theorem triangle (x : Fin 3 →o P) {h : x 0 ≤ x 1} {h' : x 1 ≤ x 2}
    (X : B.Cell (x 0) (x 1) h) (Y : B.Cell (x 1) (x 2) h') :
    (W.assoc h le_rfl h' X (B.unit (x 1)) Y).hom ≫
        ((B.comp h h').obj X).map (W.leftUnitor h' Y).hom =
      ((B.comp h h').map (W.rightUnitor h X).hom).app Y := by
  obtain ⟨w, hw, ⟨a⟩, ⟨b⟩⟩ := W.exists_point₂ x X Y
  rw [← cancel_mono (w.star _ _ a.hom b.hom)]
  simp only [Category.assoc]
  rw [PrePoint.map_star, leftUnitor_comp hw, assoc_star hw, PrePoint.map_app_star,
    rightUnitor_comp hw]

theorem leftUnitor_naturality (x : Fin 2 →o P) {h : x 0 ≤ x 1} {X X' : B.Cell (x 0) (x 1) h}
    (f : X ⟶ X') : ((B.comp le_rfl h).obj (B.unit (x 0))).map f ≫ (W.leftUnitor h X').hom =
      (W.leftUnitor h X).hom ≫ f := by
  obtain ⟨w, hw, ⟨a⟩⟩ := W.exists_point₁ x X'
  rw [← cancel_mono a.hom, Category.assoc, Category.assoc, leftUnitor_comp hw,
    leftUnitor_comp hw, PrePoint.map_star]

theorem rightUnitor_naturality (x : Fin 2 →o P) {h : x 0 ≤ x 1} {X X' : B.Cell (x 0) (x 1) h}
    (f : X ⟶ X') : ((B.comp h le_rfl).map f).app (B.unit (x 1)) ≫ (W.rightUnitor h X').hom =
      (W.rightUnitor h X).hom ≫ f := by
  obtain ⟨w, hw, ⟨a⟩⟩ := W.exists_point₁ x X'
  rw [← cancel_mono a.hom, Category.assoc, Category.assoc, rightUnitor_comp hw,
    rightUnitor_comp hw, PrePoint.map_app_star]

/-- The collage of a class of points. -/
def collage : Collage k P where
  hom := B.hom
  comp := B.comp
  cocontinuous_left := B.cocontinuous_left
  cocontinuous_right := B.cocontinuous_right
  unit := B.unit
  assoc := W.assoc
  assoc_naturality_left h h' h'' X X' f Y Z := by
    have e : bimap (B.comp _ _) (bimap (B.comp _ _) f (𝟙 Y)) (𝟙 Z) ≫
          (W.assoc h h' h'' X' Y Z).hom =
        (W.assoc h h' h'' X Y Z).hom ≫ bimap (B.comp _ _) f (bimap (B.comp _ _) (𝟙 Y) (𝟙 Z)) :=
      W.assoc_naturality (chain₃ h h' h'') f (𝟙 Y) (𝟙 Z)
    simpa [bimap] using e
  assoc_naturality_middle h h' h'' X Y Y' g Z := by
    have e : bimap (B.comp _ _) (bimap (B.comp _ _) (𝟙 X) g) (𝟙 Z) ≫
          (W.assoc h h' h'' X Y' Z).hom =
        (W.assoc h h' h'' X Y Z).hom ≫ bimap (B.comp _ _) (𝟙 X) (bimap (B.comp _ _) g (𝟙 Z)) :=
      W.assoc_naturality (chain₃ h h' h'') (𝟙 X) g (𝟙 Z)
    simpa [bimap] using e
  assoc_naturality_right h h' h'' X Y Z Z' f := by
    have e : bimap (B.comp _ _) (bimap (B.comp _ _) (𝟙 X) (𝟙 Y)) f ≫
          (W.assoc h h' h'' X Y Z').hom =
        (W.assoc h h' h'' X Y Z).hom ≫ bimap (B.comp _ _) (𝟙 X) (bimap (B.comp _ _) (𝟙 Y) f) :=
      W.assoc_naturality (chain₃ h h' h'') (𝟙 X) (𝟙 Y) f
    simpa [bimap] using e
  leftUnitor h := NatIso.ofComponents (fun X => W.leftUnitor h X)
    fun f => W.leftUnitor_naturality (chain₁ h) f
  rightUnitor h := NatIso.ofComponents (fun X => W.rightUnitor h X)
    fun f => W.rightUnitor_naturality (chain₁ h) f
  pentagon h h' h'' e X Y Z V := W.pentagon (chain₄ h h' h'' e) X Y Z V
  triangle h h' X Y := W.triangle (chain₂ h h') X Y

variable {W} {r : ℕ} {x : Fin (r + 1) →o P} {w : PrePoint B x}

/-- The points of the class are points of the collage. -/
def point (hw : W.mem w) : CollagePoint (W.collage.restrict x) where
  cell := w.cell
  compIso := w.compIso
  unitIso := w.unitIso
  compIso_assoc h h' h'' := by
    have e := assoc_star hw h h' h'' (𝟙 _) (𝟙 _) (𝟙 _)
    rw [PrePoint.star_id, PrePoint.star_id, PrePoint.star_id_left, PrePoint.star_id_right] at e
    exact e.symm
  compIso_lu h := by
    have e := leftUnitor_comp hw h (𝟙 _)
    rw [PrePoint.star_id_right, Category.comp_id] at e
    exact e.symm
  compIso_ru h := by
    have e := rightUnitor_comp hw h (𝟙 _)
    rw [PrePoint.star_id_left, Category.comp_id] at e
    exact e.symm

end BraidedDualizability.TensModel.SegalPoints
