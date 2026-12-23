/-
The interchange of the two compositions from classes of points.
-/
import Canon.Lemmas.PrTensor.Proofs.SegalPlanes.SegalPlane

/-!
# The interchange of the two compositions from classes of points
-/

noncomputable section

open CategoryTheory Canon

namespace BraidedDualizability.BrTensModel.SegalPlanePoints

open TensModel

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {B : PrePlane k P Q}
  (W : SegalPlanePoints B)

theorem exists_point_square (x : Fin 3 →o P) (y : Fin 3 →o Q)
    (X : B.Cell (x 0) (x 1) (x.monotone (by decide)) (y 0) (y 1) (y.monotone (by decide)))
    (Y : B.Cell (x 0) (x 1) (x.monotone (by decide)) (y 1) (y 2) (y.monotone (by decide)))
    (X' : B.Cell (x 1) (x 2) (x.monotone (by decide)) (y 0) (y 1) (y.monotone (by decide)))
    (Y' : B.Cell (x 1) (x 2) (x.monotone (by decide)) (y 1) (y 2) (y.monotone (by decide))) :
    ∃ w : PrePlanePoint B x y, W.mem w ∧
      Nonempty (X ≅ w.cell 0 1 (by decide) 0 1 (by decide)) ∧
      Nonempty (Y ≅ w.cell 0 1 (by decide) 1 2 (by decide)) ∧
      Nonempty (X' ≅ w.cell 1 2 (by decide) 0 1 (by decide)) ∧
      Nonempty (Y' ≅ w.cell 1 2 (by decide) 1 2 (by decide)) := by
  obtain ⟨w, hw, h⟩ := W.exists_point x y fun s u => match s, u with
    | 0, 0 => X
    | 0, 1 => Y
    | 1, 0 => X'
    | 1, 1 => Y'
  exact ⟨w, hw, h 0 0, h 0 1, h 1 0, h 1 1⟩

theorem exists_interchange (x : Fin 3 →o P) (y : Fin 3 →o Q)
    (X : B.Cell (x 0) (x 1) (x.monotone (by decide)) (y 0) (y 1) (y.monotone (by decide)))
    (Y : B.Cell (x 0) (x 1) (x.monotone (by decide)) (y 1) (y 2) (y.monotone (by decide)))
    (X' : B.Cell (x 1) (x 2) (x.monotone (by decide)) (y 0) (y 1) (y.monotone (by decide)))
    (Y' : B.Cell (x 1) (x 2) (x.monotone (by decide)) (y 1) (y 2) (y.monotone (by decide))) :
    ∃ σ : (B.row (y 0) (y 2) (y.monotone (by decide))).mul _ _
          (((B.vcomp _ _ _ _ _).obj X).obj Y) (((B.vcomp _ _ _ _ _).obj X').obj Y') ≅
        ((B.vcomp _ _ _ _ _).obj ((B.row _ _ _).mul _ _ X X')).obj ((B.row _ _ _).mul _ _ Y Y'),
      ∀ w : PrePlanePoint B x y, W.mem w → ∀ (a : X ⟶ w.cell 0 1 (by decide) 0 1 (by decide))
        (b : Y ⟶ w.cell 0 1 (by decide) 1 2 (by decide))
        (a' : X' ⟶ w.cell 1 2 (by decide) 0 1 (by decide))
        (b' : Y' ⟶ w.cell 1 2 (by decide) 1 2 (by decide)),
        σ.hom ≫ w.vstar _ _ _ (w.star _ _ _ a a') (w.star _ _ _ b b') =
          w.star _ _ _ (w.vstar _ _ _ a b) (w.vstar _ _ _ a' b') := by
  obtain ⟨v, hv, ⟨c⟩, ⟨d⟩, ⟨c'⟩, ⟨d'⟩⟩ := W.exists_point_square x y X Y X' Y'
  refine ⟨asIso (v.star _ _ _ (v.vstar _ _ _ c.hom d.hom) (v.vstar _ _ _ c'.hom d'.hom)) ≪≫
    (asIso (v.vstar _ _ _ (v.star _ _ _ c.hom c'.hom) (v.star _ _ _ d.hom d'.hom))).symm,
    fun w hw a b a' b' => ?_⟩
  obtain ⟨φ, hφ, h⟩ := W.exists_hom hv hw fun s u => match s, u with
    | 0, 0 => c.inv ≫ a
    | 0, 1 => d.inv ≫ b
    | 1, 0 => c'.inv ≫ a'
    | 1, 1 => d'.inv ≫ b'
  have ha : c.hom ≫ φ 0 1 (by decide) 0 1 (by decide) = a := by
    rw [← Iso.eq_inv_comp]; exact h 0 0
  have hb : d.hom ≫ φ 0 1 (by decide) 1 2 (by decide) = b := by
    rw [← Iso.eq_inv_comp]; exact h 0 1
  have ha' : c'.hom ≫ φ 1 2 (by decide) 0 1 (by decide) = a' := by
    rw [← Iso.eq_inv_comp]; exact h 1 0
  have hb' : d'.hom ≫ φ 1 2 (by decide) 1 2 (by decide) = b' := by
    rw [← Iso.eq_inv_comp]; exact h 1 1
  have h₁ := hφ.vstar_comp (v.star _ _ _ c.hom c'.hom) (v.star _ _ _ d.hom d'.hom)
  have h₂ := hφ.star_comp (v.vstar _ _ _ c.hom d.hom) (v.vstar _ _ _ c'.hom d'.hom)
  rw [hφ.star_comp c.hom c'.hom, hφ.star_comp d.hom d'.hom, ha, hb, ha', hb'] at h₁
  rw [hφ.vstar_comp c.hom d.hom, hφ.vstar_comp c'.hom d'.hom, ha, hb, ha', hb'] at h₂
  rw [← h₁, ← h₂]
  simp

theorem exists_unitProduct (x : Fin 1 →o P) (y : Fin 3 →o Q) :
    ∃ σ : (B.row (y 0) (y 2) (y.monotone (by decide))).unit (x 0) ≅
        ((B.vcomp (y.monotone (by decide)) (y.monotone (by decide)) _ _ (x.monotone le_rfl)).obj
          ((B.row (y 0) (y 1) (y.monotone (by decide))).unit (x 0))).obj
            ((B.row (y 1) (y 2) (y.monotone (by decide))).unit (x 0)),
      ∀ w : PrePlanePoint B x y, W.mem w →
        σ.hom ≫ w.vstar le_rfl _ _ ((w.row 0 1 (by decide)).unitIso 0).hom
            ((w.row 1 2 (by decide)).unitIso 0).hom = ((w.row 0 2 (by decide)).unitIso 0).hom := by
  obtain ⟨v, hv, -⟩ := W.exists_point x y fun s => s.elim0
  refine ⟨(v.row 0 2 (by decide)).unitIso 0 ≪≫
    (asIso (v.vstar le_rfl _ _ ((v.row 0 1 (by decide)).unitIso 0).hom
      ((v.row 1 2 (by decide)).unitIso 0).hom)).symm, fun w hw => ?_⟩
  obtain ⟨φ, hφ, -⟩ := W.exists_hom hv hw fun s => s.elim0
  have h := hφ.vstar_comp (h := le_rfl) ((v.row 0 1 (by decide)).unitIso 0).hom
    ((v.row 1 2 (by decide)).unitIso 0).hom
  rw [(hφ.row 0 1 (by decide)).unit, (hφ.row 1 2 (by decide)).unit] at h
  rw [← h, ← (hφ.row 0 2 (by decide)).unit]
  simp

theorem exists_vunitComposite (x : Fin 3 →o P) (y : Fin 1 →o Q) :
    ∃ σ : (B.row (y 0) (y 0) le_rfl).mul _ _
          (B.vunit (y 0) (x 0) (x 1) (x.monotone (by decide)))
            (B.vunit (y 0) (x 1) (x 2) (x.monotone (by decide))) ≅
        B.vunit (y 0) (x 0) (x 2) (x.monotone (by decide)),
      ∀ w : PrePlanePoint B x y, W.mem w →
        σ.hom ≫ (w.vunitIso 0 0 2 (by decide)).hom =
          w.star _ _ le_rfl (w.vunitIso 0 0 1 (by decide)).hom
            (w.vunitIso 0 1 2 (by decide)).hom := by
  obtain ⟨v, hv, -⟩ := W.exists_point x y fun _ u => u.elim0
  refine ⟨asIso (v.star _ _ le_rfl (v.vunitIso 0 0 1 (by decide)).hom
    (v.vunitIso 0 1 2 (by decide)).hom) ≪≫ (v.vunitIso 0 0 2 (by decide)).symm, fun w hw => ?_⟩
  obtain ⟨φ, hφ, -⟩ := W.exists_hom hv hw fun _ u => u.elim0
  have h := hφ.star_comp (g := le_rfl) (v.vunitIso 0 0 1 (by decide)).hom
    (v.vunitIso 0 1 2 (by decide)).hom
  have h₁ := (hφ.col 0 1 (by decide)).unit 0
  have h₂ := (hφ.col 1 2 (by decide)).unit 0
  have h₃ := (hφ.col 0 2 (by decide)).unit 0
  dsimp only at h₁ h₂ h₃
  rw [h₁, h₂] at h
  rw [← h, ← h₃]
  simp

theorem exists_unitComparison (x : Fin 1 →o P) (y : Fin 1 →o Q) :
    ∃ σ : (B.row (y 0) (y 0) le_rfl).unit (x 0) ≅ B.vunit (y 0) (x 0) (x 0) le_rfl,
      ∀ w : PrePlanePoint B x y, W.mem w →
        σ.hom ≫ (w.vunitIso 0 0 0 le_rfl).hom = ((w.row 0 0 le_rfl).unitIso 0).hom := by
  obtain ⟨v, hv, -⟩ := W.exists_point x y fun _ u => u.elim0
  refine ⟨(v.row 0 0 le_rfl).unitIso 0 ≪≫ (v.vunitIso 0 0 0 le_rfl).symm, fun w hw => ?_⟩
  obtain ⟨φ, hφ, -⟩ := W.exists_hom hv hw fun _ u => u.elim0
  have h₁ := (hφ.col 0 0 le_rfl).unit 0
  have h₂ := (hφ.row 0 0 le_rfl).unit 0
  dsimp only at h₁ h₂
  rw [← h₁, ← h₂]
  simp

end BraidedDualizability.BrTensModel.SegalPlanePoints
