/-
Associators and unitors from classes of points.
-/
import Canon.Lemmas.PrTensor.Proofs.SegalPlanes.PrePoint

/-!
# Collages from classes of points
-/

noncomputable section

open CategoryTheory Canon

namespace BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P]

/-- A class of points over chains that is closed under restriction such that points and their
morphisms are determined by their cells at the steps of the chain. -/
structure SegalPoints (B : PreCollage k P) where
  /-- The points of the class. -/
  mem : ∀ {r : ℕ} {x : Fin (r + 1) →o P}, PrePoint B x → Prop
  /-- The class is closed under restriction. -/
  restrict : ∀ {r q : ℕ} {x : Fin (r + 1) →o P} {w : PrePoint B x}, mem w →
    ∀ t : Fin (q + 1) →o Fin (r + 1), mem (w.restrict t)
  /-- Every family of cells is that of a point of the class. -/
  exists_point : ∀ {r : ℕ} (x : Fin (r + 1) →o P)
    (c : ∀ s : Fin r, B.Cell (x s.castSucc) (x s.succ) (x.monotone Fin.castSucc_lt_succ.le)),
    ∃ w : PrePoint B x, mem w ∧ ∀ s, Nonempty (c s ≅ w.cell _ _ Fin.castSucc_lt_succ.le)
  /-- Every family of morphisms of cells is that of a morphism of points. -/
  exists_hom : ∀ {r : ℕ} {x : Fin (r + 1) →o P} {w w' : PrePoint B x}, mem w → mem w' →
    ∀ f : ∀ s : Fin r, w.cell _ _ (Fin.castSucc_lt_succ (i := s)).le ⟶ w'.cell _ _ _,
      ∃ φ : ∀ s t h, w.cell s t h ⟶ w'.cell s t h, PrePoint.IsHom φ ∧ ∀ s, φ _ _ _ = f s

namespace SegalPoints

variable {B : PreCollage k P} (W : SegalPoints B)

theorem exists_point₁ (x : Fin 2 →o P) (X : B.Cell (x 0) (x 1) (x.monotone (by decide))) :
    ∃ w : PrePoint B x, W.mem w ∧ Nonempty (X ≅ w.cell 0 1 (by decide)) := by
  obtain ⟨w, hw, h⟩ := W.exists_point x fun s => match s with
    | 0 => X
  exact ⟨w, hw, h 0⟩

theorem exists_point₂ (x : Fin 3 →o P) (X : B.Cell (x 0) (x 1) (x.monotone (by decide)))
    (Y : B.Cell (x 1) (x 2) (x.monotone (by decide))) :
    ∃ w : PrePoint B x, W.mem w ∧ Nonempty (X ≅ w.cell 0 1 (by decide)) ∧
      Nonempty (Y ≅ w.cell 1 2 (by decide)) := by
  obtain ⟨w, hw, h⟩ := W.exists_point x fun s => match s with
    | 0 => X
    | 1 => Y
  exact ⟨w, hw, h 0, h 1⟩

theorem exists_point₃ (x : Fin 4 →o P) (X : B.Cell (x 0) (x 1) (x.monotone (by decide)))
    (Y : B.Cell (x 1) (x 2) (x.monotone (by decide)))
    (Z : B.Cell (x 2) (x 3) (x.monotone (by decide))) :
    ∃ w : PrePoint B x, W.mem w ∧ Nonempty (X ≅ w.cell 0 1 (by decide)) ∧
      Nonempty (Y ≅ w.cell 1 2 (by decide)) ∧ Nonempty (Z ≅ w.cell 2 3 (by decide)) := by
  obtain ⟨w, hw, h⟩ := W.exists_point x fun s => match s with
    | 0 => X
    | 1 => Y
    | 2 => Z
  exact ⟨w, hw, h 0, h 1, h 2⟩

theorem exists_point₄ (x : Fin 5 →o P) (X : B.Cell (x 0) (x 1) (x.monotone (by decide)))
    (Y : B.Cell (x 1) (x 2) (x.monotone (by decide)))
    (Z : B.Cell (x 2) (x 3) (x.monotone (by decide)))
    (V : B.Cell (x 3) (x 4) (x.monotone (by decide))) :
    ∃ w : PrePoint B x, W.mem w ∧ Nonempty (X ≅ w.cell 0 1 (by decide)) ∧
      Nonempty (Y ≅ w.cell 1 2 (by decide)) ∧ Nonempty (Z ≅ w.cell 2 3 (by decide)) ∧
        Nonempty (V ≅ w.cell 3 4 (by decide)) := by
  obtain ⟨w, hw, h⟩ := W.exists_point x fun s => match s with
    | 0 => X
    | 1 => Y
    | 2 => Z
    | 3 => V
  exact ⟨w, hw, h 0, h 1, h 2, h 3⟩

theorem exists_assoc (x : Fin 4 →o P) (X : B.Cell (x 0) (x 1) (x.monotone (by decide)))
    (Y : B.Cell (x 1) (x 2) (x.monotone (by decide)))
    (Z : B.Cell (x 2) (x 3) (x.monotone (by decide))) :
    ∃ σ : B.mul (x.monotone (by decide)) (x.monotone (by decide)) (B.mul _ _ X Y) Z ≅
        B.mul _ _ X (B.mul _ _ Y Z),
      ∀ (w : PrePoint B x), W.mem w → ∀ (a : X ⟶ w.cell 0 1 (by decide))
        (b : Y ⟶ w.cell 1 2 (by decide)) (c : Z ⟶ w.cell 2 3 (by decide)),
        σ.hom ≫ w.star _ _ a (w.star _ _ b c) = w.star _ _ (w.star _ _ a b) c := by
  obtain ⟨v, hv, ⟨a'⟩, ⟨b'⟩, ⟨c'⟩⟩ := W.exists_point₃ x X Y Z
  refine ⟨asIso (v.star _ _ (v.star _ _ a'.hom b'.hom) c'.hom) ≪≫
    (asIso (v.star _ _ a'.hom (v.star _ _ b'.hom c'.hom))).symm, fun w hw a b c => ?_⟩
  obtain ⟨φ, hφ, h⟩ := W.exists_hom hv hw fun s => match s with
    | 0 => a'.inv ≫ a
    | 1 => b'.inv ≫ b
    | 2 => c'.inv ≫ c
  have ha : a'.hom ≫ φ 0 1 (by decide) = a := by
    rw [← Iso.eq_inv_comp]; exact h 0
  have hb : b'.hom ≫ φ 1 2 (by decide) = b := by
    rw [← Iso.eq_inv_comp]; exact h 1
  have hc : c'.hom ≫ φ 2 3 (by decide) = c := by
    rw [← Iso.eq_inv_comp]; exact h 2
  have h₁ := hφ.star_comp a'.hom (v.star _ _ b'.hom c'.hom)
  have h₂ := hφ.star_comp (v.star _ _ a'.hom b'.hom) c'.hom
  rw [hφ.star_comp a'.hom b'.hom, ha, hb, hc] at h₂
  rw [hφ.star_comp b'.hom c'.hom, ha, hb, hc] at h₁
  rw [← h₁, ← h₂]
  simp

theorem exists_leftUnitor (x : Fin 2 →o P) (X : B.Cell (x 0) (x 1) (x.monotone (by decide))) :
    ∃ σ : B.mul (x.monotone le_rfl) _ (B.unit (x 0)) X ≅ X,
      ∀ (w : PrePoint B x), W.mem w → ∀ a : X ⟶ w.cell 0 1 (by decide),
        σ.hom ≫ a = w.star le_rfl _ (w.unitIso 0).hom a := by
  obtain ⟨v, hv, ⟨a'⟩⟩ := W.exists_point₁ x X
  refine ⟨asIso (v.star le_rfl _ (v.unitIso 0).hom a'.hom) ≪≫ a'.symm, fun w hw a => ?_⟩
  obtain ⟨φ, hφ, h⟩ := W.exists_hom hv hw fun s => match s with
    | 0 => a'.inv ≫ a
  have ha : φ 0 1 (by decide) = a'.inv ≫ a := h 0
  have h₁ := hφ.star_comp (h := le_rfl) (v.unitIso 0).hom a'.hom
  rw [hφ.unit, ha, Iso.hom_inv_id_assoc] at h₁
  rw [← h₁]
  simp

theorem exists_rightUnitor (x : Fin 2 →o P) (X : B.Cell (x 0) (x 1) (x.monotone (by decide))) :
    ∃ σ : B.mul _ (x.monotone le_rfl) X (B.unit (x 1)) ≅ X,
      ∀ (w : PrePoint B x), W.mem w → ∀ a : X ⟶ w.cell 0 1 (by decide),
        σ.hom ≫ a = w.star _ le_rfl a (w.unitIso 1).hom := by
  obtain ⟨v, hv, ⟨a'⟩⟩ := W.exists_point₁ x X
  refine ⟨asIso (v.star _ le_rfl a'.hom (v.unitIso 1).hom) ≪≫ a'.symm, fun w hw a => ?_⟩
  obtain ⟨φ, hφ, h⟩ := W.exists_hom hv hw fun s => match s with
    | 0 => a'.inv ≫ a
  have ha : φ 0 1 (by decide) = a'.inv ≫ a := h 0
  have h₁ := hφ.star_comp (h' := le_rfl) a'.hom (v.unitIso 1).hom
  rw [hφ.unit, ha, Iso.hom_inv_id_assoc] at h₁
  rw [← h₁]
  simp

/-- The left unitor. -/
def leftUnitor {i j : P} (h : i ≤ j) (X : B.Cell i j h) : B.mul le_rfl h (B.unit i) X ≅ X :=
  (W.exists_leftUnitor (chain₁ h) X).choose

/-- The right unitor. -/
def rightUnitor {i j : P} (h : i ≤ j) (X : B.Cell i j h) : B.mul h le_rfl X (B.unit j) ≅ X :=
  (W.exists_rightUnitor (chain₁ h) X).choose

/-- The associator. -/
def assoc {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (X : B.Cell i j h)
    (Y : B.Cell j l h') (Z : B.Cell l p h'') :
    B.mul (h.trans h') h'' (B.mul h h' X Y) Z ≅ B.mul h (h'.trans h'') X (B.mul h' h'' Y Z) :=
  (W.exists_assoc (chain₃ h h' h'') X Y Z).choose

variable {W} {r : ℕ} {x : Fin (r + 1) →o P} {w : PrePoint B x} (hw : W.mem w)

include hw in
/-- The associator is compatible with composites of morphisms to the cells of a point. -/
theorem assoc_star {s t u v : Fin (r + 1)} (h : s ≤ t) (h' : t ≤ u) (h'' : u ≤ v)
    {X : B.Cell (x s) (x t) (x.monotone h)} {Y : B.Cell (x t) (x u) (x.monotone h')}
    {Z : B.Cell (x u) (x v) (x.monotone h'')} (a : X ⟶ w.cell s t h) (b : Y ⟶ w.cell t u h')
    (c : Z ⟶ w.cell u v h'') :
    (W.assoc _ _ _ X Y Z).hom ≫ w.star h (h'.trans h'') a (w.star h' h'' b c) =
      w.star (h.trans h') h'' (w.star h h' a b) c := by
  have key (y : Fin 4 →o P) : ∀ (X : B.Cell (y 0) (y 1) (y.monotone (by decide)))
      (Y : B.Cell (y 1) (y 2) (y.monotone (by decide)))
      (Z : B.Cell (y 2) (y 3) (y.monotone (by decide))) (w : PrePoint B y), W.mem w →
      ∀ (a : X ⟶ w.cell 0 1 (by decide)) (b : Y ⟶ w.cell 1 2 (by decide))
        (c : Z ⟶ w.cell 2 3 (by decide)),
        (W.assoc _ _ _ X Y Z).hom ≫ w.star _ _ a (w.star _ _ b c) =
          w.star _ _ (w.star _ _ a b) c := by
    rw [← chain₃_eta y (y.monotone (by decide)) (y.monotone (by decide)) (y.monotone (by decide))]
    exact fun X Y Z => (W.exists_assoc (chain₃ _ _ _) X Y Z).choose_spec
  exact key (x.comp (chain₃ h h' h'')) X Y Z (w.restrict (chain₃ h h' h''))
    (W.restrict hw _) a b c

include hw in
/-- The left unitor is compatible with the units of a point. -/
theorem leftUnitor_comp {s t : Fin (r + 1)} (h : s ≤ t) {X : B.Cell (x s) (x t) (x.monotone h)}
    (a : X ⟶ w.cell s t h) :
    (W.leftUnitor _ X).hom ≫ a = w.star le_rfl h (w.unitIso s).hom a := by
  have key (y : Fin 2 →o P) : ∀ (X : B.Cell (y 0) (y 1) (y.monotone (by decide)))
      (w : PrePoint B y), W.mem w → ∀ a : X ⟶ w.cell 0 1 (by decide),
        (W.leftUnitor _ X).hom ≫ a = w.star le_rfl _ (w.unitIso 0).hom a := by
    rw [← chain₁_eta y (y.monotone (by decide))]
    exact fun X => (W.exists_leftUnitor (chain₁ _) X).choose_spec
  exact key (x.comp (chain₁ h)) X (w.restrict (chain₁ h)) (W.restrict hw _) a

include hw in
/-- The right unitor is compatible with the units of a point. -/
theorem rightUnitor_comp {s t : Fin (r + 1)} (h : s ≤ t) {X : B.Cell (x s) (x t) (x.monotone h)}
    (a : X ⟶ w.cell s t h) :
    (W.rightUnitor _ X).hom ≫ a = w.star h le_rfl a (w.unitIso t).hom := by
  have key (y : Fin 2 →o P) : ∀ (X : B.Cell (y 0) (y 1) (y.monotone (by decide)))
      (w : PrePoint B y), W.mem w → ∀ a : X ⟶ w.cell 0 1 (by decide),
        (W.rightUnitor _ X).hom ≫ a = w.star _ le_rfl a (w.unitIso 1).hom := by
    rw [← chain₁_eta y (y.monotone (by decide))]
    exact fun X => (W.exists_rightUnitor (chain₁ _) X).choose_spec
  exact key (x.comp (chain₁ h)) X (w.restrict (chain₁ h)) (W.restrict hw _) a

end SegalPoints

end BraidedDualizability.TensModel
