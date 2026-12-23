/-
Classes of points of planes without constraints.
-/
import Canon.Lemmas.PrTensor.Proofs.SegalPlanes.PrePlane

/-!
# Classes of points of planes without constraints
-/

noncomputable section

open CategoryTheory Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q]

/-- A class of points over pairs of chains that is closed under restriction such that points and
their morphisms are determined by their cells over the steps of both chains. -/
structure SegalPlanePoints (B : PrePlane k P Q) where
  /-- The points of the class. -/
  mem : ∀ {m n : ℕ} {x : Fin (m + 1) →o P} {y : Fin (n + 1) →o Q}, PrePlanePoint B x y → Prop
  /-- The class is closed under restriction. -/
  restrict : ∀ {m n m' n' : ℕ} {x : Fin (m + 1) →o P} {y : Fin (n + 1) →o Q}
    {w : PrePlanePoint B x y}, mem w → ∀ (f : Fin (m' + 1) →o Fin (m + 1))
      (e : Fin (n' + 1) →o Fin (n + 1)), mem (w.restrict f e)
  /-- Every family of cells is that of a point of the class. -/
  exists_point : ∀ {m n : ℕ} (x : Fin (m + 1) →o P) (y : Fin (n + 1) →o Q)
    (c : ∀ (s : Fin m) (u : Fin n), B.Cell (x s.castSucc) (x s.succ)
      (x.monotone Fin.castSucc_lt_succ.le) (y u.castSucc) (y u.succ)
      (y.monotone Fin.castSucc_lt_succ.le)),
    ∃ w : PrePlanePoint B x y, mem w ∧ ∀ s u,
      Nonempty (c s u ≅ w.cell _ _ Fin.castSucc_lt_succ.le _ _ Fin.castSucc_lt_succ.le)
  /-- Every family of morphisms of cells is that of a morphism of points. -/
  exists_hom : ∀ {m n : ℕ} {x : Fin (m + 1) →o P} {y : Fin (n + 1) →o Q}
    {w w' : PrePlanePoint B x y}, mem w → mem w' →
    ∀ f : ∀ (s : Fin m) (u : Fin n),
      w.cell _ _ (Fin.castSucc_lt_succ (i := s)).le _ _ (Fin.castSucc_lt_succ (i := u)).le ⟶
        w'.cell _ _ _ _ _ _,
      ∃ φ : ∀ s t h u v g, w.cell s t h u v g ⟶ w'.cell s t h u v g, PrePlanePoint.IsHom φ ∧
        ∀ s u, φ _ _ _ _ _ _ = f s u

namespace SegalPlanePoints

variable {B : PrePlane k P Q} (W : SegalPlanePoints B)

/-- The points of the rows of the points of a class. -/
def row (p q : Q) (g : p ≤ q) : SegalPoints (B.row p q g) where
  mem {_ x} v := ∃ w : PrePlanePoint B x (chain₁ g), W.mem w ∧ w.row 0 1 (by decide) = v
  restrict := by
    rintro _ _ _ _ ⟨w, hw, rfl⟩ t
    exact ⟨w.restrict t OrderHom.id, W.restrict hw _ _, rfl⟩
  exists_point x c := by
    obtain ⟨w, hw, h⟩ := W.exists_point x (chain₁ g) fun s u => match u with
      | 0 => c s
    exact ⟨w.row 0 1 (by decide), ⟨w, hw, rfl⟩, fun s => h s 0⟩
  exists_hom := by
    rintro _ _ _ _ ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩ f
    obtain ⟨φ, hφ, h⟩ := W.exists_hom hw hw' fun s u => match u with
      | 0 => f s
    exact ⟨fun s t h => φ s t h 0 1 (by decide), hφ.row _ _ _, fun s => h s 0⟩

/-- The points of the columns of the points of a class. -/
def col (i j : P) (h : i ≤ j) : SegalPoints (B.col i j h) where
  mem {_ y} v := ∃ w : PrePlanePoint B (chain₁ h) y, W.mem w ∧ w.col 0 1 (by decide) = v
  restrict := by
    rintro _ _ _ _ ⟨w, hw, rfl⟩ t
    exact ⟨w.restrict OrderHom.id t, W.restrict hw _ _, rfl⟩
  exists_point y c := by
    obtain ⟨w, hw, h⟩ := W.exists_point (chain₁ h) y fun s u => match s with
      | 0 => c u
    exact ⟨w.col 0 1 (by decide), ⟨w, hw, rfl⟩, fun u => h 0 u⟩
  exists_hom := by
    rintro _ _ _ _ ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩ f
    obtain ⟨φ, hφ, h⟩ := W.exists_hom hw hw' fun s u => match s with
      | 0 => f u
    exact ⟨fun u v g => φ 0 1 (by decide) u v g, hφ.col _ _ _, fun u => h 0 u⟩

variable {W} {m n : ℕ} {x : Fin (m + 1) →o P} {y : Fin (n + 1) →o Q} {w : PrePlanePoint B x y}

/-- The rows of a point of the class are points of the class of rows. -/
theorem row_mem (hw : W.mem w) {u v : Fin (n + 1)} (g : u ≤ v) :
    (W.row _ _ (y.monotone g)).mem (w.row u v g) := by
  have key (z : Fin 2 →o Q) : ∀ v : PrePlanePoint B x z, W.mem v →
      (W.row _ _ (z.monotone (by decide : (0 : Fin 2) ≤ 1))).mem (v.row 0 1 (by decide)) := by
    rw [← chain₁_eta z (z.monotone (by decide))]
    exact fun v hv => ⟨v, hv, rfl⟩
  exact key (y.comp (chain₁ g)) (w.restrict OrderHom.id (chain₁ g)) (W.restrict hw _ _)

/-- The columns of a point of the class are points of the class of columns. -/
theorem col_mem (hw : W.mem w) {s t : Fin (m + 1)} (h : s ≤ t) :
    (W.col _ _ (x.monotone h)).mem (w.col s t h) := by
  have key (z : Fin 2 →o P) : ∀ v : PrePlanePoint B z y, W.mem v →
      (W.col _ _ (z.monotone (by decide : (0 : Fin 2) ≤ 1))).mem (v.col 0 1 (by decide)) := by
    rw [← chain₁_eta z (z.monotone (by decide))]
    exact fun v hv => ⟨v, hv, rfl⟩
  exact key (x.comp (chain₁ h)) (w.restrict (chain₁ h) OrderHom.id) (W.restrict hw _ _)

end SegalPlanePoints

end BraidedDualizability.BrTensModel
