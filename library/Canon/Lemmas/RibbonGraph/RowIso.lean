/-
Every object of the category of ribbon diagrams over the square is isomorphic to the row of a
sequence of coloured signs.
-/
import Canon.RibbonGraph.RibCat
import Canon.Lemmas.RibbonGraph.LineIso
import Canon.Lemmas.RibbonGraph.Eval.Centring

/-!
# Rows of sequences among the objects of the category of ribbon diagrams

* `RibbonGraphB.RibCat.rowPt_lt`: the points of a row stand in the order of the sequence.
* `RibbonGraphB.RibbonCat.nonempty_iso_row_of_strictMono`: an object whose points stand on the
  centre line, framed by the first coordinate direction, with the colours and directions of a
  sequence in its order, is isomorphic to the row of the sequence.
* `RibbonGraphB.RibbonCat.exists_iso_row`: every object is isomorphic to a row.
-/

open CategoryTheory MonoidalCategory Set

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u}

/-- Along the centre line, the point of an earlier entry of a sequence comes before the point of
a later entry. -/
theorem RibCat.rowPt_lt (η : List (C × Bool)) {i j : Fin η.length} (h : i < j) :
    (RibCat.rowPt η i).1.2 < (RibCat.rowPt η j).1.2 := by
  have hn : (0 : ℝ) < 2 * (η.length : ℝ) := by
    have : (0 : ℝ) < η.length := by exact_mod_cast (Nat.zero_le _).trans_lt i.2
    linarith
  have hij : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_lt.2 h
  show (2 * ((i : ℕ) : ℝ) + 1) / (2 * (η.length : ℝ)) <
    (2 * ((j : ℕ) : ℝ) + 1) / (2 * (η.length : ℝ))
  exact div_lt_div_of_pos_right (by linarith) hn

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (k : Type w) [CommRing k]

/-- **The places of the points of a row do not matter.** An object whose points stand on the
centre line of the square at increasing heights `y i`, framed by the first coordinate direction,
with the colours and the directions of the entries of a sequence, is isomorphic to the row of
the sequence in the category of ribbon diagrams over the square. -/
theorem RibbonCat.nonempty_iso_row_of_strictMono (η : List (C × Bool)) {y : Fin η.length → ℝ}
    (hy : StrictMono y) (h0 : ∀ i, y i ∈ Ioo (0 : ℝ) 1) (A : RibbonCat k C)
    (hA : Boundary.pts A =
      range fun i => (((1 : ℝ) / 2, y i), ((1 : ℝ), (0 : ℝ)), (η.get i).1, (η.get i).2)) :
    Nonempty (A ≅ RibCat.rowObj k η) :=
  RibbonCat.nonempty_iso_of_strictMono k hy (fun _ _ h => RibCat.rowPt_lt η h) h0
    (fun i => (RibCat.rowPt_mem_openSquare η i).2) (fun i => (η.get i).1) (fun i => (η.get i).2)
    A (RibCat.rowObj k η) hA rfl

/-- **Every object is isomorphic to a row.** Every object of the category of coloured ribbon
diagrams over the square is isomorphic to the row of a sequence of coloured signs. -/
theorem RibbonCat.exists_iso_row (A : RibbonCat k C) :
    ∃ η : List (C × Bool), Nonempty (A ≅ RibCat.rowObj k η) := by
  obtain ⟨c⟩ := RibbonCat.nonempty_centring k A
  obtain ⟨B, hc, e, -⟩ := c
  have hmem : ∀ i : Fin (Boundary.pointList B).length,
      (Boundary.pointList B).get i ∈ Boundary.pts B := fun i =>
    (Boundary.mem_pointList B).1 (List.get_mem _ i)
  have hpt : ∀ i : Fin (Boundary.pointList B).length,
      (((1 : ℝ) / 2, ((Boundary.pointList B).get i).1.2), ((1 : ℝ), (0 : ℝ)),
        ((Boundary.pointList B).get i).2.2.1, ((Boundary.pointList B).get i).2.2.2) =
        (Boundary.pointList B).get i := by
    intro i
    obtain ⟨h1, h2⟩ := hc _ (hmem i)
    refine Prod.ext (Prod.ext h1.symm rfl) (Prod.ext h2.symm rfl)
  have hy : StrictMono fun i : Fin (Boundary.pointList B).length =>
      ((Boundary.pointList B).get i).1.2 := by
    intro i j hij
    rcases (List.pairwise_iff_get.1 (Boundary.pairwise_pointList B)) i j hij with h | ⟨-, h⟩
    · exact h
    · rw [(hc _ (hmem i)).1, (hc _ (hmem j)).1] at h
      exact absurd h (lt_irrefl _)
  have key : ∀ m : List (C × Bool),
      m = (Boundary.pointList B).map (fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool => a.2.2) →
      ∃ η : List (C × Bool), Nonempty (A ≅ RibCat.rowObj k η) := by
    intro m hm
    have hlen : m.length = (Boundary.pointList B).length := by
      rw [hm, List.length_map]
    have hget : ∀ i : Fin m.length,
        m.get i = ((Boundary.pointList B).get (Fin.cast hlen i)).2.2 := by
      intro i
      subst hm
      simp
    have hB : Boundary.pts B = range fun i : Fin m.length =>
        (((1 : ℝ) / 2, ((Boundary.pointList B).get (Fin.cast hlen i)).1.2), ((1 : ℝ), (0 : ℝ)),
          (m.get i).1, (m.get i).2) := by
      ext a
      constructor
      · intro ha
        obtain ⟨i, rfl⟩ := List.get_of_mem ((Boundary.mem_pointList B).2 ha)
        have hi : Fin.cast hlen (Fin.cast hlen.symm i) = i := Fin.ext rfl
        refine ⟨Fin.cast hlen.symm i, ?_⟩
        beta_reduce
        rw [hget, hi]
        exact hpt i
      · rintro ⟨i, rfl⟩
        beta_reduce
        rw [hget, hpt (Fin.cast hlen i)]
        exact hmem (Fin.cast hlen i)
    obtain ⟨e'⟩ := RibbonCat.nonempty_iso_row_of_strictMono k m
      (fun i j hij => hy (by simpa using hij))
      (fun i => (Boundary.mem_openSquare B _ (hmem (Fin.cast hlen i))).2) B hB
    exact ⟨_, ⟨e ≪≫ e'⟩⟩
  exact key _ rfl

end RibbonGraphB

end
