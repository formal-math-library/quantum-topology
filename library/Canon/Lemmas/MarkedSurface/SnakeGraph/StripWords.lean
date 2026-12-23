/-
Words of a strip of lifted triangles.
-/
import Canon.Lemmas.Cluster.Farey.CuspModel
import Canon.Lemmas.Cluster.SnakeGraph.StripVariable

/-!
# The words along a strip of lifted triangles

In a cusp model a word can lie at a pair of cusps: it carries the two ends of the starting dart to
their coordinates.  Passing to the glued side exchanges the two cusps, and the rotation moves on
in the corner.  So along a chain of lifted triangles, each left by one of the two sides after the
one it is entered by, the cusps opposite the first and the last crossed side are the ends of the
strip of those turns.

## Main results

* `Cluster.Farey.CuspModel.IsSideWord.glue`, `IsSideWord.corner`: the two steps.
* `Cluster.Farey.CuspModel.clusterVar_chain`: the variable of the ends of a chain.
-/

open FareySet FareySet.IdealTriangulation

namespace Cluster.Farey.CuspModel

variable {D L : Type*} [Field L] {H : Chart D L} {G C ι : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {label : Sym2 C → Option ι} {π : C × C × C → D} (M : CuspModel H G label π)

/-- The word carries the start and the end of the base dart to the cusps `a` and `b`. -/
def IsSideWord (W : List Move) (a b : C) : Prop :=
  det₂ (actInt W (1, 0)) (actInt (M.word a) (0, 1)) = 0 ∧
    det₂ (actInt W (0, 1)) (actInt (M.word b) (0, 1)) = 0

variable {M}

/-- Passing to the glued side exchanges the cusps. -/
theorem IsSideWord.glue {W : List Move} {a b : C} (h : M.IsSideWord W a b) :
    M.IsSideWord (W ++ [.glue]) b a := by
  refine ⟨?_, ?_⟩
  · rw [actInt_append]
    simpa [actInt] using h.2
  · have hl := actInt_linear W (-1) 0 (1, 0) (1, 0)
    simp only [actInt_append]
    simp [actInt] at hl ⊢
    rw [hl]
    have := h.1
    simp only [det₂] at this ⊢
    linear_combination -this

/-- A word at two cusps of a corner reaches the dart of the corner, and rotated it is at the next
two cusps. -/
theorem IsSideWord.corner {W : List Move} {a b y : C} (h : M.IsSideWord W a b)
    (hc : IsCorner label a b y) :
    H.dest M.base W = π (a, b, y) ∧ M.IsSideWord (W ++ [.rot]) b y := by
  obtain ⟨w, hw, h0, h1, h2⟩ := M.exists_corner_word a b y hc
  have g0 : det₂ (actInt W (1, 0)) (actInt w (1, 0)) = 0 :=
    det₂_eq_zero_trans (u := actInt (M.word a) (0, 1)) (by rw [det₂_swap, h.1, neg_zero])
      (by rw [det₂_swap, h0, neg_zero]) (actInt_ne_zero _ (by simp))
  have g1 : det₂ (actInt W (0, 1)) (actInt w (0, 1)) = 0 :=
    det₂_eq_zero_trans (u := actInt (M.word b) (0, 1)) (by rw [det₂_swap, h.2, neg_zero])
      (by rw [det₂_swap, h1, neg_zero]) (actInt_ne_zero _ (by simp))
  obtain ⟨hd, ε, hε, -, -, -, hi⟩ := H.sim_of_det₂ M.base g0 g1
  refine ⟨hd.symm.trans hw, ?_, ?_⟩
  · rw [actInt_append]
    simpa [actInt] using h.2
  · have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
    rw [hi] at h2
    simp only [actInt_append, actInt, det₂, zero_add] at h2 ⊢
    refine mul_left_cancel₀ hε0 ?_
    rw [mul_zero]
    linear_combination h2

/-- **The variable of the ends of a chain of corners.**  The corners `(u j, v j, w j)` have their
first two cusps on the entered side, the entered side of each being the one left in the triangle
before, given by the turns `l`. -/
theorem clusterVar_chain [Finite D] {P F : Type*} [ClusterAlgebra.CoefficientSemifield P] [Field F]
    (E : H.Evaluation P F) {a b y : C} (h₀ : IsCorner label a b y) (l : List Bool)
    {u v w : ℕ → C} (hstart : u 0 = b ∧ v 0 = a)
    (hcor : ∀ j ≤ l.length, IsCorner label (u j) (v j) (w j))
    (hnext : ∀ (j : ℕ) (hj : j < l.length), if l[j] = true then u (j + 1) = u j ∧ v (j + 1) = w j
      else u (j + 1) = w j ∧ v (j + 1) = v j)
    (hne : y ≠ w l.length) :
    M.clusterVar E (y, false) (w l.length, false) =
      E.clusterVar (π (a, b, y)) ⟨[.rot], false⟩ ⟨[.glue] ++ turns l ++ [.rot], false⟩ := by
  obtain ⟨γ, hγ, h0, h1, -⟩ := M.exists_corner_word a b y h₀
  have hγw : M.IsSideWord γ a b := ⟨h0, h1⟩
  have key : ∀ j ≤ l.length, M.IsSideWord (γ ++ ([.glue] ++ turns (l.take j))) (u j) (v j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [hstart.1, hstart.2, List.take_zero, turns, List.append_nil]
      exact hγw.glue
    | succ j ih =>
      intro hj
      have hW := ((ih (by omega)).corner (hcor j (by omega))).2
      have happ : ∀ l₁ b, turns (l₁ ++ [b]) = turns l₁ ++ turn b := fun l₁ b => by
        induction l₁ with
        | nil => simp [turns]
        | cons c l₁ ih => simp [turns, ih, List.append_assoc]
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, happ]
      have hn := hnext j (by omega)
      cases hb : l[j] with
      | false =>
        simp only [hb, Bool.false_eq_true, if_false] at hn
        rw [hn.1, hn.2]
        simpa [turn, List.append_assoc] using hW.glue
      | true =>
        simp only [hb, if_true] at hn
        rw [hn.1, hn.2]
        simpa [turn, List.append_assoc] using
          (hW.corner (IsCorner.rotate (hcor j (by omega)))).2.glue
  have hlast := ((key l.length le_rfl).corner (hcor l.length le_rfl)).2.2
  rw [List.take_length] at hlast
  have hp : Chart.SameTagged (M.tagged (y, false)) ⟨γ ++ [.rot], false⟩ :=
    Chart.SameTagged.symm ⟨((hγw.corner h₀).2).2, rfl⟩
  have hq : Chart.SameTagged (M.tagged (w l.length, false))
      ⟨γ ++ ([.glue] ++ turns l ++ [.rot]), false⟩ :=
    Chart.SameTagged.symm ⟨by simpa [tagged, List.append_assoc] using hlast, rfl⟩
  have hap : Chart.Apart (M.tagged (y, false)) (M.tagged (w l.length, false)) := M.apart hne
  rw [clusterVar, ← E.clusterVar_congr hp hap, E.clusterVar_comm,
    ← E.clusterVar_congr hq (hp.apart hap).symm, E.clusterVar_comm, E.clusterVar_strip_from, hγ]

end Cluster.Farey.CuspModel
