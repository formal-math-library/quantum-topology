/-
Carrying homeomorphisms carry the gluing.
-/
import Canon.Lemmas.SpineCalculus.Moves.LinkedIsotopy
import Canon.Lemmas.ThreeDIndex.Gluing

/-!
# Carrying homeomorphisms and gluings

A point inside a side, with three different coordinates, is glued to one other point only. So a
homeomorphism that carries one linked triangulation to another carries glued sides to glued sides
with the renamed gluing maps.

## Main results

* `SpineCalculus.LinkedTriangulation.Carrying.neighbourSide_eq`: glued sides go to glued sides.
* `SpineCalculus.LinkedTriangulation.Carrying.gluingPerm_eq`: with the renamed gluing maps.
-/

open TuraevViro TuraevViro.GluedTetrahedra

noncomputable section

namespace SpineCalculus

/-- A point inside the side opposite `a` with three different coordinates there. -/
def scalenePoint (a : Fin 4) : stdSimplex ℝ (Fin 4) :=
  ⟨fun b => if b = a then 0 else ((b : ℕ) + 1 : ℝ) / (9 - (a : ℕ)),
    fun b => by
      dsimp only
      split_ifs
      · exact le_rfl
      · have : ((a : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ a.2
        exact div_nonneg (by positivity) (by linarith),
    by fin_cases a <;> simp [Fin.sum_univ_four] <;> norm_num⟩

/-- The only zero coordinate of the point is the one at the opposite vertex. -/
theorem scalenePoint_eq_zero_iff (a b : Fin 4) : (scalenePoint a : Fin 4 → ℝ) b = 0 ↔ b = a := by
  show (if b = a then (0 : ℝ) else ((b : ℕ) + 1 : ℝ) / (9 - (a : ℕ))) = 0 ↔ b = a
  split_ifs with h
  · simp [h]
  · have : ((a : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ a.2
    simp only [h, iff_false]
    exact div_ne_zero (by positivity) (by linarith)

/-- The coordinates of the point are different at different vertices. -/
theorem scalenePoint_injective (a : Fin 4) : Function.Injective (scalenePoint a : Fin 4 → ℝ) := by
  intro b c h
  have ha : ((a : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ a.2
  by_cases hb : b = a
  · rw [hb] at h ⊢
    exact ((scalenePoint_eq_zero_iff a c).1 (h.symm.trans
      ((scalenePoint_eq_zero_iff a a).2 rfl))).symm
  · by_cases hc : c = a
    · exact absurd ((scalenePoint_eq_zero_iff a b).1
        (h.trans ((scalenePoint_eq_zero_iff a c).2 hc))) hb
    · change (if b = a then (0 : ℝ) else ((b : ℕ) + 1 : ℝ) / (9 - (a : ℕ))) =
        (if c = a then (0 : ℝ) else ((c : ℕ) + 1 : ℝ) / (9 - (a : ℕ))) at h
      rw [if_neg hb, if_neg hc, div_left_inj' (by linarith)] at h
      exact Fin.ext (by exact_mod_cast (add_right_cancel h : ((b : ℕ) : ℝ) = (c : ℕ)))

/-- The gluing at a side, given by the side or by its tetrahedron and apex. -/
theorem sideGluing_eq_gluingPerm {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)
    (t : T.Tet) (a : Fin 4) : sideGluing T (t, a) = T.gluingPerm t a := by
  obtain ⟨g, b, hg⟩ := T.exists_side_eq (t, a)
  obtain ⟨rfl, rfl⟩ : (T.side (g, b)).1 = t ∧ (T.side (g, b)).2 = a := by simp [hg]
  cases b
  · rw [gluingPerm_side_false]; exact sideGluing_first T g
  · rw [gluingPerm_side_true]; exact sideGluing_second T g

namespace LinkedTriangulation.Carrying

variable {M : Type*} [TopologicalSpace M] {f : M ≃ₜ M} {X Y : LinkedTriangulation M}

/-- The side glued to a carried side and the gluing there. -/
theorem gluing_eq (C : Carrying f X Y) (t : X.tri.Tet) (a : Fin 4) :
    Y.tri.neighbourSide (C.tet t) (C.vertex t a) =
        (C.tet (X.tri.neighbourSide t a).1,
          C.vertex (X.tri.neighbourSide t a).1 (X.tri.neighbourSide t a).2) ∧
      Y.tri.gluingPerm (C.tet t) (C.vertex t a) =
        C.vertex (X.tri.neighbourSide t a).1 * X.tri.gluingPerm t a * (C.vertex t)⁻¹ := by
  obtain ⟨u, hu⟩ : ∃ u, (X.tri.neighbourSide t a).1 = u := ⟨_, rfl⟩
  set z := renamePoint (X.tri.gluingPerm t a) (scalenePoint a) with hz
  have hX : X.tri.tetrahedronMap u (simplexPoint X.quasiRegular u z) =
      X.tri.tetrahedronMap t (simplexPoint X.quasiRegular t (scalenePoint a)) := by
    subst hu
    obtain ⟨g, b, hg⟩ := X.tri.exists_side_eq (t, a)
    obtain ⟨rfl, rfl⟩ : (X.tri.side (g, b)).1 = t ∧ (X.tri.side (g, b)).2 = a := by simp [hg]
    refine congrArg X.tri.homeo ?_
    have h0 := (scalenePoint_eq_zero_iff (X.tri.side (g, b)).2 _).2 rfl
    cases b
    · refine (Quot.sound ⟨g, rfl, h0, ?_, ?_⟩).symm
      · exact congrArg Prod.fst (X.tri.neighbourSide_side_false g)
      · show (z : Fin 4 → ℝ) = _
        rw [hz, gluingPerm_side_false]
        rfl
    · refine Quot.sound ⟨g, ?_, ?_, rfl, ?_⟩
      · exact congrArg Prod.fst (X.tri.neighbourSide_side_true g)
      · show (z : Fin 4 → ℝ) _ = 0
        rw [hz, gluingPerm_side_true]
        show (scalenePoint (X.tri.side (g, true)).2 : Fin 4 → ℝ) _ = 0
        rw [Equiv.symm_symm, X.tri.perm_apex]
        exact h0
      · show (scalenePoint (X.tri.side (g, true)).2 : Fin 4 → ℝ) = _
        funext c
        show _ = (z : Fin 4 → ℝ) ((X.tri.perm g).symm c)
        rw [hz, gluingPerm_side_true]
        show _ = (scalenePoint (X.tri.side (g, true)).2 : Fin 4 → ℝ)
          ((X.tri.perm g).symm.symm ((X.tri.perm g).symm c))
        simp
  have hne : C.tet u ≠ C.tet t := fun e => by
    have hside := otherSide_fst_ne X.quasiRegular (t, a)
    exact hside (hu.trans (C.tet.injective e))
  have hY : Y.tri.tetrahedronMap (C.tet t)
        (simplexPoint Y.quasiRegular (C.tet t) (renamePoint (C.vertex t) (scalenePoint a))) =
      Y.tri.tetrahedronMap (C.tet u)
        (simplexPoint Y.quasiRegular (C.tet u) (renamePoint (C.vertex u) z)) := by
    rw [← C.map_eq, ← C.map_eq, hX]
  have hzero : ∀ b, (renamePoint (C.vertex t) (scalenePoint a) : Fin 4 → ℝ) b = 0 ↔
      b = C.vertex t a := fun b => by
    show (scalenePoint a : Fin 4 → ℝ) ((C.vertex t).symm b) = 0 ↔ _
    rw [scalenePoint_eq_zero_iff, Equiv.symm_apply_eq]
  rcases eq_or_of_tetrahedronMap_eq_of_side Y.tri (C.tet t, C.vertex t a)
      (x := simplexPoint Y.quasiRegular (C.tet t) (renamePoint (C.vertex t) (scalenePoint a)))
      hzero hY with h | ⟨h1, h2⟩
  · exact absurd h.1 hne
  · have key : sideGluing Y.tri (C.tet t, C.vertex t a) =
        C.vertex u * X.tri.gluingPerm t a * (C.vertex t)⁻¹ := by
      refine Equiv.ext fun d => ?_
      obtain ⟨c, rfl⟩ := (C.vertex t).surjective d
      have h3 := congrFun h2 (C.vertex u (X.tri.gluingPerm t a c))
      change (scalenePoint a : Fin 4 → ℝ) ((X.tri.gluingPerm t a).symm
          ((C.vertex u).symm (C.vertex u (X.tri.gluingPerm t a c)))) =
        (scalenePoint a : Fin 4 → ℝ) ((C.vertex t).symm
          ((sideGluing Y.tri (C.tet t, C.vertex t a)).symm
            (C.vertex u (X.tri.gluingPerm t a c)))) at h3
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h3
      have h4 := congrArg (C.vertex t) (scalenePoint_injective a h3)
      rw [Equiv.apply_symm_apply, Equiv.eq_symm_apply] at h4
      simpa using h4
    refine ⟨Prod.ext ?_ ?_, ?_⟩
    · exact h1.symm.trans (congrArg C.tet hu.symm)
    · show _ = C.vertex (X.tri.neighbourSide t a).1 _
      rw [← gluingPerm_apply_self, hu, ← gluingPerm_apply_self]
      rw [← sideGluing_eq_gluingPerm, key]
      simp
    · rw [hu, ← sideGluing_eq_gluingPerm]
      exact key

/-- Glued sides go to glued sides. -/
theorem neighbourSide_eq (C : Carrying f X Y) (t : X.tri.Tet) (a : Fin 4) :
    Y.tri.neighbourSide (C.tet t) (C.vertex t a) =
      (C.tet (X.tri.neighbourSide t a).1,
        C.vertex (X.tri.neighbourSide t a).1 (X.tri.neighbourSide t a).2) :=
  (C.gluing_eq t a).1

/-- The gluing maps are renamed. -/
theorem gluingPerm_eq (C : Carrying f X Y) (t : X.tri.Tet) (a : Fin 4) :
    Y.tri.gluingPerm (C.tet t) (C.vertex t a) =
      C.vertex (X.tri.neighbourSide t a).1 * X.tri.gluingPerm t a * (C.vertex t)⁻¹ :=
  (C.gluing_eq t a).2

end LinkedTriangulation.Carrying

end SpineCalculus
