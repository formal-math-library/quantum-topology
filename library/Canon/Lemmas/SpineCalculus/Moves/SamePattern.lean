/-
Triangulations with the same pattern of gluing.
-/
import Canon.Lemmas.SpineCalculus.Moves.ConeRigidity
import Canon.Lemmas.ThreeDIndex.Gluing

/-!
# Triangulations with the same pattern of gluing

If a bijection of the tetrahedra of two quasi-regular triangulations, with renamings of their
vertices, carries glued sides to glued sides with the renamed gluing maps, then the tetrahedra are
identified in the same way in both.

## Main definitions

* `SpineCalculus.KeepsGluing`: glued sides go to glued sides at one side.

## Main results

* `SpineCalculus.tetMap_eq_iff_of_keepsGluing`: the same points are identified.
-/

open TuraevViro TuraevViro.GluedTetrahedra

noncomputable section

namespace SpineCalculus

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {T : GluedTetrahedra M}
  {U : GluedTetrahedra N}

/-- A map of tetrahedra with renamings of the vertices carries a side and the one glued to it to
glued sides, with the renamed gluing. -/
def KeepsGluing (e : T.Tet → U.Tet) (π : T.Tet → Equiv.Perm (Fin 4)) (s : T.Tet × Fin 4) : Prop :=
  U.neighbourSide (e s.1) (π s.1 s.2) =
      (e (T.neighbourSide s.1 s.2).1,
        π (T.neighbourSide s.1 s.2).1 (T.neighbourSide s.1 s.2).2) ∧
    U.gluingPerm (e s.1) (π s.1 s.2) =
      π (T.neighbourSide s.1 s.2).1 * T.gluingPerm s.1 s.2 * (π s.1)⁻¹

variable {e : T.Tet → U.Tet} {π : T.Tet → Equiv.Perm (Fin 4)}

/-- With a side the one glued to it keeps its gluing. -/
theorem KeepsGluing.neighbour {s : T.Tet × Fin 4} (h : KeepsGluing e π s) :
    KeepsGluing e π (T.neighbourSide s.1 s.2) := by
  obtain ⟨h1, h2⟩ := h
  have k1 := U.neighbourSide_neighbourSide (e s.1) (π s.1 s.2)
  have k2 := U.gluingPerm_neighbourSide (e s.1) (π s.1 s.2)
  rw [h1] at k1 k2
  rw [h2] at k2
  unfold KeepsGluing
  rw [neighbourSide_neighbourSide, gluingPerm_neighbourSide]
  refine ⟨k1, k2.trans ?_⟩
  rw [← Equiv.Perm.inv_def, ← Equiv.Perm.inv_def]
  group

/-- Identified points stay identified. -/
theorem tetMap_eq_of_keepsGluing (hT : T.IsQuasiRegular) (hU : U.IsQuasiRegular)
    (h : ∀ s, KeepsGluing e π s) {t u : T.Tet} {x y : stdSimplex ℝ (Fin 4)}
    (hxy : tetMap hT t x = tetMap hT u y) :
    tetMap hU (e t) (renamePoint (π t) x) = tetMap hU (e u) (renamePoint (π u) y) := by
  refine ((iff_of_tetMap_eq hT (S := fun w z =>
    tetMap hU (e t) (renamePoint (π t) x) = tetMap hU (e w) (renamePoint (π w) z))
      (fun f z hz => ?_) hxy).1 rfl)
  obtain ⟨h1, h2⟩ := h (T.side (f, false))
  rw [neighbourSide_side_false] at h1 h2
  rw [gluingPerm_side_false] at h2
  have hs : (renamePoint (π (T.side (f, false)).1) z : Fin 4 → ℝ)
      (π (T.side (f, false)).1 (T.side (f, false)).2) = 0 :=
    (congrArg (z : Fin 4 → ℝ) (Equiv.symm_apply_apply _ _)).trans hz
  have key : tetMap hU (e (T.side (f, true)).1)
        (renamePoint (π (T.side (f, true)).1) (renamePoint (T.perm f) z)) =
      tetMap hU (e (T.side (f, false)).1) (renamePoint (π (T.side (f, false)).1) z) := by
    obtain ⟨g, b, hg⟩ := U.exists_side_eq (e (T.side (f, false)).1,
      π (T.side (f, false)).1 (T.side (f, false)).2)
    obtain ⟨hg1, hg2⟩ := Prod.ext_iff.1 hg
    dsimp only at hg1 hg2
    rw [← hg1, ← hg2] at h1 h2
    rw [← hg2] at hs
    have hper : renamePoint (π (T.side (f, true)).1) (renamePoint (T.perm f) z) =
        renamePoint (U.gluingPerm (U.side (g, b)).1 (U.side (g, b)).2)
          (renamePoint (π (T.side (f, false)).1) z) := by
      rw [h2, renamePoint_renamePoint, renamePoint_renamePoint, inv_mul_cancel_right]
    rw [hper, ← hg1]
    cases b
    · rw [gluingPerm_side_false, show e (T.side (f, true)).1 = (U.side (g, true)).1 by
        rw [neighbourSide_side_false] at h1; exact (congrArg Prod.fst h1).symm]
      exact tetMap_perm hU g hs rfl
    · rw [gluingPerm_side_true, show e (T.side (f, true)).1 = (U.side (g, false)).1 by
        rw [neighbourSide_side_true] at h1; exact (congrArg Prod.fst h1).symm]
      refine (tetMap_perm hU g ?_ ?_).symm
      · show (renamePoint (U.perm g).symm _ : Fin 4 → ℝ) _ = 0
        show (renamePoint (π (T.side (f, false)).1) z : Fin 4 → ℝ)
          ((U.perm g).symm.symm (U.side (g, false)).2) = 0
        rw [Equiv.symm_symm, U.perm_apex]
        exact hs
      · funext c
        show _ = (renamePoint (π (T.side (f, false)).1) z : Fin 4 → ℝ)
          ((U.perm g).symm.symm ((U.perm g).symm c))
        simp
  exact ⟨fun hw => hw.trans key.symm, fun hw => hw.trans key⟩

/-- A bijection of the tetrahedra that keeps the gluing at every side gives the same
identifications. -/
theorem tetMap_eq_iff_of_keepsGluing (hT : T.IsQuasiRegular) (hU : U.IsQuasiRegular)
    {e : T.Tet ≃ U.Tet} (h : ∀ s, KeepsGluing e π s) (t u : T.Tet)
    (x y : stdSimplex ℝ (Fin 4)) :
    tetMap hT t x = tetMap hT u y ↔
      tetMap hU (e t) (renamePoint (π t) x) = tetMap hU (e u) (renamePoint (π u) y) := by
  refine ⟨tetMap_eq_of_keepsGluing hT hU h, fun hxy => ?_⟩
  let π' : U.Tet → Equiv.Perm (Fin 4) := fun w => (π (e.symm w))⁻¹
  have h' : ∀ s, KeepsGluing e.symm π' s := by
    rintro ⟨w, c⟩
    obtain ⟨v, rfl⟩ := e.surjective w
    obtain ⟨d, rfl⟩ := (π v).surjective c
    obtain ⟨h1, h2⟩ := h (v, d)
    unfold KeepsGluing
    dsimp only [π'] at h1 h2 ⊢
    rw [h1, h2]
    simp [mul_assoc]
  have := tetMap_eq_of_keepsGluing hU hT h' hxy
  simpa [π', renamePoint_renamePoint] using this

end SpineCalculus

end
