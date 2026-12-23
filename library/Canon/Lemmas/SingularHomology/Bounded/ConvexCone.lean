/-
Cones over singular simplices in convex sets.
-/
import Canon.Lemmas.SingularHomology.Subdivision
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Basic

/-!
# Cones over singular simplices in convex sets

The cone from a point `x` over a singular simplex of a normed space: its zeroth face is the
simplex, its other faces are the cones over the faces, and it stays in every convex set that
contains `x` and the simplex.

## Main definitions

* `SingularSubdivision.tailPoint`: the point of the opposite face under a point of the simplex.
* `SingularSubdivision.convexCone`: the cone.
-/

noncomputable section

open Set Topology Filter

namespace SingularSubdivision

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

theorem sum_succ_eq (t : Splx (n + 1)) : ∑ j : Fin (n + 1), t j.succ = 1 - t 0 := by
  rw [eq_sub_iff_add_eq', ← Fin.sum_univ_succ]
  exact t.2.2

/-- The point of the face opposite the vertex `0` under a point other than that vertex. -/
def tailPoint (t : Splx (n + 1)) : Splx n :=
  if h : t 0 < 1 then
    ⟨fun j => t j.succ / (1 - t 0), fun j => div_nonneg (t.2.1 _) (by linarith), by
      rw [← Finset.sum_div, sum_succ_eq, div_self (by linarith)]⟩
  else stdSimplex.vertex 0

theorem sub_mul_tailPoint (t : Splx (n + 1)) (j : Fin (n + 1)) :
    (1 - t 0) * tailPoint t j = t j.succ := by
  rw [tailPoint]
  split_ifs with h
  · exact mul_div_cancel₀ _ (by linarith)
  · have h1 : (1 : ℝ) - t 0 = 0 :=
      le_antisymm (by linarith [not_lt.1 h]) (by
        rw [← sum_succ_eq]; exact Finset.sum_nonneg fun i _ => t.2.1 _)
    have h2 := sum_succ_eq t
    rw [h1] at h2 ⊢
    rw [zero_mul]
    exact ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => t.2.1 _).1 h2 j (Finset.mem_univ _)).symm

theorem continuous_smul_comp_tailPoint (σ : C(Splx n, F)) :
    Continuous fun t : Splx (n + 1) => (1 - t 0) • σ (tailPoint t) := by
  have h0 : Continuous fun t : Splx (n + 1) => t 0 :=
    (continuous_apply (0 : Fin (n + 1 + 1))).comp continuous_subtype_val
  rw [continuous_iff_continuousAt]
  intro t
  rcases (stdSimplex.le_one t 0).lt_or_eq with ht | ht
  · have hopen : IsOpen {t : Splx (n + 1) | t 0 < 1} := isOpen_lt h0 continuous_const
    refine ContinuousAt.smul (continuousAt_const.sub h0.continuousAt) ?_
    refine σ.continuous.continuousAt.comp ?_
    refine (ContinuousOn.continuousAt ?_ (hopen.mem_nhds ht))
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine continuousOn_pi.2 fun j => ?_
    refine ContinuousOn.congr (f := fun u : Splx (n + 1) => u j.succ / (1 - u 0))
      (((continuous_apply j.succ).comp continuous_subtype_val).continuousOn.div
        (continuousOn_const.sub h0.continuousOn) fun u hu => by
          change u 0 < 1 at hu
          linarith) fun u hu => ?_
    simp only [Function.comp_apply, tailPoint, dif_pos (show u 0 < 1 from hu)]
  · obtain ⟨C, hC⟩ := isCompact_range σ.continuous |>.exists_bound_of_continuousOn continuousOn_id
    have hv : (1 - t 0) • σ (tailPoint t) = 0 := by rw [ht, sub_self, zero_smul]
    rw [ContinuousAt, hv]
    refine squeeze_zero_norm (a := fun u : Splx (n + 1) => (1 - u 0) * C) (fun u => ?_) ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [stdSimplex.le_one u 0])]
      exact mul_le_mul_of_nonneg_left (hC _ ⟨_, rfl⟩) (by linarith [stdSimplex.le_one u 0])
    · simpa [ht] using ((continuous_const.sub h0).mul continuous_const).tendsto t
        (f := fun u : Splx (n + 1) => (1 - u 0) * C)

/-- The cone from `x` over a singular simplex. -/
def convexCone (x : F) (σ : C(Splx n, F)) : C(Splx (n + 1), F) :=
  ⟨fun t => t 0 • x + (1 - t 0) • σ (tailPoint t),
    (((continuous_apply (0 : Fin (n + 1 + 1))).comp continuous_subtype_val).smul
      continuous_const).add (continuous_smul_comp_tailPoint σ)⟩

theorem convexCone_mem {S : Set F} (hS : Convex ℝ S) {x : F} (hx : x ∈ S) {σ : C(Splx n, F)}
    (hσ : range σ ⊆ S) : range (convexCone x σ) ⊆ S := by
  rintro _ ⟨t, rfl⟩
  exact hS hx (hσ ⟨_, rfl⟩) (t.2.1 _) (by linarith [stdSimplex.le_one t 0]) (by ring)

/-- The zeroth face of the cone is the simplex. -/
theorem convexCone_comp_face_zero (x : F) (σ : C(Splx n, F)) :
    (convexCone x σ).comp (face n 0) = σ := by
  ext t
  have h0 : face n 0 t 0 = 0 := by
    simp [face, FunOnFinite.linearMap_apply_apply]
  have ht : tailPoint (face n 0 t) = t := by
    ext j
    have h := sub_mul_tailPoint (face n 0 t) j
    rw [h0, sub_zero, one_mul] at h
    rw [h]
    simp [face, FunOnFinite.linearMap_apply_apply, Fin.succAbove_zero, Fin.succ_inj,
      Finset.filter_eq']
  change face n 0 t 0 • x + (1 - face n 0 t 0) • σ (tailPoint (face n 0 t)) = _
  rw [h0, ht, zero_smul, sub_zero, one_smul, zero_add]

/-- The other faces of the cone are the cones over the faces. -/
theorem convexCone_comp_face_succ (x : F) (σ : C(Splx (n + 1), F)) (i : Fin (n + 2)) :
    (convexCone x σ).comp (face (n + 1) i.succ) = convexCone x (σ.comp (face n i)) := by
  ext t
  set u := face (n + 1) i.succ t
  have hcoord : ∀ l : Fin (n + 2), u l.succ =
      ∑ j : Fin (n + 1), if i.succAbove j = l then t j.succ else 0 := by
    intro l
    simp only [u, face, ContinuousMap.coe_mk, stdSimplex.map_coe,
      FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
    rw [Fin.sum_univ_succ]
    simp [Fin.succ_succAbove_succ, (Fin.succ_ne_zero l).symm]
  have h0 : u 0 = t 0 := by
    simp only [u, face, ContinuousMap.coe_mk, stdSimplex.map_coe,
      FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
    rw [Fin.sum_univ_succ]
    simp [Fin.succ_succAbove_succ, Fin.succ_ne_zero]
  change u 0 • x + (1 - u 0) • σ (tailPoint u) = t 0 • x + (1 - t 0) • σ (face n i (tailPoint t))
  rw [h0]
  rcases (stdSimplex.le_one t 0).lt_or_eq with ht | ht
  · suffices h : tailPoint u = face n i (tailPoint t) by rw [h]
    ext l
    refine mul_left_cancel₀ (show (1 : ℝ) - t 0 ≠ 0 by linarith) ?_
    conv_lhs => rw [← h0]
    rw [sub_mul_tailPoint, hcoord]
    simp only [face, ContinuousMap.coe_mk, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero, sub_mul_tailPoint]
  · rw [ht, sub_self, zero_smul, zero_smul]

/-- A translate of a simplex. -/
def translate (v : F) (σ : C(Splx n, F)) : C(Splx n, F) :=
  ⟨fun t => σ t + v, σ.continuous.add continuous_const⟩

end SingularSubdivision
