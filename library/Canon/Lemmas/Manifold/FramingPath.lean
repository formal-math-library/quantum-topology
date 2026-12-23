/-
Continuous paths of framings of an oriented manifold.
-/
import Canon.Manifold.Framing
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.ProjIcc

/-!
# Continuous paths of framings

A continuous path of framings of an oriented manifold is a family `G t` of framings, indexed by
the unit interval, such that `(t, p, v) ↦ (p, G t p v)` is continuous. The lemmas here say that
such paths can be constant, reversed and joined. They are stated for the families themselves,
so that they serve wherever the homotopy of framings is spelled out.
-/

open scoped Manifold

namespace Manifold

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M} {F F₀ F₁ F₂ : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p}

/-- The constant family at a framing is a continuous path of framings. -/
theorem exists_framingPath_refl (h : IsFraming o F) :
    ∃ G : unitInterval → (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p,
      (Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin n) =>
        (⟨q.1.2, G q.1.1 q.1.2 q.2⟩ : TangentBundle I M)) ∧
      (∀ t, IsFraming o (G t)) ∧ G 0 = F ∧ G 1 = F :=
  ⟨fun _ => F, h.1.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd),
    fun _ => h, rfl, rfl⟩

/-- A continuous path of framings, run backwards, is a continuous path of framings. -/
theorem exists_framingPath_symm
    (h : ∃ G : unitInterval → (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p,
      (Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin n) =>
        (⟨q.1.2, G q.1.1 q.1.2 q.2⟩ : TangentBundle I M)) ∧
      (∀ t, IsFraming o (G t)) ∧ G 0 = F₀ ∧ G 1 = F₁) :
    ∃ G : unitInterval → (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p,
      (Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin n) =>
        (⟨q.1.2, G q.1.1 q.1.2 q.2⟩ : TangentBundle I M)) ∧
      (∀ t, IsFraming o (G t)) ∧ G 0 = F₁ ∧ G 1 = F₀ := by
  obtain ⟨G, hc, hG, h0, h1⟩ := h
  refine ⟨fun t => G (unitInterval.symm t), ?_, fun t => hG _, ?_, ?_⟩
  · have hm : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin n) =>
        (((unitInterval.symm q.1.1, q.1.2), q.2) :
          (unitInterval × M) × EuclideanSpace ℝ (Fin n)) :=
      ((unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd
    exact hc.comp hm
  · simpa using h1
  · simpa using h0

/-- Two continuous paths of framings, the second starting where the first ends, can be joined:
each is run at double speed. -/
theorem exists_framingPath_trans
    (h : ∃ G : unitInterval → (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p,
      (Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin n) =>
        (⟨q.1.2, G q.1.1 q.1.2 q.2⟩ : TangentBundle I M)) ∧
      (∀ t, IsFraming o (G t)) ∧ G 0 = F₀ ∧ G 1 = F₁)
    (h' : ∃ G : unitInterval → (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p,
      (Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin n) =>
        (⟨q.1.2, G q.1.1 q.1.2 q.2⟩ : TangentBundle I M)) ∧
      (∀ t, IsFraming o (G t)) ∧ G 0 = F₁ ∧ G 1 = F₂) :
    ∃ G : unitInterval → (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p,
      (Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin n) =>
        (⟨q.1.2, G q.1.1 q.1.2 q.2⟩ : TangentBundle I M)) ∧
      (∀ t, IsFraming o (G t)) ∧ G 0 = F₀ ∧ G 1 = F₂ := by
  obtain ⟨G, hc, hG, h0, h1⟩ := h
  obtain ⟨G', hc', hG', h0', h1'⟩ := h'
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  refine ⟨fun t => if (t : ℝ) ≤ 1 / 2 then G (Set.projIcc 0 1 h01 (2 * t))
    else G' (Set.projIcc 0 1 h01 (2 * t - 1)), ?_, fun t => ?_, ?_, ?_⟩
  · have key : (fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin n) =>
        (⟨q.1.2, (if (q.1.1 : ℝ) ≤ 1 / 2 then G (Set.projIcc 0 1 h01 (2 * q.1.1))
          else G' (Set.projIcc 0 1 h01 (2 * q.1.1 - 1))) q.1.2 q.2⟩ : TangentBundle I M)) =
        fun q => if (q.1.1 : ℝ) ≤ 1 / 2 then
          (⟨q.1.2, G (Set.projIcc 0 1 h01 (2 * q.1.1)) q.1.2 q.2⟩ : TangentBundle I M)
          else ⟨q.1.2, G' (Set.projIcc 0 1 h01 (2 * q.1.1 - 1)) q.1.2 q.2⟩ := by
      funext q
      split_ifs <;> rfl
    rw [key]
    have hproj : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin n) =>
        (q.1.1 : ℝ) := continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    refine Continuous.if_le ?_ ?_ hproj continuous_const fun q hq => ?_
    · have hm : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin n) =>
          (((Set.projIcc (0 : ℝ) 1 h01 (2 * (q.1.1 : ℝ)), q.1.2), q.2) :
            (unitInterval × M) × EuclideanSpace ℝ (Fin n)) :=
        ((continuous_projIcc.comp (continuous_const.mul hproj)).prodMk
          (continuous_snd.comp continuous_fst)).prodMk continuous_snd
      exact hc.comp hm
    · have hm : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin n) =>
          (((Set.projIcc (0 : ℝ) 1 h01 (2 * (q.1.1 : ℝ) - 1), q.1.2), q.2) :
            (unitInterval × M) × EuclideanSpace ℝ (Fin n)) :=
        ((continuous_projIcc.comp ((continuous_const.mul hproj).sub continuous_const)).prodMk
          (continuous_snd.comp continuous_fst)).prodMk continuous_snd
      exact hc'.comp hm
    · have e1 : Set.projIcc (0 : ℝ) 1 h01 (2 * (q.1.1 : ℝ)) = 1 := by
        rw [hq]
        exact Set.projIcc_of_right_le h01 (by norm_num)
      have e2 : Set.projIcc (0 : ℝ) 1 h01 (2 * (q.1.1 : ℝ) - 1) = 0 := by
        rw [hq]
        exact Set.projIcc_of_le_left h01 (by norm_num)
      rw [e1, e2, h1, h0']
  · by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [if_pos ht]
      exact hG _
    · simp only [if_neg ht]
      exact hG' _
  · have h00 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by simp
    simp only [if_pos h00]
    have : Set.projIcc (0 : ℝ) 1 h01 (2 * ((0 : unitInterval) : ℝ)) = 0 :=
      Set.projIcc_of_le_left h01 (by simp)
    rw [this, h0]
  · have h11 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by
      simp only [Set.Icc.coe_one]
      norm_num
    simp only [if_neg h11]
    have : Set.projIcc (0 : ℝ) 1 h01 (2 * ((1 : unitInterval) : ℝ) - 1) = 1 :=
      Set.projIcc_of_right_le h01 (by simp only [Set.Icc.coe_one]; norm_num)
    rw [this, h1']

end Manifold
