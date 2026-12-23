import Canon.Topology.Knot.LinkingNumber
import Canon.Models.LinkingNumber.Comm
import Canon.Models.LinkingNumber.Knots

/-!
# The levels of a knotted band

All levels of a band are isotopic knots, and the middle level has the same linking number with
either edge.
-/

noncomputable section

open Set Function Real
open scoped unitInterval ContDiff

namespace KnottedBand

variable (b : KnottedBand)

open scoped Classical in
/-- The core of a band is isotopic, through the levels, to each of them. -/
theorem isotopic_core_level (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    b.core.Isotopic (b.level u hu) := by
  let K : ℝ → ParametrizedKnot := fun s => if h : s ∈ Icc (0 : ℝ) 1 then b.level s h else b.core
  have hK : ∀ s (h : s ∈ Icc (0 : ℝ) 1), K s = b.level s h := fun s h => dif_pos h
  refine ⟨{ interval := Icc 0 1, knot := K, isSmoothFamily := ⟨ordConnected_Icc, ?_⟩,
            base := 1 / 2, base_mem := ⟨by norm_num, by norm_num⟩,
            knot_base := hK _ ⟨by norm_num, by norm_num⟩ }, u, hu, hK u hu⟩
  refine (b.contDiff'.comp (contDiff_snd.prodMk contDiff_fst)).contDiffOn.congr ?_
  rintro ⟨s, t⟩ ⟨hs, -⟩
  simp only [hK s hs, comp_apply]
  rfl

/-- The closed curve traced by the level which moves with the parameter, in the coordinates used
for counting. -/
def movingLevel (c : I → ℝ) (hc : Continuous c) : C(I × I, Linking.E) :=
  Linking.coords.comp ⟨fun p => b.toFun (Circle.exp (2 * π * p.2), c p.1),
    b.contDiff'.continuous.comp
      (f := fun p : I × I => (2 * π * (p.2 : ℝ), c p.1)) (by fun_prop)⟩

/-- The middle level has the same linking count with both edges. -/
theorem lkCount_core_level_zero :
    b.core.lkCount (b.level 0 ⟨le_rfl, zero_le_one⟩) = b.core.lkCount b.pushoff := by
  let A := b.movingLevel (fun t => (1 - t) / 2) (by fun_prop)
  let B := b.movingLevel (fun t => 1 - t / 2) (by fun_prop)
  have hne : ∀ t u v, A (t, u) ≠ B (t, v) := by
    intro t u v h
    have h' := congrArg Prod.snd (b.injOn'
      (x₁ := (Circle.exp (2 * π * u), (1 - (t : ℝ)) / 2))
      (x₂ := (Circle.exp (2 * π * v), 1 - (t : ℝ) / 2))
      ⟨mem_univ _, by constructor <;> linarith [t.2.1, t.2.2]⟩
      ⟨mem_univ _, by constructor <;> linarith [t.2.1, t.2.2]⟩ (Linking.coords_injective h))
    simp only at h'
    linarith
  have hper : ∀ (c : I → ℝ) hc t, b.movingLevel c hc (t, 0) = b.movingLevel c hc (t, 1) :=
    fun c hc t => by simp [movingLevel]
  have key := Linking.lk_homotopy A B hne (hper _ _) (hper _ _)
  have a0 : A.comp ⟨fun u => (0, u), by fun_prop⟩ = b.core.loop := by
    ext u : 1
    simp only [A, movingLevel, ParametrizedKnot.loop, Linking.loopOf, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, Set.Icc.coe_zero, sub_zero]
    rfl
  have b0 : B.comp ⟨fun v => (0, v), by fun_prop⟩ = b.pushoff.loop := by
    ext u : 1
    simp only [B, movingLevel, ParametrizedKnot.loop, Linking.loopOf, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, Set.Icc.coe_zero, zero_div, sub_zero]
    rfl
  have a1 : A.comp ⟨fun u => (1, u), by fun_prop⟩ =
      (b.level 0 ⟨le_rfl, zero_le_one⟩).loop := by
    ext u : 1
    simp only [A, movingLevel, ParametrizedKnot.loop, Linking.loopOf, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, Set.Icc.coe_one, sub_self, zero_div]
    rfl
  have b1 : B.comp ⟨fun v => (1, v), by fun_prop⟩ = b.core.loop := by
    ext u : 1
    simp only [B, movingLevel, ParametrizedKnot.loop, Linking.loopOf, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, Set.Icc.coe_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    rfl
  have hd : ∀ u v, (b.level 0 ⟨le_rfl, zero_le_one⟩).loop u ≠ b.core.loop v := fun u v => by
    rw [← a1, ← b1]
    exact hne 1 u v
  have hl : ∀ K : ParametrizedKnot, K.loop 0 = K.loop 1 := fun K => by
    simp [ParametrizedKnot.loop, Linking.loopOf]
  rw [a0, b0, a1, b1] at key
  unfold ParametrizedKnot.lkCount
  rw [key, Linking.lk_comm _ _ (hl _) (hl _) hd]

end KnottedBand
