/-
Loops along closed edge paths of a triangulation.
-/
import Canon.Lemmas.Triangulation.Realization
import Canon.Triangulation.TwistedBoundary
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Polygonal loops

A closed edge path with `m + 1` edges gives a map of the circle that runs along the `k`-th edge
during the `k`-th of `m + 1` equal intervals of time.

* `TriangulationB.exists_polygonLoop`: the loop.
-/

open Set Topology
open scoped unitInterval

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-- The hat functions centred at the natural numbers, two of which are not zero between two
neighbours. -/
theorem hat_sum_eq {n m : ℕ} (e : ℕ → Fin n → ℝ) {k : ℕ} (hk : k ≤ m) {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ 1) :
    ∑ j ∈ Finset.range (m + 2), max 0 (1 - |(k : ℝ) + s - j|) • e j =
      (1 - s) • e k + s • e (k + 1) := by
  rw [Finset.sum_eq_add_of_mem k (k + 1) (Finset.mem_range.2 (by omega))
    (Finset.mem_range.2 (by omega)) (Nat.succ_ne_self k).symm]
  · congr 2
    · rw [show (k : ℝ) + s - k = s by ring, abs_of_nonneg h0, max_eq_right (by linarith)]
    · push_cast
      rw [show (k : ℝ) + s - (k + 1) = -(1 - s) by ring, abs_neg,
        abs_of_nonneg (by linarith), max_eq_right (by linarith)]
      ring
  · intro j _ hj
    rw [max_eq_left, zero_smul]
    rcases lt_or_gt_of_ne hj.1 with h | h
    · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have : (k : ℝ) + 2 ≤ j := by exact_mod_cast (show k + 2 ≤ j by omega)
      rw [abs_of_nonpos (by linarith)]
      linarith

/-- A closed edge path gives a loop that runs along its edges at equal intervals of time. -/
theorem exists_polygonLoop {m : ℕ} (v : Fin (m + 1) → Fin T.numVertices)
    (hv : ∀ k, {v k, v (k + 1)} ∈ T.complex.faces) :
    ∃ c : C(Circle, X), (∀ (k : Fin (m + 1)) (s : I),
        c (Circle.exp (2 * Real.pi * (((k : ℝ) + s) / (m + 1)))) = T.edgePath (hv k) s) ∧
      ∀ θ, ∃ k s, c θ = T.edgePath (hv k) s := by
  classical
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hm : (0 : ℝ) < m + 1 := by positivity
  let e : ℕ → Fin T.numVertices → ℝ := fun j => Pi.single (v (Fin.ofNat (m + 1) j)) 1
  let F : ℝ → Fin T.numVertices → ℝ := fun t =>
    ∑ j ∈ Finset.range (m + 2), max 0 (1 - |((m : ℝ) + 1) * t - j|) • e j
  have hF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (k : Fin (m + 1)) (s : I),
      ((m : ℝ) + 1) * t = k + s → F t =
        (1 - (s : ℝ)) • (T.complex.vertex (v k) : Fin T.numVertices → ℝ) +
          (s : ℝ) • (T.complex.vertex (v (k + 1)) : Fin T.numVertices → ℝ) := by
    intro t _ k s hts
    simp only [F, hts]
    rw [hat_sum_eq e (Nat.le_of_lt_succ k.2) s.2.1 s.2.2,
      AbstractSimplicialComplex.coe_vertex, AbstractSimplicialComplex.coe_vertex]
    simp only [e]
    rw [show Fin.ofNat (m + 1) ((k : ℕ) + 1) = k + 1 from Fin.ext (by simp [Fin.ofNat, Fin.val_add]),
      show Fin.ofNat (m + 1) (k : ℕ) = k from Fin.ext (Nat.mod_eq_of_lt k.2)]
  have hsplit : ∀ t ∈ Icc (0 : ℝ) 1, ∃ (k : Fin (m + 1)) (s : I),
      ((m : ℝ) + 1) * t = k + s := by
    intro t ht
    have hT : 0 ≤ ((m : ℝ) + 1) * t := mul_nonneg hm.le ht.1
    have hT' : ((m : ℝ) + 1) * t ≤ m + 1 := mul_le_of_le_one_right hm.le ht.2
    let k := min m ⌊((m : ℝ) + 1) * t⌋₊
    have hk : (k : ℝ) ≤ ((m : ℝ) + 1) * t :=
      le_trans (Nat.cast_le.2 (min_le_right m _)) (Nat.floor_le hT)
    have hk' : ((m : ℝ) + 1) * t ≤ k + 1 := by
      rcases le_total m ⌊((m : ℝ) + 1) * t⌋₊ with h | h
      · rw [show k = m from min_eq_left h]
        exact hT'
      · rw [show k = ⌊((m : ℝ) + 1) * t⌋₊ from min_eq_right h]
        exact (Nat.lt_floor_add_one _).le
    exact ⟨⟨k, Nat.lt_succ_of_le (min_le_left _ _)⟩,
      ⟨((m : ℝ) + 1) * t - k, by linarith, by linarith⟩, by simp⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, F t ∈ T.complex.stdRealization := fun t ht => by
    obtain ⟨k, s, hks⟩ := hsplit t ht
    rw [hF t ht k s hks]
    exact T.segment_vertex_mem_realization (hv k) s
  let G : ℝ → X := fun t =>
    T.toHomeomorph ⟨F (projIcc (0 : ℝ) 1 zero_le_one t), hmem _ (projIcc _ _ zero_le_one t).2⟩
  have hG : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (k : Fin (m + 1)) (s : I),
      ((m : ℝ) + 1) * t = k + s → G t = T.edgePath (hv k) s := fun t ht k s hks => by
    show T.toHomeomorph _ = T.toHomeomorph _
    congr 1
    apply Subtype.ext
    rw [T.complex.linePath_apply]
    show F (projIcc (0 : ℝ) 1 zero_le_one t) = _
    rw [projIcc_of_mem zero_le_one ht]
    exact hF t ht k s hks
  have hcont : Continuous G := by
    refine T.toHomeomorph.continuous.comp (Continuous.subtype_mk ?_ _)
    have : Continuous F := by fun_prop
    exact this.comp (continuous_subtype_val.comp continuous_projIcc)
  have hperiod : G 0 = G (0 + 1) := by
    rw [zero_add, hG 0 ⟨le_rfl, zero_le_one⟩ 0 0 (by simp),
      hG 1 ⟨zero_le_one, le_rfl⟩ (Fin.last m) 1 (by simp)]
    rw [Path.source, Path.target, Fin.last_add_one]
  let c : C(Circle, X) :=
    ⟨AddCircle.liftIco 1 0 G ∘ (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm,
      (AddCircle.liftIco_continuous hperiod hcont.continuousOn).comp (Homeomorph.continuous _)⟩
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, c (Circle.exp (2 * Real.pi * t)) = G t := fun t ht => by
    have he : (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm
        (Circle.exp (2 * Real.pi * t)) = (t : AddCircle (1 : ℝ)) := by
      rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply,
        AddCircle.toCircle_apply_mk, div_one]
    show AddCircle.liftIco 1 0 G _ = _
    rw [he]
    rcases ht.2.lt_or_eq with h | h
    · exact AddCircle.liftIco_coe_apply ⟨ht.1, by linarith⟩
    · subst h
      rw [AddCircle.coe_period, ← AddCircle.coe_zero, AddCircle.liftIco_coe_apply
        ⟨le_rfl, by norm_num⟩, hperiod, zero_add]
  refine ⟨c, fun k s => ?_, fun θ => ?_⟩
  · have hk : (k : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ k.2
    have ht : ((k : ℝ) + s) / (m + 1) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (add_nonneg k.1.cast_nonneg s.2.1) hm.le,
        (div_le_one hm).2 (by linarith [s.2.2])⟩
    rw [hc _ ht, hG _ ht k s (mul_div_cancel₀ _ hm.ne')]
  · obtain ⟨x, rfl⟩ := (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).surjective θ
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) x
    obtain ⟨k, s, hks⟩ := hsplit t ⟨ht.1, ht.2.le⟩
    refine ⟨k, s, ?_⟩
    rw [← hG t ⟨ht.1, ht.2.le⟩ k s hks, ← hc t ⟨ht.1, ht.2.le⟩, AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_apply_mk, div_one]

end TriangulationB
