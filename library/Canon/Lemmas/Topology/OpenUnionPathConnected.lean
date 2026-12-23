/-
Path connectedness of the parts of an open cover by two sets.
-/
import Mathlib.Analysis.Convex.PathConnected

/-!
# Path connected parts of an open cover by two sets

The point-set step of the van Kampen arguments for trisections, apart from them so that users do
not import handle calculus.

## Main results

* `HandleCalculus.isPathConnected_left_of_union`: in a path-connected union of two open sets with
  path-connected common part, the parts are path connected.
-/

open Set Function Metric Topology

namespace HandleCalculus

variable {X : Type*} [TopologicalSpace X]

/-- In a path-connected space that is the union of two open sets with path-connected common part,
each of them is path connected. -/
theorem isPathConnected_left_of_union [PathConnectedSpace X] {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = univ) (hW : IsPathConnected (U ∩ V)) : IsPathConnected U := by
  obtain ⟨w, hw⟩ := hW.nonempty
  refine ⟨w, hw.1, fun {u} hu => JoinedIn.symm ?_⟩
  by_cases huV : u ∈ V
  · exact (hW.joinedIn u ⟨hu, huV⟩ w hw).mono inter_subset_left
  obtain ⟨γ⟩ : Joined u w := PathConnectedSpace.joined u w
  have hS : IsOpen (γ.extend ⁻¹' V) := hV.preimage γ.continuous_extend
  have hne : (γ.extend ⁻¹' V ∩ Icc 0 1).Nonempty :=
    ⟨1, by rw [mem_preimage, γ.extend_one]; exact hw.2, by simp⟩
  set t₀ := sInf (γ.extend ⁻¹' V ∩ Icc 0 1) with ht₀
  have hbdd : BddBelow (γ.extend ⁻¹' V ∩ Icc 0 1) := ⟨0, fun t ht => ht.2.1⟩
  have h0 : 0 ≤ t₀ := le_csInf hne fun t ht => ht.2.1
  have h1 : t₀ ≤ 1 := csInf_le hbdd ⟨by rw [mem_preimage, γ.extend_one]; exact hw.2, by simp⟩
  have hbefore : ∀ t, 0 ≤ t → t < t₀ → γ.extend t ∈ U := fun t ht ht' =>
    ((hUV.symm.subset (mem_univ (γ.extend t))).resolve_right fun hm =>
      absurd (csInf_le hbdd ⟨hm, ht, ht'.le.trans h1⟩) (not_le.2 ht'))
  have htU : γ.extend t₀ ∈ U := by
    refine (hUV.symm.subset (mem_univ (γ.extend t₀))).resolve_right fun hm => ?_
    rcases h0.eq_or_lt with h | h
    · rw [← h, γ.extend_zero] at hm
      exact huV hm
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hS t₀ hm
      have hmem : max (t₀ / 2) (t₀ - ε / 2) ∈ Metric.ball t₀ ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have := le_max_right (t₀ / 2) (t₀ - ε / 2)
        have : max (t₀ / 2) (t₀ - ε / 2) < t₀ := max_lt (by linarith) (by linarith)
        constructor <;> linarith
      have hlt : max (t₀ / 2) (t₀ - ε / 2) < t₀ := max_lt (by linarith) (by linarith)
      have hnn : 0 ≤ max (t₀ / 2) (t₀ - ε / 2) := le_max_of_le_left (by linarith)
      exact absurd (csInf_le hbdd ⟨hball hmem, hnn, hlt.le.trans h1⟩) (not_le.2 hlt)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage γ.continuous_extend) t₀ htU
  obtain ⟨t, ⟨htV, ht01⟩, htlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right t₀ hε)
  have hseg : ∀ s ∈ Icc 0 t, γ.extend s ∈ U := fun s hs => by
    rcases lt_or_ge s t₀ with h | h
    · exact hbefore s hs.1 h
    · refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.2]
  have hj : JoinedIn U u (γ.extend t) := by
    have himg := ((convex_Icc (0 : ℝ) t).isPathConnected (nonempty_Icc.2 ht01.1)).image
      γ.continuous_extend
    have hsub : γ.extend '' Icc 0 t ⊆ U := image_subset_iff.2 hseg
    exact (himg.joinedIn u ⟨0, left_mem_Icc.2 ht01.1, γ.extend_zero⟩ _
      ⟨t, right_mem_Icc.2 ht01.1, rfl⟩).mono hsub
  exact hj.trans ((hW.joinedIn _ ⟨hseg t (right_mem_Icc.2 ht01.1), htV⟩ w hw).mono
    inter_subset_left)

end HandleCalculus
