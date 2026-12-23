/-
The strands of a fundamental shadow link along an edge of its graph.
-/
import Canon.Topology.Knot.FundamentalShadowLink
import Mathlib.Data.Multiset.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue

/-!
# The components through the two ends of an edge

The gluing at an end takes the strand between two corners to the strand between their images, in
the same component of the link.  So the three components through an end, with multiplicity, are
those through its partner.

## Main results

* `FundamentalShadowLink.strand_strandBetween_gluing`.
* `FundamentalShadowLink.endComponents_partner`.
-/

noncomputable section

namespace FundamentalShadowLink

/-- The strand between two different corners has these corners as its ends. -/
theorem strandBetween_spec {i k : Fin 4} (h : i ≠ k) :
    strandEnds (strandBetween i k) = (i, k) ∨ strandEnds (strandBetween i k) = (k, i) := by
  revert i k
  decide

/-- The point with coordinates `s` at the corner `i` and `1 - s` at the corner `k`. -/
def segmentPoint {i k : Fin 4} (h : i ≠ k) (s : Set.Icc (1 / 3 : ℝ) (2 / 3)) : Block :=
  ⟨fun m => if m = i then s.1 else if m = k then 1 - s.1 else 0, by
    obtain ⟨s, h1, h2⟩ := s
    refine ⟨fun m => by dsimp only; split_ifs <;> constructor <;> linarith, ?_⟩
    rw [Finset.sum_ite, Finset.sum_ite]
    have : Finset.univ.filter (fun m : Fin 4 => m = i) = {i} := by ext; simp
    rw [this]
    have : (Finset.univ.filter fun m : Fin 4 => ¬m = i).filter (· = k) = {k} := by
      ext m
      simpa using fun hm : m = k => hm.trans_ne h.symm
    rw [this]
    simp⟩

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The points of the middle third of a segment lie on the link. -/
theorem segmentPoint_mem (v : Fin g) {i k : Fin 4} (h : i ≠ k)
    (s : Set.Icc (1 / 3 : ℝ) (2 / 3)) (b : Bool) :
    Quot.mk D.Glued (v, segmentPoint h s, b) ∈ D.link := by
  have key : ∀ i k : Fin 4, ∃ a c, a ≠ c ∧ a ≠ i ∧ a ≠ k ∧ c ≠ i ∧ c ≠ k := by decide
  obtain ⟨a, c, hac, h1, h2, h3, h4⟩ := key i k
  exact ⟨_, ⟨a, c, hac, by simp [segmentPoint, h1, h2], by simp [segmentPoint, h3, h4]⟩, rfl⟩

/-- The two layers agree on the edges. -/
theorem mk_segmentPoint_layer (v : Fin g) {i k : Fin 4} (h : i ≠ k)
    (s : Set.Icc (1 / 3 : ℝ) (2 / 3)) (b b' : Bool) :
    Quot.mk D.Glued (v, segmentPoint h s, b) = Quot.mk D.Glued (v, segmentPoint h s, b') := by
  have key : ∀ i k : Fin 4, ∃ a, a ≠ i ∧ a ≠ k := by decide
  obtain ⟨a, h1, h2⟩ := key i k
  exact Quot.sound (Or.inl ⟨rfl, rfl, a, by simp [segmentPoint, h1, h2]⟩)

/-- A segment between two corners lies in the component of its strand. -/
theorem component_segmentPoint (v : Fin g) {i k : Fin 4} (h : i ≠ k)
    (s : Set.Icc (1 / 3 : ℝ) (2 / 3)) :
    ConnectedComponents.mk ⟨_, D.segmentPoint_mem v h s false⟩ =
      D.strand v (strandBetween i k) := by
  have : PreconnectedSpace (Set.Icc (1 / 3 : ℝ) (2 / 3)) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have hf : Continuous fun s : Set.Icc (1 / 3 : ℝ) (2 / 3) =>
      (⟨_, D.segmentPoint_mem v h s false⟩ : D.link) := by
    refine (continuous_quot_mk.comp (continuous_const.prodMk
      (Continuous.prodMk ?_ continuous_const))).subtype_mk _
    refine Continuous.subtype_mk (continuous_pi fun m => ?_) _
    split_ifs
    exacts [continuous_subtype_val, continuous_const.sub continuous_subtype_val, continuous_const]
  have hc := (isPreconnected_range (ConnectedComponents.continuous_coe.comp hf)).subsingleton
    ⟨s, rfl⟩ ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩
  simp only [Function.comp_apply] at hc
  rw [hc, strand]
  congr 1
  apply Subtype.ext
  refine congrArg (fun p => Quot.mk D.Glued (v, p, false)) (Subtype.ext (funext fun m => ?_))
  simp only [segmentPoint, edgeMiddle]
  rcases strandBetween_spec h with e | e <;> rw [e] <;> dsimp only <;> split_ifs <;>
    first | rfl | tauto | norm_num

/-- **The strand between two corners continues as the strand between their images.** -/
theorem strand_strandBetween_gluing (e : Fin g × Fin 4) {k : Fin 4} (hk : e.2 ≠ k) :
    D.strand (D.partner e).1 (strandBetween (D.partner e).2 (D.gluing e k)) =
      D.strand e.1 (strandBetween e.2 k) := by
  have hk' : (D.partner e).2 ≠ D.gluing e k := by
    rw [← D.gluing_apply]
    exact (D.gluing e).injective.ne hk
  set s : Set.Icc (1 / 3 : ℝ) (2 / 3) := ⟨2 / 3, by norm_num, le_rfl⟩
  rw [← D.component_segmentPoint e.1 hk s, ← D.component_segmentPoint (D.partner e).1 hk' s]
  congr 1
  apply Subtype.ext
  symm
  refine (Quot.sound (r := D.Glued) (a := (e.1, segmentPoint hk s, false))
    (b := ((D.partner e).1, segmentPoint hk' s,
      if Equiv.Perm.sign (D.gluing e) = 1 then !false else false))
    (Or.inr ⟨e.2, by simp [segmentPoint, s], rfl, fun m => ?_, rfl⟩)).trans
    (D.mk_segmentPoint_layer _ hk' s _ false)
  have h1 : (D.partner e).2 = D.gluing e e.2 := (D.gluing_apply e).symm
  simp [segmentPoint, h1, (D.gluing e).injective.eq_iff]

/-- The three components through an end, with multiplicity. -/
def endComponents (e : Fin g × Fin 4) : Multiset (ConnectedComponents D.link) :=
  (Finset.univ.erase e.2).val.map fun k => D.strand e.1 (strandBetween e.2 k)

/-- **The components through the two ends of an edge agree.** -/
theorem endComponents_partner (e : Fin g × Fin 4) :
    D.endComponents (D.partner e) = D.endComponents e := by
  have h : Finset.univ.erase (D.partner e).2 =
      (Finset.univ.erase e.2).map (D.gluing e).toEmbedding := by
    rw [Finset.map_erase, Finset.map_univ_equiv, Equiv.coe_toEmbedding, D.gluing_apply]
  rw [endComponents, endComponents, h, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun k hk =>
    D.strand_strandBetween_gluing e (Finset.ne_of_mem_erase (Finset.mem_def.2 hk)).symm

/-- The components through an end in the order of `cornerStrands`. -/
theorem endComponents_eq (e : Fin g × Fin 4) :
    D.endComponents e = {D.strand e.1 (cornerStrands e.2).1, D.strand e.1 (cornerStrands e.2).2.1,
      D.strand e.1 (cornerStrands e.2).2.2} := by
  have key : ∀ i : Fin 4, (Finset.univ.erase i).val.map (strandBetween i) =
      {(cornerStrands i).1, (cornerStrands i).2.1, (cornerStrands i).2.2} := by decide
  have h := congrArg (Multiset.map (D.strand e.1)) (key e.2)
  rw [Multiset.map_map] at h
  rw [endComponents]
  exact h.trans (by simp)

end FundamentalShadowLink
