/-
The loop bound of the cluster limit for graphs.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FactorOrder
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.GraphFamily
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorClosed

/-!
# Loops of graphs inside a set of points

The factors of a graph with both ends at two points of a set are its edges there, one at each
`A`-end.  With one field `B` per monomial there are no more of them than points, each edge ending
at the only `B` of a point.  With three fields per monomial there are fewer than three halves of
their number, unless every insertion at the points is joined inside the set.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.hasLowLoops_of_single_target`
* `QuantisationTheory.BVBFV.ClusterLimit.hasLowLoops_of_not_isClosedCluster`

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n k : ℕ} {P : PolarisedManifold (n + 1)} {ι : Type} {V : Interaction (n + 1) P.M ι}
  {G : GaugeData (n + 1) P.M P.N} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}

open Classical in
/-- The `A`-ends of the edges between two points of a set. -/
def innerHeads (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (β : Finset (Fin k)) :
    Finset (HalfEdge V G τ l) :=
  Finset.univ.filter fun g => g.field.isLeft = true ∧
    ∃ g', Γ g = Sum.inl g' ∧ g.vertex ∈ β.disjSum ∅ ∧ g'.vertex ∈ β.disjSum ∅

/-- The second end of an edge whose first end is an `A` is a `B`. -/
theorem isRight_field_of_edge {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hΓ : IsGraph V G τ l Γ) {g g' : HalfEdge V G τ l} (h : Γ g = Sum.inl g')
    (hg : g.field.isLeft = true) : g'.field.isRight = true := by
  rcases (hΓ.1 g g' h).2.1 with ⟨i, -, h'⟩ | ⟨i, h', -⟩
  · simp [h']
  · simp [h'] at hg

open Classical in
/-- **The factors inside a set of points** are the edges there. -/
theorem countP_seamEnds_eq (D : GaugeWidth G)
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hΓ : IsGraph V G τ l Γ)
    (v₀ : Fin k) (β : Finset (Fin k)) :
    ((List.finRange (graphSeamFactors D Γ).length).countP fun i =>
      decide ((seamEnds v₀ (graphSeamFactors D Γ)[i]).1 ≠
          (seamEnds v₀ (graphSeamFactors D Γ)[i]).2 ∧
        (seamEnds v₀ (graphSeamFactors D Γ)[i]).1 ∈ β ∧
          (seamEnds v₀ (graphSeamFactors D Γ)[i]).2 ∈ β)) = (innerHeads Γ β).card := by
  let p : SeamFactor P k (boundaryCount G l) → Bool := fun F =>
    decide ((seamEnds v₀ F).1 ≠ (seamEnds v₀ F).2 ∧ (seamEnds v₀ F).1 ∈ β ∧
      (seamEnds v₀ F).2 ∈ β)
  calc
    _ = ((List.finRange (graphSeamFactors D Γ).length).map
          ((graphSeamFactors D Γ).get)).countP p := (List.countP_map ..).symm
    _ = (graphSeamFactors D Γ).countP p := by rw [← List.ofFn_eq_map, List.ofFn_get]
    _ = (((insertionList V G τ l).filter fun g =>
          p (slotSeamFactor D Γ (Sum.inr g)) && HalfEdge.hasFactor Γ g)).length := by
      have hp : ∀ F : SeamFactor P k (boundaryCount G l), (seamEnds v₀ F) = (v₀, v₀) →
          p F = false := fun F h => by simp [p, h]
      simp only [graphSeamFactors, graphSlots, List.map_append, List.map_map, List.countP_append,
        List.countP_map, List.countP_filter]
      rw [List.countP_eq_zero.2 fun v _ => Bool.not_eq_true _ ▸ hp _ rfl,
        List.countP_eq_zero.2 fun b _ => Bool.not_eq_true _ ▸ hp _ rfl, zero_add,
        zero_add, List.countP_eq_length_filter]
      rfl
    _ = (innerHeads Γ β).card := by
      rw [← List.toFinset_card_of_nodup (nodup_insertionList.filter _)]
      congr 1
      ext g
      simp only [List.mem_toFinset, List.mem_filter, mem_insertionList, true_and, innerHeads,
        Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, HalfEdge.hasFactor]
      cases hg : Γ g with
      | inr a => simp [slotSeamFactor, hg, p, seamEnds]
      | inl g' =>
        have hne := (hΓ.1 g g' hg).2.vertex_ne
        simp only [slotSeamFactor, hg, p, decide_eq_true_eq, Sum.isLeft_inl, Bool.true_and,
          Sum.inl.injEq, exists_eq_left']
        rcases g with g | g <;> rcases g' with g' | g' <;>
          simp_all [HalfEdge.vertex, seamEnds, and_comm]

/-- **With one field `B` per monomial there are few loops.** -/
theorem hasLowLoops_of_single_target (D : GaugeWidth G)
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hΓ : IsGraph V G τ l Γ)
    (hB : ∀ t, ∀ a b : Fin (V.arity t),
      (V.field t a).isRight = true → (V.field t b).isRight = true → a = b)
    (v₀ : Fin k) (β : Finset (Fin k)) :
    HasLowLoops (List.finRange (graphSeamFactors D Γ).length)
      (fun i => seamEnds v₀ (graphSeamFactors D Γ)[i]) n β := by
  classical
  refine Or.inl ((((List.countP_congr fun i _ => by simp).trans
    (countP_seamEnds_eq D hΓ v₀ β))).trans_le ?_)
  have key : ∀ g ∈ innerHeads Γ β, ∃ (v : Fin k) (p : Fin (V.arity (τ v))), v ∈ β ∧
      Γ g = Sum.inl (Sum.inl ⟨v, p⟩) ∧ (V.field (τ v) p).isRight = true := fun g hg => by
    obtain ⟨-, hl, g', hg', -, hmem⟩ := Finset.mem_filter.1 hg
    rcases g' with ⟨v, p⟩ | g'
    · exact ⟨v, p, Finset.inl_mem_disjSum.1 hmem, hg', isRight_field_of_edge hΓ hg' hl⟩
    · exact absurd (Finset.inr_mem_disjSum.1 hmem) (Finset.notMem_empty _)
  choose v p hv hp hr using key
  rw [← Finset.card_attach]
  refine Finset.card_le_card_of_injOn (fun g => v g.1 g.2) (fun g _ => hv g.1 g.2)
    fun a _ b _ h => Subtype.ext ?_
  have aux : ∀ (x y : Σ v : Fin k, Fin (V.arity (τ v))), (V.field (τ x.1) x.2).isRight = true →
      (V.field (τ y.1) y.2).isRight = true → x.1 = y.1 → x = y := by
    rintro ⟨x, i⟩ ⟨y, j⟩ hi hj rfl
    rw [hB _ i j hi hj]
  have := aux ⟨_, p a.1 a.2⟩ ⟨_, p b.1 b.2⟩ (hr a.1 a.2) (hr b.1 b.2) h
  exact Sum.inl_injective (((hΓ.1 _ _ (hp a.1 a.2)).1.symm.trans
    (congrArg (fun z => Γ (Sum.inl z)) this)).trans (hΓ.1 _ _ (hp b.1 b.2)).1)

/-- **Trivalent monomials: few loops unless the points are a closed cluster.** -/
theorem hasLowLoops_of_not_isClosedCluster (D : GaugeWidth G)
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hΓ : IsGraph V G τ l Γ)
    (hn : n = 1) (harity : ∀ t, V.arity t = 3) (v₀ : Fin k) {β : Finset (Fin k)}
    (hopen : ¬ IsClosedCluster Γ β) :
    HasLowLoops (List.finRange (graphSeamFactors D Γ).length)
      (fun i => seamEnds v₀ (graphSeamFactors D Γ)[i]) n β := by
  classical
  refine Or.inr ⟨hn, ?_⟩
  refine lt_of_eq_of_lt (congrArg (2 * ·) ((List.countP_congr fun i _ => by simp).trans
    (countP_seamEnds_eq D hΓ v₀ β))) ?_
  set H := Finset.univ.filter fun g : HalfEdge V G τ l => g.vertex ∈ β.disjSum ∅
  have hH : H.card = 3 * β.card := by
    have : H = ((β.sigma fun v => (Finset.univ : Finset (Fin (V.arity (τ v))))).map
        ⟨Sum.inl, Sum.inl_injective⟩ : Finset (HalfEdge V G τ l)) := by
      ext g
      rcases g with g | g <;> simp [H, HalfEdge.vertex]
    rw [this, Finset.card_map, Finset.card_sigma]
    simp [harity, mul_comm]
  let mate : HalfEdge V G τ l → HalfEdge V G τ l := fun g => (Γ g).getLeft?.getD g
  have hmate : ∀ g g', Γ g = Sum.inl g' → mate g = g' := fun g g' h => by simp [mate, h]
  have hinj : Set.InjOn mate (innerHeads Γ β) := fun a ha b hb h => by
    obtain ⟨-, -, a', hea, -⟩ := Finset.mem_filter.1 ha
    obtain ⟨-, -, b', heb, -⟩ := Finset.mem_filter.1 hb
    rw [hmate a a' hea, hmate b b' heb] at h
    subst h
    exact Sum.inl_injective ((hΓ.1 _ _ hea).1.symm.trans (hΓ.1 _ _ heb).1)
  have hdisj : Disjoint (innerHeads Γ β) ((innerHeads Γ β).image mate) := by
    refine Finset.disjoint_right.2 fun g hg hg' => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨-, hl, a', hea, -⟩ := Finset.mem_filter.1 ha
    have h := (Finset.mem_filter.1 hg').2.1
    rw [hmate a a' hea] at h
    have h' := isRight_field_of_edge hΓ hea hl
    rcases hf : a'.field with i | i <;> rw [hf] at h h'
    exacts [Bool.false_ne_true h', Bool.false_ne_true h]
  have hsub : innerHeads Γ β ∪ (innerHeads Γ β).image mate ⊆ H := by
    refine Finset.union_subset (fun g hg => ?_) fun g hg => ?_
    · obtain ⟨-, -, g', -, hm, -⟩ := Finset.mem_filter.1 hg
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hg
      obtain ⟨-, -, a', hea, -, hm⟩ := Finset.mem_filter.1 ha
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [hmate a a' hea]⟩
  have hcard : (innerHeads Γ β ∪ (innerHeads Γ β).image mate).card =
      2 * (innerHeads Γ β).card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj, two_mul]
  by_contra hle
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine hopen fun g hg => ?_
  have : g ∈ innerHeads Γ β ∪ (innerHeads Γ β).image mate := by
    rw [heq]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩
  rcases Finset.mem_union.1 this with h | h
  · obtain ⟨-, -, g', hg', -, hm⟩ := Finset.mem_filter.1 h
    exact ⟨g', hg', hm⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨-, -, a', hea, hm, -⟩ := Finset.mem_filter.1 ha
    rw [hmate a a' hea]
    exact ⟨a, (hΓ.1 _ _ hea).1, hm⟩

end QuantisationTheory.BVBFV.ClusterLimit

end
