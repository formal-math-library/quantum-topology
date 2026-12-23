/-
The space of a list as a triangulated space on its used labels.
-/
import Canon.Lemmas.NormalSurfaces.Haken.UsedLabels
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Realization

/-!
# The triangulation of a list

The space of a list is triangulated by the complex on the numbers of its used labels whose faces
are the nonempty parts of the members, and for a list of tetrahedra these members are its
tetrahedra.

## Main definitions and results

* `NormalSurfaces.Haken.listTriangulation`.
* `NormalSurfaces.Haken.mem_tets_listTriangulation`: its tetrahedra are the members.
* `NormalSurfaces.Haken.filter_mem_compactMember`: the members of the compacted list.
-/

open Set Topology Canon Manifold3

namespace NormalSurfaces.Haken

variable {d : ℕ × List (List ℕ)}

/-- The numbers of the labels of a member. -/
def memberNumbers (l : List ℕ) : Finset (Fin (usedLabels d).length) :=
  Finset.univ.filter fun i => (labelAt i : ℕ) ∈ l

variable (d) in
/-- The complex on the used labels. -/
def usedComplex : AbstractSimplicialComplex (Fin (usedLabels d).length) where
  faces := {s | s.Nonempty ∧ ∃ l ∈ d.2, s ⊆ memberNumbers l}
  isRelLowerSet_faces := by
    rintro _ ⟨hne, l, hl, hs⟩
    exact ⟨hne, fun t hts ht => ⟨ht, l, hl, hts.trans hs⟩⟩
  singleton_mem i := by
    obtain ⟨l, hl, hi⟩ := exists_mem_labelAt i
    exact ⟨Finset.singleton_nonempty i, l, hl,
      Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)⟩

/-- The weights spread on the labels. -/
noncomputable def spreadWeights (y : Fin (usedLabels d).length → ℝ) (v : Fin (d.1 + 1)) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => labelAt i = v), y i

/-- The spread weight of a used label. -/
theorem spreadWeights_labelAt (y : Fin (usedLabels d).length → ℝ) (i) :
    spreadWeights y (labelAt i) = y i := by
  simp only [spreadWeights, strictMono_labelAt.injective.eq_iff, Finset.filter_eq',
    Finset.mem_univ, if_true, Finset.sum_singleton]

/-- The spread weight elsewhere. -/
theorem spreadWeights_of_unused (y : Fin (usedLabels d).length → ℝ) {v : Fin (d.1 + 1)}
    (h : ∀ i, labelAt i ≠ v) : spreadWeights y v = 0 :=
  Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 (h i)

/-- Spreading carries the realisation into the space of the list. -/
theorem spreadWeights_mem {y : Fin (usedLabels d).length → ℝ}
    (hy : y ∈ geometricRealization (usedComplex d)) : spreadWeights y ∈ tetrahedraSpace d := by
  obtain ⟨s, ⟨-, l, hl, hs⟩, ⟨⟨h0, h1⟩, hz⟩⟩ := mem_iUnion₂.1 hy
  refine mem_iUnion₂.2 ⟨l, hl, ⟨fun v => Finset.sum_nonneg fun i _ => h0 i, ?_⟩, fun v hv => ?_⟩
  · rw [← h1]
    exact Finset.sum_fiberwise Finset.univ labelAt y
  · refine Finset.sum_eq_zero fun i hi => hz i fun his => hv ?_
    rw [← (Finset.mem_filter.1 hi).2]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 (hs his)).2⟩

/-- Reading at the used labels carries the space of the list into the realisation. -/
theorem comp_labelAt_mem {x : Fin (d.1 + 1) → ℝ} (hx : x ∈ tetrahedraSpace d) :
    x ∘ labelAt ∈ geometricRealization (usedComplex d) ∧ spreadWeights (x ∘ labelAt) = x := by
  obtain ⟨l, hl, ⟨⟨h0, h1⟩, hz⟩⟩ := mem_iUnion₂.1 hx
  have heq : spreadWeights (x ∘ labelAt) = x := by
    funext v
    by_cases h : ∃ i, labelAt (d := d) i = v
    · obtain ⟨i, rfl⟩ := h
      exact spreadWeights_labelAt _ i
    · rw [not_exists] at h
      rw [spreadWeights_of_unused _ h, hz v fun hv => ?_]
      obtain ⟨i, hi⟩ := exists_labelAt_eq hl (Finset.mem_filter.1 hv).2
      exact h i hi
  have hsum : ∑ i, (x ∘ labelAt) i = 1 := by
    rw [← h1]
    conv_rhs => rw [← heq]
    exact (Finset.sum_fiberwise Finset.univ labelAt (x ∘ labelAt)).symm
  refine ⟨mem_iUnion₂.2 ⟨memberNumbers l, ⟨?_, l, hl, subset_rfl⟩,
    ⟨fun i => h0 _, hsum⟩, fun i hi => hz _ fun h => hi
      (Finset.mem_filter.2 ⟨Finset.mem_univ i, (Finset.mem_filter.1 h).2⟩)⟩, heq⟩
  by_contra h
  have hno : ∀ i, (x ∘ labelAt (d := d)) i = 0 := fun i => hz _ fun hv => h
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, (Finset.mem_filter.1 hv).2⟩⟩
  rw [Finset.sum_eq_zero fun i _ => hno i] at hsum
  exact zero_ne_one hsum

variable (d) in
/-- **The triangulation of a list.** -/
noncomputable abbrev listTriangulation : Canon.Triangulation (tetrahedraSpace d) where
  numVertices := (usedLabels d).length
  complex := usedComplex d
  homeo :=
    { toFun := fun y => ⟨spreadWeights y.1, spreadWeights_mem y.2⟩
      invFun := fun x => ⟨x.1 ∘ labelAt, (comp_labelAt_mem x.2).1⟩
      left_inv := fun y => Subtype.ext (funext fun i => spreadWeights_labelAt y.1 i)
      right_inv := fun x => Subtype.ext (comp_labelAt_mem x.2).2
      continuous_toFun := by unfold spreadWeights; fun_prop
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun i =>
        ((continuous_apply (labelAt i)).comp continuous_subtype_val :
          Continuous fun x : tetrahedraSpace d => (x : Fin (d.1 + 1) → ℝ) (labelAt i))) _ }

/-- The homeomorphism spreads the weights. -/
theorem coe_homeo_listTriangulation (y : geometricRealization (usedComplex d)) :
    ((listTriangulation d).homeo y : Fin (d.1 + 1) → ℝ) = spreadWeights y.1 := rfl

/-- The numbers of a member of four labels are four. -/
theorem card_memberNumbers {l : List ℕ} (hd : IsTetrahedronList d) (hl : l ∈ d.2) :
    (memberNumbers l : Finset (Fin (usedLabels d).length)).card = 4 := by
  obtain ⟨h4, hnd, hle⟩ := hd l hl
  rw [← h4, ← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun i _ => (labelAt i : ℕ))
    (fun i hi => List.mem_toFinset.2 (Finset.mem_filter.1 hi).2)
    (fun i _ j _ h => strictMono_labelAt.injective (Fin.ext h)) fun v hv => ?_
  rw [List.mem_toFinset] at hv
  obtain ⟨i, hi⟩ := exists_labelAt_eq (d := d) (v := ⟨v, Nat.lt_succ_of_le (hle v hv).2⟩) hl hv
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, by rw [hi]; exact hv⟩, by rw [hi]⟩

/-- **The tetrahedra are the members.** -/
theorem mem_tets_listTriangulation (hd : IsTetrahedronList d)
    {q : Finset (Fin (usedLabels d).length)} :
    q ∈ (listTriangulation d).tetraComplex.tets ↔ ∃ l ∈ d.2, memberNumbers l = q := by
  classical
  show q ∈ (listTriangulation d).simplicesOfDim 3 ↔ _
  simp only [Triangulation.simplicesOfDim]
  rw [Finset.mem_filter]
  refine ⟨fun ⟨_, ⟨_, l, hl, hq⟩, h4⟩ => ⟨l, hl, (Finset.eq_of_subset_of_card_le hq ?_).symm⟩,
    fun ⟨l, hl, e⟩ => ⟨Finset.mem_univ _, ⟨?_, l, hl, e ▸ subset_rfl⟩, ?_⟩⟩
  · rw [card_memberNumbers hd hl, h4]
  · rw [← e, ← Finset.card_pos, card_memberNumbers hd hl]
    norm_num
  · rw [← e, card_memberNumbers hd hl]

/-- The rewritten member has the numbers of the member. -/
theorem filter_mem_compactMember {l : List ℕ} (hd : IsTetrahedronList d) (hl : l ∈ d.2) :
    (Finset.univ.filter fun i : Fin (usedLabels d).length =>
      (i : ℕ) ∈ l.map (usedLabels d).idxOf) = memberNumbers l :=
  Finset.filter_congr fun i _ => mem_map_idxOf_iff hl (fun v hv => ((hd l hl).2.2 v hv).2) i

end NormalSurfaces.Haken
