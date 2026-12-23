import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.ThreeOnce
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.TorusTriangle
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.Triangles

/-!
# Bridges across triangles of near curves compose

Three curves crossing one another once lie in systems with a common rest if every rest is made of
the curves kept; otherwise two curves do not separate together and the triangle is coned down to
triangles with a disjoint pair.

## Main results

* `CutVertex.bridgesCompose_of_isNear`
-/

noncomputable section

open Set Function CategoryTheory
open scoped Manifold ContDiff

namespace Canon.CutVertex

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {n : ℕ} {x : CutVertex n F} {K : Set (Set F)}

/-- Three curves crossing one another once, no two curves off those kept not separating together:
their systems differ at one place only. -/
private theorem bridgesCompose_of_full (o : ManifoldOrientation (𝓡 2) F)
    (hthin : ∀ c ∉ K, IsThin n (insert c K)) {a b c : NonseparatingCurve (⋃₀ K)ᶜ}
    (hab : a.1.MeetsOnce b.1) (hbc : b.1.MeetsOnce c.1) (hac : a.1.MeetsOnce c.1)
    {u : CutVertex n F} {i : Fin n} (hu : K ⊆ u.ranges) (hua : (u.curve i).range = a.1.range)
    (hfull : ∀ j, j ≠ i → (u.curve j).range ∈ K) :
    BridgesCompose n K a.1.range b.1.range c.1.range := by
  set s : Set (Fin n) := {j | j ≠ i}
  let e : Fin 1 ≃ {j : Fin n // j ∉ s} :=
    { toFun := fun _ => ⟨i, fun h => h rfl⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun j => Subtype.ext (not_not.1 j.2).symm }
  have ha := range_notMem_of_subset a.2.1
  have hs : (⋃ j ∈ s, (u.curve j).range)ᶜ = (⋃₀ K)ᶜ := by
    rw [← biUnion_eq_sUnion hu]
    congr 1
    refine iUnion_congr fun j => ?_
    rw [show j ∈ s ↔ j ∈ {j | (u.curve j).range ∈ K} from
      ⟨hfull j, fun h e => ha (hua ▸ e ▸ h)⟩]
  have hex : ∀ d : NonseparatingCurve (⋃₀ K)ᶜ, ∃ z : CutVertex n F, K ⊆ z.ranges ∧
      (z.curve i).range = d.1.range ∧ ∀ j, j ≠ i → (u.curve j).range = (z.curve j).range := by
    intro d
    obtain ⟨z, hzs, hze⟩ := exists_eq_of_isSystemIn o u s e (w := fun _ => d.1)
      (hs.symm ▸ ⟨fun _ => d.2.1, fun k l hkl => absurd (Subsingleton.elim k l) hkl,
        by rw [iUnion_const]; exact d.2.2⟩)
    refine ⟨z, fun S hS => ?_, congrArg SimpleClosedCurve.range (hze 0), fun j hj => by
      rw [hzs j hj]⟩
    obtain ⟨j, rfl⟩ := hu hS
    exact ⟨j, show (z.curve j).range = _ by rw [hzs j fun e => ha (hua ▸ e ▸ hS)]⟩
  obtain ⟨v, hv, hvb, hv'⟩ := hex b
  obtain ⟨w, hw, hwc, hw'⟩ := hex c
  have h₁ : IsSimpleStepAt i u v :=
    ⟨⟨hab.1.of_range_eq hua hvb, by rw [hua, hvb]; exact hab.2⟩, hv'⟩
  have h₂ : IsSimpleStepAt i v w :=
    ⟨⟨hbc.1.of_range_eq hvb hwc, by rw [hvb, hwc]; exact hbc.2⟩,
      fun j hj => (hv' j hj).symm.trans (hw' j hj)⟩
  have h₃ : IsSimpleStepAt i u w :=
    ⟨⟨hac.1.of_range_eq hua hwc, by rw [hua, hwc]; exact hac.2⟩, hw'⟩
  have hnd : ∀ {p q : SimpleClosedCurve (𝓡 2) F}, p.MeetsOnce q →
      Disjoint p.range q.range → ¬ IsPreconnected (((⋃₀ K)ᶜ \ p.range) \ q.range) :=
    fun h hd => by simpa [hd.inter_eq] using h.2
  refine .intro o hthin ha (range_notMem_of_subset b.2.1) (range_notMem_of_subset c.2.1)
    (.of_isPassage (.step (.inr h₁) hu hv hua hvb (hnd hab)))
    (.of_isPassage (.step (.inr h₂) hv hw hvb hwc (hnd hbc))) ?_
  rw [ofStep_comp_of_meetsOnce o h₁ h₂ h₃]
  exact .of_isPassage (.step (.inr h₃) hu hw hua hwc (hnd hac))

/-- Bridges between near curves compose. -/
theorem bridgesCompose_of_isNear (o : ManifoldOrientation (𝓡 2) F) (hx : K ⊆ x.ranges)
    (hthin : ∀ c ∉ K, IsThin n (insert c K)) {a b c : NonseparatingCurve (⋃₀ K)ᶜ}
    (hab : a.IsNear b) (hbc : b.IsNear c) (hac : a.IsNear c) :
    BridgesCompose n K a.1.range b.1.range c.1.range := by
  have ha := range_notMem_of_subset a.2.1
  have hb := range_notMem_of_subset b.2.1
  have hc := range_notMem_of_subset c.2.1
  have hcases : ∀ {p q : NonseparatingCurve (⋃₀ K)ᶜ}, p.IsNear q →
      p.1.range = q.1.range ∨ Disjoint p.1.range q.1.range ∨ p.1.MeetsOnce q.1 := fun {p q} h => by
    rcases h with h | ⟨ht, hle⟩
    · exact .inl h
    · exact .inr ((Nat.le_one_iff_eq_zero_or_eq_one.1 hle).imp
        (fun h0 => disjoint_iff_inter_eq_empty.2 ((ncard_eq_zero (finite_inter_range o ht)).1 h0))
        fun h1 => ⟨ht, h1⟩)
  rcases hcases hab with e | hd | hab'
  · rw [← e]
    exact bridgesCompose_self o hthin ha hc
  · exact bridgesCompose_of_disjoint o hx hthin hd hac hbc
  rcases hcases hac with e | hd | hac'
  · rw [← e]
    exact (bridgesCompose_self o hthin ha hb).rotate
  · exact (bridgesCompose_of_disjoint (a := a) (b := c) (c := b) o hx hthin hd hab
      hbc.symm).swap.rotate
  rcases hcases hbc with e | hd | hbc'
  · rw [← e]
    exact (bridgesCompose_self o hthin hb ha).rotate.rotate
  · exact (bridgesCompose_of_disjoint (a := b) (b := c) (c := a) o hx hthin hd hab.symm
      hac.symm).rotate.rotate
  obtain ⟨u, hu⟩ := exists_ranges_insert o hx a
  obtain ⟨⟨i, hi⟩, huK⟩ := insert_subset_iff.1 hu
  replace hi : (u.curve i).range = a.1.range := hi
  by_cases hfull : ∀ j, j ≠ i → (u.curve j).range ∈ K
  · exact bridgesCompose_of_full o hthin hab' hbc' hac' huK hi hfull
  push Not at hfull
  obtain ⟨j, hji, hjK⟩ := hfull
  -- the first curve and a further one of its system do not separate together
  have hpre : IsPreconnected (((⋃₀ K)ᶜ \ a.1.range) \ (u.curve j).range) := by
    have h := isPreconnected_compl_sUnion (x := u)
      (K := insert (u.curve j).range (insert a.1.range K))
      (insert_subset ⟨j, rfl⟩ hu)
    simp only [sUnion_insert, compl_union] at h
    convert h using 1
    ext p
    simp only [mem_sdiff, mem_inter_iff, mem_compl_iff]
    tauto
  have hj : (u.curve j).range ⊆ (⋃₀ K)ᶜ := fun p hp ⟨S, hS, hpS⟩ => by
    obtain ⟨k, rfl⟩ := huK hS
    exact disjoint_left.1 (u.isCutSystem.1 (i := j) (j := k) fun e => hjK (by rw [e]; exact hS))
      hp hpS
  have hnj : IsPreconnected ((⋃₀ K)ᶜ \ (u.curve j).range) := by
    have h := isPreconnected_compl_sUnion (x := u) (K := insert (u.curve j).range K)
      (insert_subset ⟨j, rfl⟩ huK)
    rwa [sUnion_insert, compl_union, inter_comm, ← Set.sdiff_eq] at h
  exact bridgesCompose_of_pairwise_meetsOnce o hx (exists_ranges_insert o hx)
    (fun p q h y z hy hz => exists_isBridge o hx h hy hz)
    (fun p q r _ h₂ h₃ h => bridgesCompose_of_disjoint o hx hthin h h₃ h₂) hab' hbc' hac'
    (u := a) (v := ⟨u.curve j, hj, hnj⟩) (hi ▸ (u.isCutSystem.1 hji).symm) hpre

end Canon.CutVertex
