import Canon.Other.Proofs.FiniteType.Symbol
import Canon.Other.Proofs.Lemmas.FiniteType.Resolution.Basic

/-!
# The chord diagram of a singular knot

Every singular knot has a chord diagram, with one chord for each double point: the parameters in
`[0, 1)` of its double points are twice as many as the double points.
-/

noncomputable section

open Finset Function

namespace Canon.SingularKnot

open FiniteType

/-- A singular knot has a chord diagram with one chord for each double point. -/
theorem exists_hasChordDiagram_numDoublePoints (S : SingularKnot) :
    ∃ D : ChordDiagram Skeleton.circle S.numDoublePoints, S.HasChordDiagram D := by
  classical
  have hfr : ∀ s : ℝ, S.toFun (Int.fract s) = S.toFun s := fun s => by
    have h := (S.periodic.int_mul ⌊s⌋).sub_eq s
    rw [mul_one] at h
    exact h
  have hcoe : ∀ s : ℝ, ((Int.fract s : ℝ) : UnitAddCircle) = s := fun s => by
    rw [Int.fract, AddCircle.coe_sub]
    simp [QuotientAddGroup.eq_zero_iff]
  -- the parameters of one double point
  have htwo : ∀ p : S.doublePoints, ∃ x y : ℝ, x ≠ y ∧ ∀ z : ℝ,
      (z ∈ Set.Ico 0 1 ∧ S.toFun z = p) ↔ z = x ∨ z = y := by
    rintro ⟨p, hp⟩
    obtain ⟨s, t, hne, hs, ht⟩ := mem_doublePoints.1 hp
    refine ⟨Int.fract s, Int.fract t, fun e => hne (by rw [← hcoe s, e, hcoe t]), fun z => ⟨?_, ?_⟩⟩
    · rintro ⟨hz, hzp⟩
      have key : ∀ u : ℝ, (z : UnitAddCircle) = u → z = Int.fract u := fun u e =>
        (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) (by simpa using hz)
          (by simp [Int.fract_nonneg, Int.fract_lt_one])).1 (e.trans (hcoe u).symm)
      rcases S.eq_or_eq z s t (hzp.trans hs.symm) (hzp.trans ht.symm) with h | h | h
      · exact .inl (key s h)
      · exact .inr (key t h)
      · exact absurd h hne
    · rintro (rfl | rfl)
      · exact ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (hfr s).trans hs⟩
      · exact ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (hfr t).trans ht⟩
  choose x y hxy hmem using htwo
  let P : Finset ℝ := univ.biUnion fun p => {x p, y p}
  have hP : ∀ z, z ∈ P ↔ z ∈ Set.Ico 0 1 ∧ S.toFun z ∈ S.doublePoints := fun z => by
    simp only [P, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton]
    exact ⟨fun ⟨p, h⟩ => ⟨((hmem p z).2 h).1, ((hmem p z).2 h).2.symm ▸ p.2⟩,
      fun ⟨hz, hd⟩ => ⟨⟨_, hd⟩, (hmem ⟨_, hd⟩ z).1 ⟨hz, rfl⟩⟩⟩
  have hcard : P.card = 2 * S.numDoublePoints := by
    rw [card_biUnion fun p _ q _ hpq => ?_, sum_congr rfl fun p _ => card_pair (hxy p)]
    · simp [numDoublePoints, mul_comm]
    · refine disjoint_left.2 fun z hz hz' => hpq (Subtype.ext ?_)
      exact ((hmem p z).2 (by simpa using hz)).2.symm.trans ((hmem q z).2 (by simpa using hz')).2
  let t := P.orderEmbOfFin hcard
  have hval : ∀ i, S.toFun (t i) ∈ S.doublePoints := fun i =>
    ((hP _).1 (P.orderEmbOfFin_mem hcard i)).2
  let e : S.doublePoints ≃ Fin S.numDoublePoints := S.doublePoints.equivFin
  let a : Fin (2 * S.numDoublePoints) → Fin S.numDoublePoints := fun i => e ⟨_, hval i⟩
  have hcount : ∀ b, (List.ofFn a).count b = 2 := fun b => by
    have hset : (univ.filter fun i => a i = b).image t = {x (e.symm b), y (e.symm b)} := by
      ext z
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      rw [← hmem]
      constructor
      · rintro ⟨i, rfl, rfl⟩
        exact ⟨((hP _).1 (P.orderEmbOfFin_mem hcard i)).1, by simp [a]⟩
      · rintro ⟨hz, hv⟩
        obtain ⟨i, rfl⟩ : z ∈ Set.range t := by
          rw [Finset.range_orderEmbOfFin]
          exact (hP z).2 ⟨hz, hv ▸ (e.symm b).2⟩
        exact ⟨i, by simp [a, hv], rfl⟩
    have h := congrArg card hset
    rw [card_image_of_injective _ t.injective, card_pair (hxy _)] at h
    rw [← Multiset.coe_count, ← Fin.univ_val_map, Multiset.count_map]
    refine Eq.trans ?_ h
    simp [Finset.card_def, eq_comm]
  let w : ChordWord Skeleton.circle (Fin S.numDoublePoints) :=
    ⟨fun _ => List.ofFn a, fun b => by simpa using hcount b⟩
  refine ⟨ChordDiagram.mk w, t, a, w, t.strictMono, fun z => ?_, fun i j => ?_, rfl, rfl⟩
  · rw [Finset.range_orderEmbOfFin, Finset.mem_coe, hP]
  · simp [a, Subtype.ext_iff]

end Canon.SingularKnot

end
