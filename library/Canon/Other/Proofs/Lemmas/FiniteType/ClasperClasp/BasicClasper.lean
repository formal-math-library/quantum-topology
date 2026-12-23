import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Chord
import Canon.Other.Proofs.Lemmas.FiniteType.ClasperClasp.TamingMap

/-!
# Surgery on the basic clasper with two disk-leaves

The link of the clasper with two disk-leaves and one edge consists of the two placed ovals, and the
placed exchange does the surgery on it. It is the identity outside the neighbourhood of the clasper.

## Main results

* `Canon.ClasperModels.exists_basicClasper_gluing`
-/

noncomputable section

namespace Canon.ClasperModels

open Canon Canon.Clasper Set Topology Module
open Canon.ClasperCharts (Space3 endChart endChart_zero endChart_one flipLinear flipLinear_apply)
open Canon.ClaspModel (placedExchange leftOval rightOval place place_mem_box)
open scoped _root_.Manifold ContDiff

/-- The half of the edge at the left end. -/
theorem halfEdgeImage_false (S : Set Space3) :
    basicClasper.halfEdgeImage ((0 : Fin 1), false) S = endChart 0 '' S ∪ edgeTurn false '' S := by
  simp only [GraphClasper.halfEdgeImage, basicClasper, chord]
  rw [image_congr fun p _ => ClasperModels.turn_eq_self (by simp) _ p, image_id', image_id]
  rfl

/-- The half of the edge at the right end. -/
theorem halfEdgeImage_true (S : Set Space3) :
    basicClasper.halfEdgeImage ((0 : Fin 1), true) S = endChart 1 '' S ∪ edgeTurn true '' S := by
  simp only [GraphClasper.halfEdgeImage, basicClasper, chord]
  rw [image_congr fun p _ => ClasperModels.turn_eq_self (by simp) _ p, image_id', image_id]
  rfl

/-- The two halves are carried to each other by the symmetry of space. -/
theorem halfEdgeImage_flip (S : Set Space3) :
    basicClasper.halfEdgeImage ((0 : Fin 1), true) S =
      flipLinear '' basicClasper.halfEdgeImage ((0 : Fin 1), false) S := by
  rw [halfEdgeImage_false, halfEdgeImage_true, image_union, image_image, image_image]
  congr 1 <;> refine image_congr fun p _ => ?_ <;> ext i <;> fin_cases i <;>
    simp [flipLinear_apply, endChart_zero, endChart_one, edgeTurn]

/-- The halves of the link are the two ovals. -/
theorem halfEdgeImage_hairpin :
    basicClasper.halfEdgeImage ((0 : Fin 1), false) hairpin = leftOval ∧
      basicClasper.halfEdgeImage ((0 : Fin 1), true) hairpin = rightOval := by
  suffices h : basicClasper.halfEdgeImage ((0 : Fin 1), false) hairpin = leftOval from
    ⟨h, by rw [halfEdgeImage_flip, h, rightOval]⟩
  rw [halfEdgeImage_false]
  ext p
  set q : Space3 := !₂[p 0 + 10, p 1, p 2] with hq
  show p ∈ endChart 0 '' hairpin ∪ edgeTurn false '' hairpin ↔
    widen.symm q ∈ roundOval
  have hj : joinMap true q = !₂[-p 0, p 1, -p 2] := by
    ext i; fin_cases i <;> simp [joinMap, hq]
  constructor
  · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · have e : q = r := by ext i; fin_cases i <;> simp [hq, endChart_zero]
      exact e ▸ (mem_hairpin_iff_widen hr.1).1 hr
    · have h4 : 4 ≤ q 0 := by simp [hq, edgeTurn]; linarith [hr.1]
      have e : joinMap true q = r := by
        rw [hj]; ext i; fin_cases i <;> simp [edgeTurn]
      exact (joinMap_mem_hairpin_iff_widen true h4).1 (by rwa [e])
  · intro h
    rcases le_total (q 0) 6 with h6 | h6
    · exact .inl ⟨q, (mem_hairpin_iff_widen h6).2 h,
        by ext i; fin_cases i <;> simp [hq, endChart_zero]⟩
    · refine .inr ⟨joinMap true q, (joinMap_mem_hairpin_iff_widen true (by linarith)).2 h, ?_⟩
      rw [hj]; ext i; fin_cases i <;> simp [edgeTurn]

/-- The box around the clasper lies in its neighbourhood. -/
theorem box_subset_region {p : Space3} (h0 : |p 0| ≤ 13) (h1 : |p 1| ≤ 2) (h2 : |p 2| ≤ 2) :
    p ∈ basicClasper.region := by
  obtain ⟨a0, b0⟩ := abs_le.1 h0
  obtain ⟨a1, b1⟩ := abs_le.1 h1
  obtain ⟨a2, b2⟩ := abs_le.1 h2
  rcases le_or_gt (p 0) (-6) with h | h
  · refine .inl (mem_iUnion.2 ⟨(0 : Fin 2), !₂[p 0 + 10, p 1, p 2],
      ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simpa using a1, by simpa using b1⟩,
        by simpa using a2, by simpa using b2⟩, ?_⟩)
    show endChart 0 _ = p
    ext i; fin_cases i <;> simp [endChart_zero]
  · rcases le_or_gt (p 0) 6 with h' | h'
    · refine .inr (mem_iUnion.2 ⟨(0 : Fin 1), p,
        Canon.ClasperModels.mem_edgeRegion.2 ⟨⟨h.le, h'⟩, ⟨a1, b1⟩, a2, b2⟩, rfl⟩)
    · refine .inl (mem_iUnion.2 ⟨(1 : Fin 2), !₂[10 - p 0, p 2, p 1],
        ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simpa using a2, by simpa using b2⟩,
          by simpa using a1, by simpa using b1⟩, ?_⟩)
      show endChart 1 _ = p
      ext i; fin_cases i <;> simp [endChart_one]

/-- The placed exchange fixes what lies outside the neighbourhood of the clasper. -/
theorem placedExchange_eq_self_of_notMem {x : Space3} (hx : x ∉ basicClasper.region) :
    placedExchange x = x := by
  refine ClaspModel.placedExchange_eq_self fun hm => hx ?_
  obtain ⟨v, -, rfl⟩ := hm
  obtain ⟨a, b, c⟩ := place_mem_box v
  exact box_subset_region a.le b.le c.le

/-- Tubes about the two components, inside the neighbourhood and framed by their planes, with the
placed exchange as the map of the surgery on them. -/
theorem exists_basicClasper_gluing : ∃ τ σ : Fin 1 × Bool → Circle × ℂ → Space3,
    IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) τ σ placedExchange ∧
      ∀ i, range (τ i) ⊆ interior basicClasper.region ∧
        coreCircle (τ i) = basicClasper.halfEdgeImage i hairpin ∧
        ∀ z, ∀ t : ℝ, τ i (z, (t : ℂ)) ∈ basicClasper.halfEdgeImage i framingPlane := by
  let U : Set Space3 := {p | |p 0| < 13 ∧ |p 1| < 2 ∧ |p 2| < 2 ∧
    ((p 0 + 10 ∈ Ioo (-3 : ℝ) 6 ∧ 1 / 4 < (p 0 + 10) ^ 2 + p 1 ^ 2) ∨
      (-p 0 ∈ Ioo (-3 : ℝ) 6 ∧ 1 / 4 < p 0 ^ 2 + p 1 ^ 2))}
  have hc : ∀ i : Fin 3, Continuous fun p : Space3 => p i := fun i => by fun_prop
  have hU : IsOpen U := by
    refine (isOpen_lt (hc 0).abs continuous_const).inter ((isOpen_lt (hc 1).abs
      continuous_const).inter ((isOpen_lt (hc 2).abs continuous_const).inter (.union ?_ ?_)))
    · exact (isOpen_Ioo.preimage (by fun_prop : Continuous fun p : Space3 => p 0 + 10)).inter
        (isOpen_lt continuous_const
          (by fun_prop : Continuous fun p : Space3 => (p 0 + 10) ^ 2 + p 1 ^ 2))
    · exact (isOpen_Ioo.preimage (by fun_prop : Continuous fun p : Space3 => -p 0)).inter
        (isOpen_lt continuous_const
          (by fun_prop : Continuous fun p : Space3 => p 0 ^ 2 + p 1 ^ 2))
  have hplane : ∀ p ∈ U, p 2 = 0 →
      p ∈ basicClasper.halfEdgeImage ((0 : Fin 1), false) framingPlane := by
    rintro p ⟨-, h1, -, h⟩ hz
    obtain ⟨a1, b1⟩ := abs_le.1 h1.le
    rw [halfEdgeImage_false]
    rcases h with ⟨⟨a, b⟩, hne⟩ | ⟨⟨a, b⟩, hne⟩
    · exact .inl ⟨!₂[p 0 + 10, p 1, 0], ⟨⟨⟨by simp; linarith, by simp; linarith⟩,
        ⟨by simpa using a1, by simpa using b1⟩, by simp, by simp⟩, by simp, by simpa using hne.le⟩,
        by ext i; fin_cases i <;> simp [endChart_zero, hz]⟩
    · exact .inr ⟨!₂[-p 0, p 1, 0], ⟨⟨⟨by simp; linarith, by simp; linarith⟩,
        ⟨by simpa using a1, by simpa using b1⟩, by simp, by simp⟩, by simp, by simpa using hne.le⟩,
        by ext i; fin_cases i <;> simp [edgeTurn, hz]⟩
  have hsub : leftOval ⊆ U := by
    intro p hp
    rw [← halfEdgeImage_hairpin.1, halfEdgeImage_false] at hp
    obtain ⟨q, hq, e⟩ | ⟨q, hq, e⟩ := hp <;>
      obtain ⟨h0, h1, -⟩ := (⟨neg_three_half_le_of_mem hq, hq.2.1 ▸ profile_le_one _, trivial⟩ :
        -3 / 2 ≤ q 0 ∧ q 1 ^ 2 ≤ 1 ∧ True) <;>
      have hne : 1 / 4 < q 0 ^ 2 + q 1 ^ 2 := (by
        rcases le_or_gt (q 0) (-1) with ha | ha
        · nlinarith [sq_nonneg (q 1)]
        · nlinarith [half_le_profile ha.le, hq.2.1, sq_nonneg (q 0)]) <;>
      have hb : |q 1| < 2 := (by rw [abs_lt]; constructor <;> nlinarith [hq.2.1]) <;>
      subst e
    · simp only [U, mem_ofPred_eq, endChart_zero, Matrix.cons_val,
        Matrix.cons_val_zero, Matrix.cons_val_one, hq.2.2, abs_zero, sub_add_cancel]
      refine ⟨by rw [abs_lt]; constructor <;> linarith [hq.1], hb, by norm_num, ?_⟩
      rcases hq.1.eq_or_lt with h | h
      · exact .inr ⟨⟨by linarith, by linarith⟩, by rw [h]; nlinarith [sq_nonneg (q 1)]⟩
      · exact .inl ⟨⟨by linarith, h⟩, hne⟩
    · simp only [U, mem_ofPred_eq, edgeTurn, Matrix.cons_val,
        Matrix.cons_val_zero, Matrix.cons_val_one, hq.2.2, neg_neg, neg_zero, abs_zero, neg_sq]
      refine ⟨by rw [abs_lt]; constructor <;> linarith [hq.1], hb, by norm_num, ?_⟩
      rcases hq.1.eq_or_lt with h | h
      · exact .inl ⟨⟨by linarith, by linarith⟩, by rw [h]; nlinarith [sq_nonneg (q 1)]⟩
      · exact .inr ⟨⟨by linarith, h⟩, hne⟩
  obtain ⟨τ, σ, hg, hA, hB, rA, rB, hp⟩ := ClaspModel.exists_placed_gluing hU hsub
  have hopen : IsOpen (flipLinear '' U) := flipLinear.toHomeomorph.isOpenMap U hU
  have hin : U ⊆ basicClasper.region := fun p hp => box_subset_region hp.1.le hp.2.1.le hp.2.2.1.le
  have hin' : flipLinear '' U ⊆ basicClasper.region := by
    rintro _ ⟨p, hp, rfl⟩
    rw [flipLinear_apply]
    exact box_subset_region (by simpa using hp.1.le) (by simpa using hp.2.2.1.le)
      (by simpa using hp.2.1.le)
  refine ⟨τ, σ, hg, ?_⟩
  rintro ⟨e, _ | _⟩ <;> obtain rfl : e = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) e 0
  · refine ⟨rA.trans (interior_maximal hin hU), hA.trans halfEdgeImage_hairpin.1.symm,
      fun z t => hplane _ (rA (mem_range_self _)) (hp z t).1⟩
  · refine ⟨rB.trans (interior_maximal hin' hopen), hB.trans halfEdgeImage_hairpin.2.symm,
      fun z t => ?_⟩
    obtain ⟨p, hpU, e⟩ := rB (mem_range_self (z, ((t : ℝ) : ℂ)))
    refine (halfEdgeImage_flip _).symm ▸ ?_
    refine ⟨p, hplane p hpU ?_, e⟩
    have : flipLinear p 1 = 0 := (congrArg (fun r : Space3 => r 1) e).trans (hp z t).2
    simpa [flipLinear_apply] using this

end Canon.ClasperModels
