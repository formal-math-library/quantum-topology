import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Faces.Labelled
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Graphs.Drawing

/-!
# The corners of a drawing and the types

The corner after a position round a point of the dual knot is a strip over the gap of the knot
after the position's label: over a point of the gap its angle is one of the roots. So regions of
the drawing on the dual level that stand for faces of the trace do not represent all periodic
types.

## Main definitions

* `Canon.GordonLuecke.SurgeryPair.GoodLevels.Drawing.cornerGap`
* `Canon.GordonLuecke.SurgeryPair.GoodLevels.Drawing.cornerAngle`

## Main results

* `Canon.GordonLuecke.SurgeryPair.GoodLevels.Drawing.exists_periodic_type_not_uniform`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke

namespace CircleLift

variable {Z : Finset Circle} {a : ℤ → ℝ} (h : CircleLift Z a) [NeZero Z.card]
include h

/-- The open arcs after the angles of the points are disjoint. -/
theorem pairwise_disjoint_gaps : Pairwise fun i k : ZMod Z.card =>
    Disjoint (Circle.exp '' Ioo (a i.val) (a (i.val + 1)))
      (Circle.exp '' Ioo (a k.val) (a (k.val + 1))) := by
  intro i k hik
  show Disjoint _ _
  rw [disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
  obtain ⟨l, rfl⟩ := Circle.exp_eq_exp.1 e
  have h1 := h.add_mul_card i.val l
  have h2 := h.add_mul_card (i.val + 1) l
  have h3 := h.strictMono.lt_iff_lt.1 (show a k.val < a (i.val + 1 + l * Z.card) by
    linarith [ht.1, hs.2])
  have h4 := h.strictMono.lt_iff_lt.1 (show a (i.val + l * Z.card) < a (k.val + 1) by
    linarith [ht.2, hs.1])
  have he : (k.val : ℤ) = i.val + l * Z.card := by omega
  apply hik
  have := congrArg (fun z : ℤ => (z : ZMod Z.card)) he
  simpa [eq_comm] using this

/-- The open arcs after the angles of the points fill the rest of the circle. -/
theorem exists_mem_gap {u : Circle} (hu : u ∉ Z) :
    ∃ i : ZMod Z.card, u ∈ Circle.exp '' Ioo (a i.val) (a (i.val + 1)) := by
  have hp : (0 : ℤ) < Z.card := mod_cast h.card_pos
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain ⟨t, ht⟩ : ∃ t : ℕ, |s - a 0| ≤ t * (2 * π) := by
    obtain ⟨t, ht⟩ := exists_nat_ge (|s - a 0| / (2 * π))
    exact ⟨t, (div_le_iff₀ Real.two_pi_pos).1 ht⟩
  have h1 := h.add_mul_card 0 (-(t : ℤ))
  have h2 := h.add_mul_card 0 (t : ℤ)
  push_cast at h1 h2
  obtain ⟨j, hj, hmax⟩ := Int.exists_greatest_of_bdd (P := fun j => a j ≤ s)
    ⟨0 + (t : ℤ) * Z.card, fun z hz => not_lt.1 fun hlt => by
      linarith [h.strictMono hlt, (abs_le.1 ht).2]⟩
    ⟨0 + -(t : ℤ) * Z.card, by linarith [(abs_le.1 ht).1]⟩
  have hlt : s < a (j + 1) := not_le.1 fun hle => by have := hmax _ hle; omega
  have hne : a j ≠ s := fun e => hu (e ▸ h.mem j)
  refine ⟨(j : ZMod Z.card), s - (j / Z.card : ℤ) * (2 * π), ?_, ?_⟩
  · have hm : ((j : ZMod Z.card).val : ℤ) = j + -(j / Z.card) * Z.card := by
      rw [ZMod.val_intCast, Int.emod_def]; ring
    rw [hm, show j + -(j / Z.card) * Z.card + 1 = (j + 1) + -(j / Z.card) * Z.card by ring,
      h.add_mul_card, h.add_mul_card]
    push_cast
    exact ⟨by linarith [lt_of_le_of_ne hj hne], by linarith⟩
  · rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one]

end CircleLift

namespace SurgeryPair.GoodLevels.Drawing

variable {S : SurgeryPair} {L : S.GoodLevels} (D : L.Drawing)

/-- The open interval of angles of the knot's gap after a label. -/
def cornerGap (l : ZMod L.level.points.card) : Set ℝ :=
  Ioo (D.knotAngle l.val) (D.knotAngle (l.val + 1))

/-- The angle, round a point of the dual knot, of the corner after a position over a point of its
gap. -/
def cornerAngle (d : GraphDart (ZMod L.dualLevel.points.card)
    (S.framing.natAbs * L.level.points.card)) (s : ℝ) : ℝ :=
  (D.knotAngle d.2.val -
    (D.knotAngle (windingLabel _ _ d.2).val + D.dualAngle d.1.val - s)) / S.framing

theorem exp_cornerAngle (d : GraphDart (ZMod L.dualLevel.points.card)
    (S.framing.natAbs * L.level.points.card)) (s : ℝ) :
    Circle.exp (D.cornerAngle d s) ^ S.framing * Circle.exp (D.dualAngle d.1.val) =
      Circle.exp s := by
  have he : Circle.exp (D.knotAngle d.2.val) =
      Circle.exp (D.knotAngle (windingLabel _ _ d.2).val) := by
    rw [D.knot_lift.exp_eq_iff, windingLabel_eq]
    simp
  rw [cornerAngle, ← Circle.exp_intCast_mul,
    mul_div_cancel₀ _ (Int.cast_ne_zero.2 S.framing_ne_zero), Circle.exp_sub, he,
    ← Circle.exp_sub, ← Circle.exp_add]
  congr 1
  ring

/-- Over a point of a gap every root is at a corner. -/
theorem exists_cornerAngle_eq (i : ZMod L.dualLevel.points.card) (l : ZMod L.level.points.card)
    {s θ : ℝ}
    (h : Circle.exp θ ^ S.framing * Circle.exp (D.dualAngle i.val) = Circle.exp s) :
    ∃ d : GraphDart (ZMod L.dualLevel.points.card) (S.framing.natAbs * L.level.points.card),
      d.1 = i ∧ windingLabel _ _ d.2 = l ∧
      Circle.exp (D.cornerAngle d s) = Circle.exp θ := by
  set c := D.knotAngle l.val + D.dualAngle i.val - s
  have hc : Circle.exp c * Circle.exp θ ^ S.framing = Circle.exp (D.knotAngle l.val) := by
    rw [Circle.exp_sub, Circle.exp_add, ← h, div_mul_eq_mul_div, div_eq_iff_eq_mul]
    ac_rfl
  obtain ⟨j, hj⟩ := D.knot_lift.exists_windingPoint_eq S.framing_ne_zero c
    (u := Circle.exp θ) (hc ▸ D.knot_lift.mem _)
  have hjl : windingLabel _ _ (j : ZMod (S.framing.natAbs * L.level.points.card)) = l := by
    have := exp_mul_windingPoint_zpow D.knotAngle S.framing_ne_zero c j
    rw [hj, hc, D.knot_lift.exp_eq_iff] at this
    rw [map_intCast]
    simpa [eq_comm] using this
  refine ⟨(i, j), rfl, hjl, ?_⟩
  rw [← hj, cornerAngle, hjl]
  exact (D.knot_lift.windingPoint_eq_iff S.framing_ne_zero c).2 (by simp)

/-- Two corners over a point of one gap have different angles. -/
theorem cornerAngle_injective {d d' : GraphDart (ZMod L.dualLevel.points.card)
    (S.framing.natAbs * L.level.points.card)} {s : ℝ}
    (hl : windingLabel _ _ d.2 = windingLabel _ _ d'.2)
    (he : Circle.exp (D.cornerAngle d s) = Circle.exp (D.cornerAngle d' s)) : d = d' := by
  have h1 := D.exp_cornerAngle d s
  rw [← D.exp_cornerAngle d' s, he, mul_left_cancel_iff, D.dual_lift.exp_eq_iff] at h1
  have hfst : d.1 = d'.1 := by simpa using h1
  rw [cornerAngle, cornerAngle, hl, hfst] at he
  have h2 := (D.knot_lift.windingPoint_eq_iff S.framing_ne_zero _).1 he
  exact Prod.ext hfst (by simpa using h2)

/-- **The drawing on the dual level does not represent all periodic types.** If its regions stand
for faces of the trace that meet only in the level of the knot and contain their corners, and the
corners of each disc region, at least two, are joined in its face off that level, then some
periodic type is uniform on no region. -/
theorem exists_periodic_type_not_uniform {G : Type*} [Fintype G]
    {kept : Finset (GraphDart (ZMod L.dualLevel.points.card)
      (S.framing.natAbs * L.level.points.card))}
    (R : D.dualMap.Regions kept G) (Face : G → Set SphereThree)
    (hsub : ∀ x, Face x ⊆ (coreCircle S.tube)ᶜ ∩ {p | L.dualLevel.side (S.map p) = 0})
    (hclosed : ∀ x, IsClosed (Face x ∪ coreCircle S.tube))
    (hcover : (coreCircle S.tube)ᶜ ∩ {p | L.dualLevel.side (S.map p) = 0} ⊆ ⋃ x, Face x)
    (hmeet : Pairwise fun x y => Face x ∩ Face y ⊆ {p | L.level.side p = 0})
    (hstrip : ∀ d, ∀ s ∈ D.cornerGap (windingLabel _ _ d.2), ∀ r ∈ Ioo (0 : ℝ) 1,
      S.tube (Circle.exp s, (r : ℂ) * Circle.exp (D.cornerAngle d s)) ∈ Face (R.region d))
    (hjoin : ∀ x, R.euler x = 1 → ∃ A, IsPreconnected A ∧ A ⊆ Face x \ {p | L.level.side p = 0} ∧
      ∀ d, R.region d = x → ∃ s ∈ D.cornerGap (windingLabel _ _ d.2), ∃ r ∈ Ioo (0 : ℝ) 1,
        S.tube (Circle.exp s, (r : ℂ) * Circle.exp (D.cornerAngle d s)) ∈ A)
    (htwo : ∀ x, R.euler x = 1 → ∃ d d', d ≠ d' ∧ R.region d = x ∧ R.region d' = x) :
    ∃ τ, Function.Periodic τ D.paired.shift ∧ ∀ x, ¬ R.Uniform τ x := by
  have hvbij : Function.Bijective fun i : ZMod L.dualLevel.points.card =>
      (⟨Circle.exp (D.dualAngle i.val), D.dual_lift.mem _⟩ : L.dualLevel.points) := by
    refine ⟨fun i k e => by simpa [D.dual_lift.exp_eq_iff] using congrArg Subtype.val e,
      fun ⟨v, hv⟩ => ?_⟩
    obtain ⟨j, rfl⟩ := D.dual_lift.range_exp.symm.subset hv
    exact ⟨j, Subtype.ext (D.dual_lift.exp_eq_iff.2 (by simp))⟩
  refine L.exists_periodic_type_not_uniform R (Equiv.ofBijective _ hvbij) (fun i k => ?_)
    (fun l : ZMod L.level.points.card => D.knotAngle l.val) (fun l => D.knotAngle (l.val + 1))
    (fun l => ⟨D.knot_lift.strictMono (lt_add_one _), D.knot_lift.succ_le_add_two_pi _⟩)
    D.knot_lift.pairwise_disjoint_gaps
    (fun l s hs => D.knot_lift.notMem_of_mem_Ioo hs) (fun u hu => D.knot_lift.exists_mem_gap hu)
    (windingLabel _ _) (periodic_windingLabel _ _) D.cornerAngle
    (fun d => ?_) (fun d s _ => D.exp_cornerAngle d s) (fun l i θ hθ => ?_)
    (fun d d' hg he => ?_) Face hsub hclosed hcover hmeet hstrip hjoin
    htwo
  · show (D.dualSign i = D.dualSign k) ↔ L.dualLevel.crossingSign (Circle.exp (D.dualAngle i.val)) =
      L.dualLevel.crossingSign (Circle.exp (D.dualAngle k.val))
    rw [← D.dualSide_eq_iff, dualSign, dualSign]
    cases D.dualSide i <;> cases D.dualSide k <;> cases decide (0 < S.framing) <;> simp
  · unfold cornerAngle
    exact Continuous.continuousOn (by fun_prop)
  · obtain ⟨d, -, hd, he⟩ := D.exists_cornerAngle_eq i l hθ
    exact ⟨d, hd, he⟩
  · simp only [hg] at he
    exact D.cornerAngle_injective hg he

end SurgeryPair.GoodLevels.Drawing

end Canon.GordonLuecke
