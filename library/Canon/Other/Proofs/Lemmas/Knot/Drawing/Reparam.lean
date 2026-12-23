import Canon.Other.Proofs.Knot.Diagram.Drawing
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Labels
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Reparam

/-!
# Drawings on reparametrised links

A drawing of a code on a link is one on every renumbered and reparametrised copy, at the same
points of the plane.

## Main results

* `LinkDiagram.Drawing.reparam`, `LinkDiagram.Drawing.crossingPoint_reparam`.
-/

noncomputable section

open Set

namespace Canon

variable {D : LinkDiagram} {L M : Link} {e : Fin L.numComponents ≃ Fin M.numComponents}
  {h : Fin L.numComponents → CircleReparam}

namespace Link

lemma isDoublePoint_iff_exists (p : Fin L.numComponents × ℝ) :
    L.IsDoublePoint p ↔ ∃ q, ¬ SameParam q p ∧ L.shadow q.1 q.2 = L.shadow p.1 p.2 := by
  refine ⟨fun ⟨q, _, hne, he⟩ => ⟨q, hne, he⟩, fun ⟨q, hne, he⟩ =>
    ⟨(q.1, Int.fract q.2), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      fun hs => hne ((L.sameParam_fract' q).symm.trans hs), ?_⟩⟩
  rw [← L.shadow_eq_of_sameParam (L.sameParam_fract' q)]
  exact he

lemma isDoublePoint_moveParam (H : ∀ i t, M.curve (e i) ((h i).toFun t) = L.curve i t)
    (p : Fin L.numComponents × ℝ) : M.IsDoublePoint (moveParam e h p) ↔ L.IsDoublePoint p := by
  simp only [isDoublePoint_iff_exists]
  constructor
  · rintro ⟨q, hne, he⟩
    obtain ⟨q, rfl⟩ := moveParam_surjective (e := e) (h := h) q
    exact ⟨q, fun hs => hne ((sameParam_moveParam _ _).2 hs),
      by simpa only [shadow_moveParam H] using he⟩
  · rintro ⟨q, hne, he⟩
    exact ⟨moveParam e h q, fun hs => hne ((sameParam_moveParam _ _).1 hs),
      by simpa only [shadow_moveParam H] using he⟩

/-- The copy of a parameter, taken modulo one. -/
lemma sameParam_fract_moveParam (p : Fin L.numComponents × ℝ) :
    SameParam (e p.1, Int.fract ((h p.1).toFun p.2)) (moveParam e h p) :=
  M.sameParam_fract' (moveParam e h p)

end Link

namespace LinkDiagram.Drawing

/-- The same drawing on a renumbered and reparametrised copy of the link. -/
def reparam (V : D.Drawing L) (H : ∀ i t, M.curve (e i) ((h i).toFun t) = L.curve i t) :
    D.Drawing M where
  generic := Link.IsGeneric.of_reparam H V.generic
  strand x := (e (V.strand x).1, Int.fract ((h (V.strand x).1).toFun (V.strand x).2))
  injective x y hxy := by
    obtain ⟨h₁, k, hk⟩ := (Link.sameParam_moveParam (e := e) (h := h) (V.strand x) (V.strand y)).1
      ((Link.sameParam_fract_moveParam _).symm.trans
        ((congrArg (SameParam · (Link.moveParam e h (V.strand y))) hxy).mpr
          (Link.sameParam_fract_moveParam (V.strand y))))
    have h₀ := Link.sub_eq_zero_of_mem_Ico ((V.mem_range _).1 ⟨_, rfl⟩).1
      ((V.mem_range _).1 ⟨_, rfl⟩).1 hk
    exact V.injective (Prod.ext h₁ (by rw [hk, h₀]; simp))
  mem_range p := by
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
      dsimp only
      rw [← Int.self_sub_floor, sub_eq_add_neg, ← Int.cast_neg,
        Link.isDoublePoint_iff_of_eq_add_int]
      exact (Link.isDoublePoint_moveParam H _).2 ((V.mem_range _).1 ⟨x, rfl⟩).2
    · rintro ⟨hI, hp⟩
      obtain ⟨⟨i, t⟩, rfl⟩ := Link.moveParam_surjective (e := e) (h := h) p
      rw [Link.isDoublePoint_moveParam H] at hp
      obtain ⟨x, hx⟩ := (V.mem_range (i, Int.fract t)).2
        ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, by
          rwa [← Int.self_sub_floor, sub_eq_add_neg, ← Int.cast_neg,
            Link.isDoublePoint_iff_of_eq_add_int]⟩
      refine ⟨x, ?_⟩
      simp only [hx, Link.moveParam]
      refine Prod.ext rfl ?_
      show Int.fract ((h i).toFun (Int.fract t)) = _
      rw [← Int.self_sub_floor t, sub_eq_add_neg t, ← Int.cast_neg, CircleReparam.map_add_int,
        Int.fract_add_intCast]
      exact Int.fract_eq_self.2 hI
  meets c := by
    have hc : ∀ x, M.shadow (e (V.strand x).1)
        (Int.fract ((h (V.strand x).1).toFun (V.strand x).2)) =
          L.shadow (V.strand x).1 (V.strand x).2 := fun x =>
      (M.shadow_eq_of_sameParam (Link.sameParam_fract_moveParam (V.strand x)).symm).trans
        (Link.shadow_moveParam H _)
    simpa only [hc] using V.meets c
  higher c := by
    have hc : ∀ x, M.curve (e (V.strand x).1)
        (Int.fract ((h (V.strand x).1).toFun (V.strand x).2)) =
          L.curve (V.strand x).1 (V.strand x).2 := fun x =>
      (M.curve_eq_of_sameParam (Link.sameParam_fract_moveParam (V.strand x)).symm).trans
        (Link.curve_moveParam H _)
    simpa only [hc] using V.higher c
  positive c := by
    have hd : ∀ x, deriv (L.shadow (V.strand x).1) (V.strand x).2 =
        deriv (h (V.strand x).1).toFun (V.strand x).2 • deriv (M.shadow (e (V.strand x).1))
          (Int.fract ((h (V.strand x).1).toFun (V.strand x).2)) := fun x => by
      rw [Link.deriv_shadow_moveParam H,
        M.deriv_shadow_eq_of_sameParam (Link.sameParam_fract_moveParam (V.strand x))]
    rw [V.positive, hd, hd, Link.planeCross_smul,
      mul_pos_iff_of_pos_left (mul_pos ((h _).deriv_pos _) ((h _).deriv_pos _))]
  next c b := by
    obtain ⟨c', b', he, h₁, δ, hδ, hδ₁, ⟨k, hk⟩, hno⟩ := V.next c b
    set g := h (V.strand (c, b)).1
    set s := (V.strand (c, b)).2
    refine ⟨c', b', he, by simp only [h₁], g.toFun (s + δ) - g.toFun s,
      sub_pos.2 (g.strictMono (by linarith)), ?_, ?_, fun u hu => ?_⟩
    · have := g.strictMono.monotone (show s + δ ≤ s + 1 by linarith)
      rw [g.map_add_one] at this
      linarith
    · refine ⟨⌊g.toFun (V.strand (c', b')).2⌋ - ⌊g.toFun s⌋ + k, ?_⟩
      simp only [h₁]
      rw [hk, g.map_add_int, Int.fract, Int.fract]
      push_cast
      ring
    · obtain ⟨v, hv⟩ := g.surjective (u + ⌊g.toFun s⌋)
      have hu₁ : g.toFun s < g.toFun v := by
        have := hu.1; rw [Int.fract] at this; linarith
      have hu₂ : g.toFun v < g.toFun (s + δ) := by
        have := hu.2; rw [Int.fract] at this; linarith
      intro hd
      refine hno v ⟨g.strictMono.lt_iff_lt.1 hu₁, g.strictMono.lt_iff_lt.1 hu₂⟩ ?_
      rw [← Link.isDoublePoint_moveParam H, Link.moveParam]
      show M.IsDoublePoint (_, g.toFun v)
      rw [hv, Link.isDoublePoint_iff_of_eq_add_int]
      exact hd
  free := by
    rw [V.free]
    exact Nat.card_congr (e.subtypeEquiv fun i => by simp)
  freeCircle := V.freeCircle.trans (e.subtypeEquiv fun i => by simp)

theorem crossingPoint_reparam (V : D.Drawing L)
    (H : ∀ i t, M.curve (e i) ((h i).toFun t) = L.curve i t) (c : Fin D.numCrossings) :
    (V.reparam H).crossingPoint c = V.crossingPoint c :=
  (M.shadow_eq_of_sameParam (Link.sameParam_fract_moveParam _).symm).trans
    (Link.shadow_moveParam H _)

end LinkDiagram.Drawing

end Canon
