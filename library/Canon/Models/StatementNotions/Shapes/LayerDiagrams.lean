/-
The diagrams of moving strands with born annuli.
-/
import Canon.Models.StatementNotions.Shapes.Graphs
import Canon.Models.StatementNotions.Shapes.Stack
import Canon.Models.StatementNotions.Shapes.StraightEnds

/-!
# Layers

Strands that move without meeting, below the real axis or on it, keep off the arcs of born annuli,
and arcs born one after the other along a component are disjoint.  So moving strands alone, with
one born annulus or with two, have diagrams; those of moving strands alone over the radii from
`1/2` are braid cobordisms.

## Main results

* `Lasagna.Shape.exists_bornLayer`, `exists_twoBornLayer`.
* `Lasagna.Shape.isBraid_of_hasShape`: the braid cobordism.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace Lasagna.Shape

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} (T : Knot.Tube L)
  (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m)

/-- The arc lies above the real axis but for its ends. -/
theorem bornArc_eq_end {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (him : (bornArc k i s).im ≤ 0) :
    s = 0 ∨ s = 1 := by
  by_contra h
  push Not at h
  have hsin : 0 < Real.sin (Real.pi * s) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (hs.1.lt_of_ne (Ne.symm h.1)))
    (by nlinarith [Real.pi_pos, hs.2.lt_of_ne h.2])
  have e : (bornArc k i s).im =
      ((1 - s) * copyRadius (k.1 i) + s * copyRadius (k.2 i)) * Real.sin (Real.pi * s) := by
    simp [bornArc, Complex.exp_im]
  linarith [mul_pos (arcRadius_pos k i hs) hsin, e ▸ him]

/-- A point on or below the axis off the new places is off the arc. -/
theorem bornArc_ne_of_im {z : ℂ} (him : z.im ≤ 0) (h0 : z ≠ (Strand.newPos k i).point)
    (h1 : z ≠ (Strand.newNeg k i).point) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    bornArc k i s ≠ z := by
  intro e
  rcases bornArc_eq_end k i hs (e ▸ him) with rfl | rfl
  · exact h0 (e.symm.trans (bornArc_ends k i).1)
  · exact h1 (e.symm.trans (bornArc_ends k i).2)

/-- The places of the strands are real. -/
theorem point_im (a : Strand k) : a.point.im = 0 := by
  obtain ⟨j, x | x⟩ := a <;> simp [Strand.point]

/-- An old strand is off the arc. -/
theorem bornArc_ne_point (a : Strand k) (ha : a.1 = i) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    bornArc k i s ≠ a.point := by
  refine bornArc_ne_of_im k i (point_im k a).le ?_ ?_ hs
  · rw [← (bornArc_ends k i).1]; exact (point_ne_bornArc k i a ha).1
  · rw [← (bornArc_ends k i).2]; exact (point_ne_bornArc k i a ha).2

/-- The radii of the copies grow. -/
theorem copyRadius_lt_succ (n : ℕ) : copyRadius n < copyRadius (n + 1) := by
  rw [copyRadius, copyRadius, div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

/-- Arcs born one after the other along one component are disjoint. -/
theorem bornArc_ne_addPair {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    bornArc k i s ≠ bornArc (addPair k i) i t := by
  intro h
  set a := (1 - s) * copyRadius (k.1 i) + s * copyRadius (k.2 i)
  set b := (1 - t) * copyRadius ((addPair k i).1 i) + t * copyRadius ((addPair k i).2 i)
  have ha : 0 < a := arcRadius_pos k i hs
  have hb : 0 < b := arcRadius_pos (addPair k i) i ht
  have hn : ‖bornArc k i s‖ = a ∧ ‖bornArc (addPair k i) i t‖ = b := by
    constructor <;> rw [bornArc, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
      mul_one]
    exacts [Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
  have hab : a = b := by rw [← hn.1, ← hn.2, h]
  have hre : ∀ (l : (Fin m → ℕ) × (Fin m → ℕ)) (u : ℝ), (bornArc l i u).re =
      ((1 - u) * copyRadius (l.1 i) + u * copyRadius (l.2 i)) * Real.cos (Real.pi * u) :=
    fun l u => by simp [bornArc, Complex.exp_re]
  have hcos : Real.cos (Real.pi * s) = Real.cos (Real.pi * t) := by
    have e := congrArg Complex.re h
    rw [hre, hre] at e
    change a * _ = b * _ at e
    rw [← hab] at e
    exact mul_left_cancel₀ ha.ne' e
  have hst : s = t := mul_left_cancel₀ Real.pi_pos.ne' (Real.injOn_cos
    ⟨mul_nonneg Real.pi_pos.le hs.1, mul_le_of_le_one_right Real.pi_pos.le hs.2⟩
    ⟨mul_nonneg Real.pi_pos.le ht.1, mul_le_of_le_one_right Real.pi_pos.le ht.2⟩ hcos)
  subst hst
  have e1 : (addPair k i).1 i = k.1 i + 1 ∧ (addPair k i).2 i = k.2 i + 1 := by simp [addPair]
  simp only [a, b, e1.1, e1.2] at hab
  have h1 := copyRadius_lt_succ (k.1 i)
  have h2 := copyRadius_lt_succ (k.2 i)
  rcases lt_or_eq_of_le hs.2 with hlt | rfl
  · nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 h1), mul_nonneg hs.1 (sub_pos.2 h2).le]
  · simp only [sub_self, zero_mul, one_mul, zero_add] at hab
    exact h2.ne hab

/-- A born annulus does not see the pairs along other components. -/
theorem bornShape_addPair_of_ne {j : Fin m} (h : i ≠ j) (ε c : ℝ) :
    bornShape (addPair k j) i ε c = bornShape k i ε c := by
  have e : bornArc (addPair k j) i = bornArc k i := funext fun s => by
    simp [bornArc, addPair, Pi.single_eq_of_ne h]
  show arc i (fun u => (c * bornHeight (1 - u), bornArc (addPair k j) i (bornTime ε (1 - u))))
    (bornInterval c) = _
  rw [e]
  rfl

variable {k} {i}

variable (k i)

/-- **The layer of a born annulus** beside moving strands on or below the axis. -/
theorem exists_bornLayer {r ε c : ℝ} (hr : 0 < r) (hε : 0 < ε) (hε' : ε < 1 / 4) (hc1 : c ≤ 1)
    (hrc : r < 3 / 4 * c) (w : Strand k → ℝ → ℂ) (hw : ∀ a, ContDiff ℝ ∞ (w a))
    (σ : Strand k → Strand k) (hσ : ∀ a, (σ a).1 = a.1 ∧ (σ a).direction = a.direction)
    (hσs : Function.Surjective σ)
    (hw0 : ∀ a, w a r = a.point) (hw1 : ∀ a, w a 1 = (σ a).point)
    (hwinj : ∀ a b, ∀ ρ ∈ Icc r 1, a.1 = b.1 → w a ρ = w b ρ → a = b)
    (hoff : ∀ a, a.1 = i → ∀ ρ ∈ Icc r 1, ∀ s ∈ Icc (0 : ℝ) 1, bornArc k i s ≠ w a ρ) :
    ∃ D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k i)),
      (∀ x, (D.ball ()).toFun x = r • x) ∧
      D.surface.HasShape T (strands k w (Icc r 1) ∪ bornShape k i ε c) := by
  have hc : 0 < c := by linarith
  obtain ⟨hp, he⟩ := isProfile_born (k := k) (l := addPair k i) (β := Unit) (r := r) (ε := ε)
    (by linarith) hε hε' w hw (fun a => Strand.old i (σ a))
    (fun a => ⟨(Strand.old_spec k i _).1.trans (hσ a).1,
      (Strand.old_spec k i _).2.2.trans (hσ a).2⟩) hw0
    (fun a => (hw1 a).trans (Strand.old_spec k i _).2.1.symm) hwinj (fun _ => k) (fun _ => i)
    (fun _ => c) (fun _ => ⟨hc, hc1, hrc⟩) (fun a _ => hoff a) (fun _ _ h => absurd rfl h)
    (fun _ => Strand.newPos k i) (fun _ => Strand.newNeg k i)
    (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun a => by
      rcases Strand.old_or_new k i a with ⟨b, rfl⟩ | h
      · obtain ⟨b', rfl⟩ := hσs b
        exact .inl ⟨b', rfl⟩
      · exact .inr ⟨(), h⟩)
  obtain ⟨D, hb, hS⟩ := hp.exists_diagram T ⟨hr, by linarith⟩
  rw [he, iUnion_const] at hS
  exact ⟨D, hb, hS⟩

/-- **The layer of two annuli born one after the other** beside constant strands. -/
theorem exists_twoBornLayer (j : Fin m) {r ε c c' : ℝ} (hr : 0 < r) (hε : 0 < ε) (hε' : ε < 1 / 4)
    (hc1 : c ≤ 1) (hrc : r < 3 / 4 * c) (hc1' : c' ≤ 1) (hrc' : r < 3 / 4 * c') :
    ∃ D : Diagram (fun _ : Unit => cable T k) (cable T (addPair (addPair k i) j)),
      (∀ x, (D.ball ()).toFun x = r • x) ∧
      D.surface.HasShape T (strands k (constPath k) (Icc r 1) ∪
        (bornShape k i ε c ∪ bornShape (addPair k i) j ε c')) := by
  have hc : 0 < c := by linarith
  have hc' : 0 < c' := by linarith
  let base : Bool → (Fin m → ℕ) × (Fin m → ℕ) := fun b => cond b (addPair k i) k
  let comp : Bool → Fin m := fun b => cond b j i
  let scales : Bool → ℝ := fun b => cond b c' c
  let pos : Bool → Strand (addPair (addPair k i) j) := fun b =>
    cond b (Strand.newPos (addPair k i) j) (Strand.old j (Strand.newPos k i))
  let neg : Bool → Strand (addPair (addPair k i) j) := fun b =>
    cond b (Strand.newNeg (addPair k i) j) (Strand.old j (Strand.newNeg k i))
  have hspec := fun a => Strand.old_spec (addPair k i) j (Strand.old i a)
  obtain ⟨hp, he⟩ := isProfile_born (k := k) (l := addPair (addPair k i) j) (β := Bool) (r := r)
    (ε := ε) (by linarith) hε hε' (constPath k) (fun a => contDiff_const)
    (fun a => Strand.old j (Strand.old i a))
    (fun a => ⟨(hspec a).1.trans (Strand.old_spec k i a).1,
      (hspec a).2.2.trans (Strand.old_spec k i a).2.2⟩) (fun a => rfl)
    (fun a => ((hspec a).2.1.trans (Strand.old_spec k i a).2.1).symm)
    (fun a b ρ _ h e => Strand.point_injective h e) base comp scales
    (fun b => by cases b <;> exact ⟨by assumption, by assumption, by assumption⟩)
    (fun a b h ρ _ s hs => by
      cases b with
      | false => exact bornArc_ne_point k i a h hs
      | true =>
        exact ((Strand.old_spec k i a).2.1 ▸
          bornArc_ne_point (addPair k i) j (Strand.old i a)
            ((Strand.old_spec k i a).1.trans h) hs :))
    (fun a b hab hij s hs t ht => by
      cases a <;> cases b
      · exact absurd rfl hab
      · change i = j at hij
        subst hij
        exact bornArc_ne_addPair k i hs ht
      · change j = i at hij
        subst hij
        exact fun e => bornArc_ne_addPair k j ht hs e.symm
      · exact absurd rfl hab)
    pos neg
    (fun b => by
      cases b
      · exact ⟨rfl, (Strand.old_spec (addPair k i) j (Strand.newPos k i)).2.1,
          (Strand.old_spec (addPair k i) j (Strand.newPos k i)).2.2⟩
      · exact ⟨rfl, rfl, rfl⟩)
    (fun b => by
      cases b
      · exact ⟨rfl, (Strand.old_spec (addPair k i) j (Strand.newNeg k i)).2.1,
          (Strand.old_spec (addPair k i) j (Strand.newNeg k i)).2.2⟩
      · exact ⟨rfl, rfl, rfl⟩)
    (fun a => by
      rcases Strand.old_or_new (addPair k i) j a with ⟨b, rfl⟩ | h
      · rcases Strand.old_or_new k i b with ⟨b', rfl⟩ | rfl | rfl
        · exact .inl ⟨b', rfl⟩
        · exact .inr ⟨false, .inl rfl⟩
        · exact .inr ⟨false, .inr rfl⟩
      · exact .inr ⟨true, h⟩)
  obtain ⟨D, hb, hS⟩ := hp.exists_diagram T ⟨hr, by linarith⟩
  have hU : (⋃ b, bornShape (base b) (comp b) ε (scales b)) =
      bornShape k i ε c ∪ bornShape (addPair k i) j ε c' := by
    ext q
    simp [base, comp, scales]
  rw [he, hU] at hS
  exact ⟨D, hb, hS⟩

variable {k} {i}

/-- The direction of a strand squares to one. -/
theorem direction_mul_self (a : Strand k) : a.direction * a.direction = 1 := by
  rcases a.direction_eq with h | h <;> simp [h]

/-- **Moving strands from radius `1/2` are a braid cobordism.** -/
theorem isBraid_of_hasShape (b : CableBraid k) {E : Diagram (fun _ : Unit => cable T k) (cable T k)}
    (hb : ∀ x, (E.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hS : E.surface.HasShape T (strands k b.path (Icc (1 / 2) 1))) : E.IsBraid T b := by
  refine ⟨fun p _ => hb p, ?_, ?_⟩
  · rw [hS.carrier_eq, carrier_strands]
    rfl
  · rw [hS.normal_eq, normal_strands]
    rfl

end Lasagna.Shape

end
