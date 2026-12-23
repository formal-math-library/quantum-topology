/-
Braids of graphs over the height: framed tangles whose arcs are graphs of plane curves over the
height, run at constant vertical speed, with horizontal framings given by their angles.
-/
import Canon.Lemmas.Tangle.MorseWordStandard
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Lemmas.Tangle.FramedIsotopy
import Canon.Lemmas.Tangle.TransversalEnds

/-!
# Braids of graphs over the height

A *braid of graphs* in the box of width `W` and height `H` is given by plane curves
`P i : ℝ → ℝ × ℝ`, one for each strand: at the height `z` the `i`-th strand passes through the
point `((P i z).1, (P i z).2, z)`. Its framing is horizontal and is given by an angle `θ i z`:
the framing vector of the `i`-th strand at the height `z` is `(sin (θ i z), -cos (θ i z), 0)`,
the vector `(0, -1, 0)` of the blackboard framing turned by the angle `θ i z` towards the
`x`-axis. Each strand is run upwards or downwards at the constant vertical speed `H`.

* `TangleB.IsGraphBraid W H P`: the curves `P` are the strands of a braid of graphs.
* `TangleB.IsGraphFraming H θ`: the angles `θ` give a framing of a braid of graphs.
* `FramedTangleB.graphBraid h hθ d`: the framed tangle, where `d i` says that the `i`-th strand
  is run downwards.
* `TangleB.IsGraphBraid.mem_jets_tangle`, `TangleB.IsGraphBraid.mem_carrier_tangle`: its points
  and velocities.
* `FramedTangleB.graphBraid_isBlackboard`: the angle zero gives the blackboard framing.
-/

open Set
open scoped ContDiff

namespace TangleB

namespace Curve

/-- The graph of the plane curve `p` over the height, run upwards through a box of height `H`
at constant vertical speed: at the time `t` it passes through the point over `p (H * t)` at the
height `H * t`. -/
def graphStrand (H : ℝ) (p : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  ((p (H * t)).1, (p (H * t)).2, H * t)

/-- The graph of a smooth plane curve is smooth. -/
theorem graphStrand_contDiff (H : ℝ) {p : ℝ → ℝ × ℝ} (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (graphStrand H p) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => p (H * t) := hp.comp (contDiff_const.mul contDiff_id)
  exact (contDiff_fst.comp h).prodMk ((contDiff_snd.comp h).prodMk (contDiff_const.mul contDiff_id))

/-- The velocity of the graph of a plane curve. -/
theorem graphStrand_hasDerivAt (H : ℝ) {p : ℝ → ℝ × ℝ} (hp : Differentiable ℝ p) (t : ℝ) :
    HasDerivAt (graphStrand H p)
      (H • ((deriv p (H * t)).1, (deriv p (H * t)).2, (1 : ℝ))) t := by
  have h1 : HasDerivAt (fun t : ℝ => H * t) H t := by
    simpa using (hasDerivAt_id t).const_mul H
  have h2 : HasDerivAt (fun t : ℝ => p (H * t)) (H • deriv p (H * t)) t :=
    (hp (H * t)).hasDerivAt.scomp t h1
  have h3 := h2.fst.prodMk (h2.snd.prodMk h1)
  have e : H • ((deriv p (H * t)).1, (deriv p (H * t)).2, (1 : ℝ)) =
      ((H • deriv p (H * t)).1, (H • deriv p (H * t)).2, H) := by
    simp
  rw [e]
  exact h3

/-- The velocity of the graph of a plane curve. -/
theorem deriv_graphStrand (H : ℝ) {p : ℝ → ℝ × ℝ} (hp : Differentiable ℝ p) (t : ℝ) :
    deriv (graphStrand H p) t = H • ((deriv p (H * t)).1, (deriv p (H * t)).2, (1 : ℝ)) :=
  (graphStrand_hasDerivAt H hp t).deriv

end Curve

variable {n : ℕ}

/-- The plane curves `P i` are the strands of a braid of graphs in the box of width `W` and
height `H`: they are smooth, at every height from `0` to `H` they pass through pairwise
different points of the open rectangle `(0, W) × (-1, 1)`, and at the heights `0` and `H` they
lie on the line `y = 0`. -/
structure IsGraphBraid (W H : ℝ) (P : Fin n → ℝ → ℝ × ℝ) : Prop where
  width_pos : 0 < W
  height_pos : 0 < H
  contDiff : ∀ i, ContDiff ℝ ∞ (P i)
  mem : ∀ i, ∀ z ∈ Icc (0 : ℝ) H,
    0 < (P i z).1 ∧ (P i z).1 < W ∧ -1 < (P i z).2 ∧ (P i z).2 < 1
  bot : ∀ i, (P i 0).2 = 0
  top : ∀ i, (P i H).2 = 0
  inj : ∀ i j, ∀ z ∈ Icc (0 : ℝ) H, P i z = P j z → i = j

/-- The angles `θ i` give a framing of a braid of graphs of height `H`: they are smooth, and at
the heights `0` and `H` they are multiples of the full turn, so that the framing vector
`(sin θ, -cos θ, 0)` is `(0, -1, 0)` there. -/
structure IsGraphFraming (H : ℝ) (θ : Fin n → ℝ → ℝ) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ (θ i)
  sin_bot : ∀ i, Real.sin (θ i 0) = 0
  cos_bot : ∀ i, Real.cos (θ i 0) = 1
  sin_top : ∀ i, Real.sin (θ i H) = 0
  cos_top : ∀ i, Real.cos (θ i H) = 1

/-- The angle zero gives a framing of every braid of graphs: the blackboard framing. -/
theorem isGraphFraming_zero (H : ℝ) : IsGraphFraming (n := n) H fun _ _ => 0 :=
  ⟨fun _ => contDiff_const, fun _ => Real.sin_zero, fun _ => Real.cos_zero,
    fun _ => Real.sin_zero, fun _ => Real.cos_zero⟩

namespace IsGraphBraid

variable {W H : ℝ} {P : Fin n → ℝ → ℝ × ℝ}

/-- The `i`-th arc of a braid of graphs: the graph of `P i`, run downwards when `d` holds. -/
def arc (_ : IsGraphBraid W H P) (d : Bool) (i : Fin n) : ℝ → ℝ × ℝ × ℝ :=
  Curve.directed (!d) (Curve.graphStrand H (P i))

theorem arc_contDiff (h : IsGraphBraid W H P) (d : Bool) (i : Fin n) :
    ContDiff ℝ ∞ (h.arc d i) :=
  Curve.directed_contDiff _ (Curve.graphStrand_contDiff H (h.contDiff i))

/-- The velocity of an arc of a braid of graphs. -/
theorem deriv_arc (h : IsGraphBraid W H P) (d : Bool) (i : Fin n) (t : ℝ) :
    deriv (h.arc d i) t = (if d then -H else H) •
      ((deriv (P i) (H * (if d then 1 - t else t))).1,
        (deriv (P i) (H * (if d then 1 - t else t))).2, (1 : ℝ)) := by
  have hd : Differentiable ℝ (P i) := (h.contDiff i).differentiable (by simp)
  unfold arc
  rw [Curve.deriv_directed, Curve.deriv_graphStrand H hd]
  cases d <;> simp

/-- The vertical velocity of an arc of a braid of graphs. -/
theorem deriv_arc_snd_snd (h : IsGraphBraid W H P) (d : Bool) (i : Fin n) (t : ℝ) :
    (deriv (h.arc d i) t).2.2 = if d then -H else H := by
  rw [h.deriv_arc]
  cases d <;> simp

theorem deriv_arc_snd_snd_ne_zero (h : IsGraphBraid W H P) (d : Bool) (i : Fin n) (t : ℝ) :
    (deriv (h.arc d i) t).2.2 ≠ 0 := by
  rw [h.deriv_arc_snd_snd]
  have := h.height_pos
  cases d <;> simp <;> linarith

/-- The height of a point of an arc of a braid of graphs. -/
theorem arc_snd_snd (h : IsGraphBraid W H P) (d : Bool) (i : Fin n) (t : ℝ) :
    (h.arc d i t).2.2 = H * (if d then 1 - t else t) := by
  cases d <;> rfl

/-- A point of an arc of a braid of graphs. -/
theorem arc_apply (h : IsGraphBraid W H P) (d : Bool) (i : Fin n) (t : ℝ) :
    h.arc d i t = ((P i (H * (if d then 1 - t else t))).1,
      (P i (H * (if d then 1 - t else t))).2, H * (if d then 1 - t else t)) := by
  cases d <;> rfl

/-- The heights of the points of the arcs of a braid of graphs lie between `0` and `H`. -/
theorem height_mem (h : IsGraphBraid W H P) (d : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    H * (if d then 1 - t else t) ∈ Icc (0 : ℝ) H := by
  have hH := h.height_pos
  have h1 : (if d then 1 - t else t) ∈ Icc (0 : ℝ) 1 := by
    cases d
    · simpa using ht
    · exact ⟨by simp only [if_true]; linarith [ht.2], by simp only [if_true]; linarith [ht.1]⟩
  exact ⟨mul_nonneg hH.le h1.1, by nlinarith [h1.2]⟩

/-- The underlying tangle of a braid of graphs; `d i` says that the `i`-th strand is run
downwards. -/
def tangle (h : IsGraphBraid W H P) (d : Fin n → Bool) : TangleB n 0 :=
  ofStrands W H h.width_pos h.height_pos (fun i => h.arc (d i) i)
    (fun i => h.arc_contDiff (d i) i)
    (fun i t _ h0 => h.deriv_arc_snd_snd_ne_zero (d i) i t (by rw [h0]; rfl))
    (fun i i' t ht t' ht' e => by
      have hz : H * (if d i then 1 - t else t) = H * (if d i' then 1 - t' else t') := by
        have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
        simpa only [h.arc_snd_snd] using this
      have hP : P i (H * (if d i then 1 - t else t)) = P i' (H * (if d i then 1 - t else t)) := by
        rw [h.arc_apply, h.arc_apply, ← hz] at e
        have e1 : (P i (H * (if d i then 1 - t else t))).1 =
            (P i' (H * (if d i then 1 - t else t))).1 := (Prod.ext_iff.1 e).1
        have e2 : (P i (H * (if d i then 1 - t else t))).2 =
            (P i' (H * (if d i then 1 - t else t))).2 :=
          (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).1
        exact Prod.ext e1 e2
      have hi : i = i' := h.inj i i' _ (h.height_mem (d i) ht) hP
      subst hi
      refine ⟨rfl, ?_⟩
      have h2 := mul_left_cancel₀ h.height_pos.ne' hz
      cases hd : d i <;> simp only [hd, Bool.false_eq_true, if_false, if_true] at h2 <;> linarith)
    (fun i t ht => by
      have hz := h.height_mem (d i) (Ioo_subset_Icc_self ht)
      have hm := h.mem i _ hz
      have hH := h.height_pos
      have h1 : (if d i then 1 - t else t) ∈ Ioo (0 : ℝ) 1 := by
        cases d i
        · simpa using ht
        · exact ⟨by simp only [if_true]; linarith [ht.2], by simp only [if_true]; linarith [ht.1]⟩
      rw [h.arc_apply]
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, mul_pos hH h1.1, by nlinarith [h1.2]⟩)
    (fun i => by
      have hH := h.height_pos
      rw [h.arc_apply]
      cases hd : d i
      · simp only [Bool.false_eq_true, if_false, mul_zero]
        have hm := h.mem i 0 ⟨le_rfl, hH.le⟩
        exact ⟨hm.1, hm.2.1, h.bot i, Or.inl rfl⟩
      · simp only [if_true, sub_zero, mul_one]
        have hm := h.mem i H ⟨hH.le, le_rfl⟩
        exact ⟨hm.1, hm.2.1, h.top i, Or.inr rfl⟩)
    (fun i => by
      have hH := h.height_pos
      rw [h.arc_apply]
      cases hd : d i
      · simp only [Bool.false_eq_true, if_false, mul_one]
        have hm := h.mem i H ⟨hH.le, le_rfl⟩
        exact ⟨hm.1, hm.2.1, h.top i, Or.inr rfl⟩
      · simp only [if_true, sub_self, mul_zero]
        have hm := h.mem i 0 ⟨le_rfl, hH.le⟩
        exact ⟨hm.1, hm.2.1, h.bot i, Or.inl rfl⟩)

@[simp] theorem tangle_width (h : IsGraphBraid W H P) (d : Fin n → Bool) :
    (h.tangle d).width = W := rfl

@[simp] theorem tangle_height (h : IsGraphBraid W H P) (d : Fin n → Bool) :
    (h.tangle d).height = H := rfl

theorem tangle_arc (h : IsGraphBraid W H P) (d : Fin n → Bool) (i : Fin n) :
    (h.tangle d).arc i = h.arc (d i) i := rfl

/-- **The points and velocities of a braid of graphs.** -/
theorem mem_jets_tangle (h : IsGraphBraid W H P) (d : Fin n → Bool)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j ∈ (h.tangle d).jets ↔ ∃ i, ∃ z ∈ Icc (0 : ℝ) H,
      j = (((P i z).1, (P i z).2, z),
        (if d i then -H else H) • ((deriv (P i) z).1, (deriv (P i) z).2, (1 : ℝ))) := by
  have hH := h.height_pos
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨k, -⟩)
    · refine ⟨i, _, h.height_mem (d i) ht, ?_⟩
      rw [h.tangle_arc, h.deriv_arc, h.arc_apply]
    · exact k.elim0
  · rintro ⟨i, z, hz, rfl⟩
    have hz1 : z / H ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hz.1 hH.le, (div_le_one hH).2 hz.2⟩
    have hmul : H * (z / H) = z := mul_div_cancel₀ z hH.ne'
    cases hd : d i
    · refine Or.inl ⟨i, z / H, hz1, ?_⟩
      rw [h.tangle_arc, h.deriv_arc, h.arc_apply]
      simp only [hd, Bool.false_eq_true, if_false, hmul]
    · refine Or.inl ⟨i, 1 - z / H, ⟨by linarith [hz1.2], by linarith [hz1.1]⟩, ?_⟩
      rw [h.tangle_arc, h.deriv_arc, h.arc_apply]
      simp only [hd, if_true, sub_sub_cancel, hmul]

/-- The points of a braid of graphs. -/
theorem mem_carrier_tangle (h : IsGraphBraid W H P) (d : Fin n → Bool) {p : ℝ × ℝ × ℝ} :
    p ∈ (h.tangle d).carrier ↔ ∃ i, ∃ z ∈ Icc (0 : ℝ) H, p = ((P i z).1, (P i z).2, z) := by
  rw [carrier_eq_image_jets]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨i, z, hz, rfl⟩ := (h.mem_jets_tangle d).1 hj
    exact ⟨i, z, hz, rfl⟩
  · rintro ⟨i, z, hz, rfl⟩
    exact ⟨_, (h.mem_jets_tangle d).2 ⟨i, z, hz, rfl⟩, rfl⟩

/-- The image of a braid of graphs does not depend on the directions of its strands. -/
theorem carrier_tangle_eq (h : IsGraphBraid W H P) (d d' : Fin n → Bool) :
    (h.tangle d).carrier = (h.tangle d').carrier :=
  Set.ext fun _ => (h.mem_carrier_tangle d).trans (h.mem_carrier_tangle d').symm

/-- A braid of graphs whose strands are constant near the bottom and near the top has vertical
ends. -/
theorem hasVerticalEnds_tangle (h : IsGraphBraid W H P) (d : Fin n → Bool) {ε : ℝ} (hε : 0 < ε)
    (hbot : ∀ i, ∀ z, z < ε → P i z = P i 0) (htop : ∀ i, ∀ z, H - ε < z → P i z = P i H) :
    (h.tangle d).HasVerticalEnds := by
  have hH := h.height_pos
  have key : ∀ i z, z < ε ∨ H - ε < z → deriv (P i) z = 0 := by
    intro i z hz
    rcases hz with hz | hz
    · have : P i =ᶠ[nhds z] fun _ => P i 0 := by
        filter_upwards [Iio_mem_nhds hz] with y hy using hbot i y hy
      rw [this.deriv_eq, deriv_const]
    · have : P i =ᶠ[nhds z] fun _ => P i H := by
        filter_upwards [Ioi_mem_nhds hz] with y hy using htop i y hy
      rw [this.deriv_eq, deriv_const]
  intro i
  refine ⟨ε / (2 * H), by positivity, fun t ht => ?_⟩
  have hεH : H * (ε / (2 * H)) = ε / 2 := by field_simp
  have hz : H * (if d i then 1 - t else t) < ε ∨ H - ε < H * (if d i then 1 - t else t) := by
    rcases ht with ht | ht
    · cases d i
      · left
        simp only [Bool.false_eq_true, if_false]
        nlinarith [ht.1, ht.2]
      · right
        simp only [if_true]
        nlinarith [ht.1, ht.2]
    · cases d i
      · right
        simp only [Bool.false_eq_true, if_false]
        nlinarith [ht.1, ht.2]
      · left
        simp only [if_true]
        nlinarith [ht.1, ht.2]
  rw [h.tangle_arc, h.deriv_arc, key i _ hz]
  cases d i <;> simp

end IsGraphBraid

end TangleB

namespace FramedTangleB

open TangleB

variable {n : ℕ} {W H : ℝ} {P : Fin n → ℝ → ℝ × ℝ} {θ : Fin n → ℝ → ℝ}

/-- The framed tangle of a braid of graphs with a horizontal framing given by angles: the
framing vector of the `i`-th strand at the height `z` is `(sin (θ i z), -cos (θ i z), 0)`, and
`d i` says that the `i`-th strand is run downwards. -/
noncomputable def graphBraid (h : IsGraphBraid W H P) (hθ : IsGraphFraming H θ)
    (d : Fin n → Bool) : FramedTangleB n 0 :=
  { h.tangle d with
    arcFrame := fun i t => (Real.sin (θ i (H * (if d i then 1 - t else t))),
      -Real.cos (θ i (H * (if d i then 1 - t else t))), 0)
    circleFrame := fun j _ => j.elim0
    arcFrame_not_tangent := fun i t _ c e => by
      have hz : (0 : ℝ) = c * (deriv ((h.tangle d).arc i) t).2.2 := by
        simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
      have hc : c = 0 := by
        rcases mul_eq_zero.1 hz.symm with hc | hc
        · exact hc
        · exact absurd hc (h.deriv_arc_snd_snd_ne_zero (d i) i t)
      rw [hc, zero_smul] at e
      have h1 : Real.sin (θ i (H * (if d i then 1 - t else t))) = 0 := congrArg Prod.fst e
      have h2 : -Real.cos (θ i (H * (if d i then 1 - t else t))) = 0 :=
        congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
      have h3 := Real.sin_sq_add_cos_sq (θ i (H * (if d i then 1 - t else t)))
      rw [h1, neg_eq_zero.1 h2] at h3
      norm_num at h3
    arcFrame_zero := fun i => by
      cases d i
      · simp [hθ.sin_bot, hθ.cos_bot]
      · simp [hθ.sin_top, hθ.cos_top]
    arcFrame_one := fun i => by
      cases d i
      · simp [hθ.sin_top, hθ.cos_top]
      · simp [hθ.sin_bot, hθ.cos_bot]
    arcFrame_contDiff := fun i => by
      have h2 : ContDiff ℝ ∞ fun t : ℝ => H * (if d i then 1 - t else t) := by
        cases d i
        · simp only [Bool.false_eq_true, if_false]
          exact contDiff_const.mul contDiff_id
        · simp only [if_true]
          exact contDiff_const.mul (contDiff_const.sub contDiff_id)
      have h1 : ContDiff ℝ ∞ fun t : ℝ => θ i (H * (if d i then 1 - t else t)) :=
        (hθ.contDiff i).comp h2
      exact (Real.contDiff_sin.comp h1).prodMk
        ((Real.contDiff_cos.comp h1).neg.prodMk contDiff_const)
    circleFrame_not_tangent := fun j => j.elim0
    circleFrame_periodic := fun j => j.elim0
    circleFrame_contDiff := fun j => j.elim0 }

@[simp] theorem graphBraid_toTangleB (h : IsGraphBraid W H P) (hθ : IsGraphFraming H θ)
    (d : Fin n → Bool) : (graphBraid h hθ d).toTangleB = h.tangle d := rfl

theorem graphBraid_arcFrame (h : IsGraphBraid W H P) (hθ : IsGraphFraming H θ)
    (d : Fin n → Bool) (i : Fin n) (t : ℝ) :
    (graphBraid h hθ d).arcFrame i t = (Real.sin (θ i (H * (if d i then 1 - t else t))),
      -Real.cos (θ i (H * (if d i then 1 - t else t))), 0) := rfl

/-- The braid of graphs with the angle zero carries the blackboard framing. -/
theorem graphBraid_isBlackboard (h : IsGraphBraid W H P) (d : Fin n → Bool) :
    (graphBraid h (isGraphFraming_zero H) d).IsBlackboard :=
  ⟨fun i t _ => by simp [graphBraid_arcFrame], fun j => j.elim0⟩

end FramedTangleB
