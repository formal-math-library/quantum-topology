/-
The classes of framed tangles in terms of framings with the end vector `(1, 0, 0)`: every class
is the class of the quarter turns of such a framing, and the quarter turn carries strands,
crossings and twisted strands with this end vector, stacking, juxtaposition and isotopy to
the classes and operations of the category of framed tangles.
-/
import Canon.Models.EndFraming.Product
import Canon.Lemmas.Tangle.Ribbon.StackingComp
import Canon.Lemmas.Tangle.Ribbon.ClassInvariants
import Canon.Lemmas.Tangle.FramedNormalForm
import Canon.Lemmas.Tangle.EndRays
import Canon.Lemmas.Tangle.WordStack

/-!
# The quarter turn and the classes of framed tangles

The morphisms of the category of framed tangles are classes of framed tangles whose framing
vector at the end points is `(0, -1, 0)` (`TangleB.FramedHom`). This file describes them by the
framings whose vector at the end points is `(1, 0, 0)`, through the quarter turn of
`Canon.Models.EndFraming.Basic`.

## Main results

* `FramedTangleB.isQuarterTurnOf_strands`, `FramedTangleB.isQuarterTurnOf_crossing`,
  `FramedTangleB.isQuarterTurnOf_twist`: the framed strands, crossings and twisted strands are
  quarter turns of the same tangles with the constant framing `(1, 0, 0)`, respectively with
  the framing that starts as `(1, 0, 0)` and makes full turns.
* `FramedTangleB.exists_isQuarterTurnOf_cap`, `FramedTangleB.exists_isQuarterTurnOf_cup`: the
  framed cap and cup are quarter turns of framings with the end vector `(1, 0, 0)`.
* `TangleB.FramedHom.exists_isClassOf_isQuarterTurnOf`: every class of framed tangles is the
  class of a quarter turn.
* `TangleB.FramedHom.IsClassOf.of_isQuarterTurnOf`: the quarter turns of one framing are
  members of one class.
* `TangleB.FramedHom.isClassOf_comp_of_isQuarterTurnOf`,
  `TangleB.FramedHom.isClassOf_tensor_of_isQuarterTurnOf`: the quarter turns of a stacked,
  respectively juxtaposed, framing are members of the composite, respectively of the tensor
  product, of the classes of the quarter turns of the two framings.
* `TangleB.FramedHom.eq_of_isQuarterTurnOf_family`: the quarter turns of the two ends of a
  smooth family of framings have the same class.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- A tangle whose arcs are vertical near their end points meets the faces of the box
transversally. -/
theorem HasVerticalEnds.hasTransversalEnds {T : TangleB a c} (h : T.HasVerticalEnds) :
    T.HasTransversalEnds := by
  intro i
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h.deriv_ends i
  constructor
  · intro h0
    exact T.arc_deriv_ne_zero i 0 ⟨le_rfl, zero_le_one⟩ (Prod.ext h1 (Prod.ext h2 h0))
  · intro h0
    exact T.arc_deriv_ne_zero i 1 ⟨zero_le_one, le_rfl⟩ (Prod.ext h3 (Prod.ext h4 h0))

/-- The velocity of a sideways strand, in whichever direction it is run, is nowhere
horizontal. -/
theorem Curve.deriv_directed_crossArc_snd_snd_ne_zero (fwd : Bool) (a d e t : ℝ) :
    (deriv (Curve.directed fwd (Curve.crossArc a d e)) t).2.2 ≠ 0 := by
  rw [Curve.deriv_snd_snd (((Curve.directed_contDiff fwd
    (Curve.crossArc_contDiff a d e)).differentiable (by simp)) t)]
  cases fwd
  · have : (fun s => (Curve.directed false (Curve.crossArc a d e) s).2.2) =
        fun s : ℝ => 1 - s := rfl
    rw [this, deriv_const_sub, deriv_id'']
    norm_num
  · have : (fun s => (Curve.directed true (Curve.crossArc a d e) s).2.2) = fun s : ℝ => s := rfl
    rw [this, deriv_id'']
    norm_num

/-- The velocities of the arcs of a crossing are nowhere horizontal. -/
theorem deriv_crossing_arc_snd_snd_ne_zero (pos up₀ up₁ : Bool) (i : Fin 2) (t : ℝ) :
    (deriv ((crossing pos up₀ up₁).arc i) t).2.2 ≠ 0 := by
  fin_cases i
  · exact Curve.deriv_directed_crossArc_snd_snd_ne_zero _ _ _ _ t
  · exact Curve.deriv_directed_crossArc_snd_snd_ne_zero _ _ _ _ t

/-- A constant horizontal field along a tangle without closed components whose velocities are
nowhere horizontal is a framing. -/
theorem isFraming_const {T : TangleB a 0} (e : ℝ × ℝ × ℝ)
    (h : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Curve.IsFlatter e (deriv (T.arc i) t)) :
    T.IsFraming e (fun _ _ => e) fun _ _ => e :=
  ⟨fun i t ht r => (h i t ht).ne_smul r, fun _ => rfl, fun _ => rfl, fun _ => contDiff_const,
    fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩

/-- The vertical strands with the constant field `(1, 0, 0)`: a framing with the end vector
`(1, 0, 0)`. -/
theorem isFraming_strands (w : List Bool) :
    (strands w).IsFraming (1, 0, 0) (fun _ _ => (1, 0, 0)) fun _ _ => (1, 0, 0) :=
  isFraming_const _ fun i t _ => Curve.isFlatter_of_snd_snd_ne_zero (by
    rw [deriv_strands_arc]
    cases w.get i <;> norm_num)

/-- The crossing with the constant field `(1, 0, 0)`: a framing with the end vector
`(1, 0, 0)`. -/
theorem isFraming_crossing (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).IsFraming (1, 0, 0) (fun _ _ => (1, 0, 0)) fun _ _ => (1, 0, 0) :=
  isFraming_const _ fun i t _ =>
    Curve.isFlatter_of_snd_snd_ne_zero (deriv_crossing_arc_snd_snd_ne_zero pos up₀ up₁ i t)

/-- The horizontal unit vector that starts as `(1, 0, 0)` and makes `n` full turns, clockwise
as seen from above, as the parameter runs from `1/3` to `2/3`. -/
noncomputable def Curve.flatTurningFrame (n : ℤ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos (2 * Real.pi * n * Curve.smoothStep t),
    -Real.sin (2 * Real.pi * n * Curve.smoothStep t), 0)

/-- The clockwise quarter turn of the flat turning frame is the turning frame. -/
theorem Curve.turn_flatTurningFrame (n : ℤ) (t : ℝ) :
    Curve.turn (-(Real.pi / 2)) (Curve.flatTurningFrame n t) = Curve.turningFrame n t := by
  simp [Curve.turn, Curve.flatTurningFrame, Curve.turningFrame]

/-- The flat turning frame is smooth. -/
theorem Curve.flatTurningFrame_contDiff (n : ℤ) : ContDiff ℝ ∞ (Curve.flatTurningFrame n) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => 2 * Real.pi * n * Curve.smoothStep t :=
    contDiff_const.mul Curve.smoothStep_contDiff
  exact (Real.contDiff_cos.comp h).prodMk ((Real.contDiff_sin.comp h).neg.prodMk contDiff_const)

/-- The flat turning frame is flatter than every vector that is not horizontal. -/
theorem Curve.isFlatter_flatTurningFrame (n : ℤ) (t : ℝ) {v : ℝ × ℝ × ℝ} (hv : v.2.2 ≠ 0) :
    Curve.IsFlatter (Curve.flatTurningFrame n t) v := by
  unfold Curve.IsFlatter Curve.flatTurningFrame
  have h1 := Real.cos_sq_add_sin_sq (2 * Real.pi * n * Curve.smoothStep t)
  have h2 := sq_pos_of_ne_zero hv
  have e : Real.cos (2 * Real.pi * n * Curve.smoothStep t) ^ 2 +
      (-Real.sin (2 * Real.pi * n * Curve.smoothStep t)) ^ 2 = 1 := by
    rw [neg_sq]
    exact h1
  simp only [e, mul_one]
  simpa using h2

/-- The straight strand with the field that starts as `(1, 0, 0)` and makes `n` full turns: a
framing with the end vector `(1, 0, 0)`. -/
theorem isFraming_flatTurningFrame (n : ℤ) :
    (strands [true]).IsFraming (1, 0, 0) (fun _ => Curve.flatTurningFrame n)
      fun _ _ => (1, 0, 0) := by
  have hnz : ∀ (i : Fin [true].length) (t : ℝ), (deriv ((strands [true]).arc i) t).2.2 ≠ 0 := by
    intro i t
    rw [deriv_strands_arc]
    cases [true].get i <;> norm_num
  have hq : ∀ t, Curve.flatTurningFrame n t =
      Curve.turn (Real.pi / 2) (Curve.turningFrame n t) := fun t => by
    rw [← Curve.turn_flatTurningFrame, Curve.turn_turn, add_neg_cancel, Curve.turn_zero]
  refine ⟨fun i t _ r => (Curve.isFlatter_flatTurningFrame n t (hnz i t)).ne_smul r,
    fun _ => ?_, fun _ => ?_, fun _ => Curve.flatTurningFrame_contDiff n, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0⟩
  · show Curve.flatTurningFrame n 0 = (1, 0, 0)
    rw [hq, Curve.turningFrame_zero, Curve.turn_pi_div_two]
  · show Curve.flatTurningFrame n 1 = (1, 0, 0)
    rw [hq, Curve.turningFrame_one, Curve.turn_pi_div_two]

end TangleB

namespace FramedTangleB

open TangleB

variable {a c : ℕ}

/-- A framed tangle whose framing is the clockwise quarter turn of a field that is everywhere
flatter than the velocity is a quarter turn of that field: the profile is the constant
`-π/2`. -/
theorem isQuarterTurnOf_of_forall_isFlatter {G : FramedTangleB a c} {ν : Fin a → ℝ → ℝ × ℝ × ℝ}
    {μ : Fin c → ℝ → ℝ × ℝ × ℝ}
    (hA : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Curve.IsFlatter (ν i t) (deriv (G.arc i) t))
    (hC : ∀ j t, Curve.IsFlatter (μ j t) (deriv (G.circle j) t))
    (hGA : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, G.arcFrame i t = Curve.turn (-(Real.pi / 2)) (ν i t))
    (hGC : ∀ j t, G.circleFrame j t = Curve.turn (-(Real.pi / 2)) (μ j t)) :
    G.IsQuarterTurnOf G.toTangleB ν μ :=
  ⟨rfl, fun _ => -(Real.pi / 2),
    ⟨contDiff_const, fun i t ht _ => hA i t ht, fun j t _ => hC j t⟩, rfl, rfl, hGA, hGC⟩

/-- The framed vertical strands are a quarter turn of the vertical strands with the constant
field `(1, 0, 0)`. -/
theorem isQuarterTurnOf_strands (w : List Bool) :
    (strands w).IsQuarterTurnOf (TangleB.strands w) (fun _ _ => (1, 0, 0))
      fun _ _ => (1, 0, 0) :=
  isQuarterTurnOf_of_forall_isFlatter (G := strands w)
    (fun i t _ => Curve.isFlatter_of_snd_snd_ne_zero (by
      show (deriv ((TangleB.strands w).arc i) t).2.2 ≠ 0
      rw [deriv_strands_arc]
      cases w.get i <;> norm_num))
    (fun j => j.elim0) (fun _ _ _ => Curve.turn_neg_pi_div_two.symm) fun j => j.elim0

/-- The framed crossing is a quarter turn of the crossing with the constant field
`(1, 0, 0)`. -/
theorem isQuarterTurnOf_crossing (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).IsQuarterTurnOf (TangleB.crossing pos up₀ up₁)
      (fun _ _ => (1, 0, 0)) fun _ _ => (1, 0, 0) :=
  isQuarterTurnOf_of_forall_isFlatter (G := crossing pos up₀ up₁)
    (fun i t _ => Curve.isFlatter_of_snd_snd_ne_zero
      (deriv_crossing_arc_snd_snd_ne_zero pos up₀ up₁ i t))
    (fun j => j.elim0) (fun _ _ _ => Curve.turn_neg_pi_div_two.symm) fun j => j.elim0

/-- The strand whose framing makes `n` full turns is a quarter turn of the straight strand
with the field that starts as `(1, 0, 0)` and makes `n` full turns. -/
theorem isQuarterTurnOf_twist (n : ℤ) :
    (twist n).IsQuarterTurnOf (TangleB.strands [true]) (fun _ => Curve.flatTurningFrame n)
      fun _ _ => (1, 0, 0) :=
  isQuarterTurnOf_of_forall_isFlatter (G := twist n)
    (fun i t _ => Curve.isFlatter_flatTurningFrame n t (by
      show (deriv ((TangleB.strands [true]).arc i) t).2.2 ≠ 0
      rw [deriv_strands_arc]
      cases [true].get i <;> norm_num))
    (fun j => j.elim0) (fun _ t _ => (Curve.turn_flatTurningFrame n t).symm) fun j => j.elim0

/-- The framed cap is a quarter turn of a framing of the cap with the end vector
`(1, 0, 0)`. -/
theorem exists_isQuarterTurnOf_cap (r : Bool) :
    ∃ (ν : Fin 1 → ℝ → ℝ × ℝ × ℝ) (μ : Fin 0 → ℝ → ℝ × ℝ × ℝ),
      (TangleB.cap r).IsFraming (1, 0, 0) ν μ ∧ (cap r).IsQuarterTurnOf (TangleB.cap r) ν μ :=
  (cap r).exists_isQuarterTurnOf
    (hasVerticalEnds_of_isUpright (isUpright_cap_arc r)).hasTransversalEnds

/-- The framed cup is a quarter turn of a framing of the cup with the end vector
`(1, 0, 0)`. -/
theorem exists_isQuarterTurnOf_cup (r : Bool) :
    ∃ (ν : Fin 1 → ℝ → ℝ × ℝ × ℝ) (μ : Fin 0 → ℝ → ℝ × ℝ × ℝ),
      (TangleB.cup r).IsFraming (1, 0, 0) ν μ ∧ (cup r).IsQuarterTurnOf (TangleB.cup r) ν μ :=
  (cup r).exists_isQuarterTurnOf
    (hasVerticalEnds_of_isUpright (isUpright_cup_arc r)).hasTransversalEnds

/-- A quarter turn of a framing of a tangle goes between the words of the tangle. -/
theorem IsQuarterTurnOf.hasEnds {G : FramedTangleB a c} {T : TangleB a c}
    {ν : Fin a → ℝ → ℝ × ℝ × ℝ} {μ : Fin c → ℝ → ℝ × ℝ × ℝ} (h : G.IsQuarterTurnOf T ν μ) :
    G.HasEnds T.botWord T.topWord := by
  obtain ⟨rfl, -⟩ := h
  exact ⟨rfl, rfl⟩

end FramedTangleB

namespace TangleB

namespace FramedHom

variable {u v w z : List Bool} {a c : ℕ}

/-- **The quarter turns of one framing are members of one class.** -/
theorem IsClassOf.of_isQuarterTurnOf {f : FramedHom v w} {G G' : FramedTangleB a c}
    {T : TangleB a c} {ν : Fin a → ℝ → ℝ × ℝ × ℝ} {μ : Fin c → ℝ → ℝ × ℝ × ℝ}
    (hf : f.IsClassOf G) (hT : T.IsFraming (1, 0, 0) ν μ) (hG : G.IsQuarterTurnOf T ν μ)
    (hG' : G'.IsQuarterTurnOf T ν μ) : f.IsClassOf G' :=
  hf.of_freeEndIsotopic (hG.fixedEndIsotopic hT hG').isotopic.freeEndIsotopic

/-- **Every class of framed tangles is the class of a quarter turn** of a framing with the end
vector `(1, 0, 0)` of a tangle that meets the faces of the box transversally. -/
theorem exists_isClassOf_isQuarterTurnOf (f : FramedHom v w) :
    ∃ (a c : ℕ) (T : TangleB a c) (ν : Fin a → ℝ → ℝ × ℝ × ℝ) (μ : Fin c → ℝ → ℝ × ℝ × ℝ)
      (G : FramedTangleB a c), T.IsFraming (1, 0, 0) ν μ ∧ T.HasTransversalEnds ∧
        G.IsQuarterTurnOf T ν μ ∧ f.IsClassOf G := by
  obtain ⟨a, c, G₀, hG₀⟩ := exists_isClassOf f
  obtain ⟨G₁, h₁, ht₁⟩ := G₀.exists_fixedEndIsotopic_transversal
  obtain ⟨ν, μ, hfr, hq⟩ := G₁.exists_isQuarterTurnOf ht₁
  exact ⟨a, c, G₁.toTangleB, ν, μ, G₁, hfr, ht₁, hq,
    hG₀.of_freeEndIsotopic h₁.isotopic.freeEndIsotopic⟩

/-- **The quarter turn carries stacking to composition.** If a framing with the end vector
`(1, 0, 0)` is obtained by putting a second such framing on top of a first one, then its
quarter turns are members of the composite of the classes of the quarter turns of the first
and of the second. -/
theorem isClassOf_comp_of_isQuarterTurnOf {a₁ c₁ a₂ c₂ : ℕ} {S : TangleB a₁ c₁}
    {T : TangleB a₂ c₂} {U : TangleB a c} {νS : Fin a₁ → ℝ → ℝ × ℝ × ℝ}
    {μS : Fin c₁ → ℝ → ℝ × ℝ × ℝ} {νT : Fin a₂ → ℝ → ℝ × ℝ × ℝ} {μT : Fin c₂ → ℝ → ℝ × ℝ × ℝ}
    {νU : Fin a → ℝ → ℝ × ℝ × ℝ} {μU : Fin c → ℝ → ℝ × ℝ × ℝ}
    (hS : S.IsFraming (1, 0, 0) νS μS) (hT : T.IsFraming (1, 0, 0) νT μT)
    (hU : U.IsFraming (1, 0, 0) νU μU) (htS : S.HasTransversalEnds)
    (htT : T.HasTransversalEnds) (hP : T.IsProduct S U)
    (hfr : U.frameSet νU μU = S.frameSet νS μS ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, S.height), q.2)) ''
        T.frameSet νT μT)
    {f : FramedHom u v} {g : FramedHom v w} {GS : FramedTangleB a₁ c₁}
    {GT : FramedTangleB a₂ c₂} {GU : FramedTangleB a c} (hGS : GS.IsQuarterTurnOf S νS μS)
    (hGT : GT.IsQuarterTurnOf T νT μT) (hGU : GU.IsQuarterTurnOf U νU μU)
    (hf : f.IsClassOf GS) (hg : g.IsClassOf GT) : (comp f g).IsClassOf GU := by
  obtain ⟨GS', GT', GU', qS, qT, qU, hprod⟩ :=
    FramedTangleB.exists_isQuarterTurnOf_isProduct hS hT hU htS htT hP hfr
  obtain ⟨eS, rfl⟩ := hf.of_isQuarterTurnOf hS hGS qS
  obtain ⟨eT, rfl⟩ := hg.of_isQuarterTurnOf hT hGT qT
  have eU := hprod.hasEnds eS eT
  have hc : (comp (mk GS' eS) (mk GT' eT)).IsClassOf GU' := by
    rw [comp_mk eS eT hprod eU]
    exact isClassOf_mk GU' eU
  exact hc.of_isQuarterTurnOf hU qU hGU

/-- **The quarter turn carries juxtaposition to the tensor product.** If a framing with the
end vector `(1, 0, 0)` is obtained by placing a second such framing to the right of a first
one, then its quarter turns are members of the tensor product of the classes of the quarter
turns of the first and of the second. -/
theorem isClassOf_tensor_of_isQuarterTurnOf {a₁ c₁ a₂ c₂ : ℕ} {S : TangleB a₁ c₁}
    {T : TangleB a₂ c₂} {U : TangleB a c} {νS : Fin a₁ → ℝ → ℝ × ℝ × ℝ}
    {μS : Fin c₁ → ℝ → ℝ × ℝ × ℝ} {νT : Fin a₂ → ℝ → ℝ × ℝ × ℝ} {μT : Fin c₂ → ℝ → ℝ × ℝ × ℝ}
    {νU : Fin a → ℝ → ℝ × ℝ × ℝ} {μU : Fin c → ℝ → ℝ × ℝ × ℝ}
    (hS : S.IsFraming (1, 0, 0) νS μS) (hT : T.IsFraming (1, 0, 0) νT μT)
    (hU : U.IsFraming (1, 0, 0) νU μU) (htU : U.HasTransversalEnds) (hP : S.IsTensor T U)
    (hfr : U.frameSet νU μU = S.frameSet νS μS ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (S.width, 0, 0), q.2)) ''
        T.frameSet νT μT)
    {f : FramedHom u v} {g : FramedHom w z} {GS : FramedTangleB a₁ c₁}
    {GT : FramedTangleB a₂ c₂} {GU : FramedTangleB a c} (hGS : GS.IsQuarterTurnOf S νS μS)
    (hGT : GT.IsQuarterTurnOf T νT μT) (hGU : GU.IsQuarterTurnOf U νU μU)
    (hf : f.IsClassOf GS) (hg : g.IsClassOf GT) : (tensor f g).IsClassOf GU := by
  obtain ⟨GS', GT', GU', qS, qT, qU, hprod⟩ :=
    FramedTangleB.exists_isQuarterTurnOf_isTensor hS hT hU htU hP hfr
  obtain ⟨eS, rfl⟩ := hf.of_isQuarterTurnOf hS hGS qS
  obtain ⟨eT, rfl⟩ := hg.of_isQuarterTurnOf hT hGT qT
  have eU := hprod.hasEnds eS eT
  have hc : (tensor (mk GS' eS) (mk GT' eT)).IsClassOf GU' := by
    rw [tensor_mk eS eT hprod eU]
    exact isClassOf_mk GU' eU
  exact hc.of_isQuarterTurnOf hU qU hGU

/-- **The quarter turn carries isotopy to equality of classes.** The quarter turns of the
framings at the two ends of a smooth family of framings with the end vector `(1, 0, 0)`, along
a smooth family of tangles that meet the faces of the box transversally, have the same
class. -/
theorem eq_of_isQuarterTurnOf_family {F : ℝ → TangleB a c} (hF : TangleB.IsSmoothFamily F)
    {ν : ℝ → Fin a → ℝ → ℝ × ℝ × ℝ} {μ : ℝ → Fin c → ℝ → ℝ × ℝ × ℝ}
    (hν : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => ν p.1 i p.2)
    (hμ : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => μ p.1 j p.2)
    (hfr : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsFraming (1, 0, 0) (ν s) (μ s))
    (ht : ∀ s ∈ Icc (0 : ℝ) 1, (F s).HasTransversalEnds) {G₀ G₁ : FramedTangleB a c}
    (h₀ : G₀.IsQuarterTurnOf (F 0) (ν 0) (μ 0)) (h₁ : G₁.IsQuarterTurnOf (F 1) (ν 1) (μ 1))
    {f g : FramedHom v w} (hf : f.IsClassOf G₀) (hg : g.IsClassOf G₁) : f = g :=
  (hf.of_freeEndIsotopic
    (FramedTangleB.IsQuarterTurnOf.freeEndIsotopic_of_family hF hν hμ hfr ht h₀ h₁)).eq hg

end FramedHom

end TangleB
