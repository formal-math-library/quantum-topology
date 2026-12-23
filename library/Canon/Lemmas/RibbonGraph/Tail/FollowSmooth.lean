/-
The ribbons of the diagrams of a smooth family, cut along tails that follow the family, depend
smoothly on the parameter.
-/
import Canon.Lemmas.RibbonGraph.Tail.Follow
import Canon.Lemmas.RibbonGraph.Tail.Cont
import Canon.Lemmas.RibbonGraph.Tail.FollowCont
import Canon.Lemmas.RibbonGraph.TailIndep.CutSmooth

/-!
# Smoothness of the cut along tails that follow a family of diagrams

Let `D` be a ribbon diagram with a system of tails `τ` and blends `β`, and let `γ`, `ν`, `κ` be
families of ribbons, framings and squares of coupons, indexed by the ribbons and the coupons of
`D` and depending on a parameter `p`, and let `x ℓ p` be positions of the legs. A diagram of the
family at `p` is a diagram `D'` with the graph of `D` whose ribbons, framings and squares are
`γ r p`, `ν r p` and `κ c p` and whose legs are attached at the positions `x ℓ p`. If a system
of tails `τ'` of `D'` follows `τ`, the ribbons of `D'` cut along `τ'` are given by one formula
in `γ`, `ν`, `κ`, `x`, `τ` and `β` at `p`.
This file writes the formula down and shows that it is jointly smooth in the parameter and the
parameter of the ribbon, on the product of an open set of parameters each of which carries a
diagram of the family with a following system of tails and of the real line.

* `RibbonGraphB.Diagram.TailSystem.familyCutStrand`, `familyCutFraming`: the formula.
* `RibbonGraphB.Diagram.TailSystem.FollowsAt`: a system of tails of a diagram of the family at
  `p` that follows `τ`.
* `RibbonGraphB.Diagram.TailSystem.FollowsAt.cutStrand`, `cutFraming`: the cut ribbons of a
  following system are given by the formula.
* `RibbonGraphB.Diagram.TailSystem.exists_contDiffOn_cut_of_follows`: joint smoothness.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-! ### Legs of equal graphs -/

/-- The leg at which a base of a ribbon is attached, in two equal ribbon graphs. -/
theorem legOf_cast {Γ' Γ : RibbonGraphB} (e : Γ' = Γ) (b : Fin Γ'.ribbons × Bool) :
    Γ.legOf (Fin.cast (congrArg ribbons e) b.1, b.2) = (Γ'.legOf b).map (Leg.cast e) := by
  subst e
  cases h : Γ'.legOf b with
  | none => exact h
  | some ℓ => exact h

/-! ### Partial derivatives of jointly smooth maps -/

/-- The derivative in the second variable of a map that is jointly smooth on the product of an
open set and a normed space, applied to a fixed vector, is jointly smooth. -/
theorem contDiffOn_fderiv_snd_apply {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : P × E → F} {U : Set P} (hU : IsOpen U) (hK : ContDiffOn ℝ ∞ K (U ×ˢ univ)) (w : E) :
    ContDiffOn ℝ ∞ (fun z : P × E => fderiv ℝ (fun y => K (z.1, y)) z.2 w) (U ×ˢ univ) := by
  have ho : IsOpen (U ×ˢ (univ : Set E)) := hU.prod isOpen_univ
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ K) (U ×ˢ univ) := hK.fderiv_of_isOpen ho (by simp)
  have h1 : ContDiffOn ℝ ∞ (fun z : P × E => fderiv ℝ K z ((0 : P), w)) (U ×ˢ univ) :=
    hd.clm_apply contDiffOn_const
  refine h1.congr fun z hz => ?_
  have hdiff : DifferentiableAt ℝ K (z.1, z.2) :=
    (hK.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have hcomp := hdiff.hasFDerivAt.comp z.2
    ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  have e := hcomp.fderiv
  have e' : (K ∘ fun y : E => (z.1, y)) = fun y => K (z.1, y) := rfl
  rw [e'] at e
  rw [e]
  rfl

/-- The determinant of three vectors of space is a smooth function of the vectors. -/
theorem contDiff_det3 :
    ContDiff ℝ ∞ fun v : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => det3 v.1 v.2.1 v.2.2 := by
  unfold det3
  fun_prop

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B A' B' : Boundary C} {D : Diagram A B}

namespace TailSystem

variable {P : Type*}

/-! ### The formula of the cut in a family -/

section Formula

variable (τ : D.TailSystem) (β : ∀ c, (τ c).Blend) (γ ν : Fin D.graph.ribbons → P → ℝ → ℝ × ℝ × ℝ)
  (κ : Fin D.graph.coupons → P → ℝ × ℝ → ℝ × ℝ × ℝ) (x : D.graph.Leg → P → ℝ)

/-- The chart of the coupon `c` at the parameter `p`: the chart of the tail of `c` moved with
the square `κ c p`. -/
def familyChart (c : Fin D.graph.coupons) (p : P) : ℝ × ℝ → ℝ × ℝ × ℝ :=
  (τ c).followChart (β c) (κ c p)

/-- The speed of a leg at the parameter `p`: the formula of `legSpeed` for the chart
`familyChart` and the ribbon `γ r p` of the leg. -/
def familySpeed (ℓ : D.graph.Leg) (p : P) : ℝ :=
  -outward ℓ.top *
    det3 (fderiv ℝ (τ.familyChart β κ ℓ.coupon p) (x ℓ p, level ℓ.top) (1, 0))
      (outward (D.graph.legEnd ℓ).2 •
        deriv (γ (D.graph.legEnd ℓ).1 p) (level (D.graph.legEnd ℓ).2))
      (chartNormal (τ.familyChart β κ ℓ.coupon p) (x ℓ p, level ℓ.top)) /
    det3 (fderiv ℝ (τ.familyChart β κ ℓ.coupon p) (x ℓ p, level ℓ.top) (1, 0))
      (fderiv ℝ (τ.familyChart β κ ℓ.coupon p) (x ℓ p, level ℓ.top) (0, 1))
      (chartNormal (τ.familyChart β κ ℓ.coupon p) (x ℓ p, level ℓ.top))

/-- The continuation of a leg in space at the parameter `p`. -/
def familyCont (ℓ : D.graph.Leg) (p : P) (t : ℝ) : ℝ × ℝ × ℝ :=
  τ.familyChart β κ ℓ.coupon p (τ.legCurveFrom ℓ (x ℓ p)
    (τ.familySpeed β γ κ x ℓ p * t))

/-- The framing along the continuation of a leg at the parameter `p`. -/
def familyContFrame (ℓ : D.graph.Leg) (p : P) (t : ℝ) : ℝ × ℝ × ℝ :=
  chartNormal (τ.familyChart β κ ℓ.coupon p) (τ.legCurveFrom ℓ (x ℓ p)
    (τ.familySpeed β γ κ x ℓ p * t))

/-- The time that the continuation of a leg takes to reach the bottom face, at the parameter
`p`. -/
def familyLead (ℓ : D.graph.Leg) (p : P) : ℝ :=
  τ.legTime ℓ / τ.familySpeed β γ κ x ℓ p

/-- The time by which a ribbon is prolonged beyond its base `b`, at the parameter `p`. -/
def familyEndLead (b : Fin D.graph.ribbons × Bool) (p : P) : ℝ :=
  match D.graph.legOf b with
  | some ℓ => τ.familyLead β γ κ x ℓ p
  | none => 0

/-- The continuation of a ribbon beyond its base `b`, at the parameter `p`. -/
def familyEndCont (b : Fin D.graph.ribbons × Bool) (p : P) : ℝ → ℝ × ℝ × ℝ :=
  match D.graph.legOf b with
  | some ℓ => τ.familyCont β γ κ x ℓ p
  | none => fun _ => 0

/-- The framing of the continuation of a ribbon beyond its base `b`, at the parameter `p`. -/
def familyEndFrame (b : Fin D.graph.ribbons × Bool) (p : P) : ℝ → ℝ × ℝ × ℝ :=
  match D.graph.legOf b with
  | some ℓ => τ.familyContFrame β γ κ x ℓ p
  | none => fun _ => 0

/-- The ribbon `r` of the cut diagram at the parameter `p`, in the parameter of the ribbon of
the diagram: the formula of `cutPath`. -/
def familyCutPath (δ : ℝ) (r : Fin D.graph.ribbons) (p : P) (u : ℝ) : ℝ × ℝ × ℝ :=
  γ r p u +
    (τ.endOn (r, true) * smoothStep δ (2 * δ) (u - 1)) •
      (τ.familyEndCont β γ κ x (r, true) p (u - 1) - γ r p u) +
    (τ.endOn (r, false) * smoothStep δ (2 * δ) (-u)) •
      (τ.familyEndCont β γ κ x (r, false) p (-u) - γ r p u)

/-- The framing of the ribbon `r` of the cut diagram at the parameter `p`, in the parameter of
the ribbon of the diagram: the formula of `cutFramePath`. -/
def familyCutFramePath (δ : ℝ) (r : Fin D.graph.ribbons) (p : P) (u : ℝ) : ℝ × ℝ × ℝ :=
  ν r p u +
    (τ.endOn (r, true) * smoothStep δ (2 * δ) (u - 1)) •
      (τ.familyEndFrame β γ κ x (r, true) p (u - 1) - ν r p u) +
    (τ.endOn (r, false) * smoothStep δ (2 * δ) (-u)) •
      (τ.familyEndFrame β γ κ x (r, false) p (-u) - ν r p u)

/-- The parameter of the ribbon of the diagram that corresponds to the parameter `s` of the
ribbon of the cut diagram, at the parameter `p`. -/
def familyCutParam (r : Fin D.graph.ribbons) (p : P) (s : ℝ) : ℝ :=
  -τ.familyEndLead β γ κ x (r, false) p +
    s * (1 + τ.familyEndLead β γ κ x (r, false) p + τ.familyEndLead β γ κ x (r, true) p)

/-- The ribbon `r` of the diagram of the family at the parameter `z.1`, cut along a system of
tails that follows `τ`, at the parameter `z.2` of the ribbon. -/
def familyCutStrand (δ : ℝ) (r : Fin D.graph.ribbons) (z : P × ℝ) : ℝ × ℝ × ℝ :=
  τ.familyCutPath β γ κ x δ r z.1 (τ.familyCutParam β γ κ x r z.1 z.2)

/-- The framing of the ribbon `r` of the diagram of the family at the parameter `z.1`, cut
along a system of tails that follows `τ`, at the parameter `z.2` of the ribbon. -/
def familyCutFraming (δ : ℝ) (r : Fin D.graph.ribbons) (z : P × ℝ) : ℝ × ℝ × ℝ :=
  τ.familyCutFramePath β γ ν κ x δ r z.1 (τ.familyCutParam β γ κ x r z.1 z.2)

end Formula

/-! ### Following systems of tails of the diagrams of the family -/

/-- `τ'.FollowsAt τ β e γ κ x p`: the diagram `D'` of the system of tails `τ'` is a diagram of
the family at the parameter `p`, with the ribbons `γ r p` and the squares `κ c p` and with its
legs attached at the positions `x ℓ p`, and `τ'` follows `τ`. -/
structure FollowsAt {D' : Diagram A' B'} (τ' : D'.TailSystem) (τ : D.TailSystem)
    (β : ∀ c, (τ c).Blend) (e : D'.graph = D.graph)
    (γ : Fin D.graph.ribbons → P → ℝ → ℝ × ℝ × ℝ)
    (κ : Fin D.graph.coupons → P → ℝ × ℝ → ℝ × ℝ × ℝ) (x : D.graph.Leg → P → ℝ) (p : P) :
    Prop where
  follows : τ'.Follows τ β e
  strand : ∀ r, D'.strand (Fin.cast (congrArg ribbons e.symm) r) = γ r p
  plaque : ∀ c, D'.plaque (Fin.cast (congrArg coupons e.symm) c) = κ c p
  legX : ∀ ℓ : D.graph.Leg, D'.legX (ℓ.cast e.symm) = x ℓ p

namespace FollowsAt

variable {D' : Diagram A' B'} {τ' : D'.TailSystem} {τ : D.TailSystem} {β : ∀ c, (τ c).Blend}
  {e : D'.graph = D.graph} {γ ν : Fin D.graph.ribbons → P → ℝ → ℝ × ℝ × ℝ}
  {κ : Fin D.graph.coupons → P → ℝ × ℝ → ℝ × ℝ × ℝ} {x : D.graph.Leg → P → ℝ} {p : P}

/-- The chart of a coupon in a following system of tails is the chart of the family. -/
theorem chart (h : τ'.FollowsAt τ β e γ κ x p) (c : Fin D.graph.coupons) :
    (τ' (Fin.cast (congrArg coupons e.symm) c)).chart = τ.familyChart β κ c p := by
  rw [h.follows.chart, h.plaque]
  rfl

/-- The base points of the legs of a diagram of the family are at the positions `x ℓ p`. -/
theorem legBase (h : τ'.FollowsAt τ β e γ κ x p) (ℓ : D.graph.Leg) :
    D'.legBase (ℓ.cast e.symm) = (x ℓ p, level ℓ.top) := by
  unfold Diagram.legBase
  rw [h.legX]
  rfl

/-- The speed of a leg in a following system of tails is the speed of the family. -/
theorem legSpeed (h : τ'.FollowsAt τ β e γ κ x p) (ℓ : D.graph.Leg) :
    τ'.legSpeed (ℓ.cast e.symm) = τ.familySpeed β γ κ x ℓ p := by
  have hc : (τ' (ℓ.cast e.symm).coupon).chart = τ.familyChart β κ ℓ.coupon p := h.chart ℓ.coupon
  have hs : D'.strand (D'.graph.legEnd (ℓ.cast e.symm)).1 = γ (D.graph.legEnd ℓ).1 p := by
    rw [legEnd_cast e.symm ℓ]
    exact h.strand _
  have h2 : (D'.graph.legEnd (ℓ.cast e.symm)).2 = (D.graph.legEnd ℓ).2 := by
    rw [legEnd_cast e.symm ℓ]
  unfold TailSystem.legSpeed familySpeed TailSystem.legNormal
  rw [hc, h.legBase, hs, h2]
  rfl

/-- The curves of the legs in a following system of tails are those of `τ` from the positions
of the family. -/
theorem legCurve (h : τ'.FollowsAt τ β e γ κ x p) (ℓ : D.graph.Leg) :
    τ'.legCurve (ℓ.cast e.symm) = τ.legCurveFrom ℓ (x ℓ p) := by
  rw [h.follows.legCurve, h.legX]

/-- The continuation of a leg in a following system of tails is that of the family. -/
theorem cont (h : τ'.FollowsAt τ β e γ κ x p) (ℓ : D.graph.Leg) :
    τ'.cont (ℓ.cast e.symm) = τ.familyCont β γ κ x ℓ p := by
  have hc : (τ' (ℓ.cast e.symm).coupon).chart = τ.familyChart β κ ℓ.coupon p := h.chart ℓ.coupon
  funext t
  unfold TailSystem.cont familyCont
  rw [hc, h.legCurve, h.legSpeed]

/-- The framing along the continuation of a leg in a following system of tails is that of
the family. -/
theorem contFrame (h : τ'.FollowsAt τ β e γ κ x p) (ℓ : D.graph.Leg) :
    τ'.contFrame (ℓ.cast e.symm) = τ.familyContFrame β γ κ x ℓ p := by
  have hc : (τ' (ℓ.cast e.symm).coupon).chart = τ.familyChart β κ ℓ.coupon p := h.chart ℓ.coupon
  funext t
  unfold TailSystem.contFrame familyContFrame
  rw [hc, h.legCurve, h.legSpeed]

/-- The time that the continuation of a leg takes to reach the bottom face, in a following
system of tails, is that of the family. -/
theorem lead (h : τ'.FollowsAt τ β e γ κ x p) (ℓ : D.graph.Leg) :
    τ'.lead (ℓ.cast e.symm) = τ.familyLead β γ κ x ℓ p := by
  unfold TailSystem.lead familyLead
  rw [h.follows.legTime, h.legSpeed]

/-- The time by which a ribbon is prolonged beyond a base, in a following system of tails, is
that of the family. -/
theorem endLead (h : τ'.FollowsAt τ β e γ κ x p) (r : Fin D.graph.ribbons) (b : Bool) :
    τ'.endLead (Fin.cast (congrArg ribbons e.symm) r, b) = τ.familyEndLead β γ κ x (r, b) p := by
  have hl : D'.graph.legOf (Fin.cast (congrArg ribbons e.symm) r, b) =
      (D.graph.legOf (r, b)).map (Leg.cast e.symm) := legOf_cast e.symm (r, b)
  unfold TailSystem.endLead familyEndLead
  rw [hl]
  cases D.graph.legOf (r, b) with
  | none => rfl
  | some ℓ => exact h.lead ℓ

/-- The continuation of a ribbon beyond a base, in a following system of tails, is that of the
family. -/
theorem endCont (h : τ'.FollowsAt τ β e γ κ x p) (r : Fin D.graph.ribbons) (b : Bool) :
    τ'.endCont (Fin.cast (congrArg ribbons e.symm) r, b) = τ.familyEndCont β γ κ x (r, b) p := by
  have hl : D'.graph.legOf (Fin.cast (congrArg ribbons e.symm) r, b) =
      (D.graph.legOf (r, b)).map (Leg.cast e.symm) := legOf_cast e.symm (r, b)
  unfold TailSystem.endCont familyEndCont
  rw [hl]
  cases D.graph.legOf (r, b) with
  | none => rfl
  | some ℓ => exact h.cont ℓ

/-- The framing of the continuation of a ribbon beyond a base, in a following system of tails,
is that of the family. -/
theorem endFrame (h : τ'.FollowsAt τ β e γ κ x p) (r : Fin D.graph.ribbons) (b : Bool) :
    τ'.endFrame (Fin.cast (congrArg ribbons e.symm) r, b) = τ.familyEndFrame β γ κ x (r, b) p := by
  have hl : D'.graph.legOf (Fin.cast (congrArg ribbons e.symm) r, b) =
      (D.graph.legOf (r, b)).map (Leg.cast e.symm) := legOf_cast e.symm (r, b)
  unfold TailSystem.endFrame familyEndFrame
  rw [hl]
  cases D.graph.legOf (r, b) with
  | none => rfl
  | some ℓ => exact h.contFrame ℓ

/-- A base of a ribbon of a diagram of the family is attached to a coupon exactly when the base
of the ribbon of `D` is. -/
theorem endOn (_ : τ'.FollowsAt τ β e γ κ x p) (r : Fin D.graph.ribbons) (b : Bool) :
    τ'.endOn (Fin.cast (congrArg ribbons e.symm) r, b) = τ.endOn (r, b) := by
  have hl : D'.graph.legOf (Fin.cast (congrArg ribbons e.symm) r, b) =
      (D.graph.legOf (r, b)).map (Leg.cast e.symm) := legOf_cast e.symm (r, b)
  unfold TailSystem.endOn
  rw [hl]
  cases D.graph.legOf (r, b) with
  | none => rfl
  | some ℓ => rfl

/-- The prolonged ribbons of a diagram of the family, in a following system of tails, are
those of the family. -/
theorem cutPath (h : τ'.FollowsAt τ β e γ κ x p) (δ : ℝ) (r : Fin D.graph.ribbons) :
    τ'.cutPath δ (Fin.cast (congrArg ribbons e.symm) r) = τ.familyCutPath β γ κ x δ r p := by
  funext u
  unfold TailSystem.cutPath familyCutPath
  rw [h.strand, h.endOn, h.endOn, h.endCont, h.endCont]

/-- The framings of the prolonged ribbons of a diagram of the family, in a following system
of tails, are those of the family. -/
theorem cutFramePath (h : τ'.FollowsAt τ β e γ κ x p)
    (hf : ∀ r, D'.framing (Fin.cast (congrArg ribbons e.symm) r) = ν r p) (δ : ℝ)
    (r : Fin D.graph.ribbons) :
    τ'.cutFramePath δ (Fin.cast (congrArg ribbons e.symm) r) =
      τ.familyCutFramePath β γ ν κ x δ r p := by
  funext u
  unfold TailSystem.cutFramePath familyCutFramePath
  rw [hf, h.endOn, h.endOn, h.endFrame, h.endFrame]

/-- The change of parameter of a cut ribbon, in a following system of tails, is that of the
family. -/
theorem cutParam (h : τ'.FollowsAt τ β e γ κ x p) (r : Fin D.graph.ribbons) :
    τ'.cutParam (Fin.cast (congrArg ribbons e.symm) r) = τ.familyCutParam β γ κ x r p := by
  funext s
  unfold TailSystem.cutParam familyCutParam
  rw [h.endLead, h.endLead]

/-- The ribbons of a diagram of the family cut along a following system of tails are given by
the formula of the family. -/
theorem cutStrand (h : τ'.FollowsAt τ β e γ κ x p) (δ : ℝ) (r : Fin D.graph.ribbons) :
    τ'.cutStrand δ (Fin.cast (congrArg ribbons e.symm) r) =
      fun s => τ.familyCutStrand β γ κ x δ r (p, s) := by
  funext s
  unfold TailSystem.cutStrand familyCutStrand
  rw [h.cutPath, h.cutParam]

/-- The framings of the ribbons of a diagram of the family cut along a following system of
tails are given by the formula of the family. -/
theorem cutFraming (h : τ'.FollowsAt τ β e γ κ x p)
    (hf : ∀ r, D'.framing (Fin.cast (congrArg ribbons e.symm) r) = ν r p) (δ : ℝ)
    (r : Fin D.graph.ribbons) :
    τ'.cutFraming δ (Fin.cast (congrArg ribbons e.symm) r) =
      fun s => τ.familyCutFraming β γ ν κ x δ r (p, s) := by
  funext s
  unfold TailSystem.cutFraming familyCutFraming
  rw [h.cutFramePath hf, h.cutParam]

/-- At a parameter that carries a following system of tails the determinant in the formula of
the speed is positive. -/
theorem det3_pos (h : τ'.FollowsAt τ β e γ κ x p) (ℓ : D.graph.Leg) :
    0 < det3 (fderiv ℝ (τ.familyChart β κ ℓ.coupon p) (x ℓ p, level ℓ.top) (1, 0))
      (fderiv ℝ (τ.familyChart β κ ℓ.coupon p) (x ℓ p, level ℓ.top) (0, 1))
      (chartNormal (τ.familyChart β κ ℓ.coupon p) (x ℓ p, level ℓ.top)) := by
  have hc : (τ' (ℓ.cast e.symm).coupon).chart = τ.familyChart β κ ℓ.coupon p := h.chart ℓ.coupon
  have hpos := τ'.det3_legNormal_pos (ℓ.cast e.symm)
  unfold TailSystem.legNormal at hpos
  rw [hc, h.legBase] at hpos
  exact hpos

/-- At a parameter that carries a following system of tails the speeds of the legs are
positive. -/
theorem familySpeed_pos (h : τ'.FollowsAt τ β e γ κ x p) (ℓ : D.graph.Leg) :
    0 < τ.familySpeed β γ κ x ℓ p := by
  rw [← h.legSpeed]
  exact τ'.legSpeed_pos _

end FollowsAt

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-! ### Smoothness of the formula -/

section Smooth

variable {τ : D.TailSystem} {β : ∀ c, (τ c).Blend} {γ ν : Fin D.graph.ribbons → P → ℝ → ℝ × ℝ × ℝ}
  {κ : Fin D.graph.coupons → P → ℝ × ℝ → ℝ × ℝ × ℝ} {x : D.graph.Leg → P → ℝ} {U : Set P}

/-- The charts of a coupon are jointly smooth in the parameter and the point of the plane. -/
theorem contDiffOn_familyChart (hκ : ∀ c, ContDiffOn ℝ ∞ (uncurry (κ c)) (U ×ˢ univ))
    (c : Fin D.graph.coupons) :
    ContDiffOn ℝ ∞ (fun z : P × (ℝ × ℝ) => τ.familyChart β κ c z.1 z.2) (U ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : P × (ℝ × ℝ) => (τ c).chart z.2) (U ×ˢ univ) :=
    ((τ c).chart_contDiff.comp contDiff_snd).contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun z : P × (ℝ × ℝ) => (β c).step z.2.2) (U ×ˢ univ) :=
    ((β c).step_contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have h3 : ContDiffOn ℝ ∞ (fun z : P × (ℝ × ℝ) => D.plaque c z.2) (U ×ˢ univ) :=
    ((D.plaque_contDiff c).comp contDiff_snd).contDiffOn
  exact h1.add (h2.smul ((hκ c).sub h3))

/-- The partial derivatives of the charts of a coupon are jointly smooth in the parameter and
the point of the plane. -/
theorem contDiffOn_fderiv_familyChart (hU : IsOpen U)
    (hκ : ∀ c, ContDiffOn ℝ ∞ (uncurry (κ c)) (U ×ˢ univ)) (c : Fin D.graph.coupons)
    (w : ℝ × ℝ) :
    ContDiffOn ℝ ∞ (fun z : P × (ℝ × ℝ) => fderiv ℝ (τ.familyChart β κ c z.1) z.2 w)
      (U ×ˢ univ) :=
  contDiffOn_fderiv_snd_apply hU (contDiffOn_familyChart hκ c) w

/-- The normal vectors of the charts of a coupon are jointly smooth in the parameter and the
point of the plane. -/
theorem contDiffOn_chartNormal_familyChart (hU : IsOpen U)
    (hκ : ∀ c, ContDiffOn ℝ ∞ (uncurry (κ c)) (U ×ˢ univ)) (c : Fin D.graph.coupons) :
    ContDiffOn ℝ ∞ (fun z : P × (ℝ × ℝ) => chartNormal (τ.familyChart β κ c z.1) z.2)
      (U ×ˢ univ) :=
  (ContDiff.cross3 contDiff_fst contDiff_snd).comp_contDiffOn
    ((contDiffOn_fderiv_familyChart hU hκ c (1, 0)).prodMk
      (contDiffOn_fderiv_familyChart hU hκ c (0, 1)))

/-- The speed of a leg is smooth in the parameter, where the determinant in its formula does
not vanish. -/
theorem contDiffOn_familySpeed (hU : IsOpen U)
    (hγ : ∀ r, ContDiffOn ℝ ∞ (uncurry (γ r)) (U ×ˢ univ))
    (hκ : ∀ c, ContDiffOn ℝ ∞ (uncurry (κ c)) (U ×ˢ univ)) (ℓ : D.graph.Leg)
    (hx : ContDiffOn ℝ ∞ (x ℓ) U) (hdet : ∀ p ∈ U, det3
      (fderiv ℝ (τ.familyChart β κ ℓ.coupon p) (x ℓ p, level ℓ.top) (1, 0))
      (fderiv ℝ (τ.familyChart β κ ℓ.coupon p) (x ℓ p, level ℓ.top) (0, 1))
      (chartNormal (τ.familyChart β κ ℓ.coupon p) (x ℓ p, level ℓ.top)) ≠ 0) :
    ContDiffOn ℝ ∞ (τ.familySpeed β γ κ x ℓ) U := by
  have hb : ContDiffOn ℝ ∞ (fun p : P => (p, x ℓ p, level ℓ.top)) U :=
    contDiff_id.contDiffOn.prodMk (hx.prodMk contDiffOn_const)
  have hbm : MapsTo (fun p : P => (p, x ℓ p, level ℓ.top)) U (U ×ˢ univ) :=
    fun p hp => ⟨hp, mem_univ _⟩
  have h10 : ContDiffOn ℝ ∞
      (fun p : P => fderiv ℝ (τ.familyChart β κ ℓ.coupon p) (x ℓ p, level ℓ.top) (1, 0)) U :=
    (contDiffOn_fderiv_familyChart hU hκ ℓ.coupon (1, 0)).comp hb hbm
  have h01 : ContDiffOn ℝ ∞
      (fun p : P => fderiv ℝ (τ.familyChart β κ ℓ.coupon p) (x ℓ p, level ℓ.top) (0, 1)) U :=
    (contDiffOn_fderiv_familyChart hU hκ ℓ.coupon (0, 1)).comp hb hbm
  have hN : ContDiffOn ℝ ∞
      (fun p : P => chartNormal (τ.familyChart β κ ℓ.coupon p) (x ℓ p, level ℓ.top)) U :=
    ((contDiffOn_chartNormal_familyChart (τ := τ) (β := β) hU hκ ℓ.coupon).comp hb hbm :)
  have hl : ContDiffOn ℝ ∞ (fun p : P => (p, level (D.graph.legEnd ℓ).2)) U :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  have hd : ContDiffOn ℝ ∞
      (fun p : P => deriv (γ (D.graph.legEnd ℓ).1 p) (level (D.graph.legEnd ℓ).2)) U :=
    (contDiffOn_fderiv_snd_apply hU (hγ (D.graph.legEnd ℓ).1) (1 : ℝ)).comp hl
      fun p hp => ⟨hp, mem_univ _⟩
  have hnum : ContDiffOn ℝ ∞ (fun p : P =>
      det3 (fderiv ℝ (τ.familyChart β κ ℓ.coupon p) (x ℓ p, level ℓ.top) (1, 0))
        (outward (D.graph.legEnd ℓ).2 •
          deriv (γ (D.graph.legEnd ℓ).1 p) (level (D.graph.legEnd ℓ).2))
        (chartNormal (τ.familyChart β κ ℓ.coupon p) (x ℓ p, level ℓ.top))) U :=
    contDiff_det3.comp_contDiffOn (h10.prodMk ((hd.const_smul _).prodMk hN))
  have hden : ContDiffOn ℝ ∞ (fun p : P =>
      det3 (fderiv ℝ (τ.familyChart β κ ℓ.coupon p) (x ℓ p, level ℓ.top) (1, 0))
        (fderiv ℝ (τ.familyChart β κ ℓ.coupon p) (x ℓ p, level ℓ.top) (0, 1))
        (chartNormal (τ.familyChart β κ ℓ.coupon p) (x ℓ p, level ℓ.top))) U :=
    contDiff_det3.comp_contDiffOn (h10.prodMk (h01.prodMk hN))
  exact (contDiffOn_const.mul hnum).div hden hdet

/-- The continuation of a leg is jointly smooth in the parameter and the time, where the speed
of the leg is smooth. -/
theorem contDiffOn_familyCont (hκ : ∀ c, ContDiffOn ℝ ∞ (uncurry (κ c)) (U ×ˢ univ))
    (ℓ : D.graph.Leg) (hx : ContDiffOn ℝ ∞ (x ℓ) U)
    (hsp : ContDiffOn ℝ ∞ (τ.familySpeed β γ κ x ℓ) U) :
    ContDiffOn ℝ ∞ (fun z : P × ℝ => τ.familyCont β γ κ x ℓ z.1 z.2) (U ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : P × ℝ => τ.familySpeed β γ κ x ℓ z.1 * z.2) (U ×ˢ univ) :=
    (hsp.comp contDiff_fst.contDiffOn fun z hz => hz.1).mul contDiff_snd.contDiffOn
  have h2 : ContDiffOn ℝ ∞
      (fun z : P × ℝ => (z.1, τ.legCurveFrom ℓ (x ℓ z.1) (τ.familySpeed β γ κ x ℓ z.1 * z.2)))
      (U ×ˢ univ) :=
    contDiff_fst.contDiffOn.prodMk ((τ.contDiff_legCurveFrom ℓ).comp_contDiffOn
      ((hx.comp contDiff_fst.contDiffOn fun z hz => hz.1).prodMk h1))
  exact (contDiffOn_familyChart hκ ℓ.coupon).comp h2 fun z hz => ⟨hz.1, mem_univ _⟩

/-- The framing along the continuation of a leg is jointly smooth in the parameter and the
time, where the speed of the leg is smooth. -/
theorem contDiffOn_familyContFrame (hU : IsOpen U)
    (hκ : ∀ c, ContDiffOn ℝ ∞ (uncurry (κ c)) (U ×ˢ univ))
    (ℓ : D.graph.Leg) (hx : ContDiffOn ℝ ∞ (x ℓ) U)
    (hsp : ContDiffOn ℝ ∞ (τ.familySpeed β γ κ x ℓ) U) :
    ContDiffOn ℝ ∞ (fun z : P × ℝ => τ.familyContFrame β γ κ x ℓ z.1 z.2) (U ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : P × ℝ => τ.familySpeed β γ κ x ℓ z.1 * z.2) (U ×ˢ univ) :=
    (hsp.comp contDiff_fst.contDiffOn fun z hz => hz.1).mul contDiff_snd.contDiffOn
  have h2 : ContDiffOn ℝ ∞
      (fun z : P × ℝ => (z.1, τ.legCurveFrom ℓ (x ℓ z.1) (τ.familySpeed β γ κ x ℓ z.1 * z.2)))
      (U ×ˢ univ) :=
    contDiff_fst.contDiffOn.prodMk ((τ.contDiff_legCurveFrom ℓ).comp_contDiffOn
      ((hx.comp contDiff_fst.contDiffOn fun z hz => hz.1).prodMk h1))
  have h3 := (contDiffOn_chartNormal_familyChart (τ := τ) (β := β) hU hκ ℓ.coupon).comp h2
    fun z hz => ⟨hz.1, mem_univ _⟩
  exact h3

/-- The time by which a ribbon is prolonged beyond a base is smooth in the parameter, where the
speeds of the legs are smooth and do not vanish. -/
theorem contDiffOn_familyEndLead (hsp : ∀ ℓ, ContDiffOn ℝ ∞ (τ.familySpeed β γ κ x ℓ) U)
    (hne : ∀ ℓ, ∀ p ∈ U, τ.familySpeed β γ κ x ℓ p ≠ 0) (b : Fin D.graph.ribbons × Bool) :
    ContDiffOn ℝ ∞ (τ.familyEndLead β γ κ x b) U := by
  unfold familyEndLead
  cases D.graph.legOf b with
  | none => exact contDiffOn_const
  | some ℓ => exact contDiffOn_const.div (hsp ℓ) (hne ℓ)

/-- The continuation of a ribbon beyond a base is jointly smooth in the parameter and the
time. -/
theorem contDiffOn_familyEndCont (hκ : ∀ c, ContDiffOn ℝ ∞ (uncurry (κ c)) (U ×ˢ univ))
    (hx : ∀ ℓ, ContDiffOn ℝ ∞ (x ℓ) U)
    (hsp : ∀ ℓ, ContDiffOn ℝ ∞ (τ.familySpeed β γ κ x ℓ) U) (b : Fin D.graph.ribbons × Bool) :
    ContDiffOn ℝ ∞ (fun z : P × ℝ => τ.familyEndCont β γ κ x b z.1 z.2) (U ×ˢ univ) := by
  unfold familyEndCont
  cases D.graph.legOf b with
  | none => exact contDiffOn_const
  | some ℓ => exact contDiffOn_familyCont hκ ℓ (hx ℓ) (hsp ℓ)

/-- The framing of the continuation of a ribbon beyond a base is jointly smooth in the
parameter and the time. -/
theorem contDiffOn_familyEndFrame (hU : IsOpen U)
    (hκ : ∀ c, ContDiffOn ℝ ∞ (uncurry (κ c)) (U ×ˢ univ))
    (hx : ∀ ℓ, ContDiffOn ℝ ∞ (x ℓ) U)
    (hsp : ∀ ℓ, ContDiffOn ℝ ∞ (τ.familySpeed β γ κ x ℓ) U) (b : Fin D.graph.ribbons × Bool) :
    ContDiffOn ℝ ∞ (fun z : P × ℝ => τ.familyEndFrame β γ κ x b z.1 z.2) (U ×ˢ univ) := by
  unfold familyEndFrame
  cases D.graph.legOf b with
  | none => exact contDiffOn_const
  | some ℓ => exact contDiffOn_familyContFrame hU hκ ℓ (hx ℓ) (hsp ℓ)

/-- A ribbon with two ends spliced to families of curves that are jointly smooth in the
parameter and the time is jointly smooth: the common shape of `familyCutPath` and
`familyCutFramePath`. -/
theorem contDiffOn_splice {g : P → ℝ → ℝ × ℝ × ℝ} {c₁ c₀ : P → ℝ → ℝ × ℝ × ℝ} (a₁ a₀ δ : ℝ)
    (hg : ContDiffOn ℝ ∞ (uncurry g) (U ×ˢ univ))
    (h₁ : ContDiffOn ℝ ∞ (fun z : P × ℝ => c₁ z.1 z.2) (U ×ˢ univ))
    (h₀ : ContDiffOn ℝ ∞ (fun z : P × ℝ => c₀ z.1 z.2) (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : P × ℝ => g z.1 z.2 +
      (a₁ * smoothStep δ (2 * δ) (z.2 - 1)) • (c₁ z.1 (z.2 - 1) - g z.1 z.2) +
      (a₀ * smoothStep δ (2 * δ) (-z.2)) • (c₀ z.1 (-z.2) - g z.1 z.2)) (U ×ˢ univ) := by
  have hstr : ContDiffOn ℝ ∞ (fun z : P × ℝ => g z.1 z.2) (U ×ˢ univ) := hg
  have hup : ContDiffOn ℝ ∞ (fun z : P × ℝ => (z.1, z.2 - 1)) (U ×ˢ univ) :=
    (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
  have hdown : ContDiffOn ℝ ∞ (fun z : P × ℝ => (z.1, -z.2)) (U ×ˢ univ) :=
    (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn
  have hmaps : ∀ {f : P × ℝ → P × ℝ}, (∀ z, (f z).1 = z.1) → MapsTo f (U ×ˢ univ) (U ×ˢ univ) :=
    fun hf z hz => ⟨by rw [hf]; exact hz.1, mem_univ _⟩
  have hs1 : ContDiffOn ℝ ∞ (fun z : P × ℝ => smoothStep δ (2 * δ) (z.2 - 1)) (U ×ˢ univ) :=
    ((contDiff_smoothStep δ (2 * δ)).comp (contDiff_snd.sub contDiff_const)).contDiffOn
  have hs0 : ContDiffOn ℝ ∞ (fun z : P × ℝ => smoothStep δ (2 * δ) (-z.2)) (U ×ˢ univ) :=
    ((contDiff_smoothStep δ (2 * δ)).comp contDiff_snd.neg).contDiffOn
  exact (hstr.add ((contDiffOn_const.mul hs1).smul
    ((h₁.comp hup (hmaps fun z => rfl)).sub hstr))).add
      ((contDiffOn_const.mul hs0).smul ((h₀.comp hdown (hmaps fun z => rfl)).sub hstr))

/-- The change of parameter of a cut ribbon is jointly smooth. -/
theorem contDiffOn_familyCutParam (hsp : ∀ ℓ, ContDiffOn ℝ ∞ (τ.familySpeed β γ κ x ℓ) U)
    (hne : ∀ ℓ, ∀ p ∈ U, τ.familySpeed β γ κ x ℓ p ≠ 0) (r : Fin D.graph.ribbons) :
    ContDiffOn ℝ ∞ (fun z : P × ℝ => τ.familyCutParam β γ κ x r z.1 z.2) (U ×ˢ univ) := by
  have hl : ∀ b, ContDiffOn ℝ ∞ (fun z : P × ℝ => τ.familyEndLead β γ κ x b z.1) (U ×ˢ univ) :=
    fun b => (contDiffOn_familyEndLead hsp hne b).comp contDiff_fst.contDiffOn fun z hz => hz.1
  unfold familyCutParam
  exact (hl (r, false)).neg.add (contDiff_snd.contDiffOn.mul
    ((contDiffOn_const.add (hl (r, false))).add (hl (r, true))))

/-- The formula of the cut ribbons is jointly smooth in the parameter and the parameter of the
ribbon, where the speeds of the legs are smooth and do not vanish. -/
theorem contDiffOn_familyCutStrand (hγ : ∀ r, ContDiffOn ℝ ∞ (uncurry (γ r)) (U ×ˢ univ))
    (hκ : ∀ c, ContDiffOn ℝ ∞ (uncurry (κ c)) (U ×ˢ univ))
    (hx : ∀ ℓ, ContDiffOn ℝ ∞ (x ℓ) U)
    (hsp : ∀ ℓ, ContDiffOn ℝ ∞ (τ.familySpeed β γ κ x ℓ) U)
    (hne : ∀ ℓ, ∀ p ∈ U, τ.familySpeed β γ κ x ℓ p ≠ 0) (δ : ℝ) (r : Fin D.graph.ribbons) :
    ContDiffOn ℝ ∞ (τ.familyCutStrand β γ κ x δ r) (U ×ˢ univ) := by
  have hpath : ContDiffOn ℝ ∞ (fun z : P × ℝ => τ.familyCutPath β γ κ x δ r z.1 z.2)
      (U ×ˢ univ) := by
    unfold familyCutPath
    exact contDiffOn_splice _ _ δ (hγ r) (contDiffOn_familyEndCont hκ hx hsp (r, true))
      (contDiffOn_familyEndCont hκ hx hsp (r, false))
  exact hpath.comp (contDiff_fst.contDiffOn.prodMk (contDiffOn_familyCutParam hsp hne r))
    fun _ hz => ⟨hz.1, mem_univ _⟩

/-- The formula of the framings of the cut ribbons is jointly smooth in the parameter and the
parameter of the ribbon, where the speeds of the legs are smooth and do not vanish. -/
theorem contDiffOn_familyCutFraming (hU : IsOpen U)
    (hν : ∀ r, ContDiffOn ℝ ∞ (uncurry (ν r)) (U ×ˢ univ))
    (hκ : ∀ c, ContDiffOn ℝ ∞ (uncurry (κ c)) (U ×ˢ univ))
    (hx : ∀ ℓ, ContDiffOn ℝ ∞ (x ℓ) U)
    (hsp : ∀ ℓ, ContDiffOn ℝ ∞ (τ.familySpeed β γ κ x ℓ) U)
    (hne : ∀ ℓ, ∀ p ∈ U, τ.familySpeed β γ κ x ℓ p ≠ 0) (δ : ℝ) (r : Fin D.graph.ribbons) :
    ContDiffOn ℝ ∞ (τ.familyCutFraming β γ ν κ x δ r) (U ×ˢ univ) := by
  have hpath : ContDiffOn ℝ ∞ (fun z : P × ℝ => τ.familyCutFramePath β γ ν κ x δ r z.1 z.2)
      (U ×ˢ univ) := by
    unfold familyCutFramePath
    exact contDiffOn_splice _ _ δ (hν r) (contDiffOn_familyEndFrame hU hκ hx hsp (r, true))
      (contDiffOn_familyEndFrame hU hκ hx hsp (r, false))
  exact hpath.comp (contDiff_fst.contDiffOn.prodMk (contDiffOn_familyCutParam hsp hne r))
    fun _ hz => ⟨hz.1, mem_univ _⟩

end Smooth

/-- **The cut ribbons of a family of diagrams are jointly smooth.** Let `γ`, `ν`, `κ` be
families of ribbons, framings and squares that are jointly smooth on the product of an open set
`U` of parameters and the line or the plane, let the positions `x ℓ` be smooth on `U`, and
suppose that every parameter of `U` carries a diagram of the family, with the graph of `D` and
its legs at the positions `x ℓ p`, and a system of tails of it that follows `τ`. Then there are
maps `γc r` and `νc r`, jointly smooth on the product of `U` and the line, such that for every diagram of the family at a
parameter `p` and every system of tails of it that follows `τ`, the ribbons and framings of the
cut diagram are `γc r (p, ·)` and `νc r (p, ·)`. -/
theorem exists_contDiffOn_cut_of_follows (τ : D.TailSystem) (β : ∀ c, (τ c).Blend) {U : Set P}
    (hU : IsOpen U) {γ ν : Fin D.graph.ribbons → P → ℝ → ℝ × ℝ × ℝ}
    {κ : Fin D.graph.coupons → P → ℝ × ℝ → ℝ × ℝ × ℝ} {x : D.graph.Leg → P → ℝ}
    (hγ : ∀ r, ContDiffOn ℝ ∞ (uncurry (γ r)) (U ×ˢ univ))
    (hν : ∀ r, ContDiffOn ℝ ∞ (uncurry (ν r)) (U ×ˢ univ))
    (hκ : ∀ c, ContDiffOn ℝ ∞ (uncurry (κ c)) (U ×ˢ univ))
    (hxs : ∀ ℓ, ContDiffOn ℝ ∞ (x ℓ) U)
    (hex : ∀ p ∈ U, ∃ (A' B' : Boundary C) (D' : Diagram A' B') (e : D'.graph = D.graph)
      (τ' : D'.TailSystem),
      (∀ r, D'.strand (Fin.cast (congrArg ribbons e.symm) r) = γ r p) ∧
      (∀ c, D'.plaque (Fin.cast (congrArg coupons e.symm) c) = κ c p) ∧
      (∀ ℓ : D.graph.Leg, D'.legX (ℓ.cast e.symm) = x ℓ p) ∧ τ'.Follows τ β e)
    (δ : ℝ) :
    ∃ γc νc : Fin D.graph.ribbons → P × ℝ → ℝ × ℝ × ℝ,
      (∀ r, ContDiffOn ℝ ∞ (γc r) (U ×ˢ univ)) ∧ (∀ r, ContDiffOn ℝ ∞ (νc r) (U ×ˢ univ)) ∧
      ∀ (p : P) {A' B' : Boundary C} (D' : Diagram A' B') (e : D'.graph = D.graph),
        (∀ r, D'.strand (Fin.cast (congrArg ribbons e.symm) r) = γ r p) →
        (∀ r, D'.framing (Fin.cast (congrArg ribbons e.symm) r) = ν r p) →
        (∀ c, D'.plaque (Fin.cast (congrArg coupons e.symm) c) = κ c p) →
        (∀ ℓ : D.graph.Leg, D'.legX (ℓ.cast e.symm) = x ℓ p) →
        ∀ τ' : D'.TailSystem, τ'.Follows τ β e → ∀ r,
          τ'.cutStrand δ (Fin.cast (congrArg ribbons e.symm) r) = (fun s => γc r (p, s)) ∧
          τ'.cutFraming δ (Fin.cast (congrArg ribbons e.symm) r) = fun s => νc r (p, s) := by
  have key : ∀ p ∈ U, ∀ ℓ : D.graph.Leg,
      0 < det3 (fderiv ℝ (τ.familyChart β κ ℓ.coupon p) (x ℓ p, level ℓ.top) (1, 0))
        (fderiv ℝ (τ.familyChart β κ ℓ.coupon p) (x ℓ p, level ℓ.top) (0, 1))
        (chartNormal (τ.familyChart β κ ℓ.coupon p) (x ℓ p, level ℓ.top)) ∧
      0 < τ.familySpeed β γ κ x ℓ p := by
    intro p hp ℓ
    obtain ⟨A', B', D', e, τ', hs, hk, hx, hfol⟩ := hex p hp
    have h : τ'.FollowsAt τ β e γ κ x p := ⟨hfol, hs, hk, hx⟩
    exact ⟨h.det3_pos ℓ, h.familySpeed_pos ℓ⟩
  have hsp : ∀ ℓ, ContDiffOn ℝ ∞ (τ.familySpeed β γ κ x ℓ) U := fun ℓ =>
    contDiffOn_familySpeed hU hγ hκ ℓ (hxs ℓ) fun p hp => (key p hp ℓ).1.ne'
  have hne : ∀ ℓ, ∀ p ∈ U, τ.familySpeed β γ κ x ℓ p ≠ 0 := fun ℓ p hp => (key p hp ℓ).2.ne'
  refine ⟨τ.familyCutStrand β γ κ x δ, τ.familyCutFraming β γ ν κ x δ,
    contDiffOn_familyCutStrand hγ hκ hxs hsp hne δ,
    contDiffOn_familyCutFraming hU hν hκ hxs hsp hne δ, ?_⟩
  intro p A' B' D' e hs hf hk hx τ' hfol r
  have h : τ'.FollowsAt τ β e γ κ x p := ⟨hfol, hs, hk, hx⟩
  exact ⟨h.cutStrand δ r, h.cutFraming hf δ r⟩

end TailSystem

end Diagram

end RibbonGraphB

end
