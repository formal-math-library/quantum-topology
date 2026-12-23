/-
Fine splicing widths for the tails that follow a moving diagram.
-/
import Canon.Lemmas.RibbonGraph.Tail.Cont
import Canon.Lemmas.RibbonGraph.Tail.FineMoving

/-!
# Fine splicing widths for the tails that follow a moving diagram

Let `τ` be a separated system of tails of a ribbon diagram `D`, and let `γ r p`, `ν r p`,
`κ c p` be families of curves, of vector fields and of squares that are the ribbons, framings
and squares of `D` at the parameter `p₀`, the curves and the squares continuously differentiable
and the vector fields continuous in the parameter and the point, and let `x ℓ p` be positions of
the legs, continuous at `p₀`, that are those of `D` there. Then the small splicing widths are
fine, with one window, for every system of tails that follows `τ` in a diagram with the graph of
`D`, the ribbons `γ r p`, the framings `ν r p` and the squares `κ c p`, whose legs are attached
at the positions `x ℓ p`, for all parameters `p` near `p₀`
(`RibbonGraphB.Diagram.TailSystem.eventually_isFine_of_follows`).

The continuations of the legs of such a following system depend only on the parameter: they are
the plane curves of the legs of `τ`, run at the speed `followSpeed` at which the curve `γ r p`
crosses the base of the chart moved with `κ c p`, in that chart (`followCont`, with the framing
`followContFrame`). As the parameter tends to `p₀` they tend to the continuations of the legs of
`τ`, jointly with the time, and so do their velocities and framings; this is what the uniform
fineness of a moving diagram (`eventually_isFine_of_continuousAt`) asks for.

## Main definitions

* `RibbonGraphB.Leg.speedFrom`: the speed of a leg, as a function of the chart, of the ribbon
  and of the position of the leg.
* `RibbonGraphB.Diagram.TailSystem.followSpeed`, `followCont`, `followContFrame`: the speed, the
  continuation and its framing of a leg for the member at a parameter of the families.

## Main statements

* `RibbonGraphB.Diagram.TailSystem.Follows.cont_eq_followCont`, `contFrame_eq_followContFrame`,
  `lead_eq`, `fderiv_chart_legBase`: the continuations of a system of tails that follows `τ`.
* `RibbonGraphB.Diagram.TailSystem.tendsto_followSpeed`, `tendsto_followCont`,
  `tendsto_deriv_followCont`, `tendsto_followContFrame`: their limits as the parameter tends to
  `p₀`.
* `RibbonGraphB.Diagram.TailSystem.eventually_isFine_of_follows`: the uniform fineness.
-/

open CategoryTheory MonoidalCategory Set Function Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-! ### Limits of determinants, vector products and derivatives of families -/

section Limits

variable {α : Type*} {l : Filter α}

/-- The determinant `det3` of three vectors of space is continuous: if `f`, `g` and `h` tend to `a`,
`b` and `c`, then `det3 (f x) (g x) (h x)` tends to `det3 a b c`. -/
theorem tendsto_det3 {f g h : α → ℝ × ℝ × ℝ} {a b c : ℝ × ℝ × ℝ} (hf : Tendsto f l (𝓝 a))
    (hg : Tendsto g l (𝓝 b)) (hh : Tendsto h l (𝓝 c)) :
    Tendsto (fun x => det3 (f x) (g x) (h x)) l (𝓝 (det3 a b c)) := by
  have hc : Continuous fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      det3 z.1 z.2.1 z.2.2 := by
    unfold det3
    fun_prop
  exact (hc.tendsto (a, b, c)).comp (hf.prodMk_nhds (hg.prodMk_nhds hh))

/-- The vector product `cross3` is continuous: if `f` and `g` tend to `a` and `b`, then `cross3 (f
x) (g x)` tends to `cross3 a b`. -/
theorem tendsto_cross3 {f g : α → ℝ × ℝ × ℝ} {a b : ℝ × ℝ × ℝ} (hf : Tendsto f l (𝓝 a))
    (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun x => cross3 (f x) (g x)) l (𝓝 (cross3 a b)) := by
  have hc : Continuous fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => cross3 z.1 z.2 := by
    unfold cross3
    fun_prop
  exact (hc.tendsto (a, b)).comp (hf.prodMk_nhds hg)

variable {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- If continuous linear maps `f a` tend to `L` and vectors `g a` tend to `y`, then the values `f a
(g a)` tend to `L y`. -/
theorem tendsto_clm_apply {f : α → E →L[ℝ] G} {g : α → E} {L : E →L[ℝ] G} {y : E}
    (hf : Tendsto f l (𝓝 L)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun a => f a (g a)) l (𝓝 (L y)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := G)).continuous.tendsto (L, y)).comp
    (hf.prodMk_nhds hg)

/-- The derivatives of the members of a family, at points that converge, converge when the
parameter converges to one near which the family is jointly continuously differentiable. -/
theorem tendsto_fderiv_family {K : P → E → G} {p₀ : P} {q₀ : E}
    (hK : ContDiffAt ℝ 1 (uncurry K) (p₀, q₀)) {π : α → P} {q : α → E}
    (hπ : Tendsto π l (𝓝 p₀)) (hq : Tendsto q l (𝓝 q₀)) :
    Tendsto (fun a => fderiv ℝ (K (π a)) (q a)) l (𝓝 (fderiv ℝ (K p₀) q₀)) :=
  (ImmersionOpen.continuousAt_fderiv hK).tendsto.comp (hπ.prodMk_nhds hq)

/-- The velocities of the members of a family of curves, at times that converge, converge when
the parameter converges to one near which the family is jointly continuously differentiable. -/
theorem tendsto_deriv_family {K : P → ℝ → G} {p₀ : P} {s₀ : ℝ}
    (hK : ContDiffAt ℝ 1 (uncurry K) (p₀, s₀)) {π : α → P} {s : α → ℝ}
    (hπ : Tendsto π l (𝓝 p₀)) (hs : Tendsto s l (𝓝 s₀)) :
    Tendsto (fun a => deriv (K (π a)) (s a)) l (𝓝 (deriv (K p₀) s₀)) := by
  simp only [← fderiv_apply_one_eq_deriv]
  exact tendsto_clm_apply (tendsto_fderiv_family hK hπ hs) tendsto_const_nhds

end Limits

/-! ### The speed of a leg as a function of the chart, the ribbon and the position -/

/-- The speed with which the curve `g`, attached at the position `x` of a base of the square `K`
as the leg `ℓ` is attached in its ribbon graph, crosses that base, measured in the chart `K`. -/
def Leg.speedFrom {Γ : RibbonGraphB} (ℓ : Γ.Leg) (K : ℝ × ℝ → ℝ × ℝ × ℝ) (g : ℝ → ℝ × ℝ × ℝ)
    (x : ℝ) : ℝ :=
  -outward ℓ.top *
    det3 (fderiv ℝ K (x, level ℓ.top) (1, 0))
      (outward (Γ.legEnd ℓ).2 • deriv g (level (Γ.legEnd ℓ).2))
      (chartNormal K (x, level ℓ.top)) /
    det3 (fderiv ℝ K (x, level ℓ.top) (1, 0)) (fderiv ℝ K (x, level ℓ.top) (0, 1))
      (chartNormal K (x, level ℓ.top))

/-- The speed `Leg.speedFrom` of a leg does not change when the leg is carried to an equal ribbon
graph by `Leg.cast`. -/
theorem Leg.speedFrom_cast {Γ' Γ : RibbonGraphB} (e : Γ' = Γ) (ℓ : Γ'.Leg)
    (K : ℝ × ℝ → ℝ × ℝ × ℝ) (g : ℝ → ℝ × ℝ × ℝ) (x : ℝ) :
    (ℓ.cast e).speedFrom K g x = ℓ.speedFrom K g x := by
  subst e
  rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace Tail

variable {c : Fin D.graph.coupons} (T : D.Tail c) (β : T.Blend) {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {κ : P → ℝ × ℝ → ℝ × ℝ × ℝ} {p₀ : P} {α : Type*}
  {l : Filter α} {π : α → P} {q : α → ℝ × ℝ} {q₀ : ℝ × ℝ}

/-- The charts that follow a family of squares converge to the chart of the tail, at points that
converge, as the parameter tends to one at which the family is the square of the coupon. -/
theorem tendsto_followChart (hκ : ∀ q, ContDiffAt ℝ 1 (uncurry κ) (p₀, q))
    (hκ₀ : κ p₀ = D.plaque c) (hπ : Tendsto π l (𝓝 p₀)) (hq : Tendsto q l (𝓝 q₀)) :
    Tendsto (fun a => T.followChart β (κ (π a)) (q a)) l (𝓝 (T.chart q₀)) := by
  have h0 : T.followChart β (κ p₀) = T.chart := by rw [hκ₀, followChart_plaque]
  rw [← h0]
  exact (T.contDiffAt_followChart_family β (hκ q₀)).continuousAt.tendsto.comp
    (hπ.prodMk_nhds hq)

/-- The derivatives of the charts that follow a family of squares converge to the derivative of
the chart of the tail. -/
theorem tendsto_fderiv_followChart (hκ : ∀ q, ContDiffAt ℝ 1 (uncurry κ) (p₀, q))
    (hκ₀ : κ p₀ = D.plaque c) (hπ : Tendsto π l (𝓝 p₀)) (hq : Tendsto q l (𝓝 q₀)) :
    Tendsto (fun a => fderiv ℝ (T.followChart β (κ (π a))) (q a)) l
      (𝓝 (fderiv ℝ T.chart q₀)) := by
  have h0 : T.followChart β (κ p₀) = T.chart := by rw [hκ₀, followChart_plaque]
  rw [← h0]
  exact tendsto_fderiv_family (K := fun p => T.followChart β (κ p))
    (T.contDiffAt_followChart_family β (hκ q₀)) hπ hq

/-- The normal vectors of the charts that follow a family of squares converge to the normal
vector of the chart of the tail. -/
theorem tendsto_chartNormal_followChart (hκ : ∀ q, ContDiffAt ℝ 1 (uncurry κ) (p₀, q))
    (hκ₀ : κ p₀ = D.plaque c) (hπ : Tendsto π l (𝓝 p₀)) (hq : Tendsto q l (𝓝 q₀)) :
    Tendsto (fun a => chartNormal (T.followChart β (κ (π a))) (q a)) l
      (𝓝 (chartNormal T.chart q₀)) := by
  have h := T.tendsto_fderiv_followChart β hκ hκ₀ hπ hq
  exact tendsto_cross3 (tendsto_clm_apply h tendsto_const_nhds)
    (tendsto_clm_apply h tendsto_const_nhds)

/-- The charts that follow a family of squares are differentiable at the points and for the
parameters near a point and a parameter at which the family is jointly continuously
differentiable. -/
theorem eventually_differentiableAt_followChart (hκ : ContDiffAt ℝ 1 (uncurry κ) (p₀, q₀)) :
    ∀ᶠ z : P × (ℝ × ℝ) in 𝓝 (p₀, q₀), DifferentiableAt ℝ (T.followChart β (κ z.1)) z.2 := by
  filter_upwards [(T.contDiffAt_followChart_family β hκ).eventually (by simp)] with z hz
  have h0 : HasFDerivAt (uncurry fun p => T.followChart β (κ p)) _ (z.1, z.2) :=
    (hz.differentiableAt one_ne_zero).hasFDerivAt
  exact (h0.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).differentiableAt

end Tail

namespace TailSystem

/-- The continuation of a leg in the chart is jointly smooth in the position of the leg and the
time. -/
theorem contDiff_legCurveFrom (τ : D.TailSystem) (ℓ : D.graph.Leg) :
    ContDiff ℝ ∞ (uncurry (τ.legCurveFrom ℓ)) := by
  show ContDiff ℝ ∞ fun z : ℝ × ℝ => τ.legCurveFrom ℓ z.1 z.2
  unfold legCurveFrom
  split_ifs
  · exact contDiff_shiftCurve (E := ℝ × ℝ) contDiff_fst contDiff_const contDiff_snd
  · exact contDiff_turnCurve (E := ℝ × ℝ) _ _ contDiff_fst contDiff_const contDiff_snd

/-! ### The speed of a leg -/

/-- The speed `legSpeed` of a leg is `Leg.speedFrom` for the chart of the tail of its coupon, the
strand of its ribbon and the position of the leg in the diagram. -/
theorem legSpeed_eq_speedFrom (τ : D.TailSystem) (ℓ : D.graph.Leg) :
    τ.legSpeed ℓ =
      ℓ.speedFrom (τ ℓ.coupon).chart (D.strand (D.graph.legEnd ℓ).1) (D.legX ℓ) := rfl

/-- The speed of a leg of a system of tails that follows `τ`, in terms of the followed chart. -/
theorem Follows.legSpeed {A' B' : Boundary C} {D' : Diagram A' B'} {τ' : D'.TailSystem}
    {τ : D.TailSystem} {β : ∀ c, (τ c).Blend} {e : D'.graph = D.graph} (h : τ'.Follows τ β e)
    (ℓ : D.graph.Leg) :
    τ'.legSpeed (ℓ.cast e.symm) =
      ℓ.speedFrom ((τ ℓ.coupon).followChart (β ℓ.coupon)
          (D'.plaque (Fin.cast (congrArg coupons e.symm) ℓ.coupon)))
        (D'.strand (Fin.cast (congrArg ribbons e.symm) (D.graph.legEnd ℓ).1))
        (D'.legX (ℓ.cast e.symm)) := by
  rw [legSpeed_eq_speedFrom, Leg.speedFrom_cast, legEnd_cast, ← h.chart]
  rfl

/-! ### The continuations of the legs in a family of ribbons and squares -/

section Follow

variable {P : Type*} (τ : D.TailSystem) (β : ∀ c, (τ c).Blend)
  (γ : Fin D.graph.ribbons → P → ℝ → ℝ × ℝ × ℝ)
  (κ : Fin D.graph.coupons → P → ℝ × ℝ → ℝ × ℝ × ℝ) (x : D.graph.Leg → P → ℝ)

/-- The speed of a leg of `D` for the member at the parameter `p` of a family of curves `γ` and
of squares `κ`: the speed with which the curve `γ r p` of the ribbon of the leg crosses the base
of the chart of the tail moved with the square `κ c p`, at the position `x ℓ p` of the leg. -/
def followSpeed (ℓ : D.graph.Leg) (p : P) : ℝ :=
  ℓ.speedFrom ((τ ℓ.coupon).followChart (β ℓ.coupon) (κ ℓ.coupon p))
    (γ (D.graph.legEnd ℓ).1 p) (x ℓ p)

/-- The continuation of a leg of `D` for the member at the parameter `p` of the families: the
plane curve of the leg, run at the speed `followSpeed`, in the chart of the tail moved with the
square `κ c p`. -/
def followCont (ℓ : D.graph.Leg) (p : P) (t : ℝ) : ℝ × ℝ × ℝ :=
  (τ ℓ.coupon).followChart (β ℓ.coupon) (κ ℓ.coupon p)
    (τ.legCurveFrom ℓ (x ℓ p) (τ.followSpeed β γ κ x ℓ p * t))

/-- The framing of the continuation `followCont`: the normal vector of the moved chart. -/
def followContFrame (ℓ : D.graph.Leg) (p : P) (t : ℝ) : ℝ × ℝ × ℝ :=
  chartNormal ((τ ℓ.coupon).followChart (β ℓ.coupon) (κ ℓ.coupon p))
    (τ.legCurveFrom ℓ (x ℓ p) (τ.followSpeed β γ κ x ℓ p * t))

variable {γ κ x} {p₀ : P}

/-! #### At the parameter of the diagram -/

/-- At a parameter `p₀` at which the families `γ` and `κ` are the strands and the squares of `D`,
the speed `followSpeed` of a leg is its speed `legSpeed`. -/
theorem followSpeed_eq (hγ₀ : ∀ r, γ r p₀ = D.strand r) (hκ₀ : ∀ c, κ c p₀ = D.plaque c)
    (hx₀ : ∀ ℓ, x ℓ p₀ = D.legX ℓ) (ℓ : D.graph.Leg) :
    τ.followSpeed β γ κ x ℓ p₀ = τ.legSpeed ℓ := by
  rw [followSpeed, hγ₀, hκ₀, hx₀, Tail.followChart_plaque]
  rfl

/-- At a parameter `p₀` at which the families `γ` and `κ` are the strands and the squares of `D`,
the continuation `followCont` of a leg is its continuation `cont`. -/
theorem followCont_eq (hγ₀ : ∀ r, γ r p₀ = D.strand r) (hκ₀ : ∀ c, κ c p₀ = D.plaque c)
    (hx₀ : ∀ ℓ, x ℓ p₀ = D.legX ℓ) (ℓ : D.graph.Leg) :
    τ.followCont β γ κ x ℓ p₀ = τ.cont ℓ := by
  funext t
  rw [followCont, τ.followSpeed_eq β hγ₀ hκ₀ hx₀, hκ₀, hx₀, Tail.followChart_plaque]
  rfl

/-- At a parameter `p₀` at which the families `γ` and `κ` are the strands and the squares of `D`,
the framing `followContFrame` of a leg is its framing `contFrame`. -/
theorem followContFrame_eq (hγ₀ : ∀ r, γ r p₀ = D.strand r) (hκ₀ : ∀ c, κ c p₀ = D.plaque c)
    (hx₀ : ∀ ℓ, x ℓ p₀ = D.legX ℓ) (ℓ : D.graph.Leg) :
    τ.followContFrame β γ κ x ℓ p₀ = τ.contFrame ℓ := by
  funext t
  rw [followContFrame, τ.followSpeed_eq β hγ₀ hκ₀ hx₀, hκ₀, hx₀, Tail.followChart_plaque]
  rfl

/-- The velocity of the continuation of a leg for the member at a parameter of the families, at
a time at which the moved chart is differentiable at the point of the plane curve. -/
theorem hasDerivAt_followCont (ℓ : D.graph.Leg) (p : P) (t : ℝ)
    (hd : DifferentiableAt ℝ ((τ ℓ.coupon).followChart (β ℓ.coupon) (κ ℓ.coupon p))
      (τ.legCurveFrom ℓ (x ℓ p) (τ.followSpeed β γ κ x ℓ p * t))) :
    HasDerivAt (τ.followCont β γ κ x ℓ p)
      (fderiv ℝ ((τ ℓ.coupon).followChart (β ℓ.coupon) (κ ℓ.coupon p))
        (τ.legCurveFrom ℓ (x ℓ p) (τ.followSpeed β γ κ x ℓ p * t))
        (τ.followSpeed β γ κ x ℓ p •
          deriv (τ.legCurveFrom ℓ (x ℓ p)) (τ.followSpeed β γ κ x ℓ p * t))) t := by
  have hc : ContDiff ℝ ∞ (τ.legCurveFrom ℓ (x ℓ p)) :=
    (τ.contDiff_legCurveFrom ℓ).comp (contDiff_const.prodMk contDiff_id)
  have h1 : HasDerivAt (τ.legCurveFrom ℓ (x ℓ p))
      (deriv (τ.legCurveFrom ℓ (x ℓ p)) (τ.followSpeed β γ κ x ℓ p * t))
      (τ.followSpeed β γ κ x ℓ p * t) :=
    (hc.differentiable (by simp) _).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => τ.followSpeed β γ κ x ℓ p * t)
      (τ.followSpeed β γ κ x ℓ p) t := by
    simpa using (hasDerivAt_id t).const_mul (τ.followSpeed β γ κ x ℓ p)
  exact hd.hasFDerivAt.comp_hasDerivAt t (h1.scomp t h2)

/-! #### Limits as the parameter tends to that of the diagram -/

section Tendsto

variable [NormedAddCommGroup P] [NormedSpace ℝ P] {α : Type*} {l : Filter α} {π : α → P}
  {t : α → ℝ} {t₀ : ℝ}

omit [NormedSpace ℝ P] in
/-- The positions of a leg tend to the position of the leg. -/
theorem tendsto_position (hx : ∀ ℓ, ContinuousAt (x ℓ) p₀) (hx₀ : ∀ ℓ, x ℓ p₀ = D.legX ℓ)
    (ℓ : D.graph.Leg) (hπ : Tendsto π l (𝓝 p₀)) :
    Tendsto (fun a => x ℓ (π a)) l (𝓝 (D.legX ℓ)) := by
  rw [← hx₀ ℓ]
  exact (hx ℓ).tendsto.comp hπ

/-- The speeds of a leg tend to the speed of the leg. -/
theorem tendsto_followSpeed (hγ : ∀ r s, ContDiffAt ℝ 1 (uncurry (γ r)) (p₀, s))
    (hκ : ∀ c q, ContDiffAt ℝ 1 (uncurry (κ c)) (p₀, q)) (hγ₀ : ∀ r, γ r p₀ = D.strand r)
    (hκ₀ : ∀ c, κ c p₀ = D.plaque c) (hx : ∀ ℓ, ContinuousAt (x ℓ) p₀)
    (hx₀ : ∀ ℓ, x ℓ p₀ = D.legX ℓ) (ℓ : D.graph.Leg) (hπ : Tendsto π l (𝓝 p₀)) :
    Tendsto (fun a => τ.followSpeed β γ κ x ℓ (π a)) l (𝓝 (τ.legSpeed ℓ)) := by
  have hq : Tendsto (fun a => (x ℓ (π a), level ℓ.top)) l (𝓝 (D.legBase ℓ)) :=
    (tendsto_position hx hx₀ ℓ hπ).prodMk_nhds tendsto_const_nhds
  have hF := (τ ℓ.coupon).tendsto_fderiv_followChart (β ℓ.coupon) (hκ ℓ.coupon) (hκ₀ ℓ.coupon)
    hπ hq
  have h10 := tendsto_clm_apply hF (tendsto_const_nhds (x := ((1 : ℝ), (0 : ℝ))))
  have h01 := tendsto_clm_apply hF (tendsto_const_nhds (x := ((0 : ℝ), (1 : ℝ))))
  have hN := (τ ℓ.coupon).tendsto_chartNormal_followChart (β ℓ.coupon) (hκ ℓ.coupon)
    (hκ₀ ℓ.coupon) hπ hq
  have hg : Tendsto (fun a => outward (D.graph.legEnd ℓ).2 •
      deriv (γ (D.graph.legEnd ℓ).1 (π a)) (level (D.graph.legEnd ℓ).2)) l
      (𝓝 (outward (D.graph.legEnd ℓ).2 •
        deriv (D.strand (D.graph.legEnd ℓ).1) (level (D.graph.legEnd ℓ).2))) := by
    rw [← hγ₀]
    exact (tendsto_deriv_family (hγ _ _) hπ tendsto_const_nhds).const_smul _
  exact ((tendsto_det3 h10 hg hN).const_mul (-outward ℓ.top)).div (tendsto_det3 h10 h01 hN)
    (τ.det3_legNormal_pos ℓ).ne'

/-- The points of the plane curve of a leg under the continuations converge. -/
theorem tendsto_legCurve_followSpeed (hγ : ∀ r s, ContDiffAt ℝ 1 (uncurry (γ r)) (p₀, s))
    (hκ : ∀ c q, ContDiffAt ℝ 1 (uncurry (κ c)) (p₀, q)) (hγ₀ : ∀ r, γ r p₀ = D.strand r)
    (hκ₀ : ∀ c, κ c p₀ = D.plaque c) (hx : ∀ ℓ, ContinuousAt (x ℓ) p₀)
    (hx₀ : ∀ ℓ, x ℓ p₀ = D.legX ℓ) (ℓ : D.graph.Leg) (hπ : Tendsto π l (𝓝 p₀))
    (ht : Tendsto t l (𝓝 t₀)) :
    Tendsto (fun a => τ.legCurveFrom ℓ (x ℓ (π a)) (τ.followSpeed β γ κ x ℓ (π a) * t a)) l
      (𝓝 (τ.legCurve ℓ (τ.legSpeed ℓ * t₀))) := by
  rw [← τ.legCurveFrom_legX]
  exact ((τ.continuous_legCurveFrom ℓ).tendsto (D.legX ℓ, τ.legSpeed ℓ * t₀)).comp
    ((tendsto_position hx hx₀ ℓ hπ).prodMk_nhds
      ((τ.tendsto_followSpeed β hγ hκ hγ₀ hκ₀ hx hx₀ ℓ hπ).mul ht))

/-- The continuations of a leg tend to the continuation of the leg, jointly with the time. -/
theorem tendsto_followCont (hγ : ∀ r s, ContDiffAt ℝ 1 (uncurry (γ r)) (p₀, s))
    (hκ : ∀ c q, ContDiffAt ℝ 1 (uncurry (κ c)) (p₀, q)) (hγ₀ : ∀ r, γ r p₀ = D.strand r)
    (hκ₀ : ∀ c, κ c p₀ = D.plaque c) (hx : ∀ ℓ, ContinuousAt (x ℓ) p₀)
    (hx₀ : ∀ ℓ, x ℓ p₀ = D.legX ℓ) (ℓ : D.graph.Leg) (hπ : Tendsto π l (𝓝 p₀))
    (ht : Tendsto t l (𝓝 t₀)) :
    Tendsto (fun a => τ.followCont β γ κ x ℓ (π a) (t a)) l (𝓝 (τ.cont ℓ t₀)) :=
  (τ ℓ.coupon).tendsto_followChart (β ℓ.coupon) (hκ ℓ.coupon) (hκ₀ ℓ.coupon) hπ
    (τ.tendsto_legCurve_followSpeed β hγ hκ hγ₀ hκ₀ hx hx₀ ℓ hπ ht)

/-- The framings of the continuations of a leg tend to the framing of the continuation of the
leg, jointly with the time. -/
theorem tendsto_followContFrame (hγ : ∀ r s, ContDiffAt ℝ 1 (uncurry (γ r)) (p₀, s))
    (hκ : ∀ c q, ContDiffAt ℝ 1 (uncurry (κ c)) (p₀, q)) (hγ₀ : ∀ r, γ r p₀ = D.strand r)
    (hκ₀ : ∀ c, κ c p₀ = D.plaque c) (hx : ∀ ℓ, ContinuousAt (x ℓ) p₀)
    (hx₀ : ∀ ℓ, x ℓ p₀ = D.legX ℓ) (ℓ : D.graph.Leg) (hπ : Tendsto π l (𝓝 p₀))
    (ht : Tendsto t l (𝓝 t₀)) :
    Tendsto (fun a => τ.followContFrame β γ κ x ℓ (π a) (t a)) l (𝓝 (τ.contFrame ℓ t₀)) :=
  (τ ℓ.coupon).tendsto_chartNormal_followChart (β ℓ.coupon) (hκ ℓ.coupon) (hκ₀ ℓ.coupon) hπ
    (τ.tendsto_legCurve_followSpeed β hγ hκ hγ₀ hκ₀ hx hx₀ ℓ hπ ht)

/-- The velocities of the continuations of a leg tend to the velocity of the continuation of the
leg, jointly with the time. -/
theorem tendsto_deriv_followCont (hγ : ∀ r s, ContDiffAt ℝ 1 (uncurry (γ r)) (p₀, s))
    (hκ : ∀ c q, ContDiffAt ℝ 1 (uncurry (κ c)) (p₀, q)) (hγ₀ : ∀ r, γ r p₀ = D.strand r)
    (hκ₀ : ∀ c, κ c p₀ = D.plaque c) (hx : ∀ ℓ, ContinuousAt (x ℓ) p₀)
    (hx₀ : ∀ ℓ, x ℓ p₀ = D.legX ℓ) (ℓ : D.graph.Leg) (hπ : Tendsto π l (𝓝 p₀))
    (ht : Tendsto t l (𝓝 t₀)) :
    Tendsto (fun a => deriv (τ.followCont β γ κ x ℓ (π a)) (t a)) l
      (𝓝 (deriv (τ.cont ℓ) t₀)) := by
  have hs := (τ.tendsto_followSpeed β hγ hκ hγ₀ hκ₀ hx hx₀ ℓ hπ).mul ht
  have hq := τ.tendsto_legCurve_followSpeed β hγ hκ hγ₀ hκ₀ hx hx₀ ℓ hπ ht
  have hdq : Tendsto (fun a => deriv (τ.legCurveFrom ℓ (x ℓ (π a)))
      (τ.followSpeed β γ κ x ℓ (π a) * t a)) l
      (𝓝 (deriv (τ.legCurve ℓ) (τ.legSpeed ℓ * t₀))) := by
    rw [← τ.legCurveFrom_legX]
    exact tendsto_deriv_family (((τ.contDiff_legCurveFrom ℓ).of_le (by simp)).contDiffAt)
      (tendsto_position hx hx₀ ℓ hπ) hs
  have h1 := tendsto_clm_apply ((τ ℓ.coupon).tendsto_fderiv_followChart (β ℓ.coupon)
    (hκ ℓ.coupon) (hκ₀ ℓ.coupon) hπ hq)
    ((τ.tendsto_followSpeed β hγ hκ hγ₀ hκ₀ hx hx₀ ℓ hπ).smul hdq)
  rw [(τ.hasDerivAt_cont ℓ t₀).deriv]
  refine h1.congr' ?_
  filter_upwards [(hπ.prodMk_nhds hq).eventually
    ((τ ℓ.coupon).eventually_differentiableAt_followChart (β ℓ.coupon) (hκ ℓ.coupon _))]
    with a ha
  exact ((τ.hasDerivAt_followCont β ℓ (π a) (t a) ha).deriv).symm

end Tendsto

/-! #### The continuations of a system of tails that follows `τ` -/

section Identify

variable {τ β} {A' B' : Boundary C} {D' : Diagram A' B'} {τ' : D'.TailSystem}
  {e : D'.graph = D.graph} {p : P}

/-- The chart of a tail of a system that follows `τ` in a diagram with the squares `κ c p`. -/
theorem Follows.chart_cast (h : τ'.Follows τ β e)
    (hk : ∀ c, D'.plaque (Fin.cast (congrArg coupons e.symm) c) = κ c p) (ℓ : D.graph.Leg) :
    (τ' (ℓ.cast e.symm).coupon).chart =
      (τ ℓ.coupon).followChart (β ℓ.coupon) (κ ℓ.coupon p) := by
  rw [← hk]
  exact h.chart ℓ.coupon

/-- The plane curves of the legs of a system that follows `τ` in a diagram whose legs are
attached at the positions `x ℓ p` are those of `τ` from these positions. -/
theorem Follows.legCurve_eq (h : τ'.Follows τ β e)
    (hx : ∀ ℓ : D.graph.Leg, D'.legX (ℓ.cast e.symm) = x ℓ p) (ℓ : D.graph.Leg) :
    τ'.legCurve (ℓ.cast e.symm) = τ.legCurveFrom ℓ (x ℓ p) := by
  rw [h.legCurve, hx]

/-- The speeds of the legs of a system of tails that follows `τ`, in a diagram with the ribbons `γ r
p` and the squares `κ c p` whose legs are attached at the positions `x ℓ p`, are the
speeds `followSpeed` at the parameter `p`. -/
theorem Follows.legSpeed_eq_followSpeed (h : τ'.Follows τ β e)
    (hs : ∀ r, D'.strand (Fin.cast (congrArg ribbons e.symm) r) = γ r p)
    (hk : ∀ c, D'.plaque (Fin.cast (congrArg coupons e.symm) c) = κ c p)
    (hx : ∀ ℓ : D.graph.Leg, D'.legX (ℓ.cast e.symm) = x ℓ p) (ℓ : D.graph.Leg) :
    τ'.legSpeed (ℓ.cast e.symm) = τ.followSpeed β γ κ x ℓ p := by
  rw [h.legSpeed, hk, hs, hx]
  rfl

/-- The continuations of the legs of a system of tails that follows `τ`, in a diagram with the
ribbons `γ r p` and the squares `κ c p` whose legs are attached at the positions `x ℓ p`,
are the continuations `followCont` at the parameter `p`. -/
theorem Follows.cont_eq_followCont (h : τ'.Follows τ β e)
    (hs : ∀ r, D'.strand (Fin.cast (congrArg ribbons e.symm) r) = γ r p)
    (hk : ∀ c, D'.plaque (Fin.cast (congrArg coupons e.symm) c) = κ c p)
    (hx : ∀ ℓ : D.graph.Leg, D'.legX (ℓ.cast e.symm) = x ℓ p) (ℓ : D.graph.Leg) :
    τ'.cont (ℓ.cast e.symm) = τ.followCont β γ κ x ℓ p := by
  funext t
  rw [cont, h.chart_cast hk, h.legCurve_eq hx, h.legSpeed_eq_followSpeed hs hk hx]
  rfl

/-- The framings of the continuations of the legs of a system of tails that follows `τ`, in a
diagram with the ribbons `γ r p` and the squares `κ c p` whose legs are attached at the positions
`x ℓ p`, are the framings `followContFrame` at the parameter `p`. -/
theorem Follows.contFrame_eq_followContFrame (h : τ'.Follows τ β e)
    (hs : ∀ r, D'.strand (Fin.cast (congrArg ribbons e.symm) r) = γ r p)
    (hk : ∀ c, D'.plaque (Fin.cast (congrArg coupons e.symm) c) = κ c p)
    (hx : ∀ ℓ : D.graph.Leg, D'.legX (ℓ.cast e.symm) = x ℓ p) (ℓ : D.graph.Leg) :
    τ'.contFrame (ℓ.cast e.symm) = τ.followContFrame β γ κ x ℓ p := by
  funext t
  rw [contFrame, h.chart_cast hk, h.legCurve_eq hx, h.legSpeed_eq_followSpeed hs hk hx]
  rfl

/-- For a system of tails that follows `τ`, in a diagram with the ribbons `γ r p` and the squares `κ
c p` whose legs are attached at the positions `x ℓ p`, the time `lead` of a leg is the
time `legTime` of the leg in `τ` divided by its speed `followSpeed` at the parameter `p`. -/
theorem Follows.lead_eq (h : τ'.Follows τ β e)
    (hs : ∀ r, D'.strand (Fin.cast (congrArg ribbons e.symm) r) = γ r p)
    (hk : ∀ c, D'.plaque (Fin.cast (congrArg coupons e.symm) c) = κ c p)
    (hx : ∀ ℓ : D.graph.Leg, D'.legX (ℓ.cast e.symm) = x ℓ p) (ℓ : D.graph.Leg) :
    τ'.lead (ℓ.cast e.symm) = τ.legTime ℓ / τ.followSpeed β γ κ x ℓ p := by
  rw [lead, h.legTime, h.legSpeed_eq_followSpeed hs hk hx]

/-- The derivative of the chart of a tail of a system that follows `τ` at the point where a leg
is attached. -/
theorem Follows.fderiv_chart_legBase (h : τ'.Follows τ β e)
    (hk : ∀ c, D'.plaque (Fin.cast (congrArg coupons e.symm) c) = κ c p)
    (hx : ∀ ℓ : D.graph.Leg, D'.legX (ℓ.cast e.symm) = x ℓ p) (ℓ : D.graph.Leg) :
    fderiv ℝ (τ' (ℓ.cast e.symm).coupon).chart (D'.legBase (ℓ.cast e.symm)) =
      fderiv ℝ ((τ ℓ.coupon).followChart (β ℓ.coupon) (κ ℓ.coupon p))
        (x ℓ p, level ℓ.top) := by
  rw [h.chart_cast hk, legBase, hx]
  rfl

end Identify

/-! #### Uniform fineness -/

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Small splicing widths are fine for the tails that follow a moving diagram.** Let `τ` be a
separated system of tails of a diagram `D`, with a blend for every tail, and let `γ r p`,
`ν r p`, `κ c p` be families of curves, of vector fields and of squares, the curves and the
squares continuously differentiable and the vector fields continuous in the parameter and the
point, that are the ribbons, the framings and the squares of `D` at the parameter `p₀`, and
let the positions `x ℓ p` be continuous at `p₀` and be those of the legs of `D` there. Then
there is a window `η` such that, for all parameters `p` near `p₀` and all small splicing widths
`δ`, the width `δ` is fine with the window `η` for every system of tails that follows `τ` in a
diagram with the graph of `D`, the ribbons `γ r p`, the framings `ν r p` and the squares
`κ c p`, whose legs are attached at the positions `x ℓ p`. -/
theorem eventually_isFine_of_follows (hsep : τ.IsSeparated)
    {ν : Fin D.graph.ribbons → P → ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ r s, ContDiffAt ℝ 1 (uncurry (γ r)) (p₀, s))
    (hν : ∀ r s, ContinuousAt (uncurry (ν r)) (p₀, s))
    (hκ : ∀ c q, ContDiffAt ℝ 1 (uncurry (κ c)) (p₀, q)) (hγ₀ : ∀ r, γ r p₀ = D.strand r)
    (hν₀ : ∀ r, ν r p₀ = D.framing r) (hκ₀ : ∀ c, κ c p₀ = D.plaque c)
    (hx : ∀ ℓ, ContinuousAt (x ℓ) p₀) (hx₀ : ∀ ℓ, x ℓ p₀ = D.legX ℓ) :
    ∃ η > 0, ∀ᶠ z in 𝓝 p₀ ×ˢ 𝓝[>] (0 : ℝ), ∀ {A' B' : Boundary C} (D' : Diagram A' B')
      (e : D'.graph = D.graph),
      (∀ r, D'.strand (Fin.cast (congrArg ribbons e.symm) r) = γ r z.1) →
      (∀ r, D'.framing (Fin.cast (congrArg ribbons e.symm) r) = ν r z.1) →
      (∀ c, D'.plaque (Fin.cast (congrArg coupons e.symm) c) = κ c z.1) →
      (∀ ℓ : D.graph.Leg, D'.legX (ℓ.cast e.symm) = x ℓ z.1) →
      ∀ τ' : D'.TailSystem, τ'.Follows τ β e → τ'.IsFine z.2 η := by
  obtain ⟨η, hη, hev⟩ := τ.eventually_isFine_of_continuousAt hsep p₀ γ ν (τ.followCont β γ κ x)
    (τ.followContFrame β γ κ x) (fun ℓ p => τ.legTime ℓ / τ.followSpeed β γ κ x ℓ p)
    (fun ℓ p => fderiv ℝ ((τ ℓ.coupon).followChart (β ℓ.coupon) (κ ℓ.coupon p))
      (x ℓ p, level ℓ.top) (1, 0))
    (fun ℓ p => fderiv ℝ ((τ ℓ.coupon).followChart (β ℓ.coupon) (κ ℓ.coupon p))
      (x ℓ p, level ℓ.top) (0, 1))
    hγ₀ hν₀ (τ.followCont_eq β hγ₀ hκ₀ hx₀) (τ.followContFrame_eq β hγ₀ hκ₀ hx₀)
    (fun ℓ => by rw [τ.followSpeed_eq β hγ₀ hκ₀ hx₀]; rfl)
    (fun ℓ => by rw [hκ₀, hx₀, Tail.followChart_plaque]; rfl)
    (fun ℓ => by rw [hκ₀, hx₀, Tail.followChart_plaque]; rfl)
    (fun r u _ => (hγ r u).continuousAt)
    (fun r u _ => tendsto_deriv_family (hγ r u) continuousAt_fst continuousAt_snd)
    (fun r u _ => hν r u)
    (fun ℓ t => continuousAt_of_tendsto_nhds
      (τ.tendsto_followCont β hγ hκ hγ₀ hκ₀ hx hx₀ ℓ continuousAt_fst continuousAt_snd))
    (fun ℓ => continuousAt_of_tendsto_nhds
      (τ.tendsto_deriv_followCont β hγ hκ hγ₀ hκ₀ hx hx₀ ℓ continuousAt_fst continuousAt_snd))
    (fun ℓ => continuousAt_of_tendsto_nhds
      (τ.tendsto_followContFrame β hγ hκ hγ₀ hκ₀ hx hx₀ ℓ continuousAt_fst continuousAt_snd))
    (fun ℓ => continuousAt_of_tendsto_nhds ((tendsto_const_nhds (x := τ.legTime ℓ)).div
      (τ.tendsto_followSpeed β hγ hκ hγ₀ hκ₀ hx hx₀ ℓ tendsto_id) (τ.legSpeed_pos ℓ).ne'))
    (fun ℓ => continuousAt_of_tendsto_nhds (tendsto_clm_apply
      ((τ ℓ.coupon).tendsto_fderiv_followChart (β ℓ.coupon) (hκ ℓ.coupon) (hκ₀ ℓ.coupon)
        tendsto_id ((tendsto_position hx hx₀ ℓ tendsto_id).prodMk_nhds tendsto_const_nhds))
        tendsto_const_nhds))
    (fun ℓ => continuousAt_of_tendsto_nhds (tendsto_clm_apply
      ((τ ℓ.coupon).tendsto_fderiv_followChart (β ℓ.coupon) (hκ ℓ.coupon) (hκ₀ ℓ.coupon)
        tendsto_id ((tendsto_position hx hx₀ ℓ tendsto_id).prodMk_nhds tendsto_const_nhds))
        tendsto_const_nhds))
  refine ⟨η, hη, hev.mono fun z hz A' B' D' e hs hfr hk hX τ' hfol => ?_⟩
  exact hz D' e τ' hs hfr (hfol.cont_eq_followCont hs hk hX)
    (hfol.contFrame_eq_followContFrame hs hk hX) (hfol.lead_eq hs hk hX)
    (fun ℓ => by rw [hfol.fderiv_chart_legBase hk hX])
    (fun ℓ => by rw [hfol.fderiv_chart_legBase hk hX])

end Follow

end TailSystem

end Diagram

end RibbonGraphB

end
