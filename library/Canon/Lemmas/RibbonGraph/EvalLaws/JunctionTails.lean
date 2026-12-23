/-
The junction of a chord with two legs of a system of tails.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CornerFamily
import Canon.Lemmas.RibbonGraph.EvalLaws.JunctionIsotopy

/-!
# The junction of a chord with two legs of a system of tails

An arc that crosses the square of a chart along a chord (`RibbonGraphB.ArcJunction`) is matched
with two legs of a coupon of a ribbon diagram with a system of tails: the chart is the chart of
the tail, and the arc, in the times of the two legs, is the ribbons of the two legs. Then the
bridge of the junction is the bridge between the two legs, the windows of the two corners exist,
and the arc can be moved to the bridge between the two legs by an isotopy that fixes the ends.

* `RibbonGraphB.ArcJunction.IsJunctionOf`: the junction matches two legs of a system of tails.
* `RibbonGraphB.ArcJunction.IsJunctionOf.bridge_eq`, `bridgeFrame_eq`: the two bridges agree.
* `RibbonGraphB.ArcJunction.IsJunctionOf.exists_window_bot`, `exists_window_top`: the windows of
  the two corners.
* `RibbonGraphB.ArcJunction.IsJunctionOf.exists_fixedEndIsotopic`: the isotopy.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

namespace ArcJunction

variable (J : ArcJunction)

/-! ### The speeds of the paths at the two ends -/

/-- At the parameter `J.lo` the height `J.H` after the junction has the slope of the height `J.Q` of
the arc. -/
theorem deriv_H_lo : deriv J.H J.lo = deriv J.Q J.lo := by
  have hev : J.H =ᶠ[𝓝 J.lo] fun v => deriv J.Q J.lo * (v - J.lo) := by
    filter_upwards [Iio_mem_nhds (show J.lo < J.lo + J.room by linarith [J.room_pos])] with v hv
    exact J.H_bot v (le_of_lt hv)
  rw [hev.deriv_eq]
  have h : HasDerivAt (fun v : ℝ => deriv J.Q J.lo * (v - J.lo)) (deriv J.Q J.lo * 1) J.lo :=
    ((hasDerivAt_id J.lo).sub_const J.lo).const_mul _
  rw [h.deriv, mul_one]

/-- At the parameter `J.hi` the height `J.H` after the junction has the slope of the height `J.Q` of
the arc. -/
theorem deriv_H_hi : deriv J.H J.hi = deriv J.Q J.hi := by
  have hev : J.H =ᶠ[𝓝 J.hi] fun v => 1 - deriv J.Q J.hi * (J.hi - v) := by
    filter_upwards [Ioi_mem_nhds (show J.hi - J.room < J.hi by linarith [J.room_pos])] with v hv
    exact J.H_top v (le_of_lt hv)
  rw [hev.deriv_eq]
  have h : HasDerivAt (fun v : ℝ => 1 - deriv J.Q J.hi * (J.hi - v))
      (0 - deriv J.Q J.hi * (0 - 1)) J.hi :=
    (hasDerivAt_const J.hi (1 : ℝ)).sub
      (((hasDerivAt_const J.hi J.hi).sub (hasDerivAt_id J.hi)).const_mul _)
  rw [h.deriv]
  ring

/-- The speed at which the height of a path leaves the bottom base, in the time of the leg
below. -/
theorem deriv_path_bot_snd (u : ℝ) :
    (deriv (fun t => J.path u (J.lo + t * J.botLen)) 0).2 = J.botSpeed := by
  have hf : HasDerivAt (fun t => J.path u (J.lo + t * J.botLen))
      (deriv (fun t => J.path u (J.lo + t * J.botLen)) 0) 0 :=
    (((J.contDiff_path_right u).comp
      (contDiff_const.add (contDiff_id.mul contDiff_const))).differentiable (by simp) 0).hasDerivAt
  have h2 : HasDerivAt (fun t => (J.path u (J.lo + t * J.botLen)).2)
      (deriv (fun t => J.path u (J.lo + t * J.botLen)) 0).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hf
  have haff : HasDerivAt (fun t : ℝ => J.lo + t * J.botLen) J.botLen 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const J.botLen).const_add J.lo
  have hQ : HasDerivAt J.Q (deriv J.Q J.lo) (J.lo + 0 * J.botLen) := by
    rw [zero_mul, add_zero]
    exact (J.contDiff_Q.differentiable (by simp) _).hasDerivAt
  have hH : HasDerivAt J.H (deriv J.Q J.lo) (J.lo + 0 * J.botLen) := by
    rw [zero_mul, add_zero, ← J.deriv_H_lo]
    exact (J.contDiff_H.differentiable (by simp) _).hasDerivAt
  have h3 : HasDerivAt (fun t => (J.path u (J.lo + t * J.botLen)).2)
      ((1 - u) * (deriv J.Q J.lo * J.botLen) + u * (deriv J.Q J.lo * J.botLen)) 0 := by
    simp only [path_snd]
    exact ((hQ.comp 0 haff).const_mul (1 - u)).add ((hH.comp 0 haff).const_mul u)
  rw [h2.unique h3, botSpeed]
  ring

/-- The speed at which the height of a path reaches the top base, in the time of the leg
above. -/
theorem deriv_path_top_snd (u : ℝ) :
    (deriv (fun t => J.path u (J.hi - t * J.topLen)) 0).2 = -J.topSpeed := by
  have hf : HasDerivAt (fun t => J.path u (J.hi - t * J.topLen))
      (deriv (fun t => J.path u (J.hi - t * J.topLen)) 0) 0 :=
    (((J.contDiff_path_right u).comp
      (contDiff_const.sub (contDiff_id.mul contDiff_const))).differentiable (by simp) 0).hasDerivAt
  have h2 : HasDerivAt (fun t => (J.path u (J.hi - t * J.topLen)).2)
      (deriv (fun t => J.path u (J.hi - t * J.topLen)) 0).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hf
  have haff : HasDerivAt (fun t : ℝ => J.hi - t * J.topLen) (-J.topLen) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const J.topLen).const_sub J.hi
  have hQ : HasDerivAt J.Q (deriv J.Q J.hi) (J.hi - 0 * J.topLen) := by
    rw [zero_mul, sub_zero]
    exact (J.contDiff_Q.differentiable (by simp) _).hasDerivAt
  have hH : HasDerivAt J.H (deriv J.Q J.hi) (J.hi - 0 * J.topLen) := by
    rw [zero_mul, sub_zero, ← J.deriv_H_hi]
    exact (J.contDiff_H.differentiable (by simp) _).hasDerivAt
  have h3 : HasDerivAt (fun t => (J.path u (J.hi - t * J.topLen)).2)
      ((1 - u) * (deriv J.Q J.hi * -J.topLen) + u * (deriv J.Q J.hi * -J.topLen)) 0 := by
    simp only [path_snd]
    exact ((hQ.comp 0 haff).const_mul (1 - u)).add ((hH.comp 0 haff).const_mul u)
  rw [h2.unique h3, topSpeed]
  ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {W : Diagram A B}

/-- The junction `J` matches the legs `ℓ₀`, at the bottom base, and `ℓ₁`, at the top base, of
one coupon of a diagram with a system of tails: its chart is the chart of the tail of the
coupon, its arc enters and leaves the square at the points of the two legs, and in the times of
the two legs the arc and its framing are the ribbons of the legs and their framings, with the
speeds of the legs. -/
structure IsJunctionOf (J : ArcJunction) (τ : W.TailSystem) (ℓ₀ ℓ₁ : W.graph.Leg) : Prop where
  bot : ℓ₀.top = false
  top : ℓ₁.top = true
  coupon : ℓ₁.coupon = ℓ₀.coupon
  chart : J.K = (τ ℓ₀.coupon).chart
  x₀ : W.legX ℓ₀ = J.x₀
  x₁ : W.legX ℓ₁ = J.x₁
  botArc : W.legPath ℓ₀ = J.botArc
  topArc : W.legPath ℓ₁ = J.topArc
  botFrame : W.legFramePath ℓ₀ = J.botFrame
  topFrame : W.legFramePath ℓ₁ = J.topFrame
  botSpeed : τ.legSpeed ℓ₀ = J.botSpeed
  topSpeed : τ.legSpeed ℓ₁ = J.topSpeed

namespace IsJunctionOf

variable {J} {τ : W.TailSystem} {ℓ₀ ℓ₁ : W.graph.Leg}

/-- The bridge between the two legs is the bridge of the junction. -/
theorem bridge_eq (h : J.IsJunctionOf τ ℓ₀ ℓ₁) (δ : ℝ) : τ.bridge δ ℓ₀ ℓ₁ = J.bridge δ := by
  funext η
  simp only [Diagram.TailSystem.bridge, ArcJunction.bridge]
  rw [h.botArc, h.topArc, h.x₀, h.x₁, h.botSpeed, h.topSpeed, ← h.chart]

/-- The framing of the bridge between the two legs is the framing of the bridge of the
junction. -/
theorem bridgeFrame_eq (h : J.IsJunctionOf τ ℓ₀ ℓ₁) (δ : ℝ) :
    τ.bridgeFrame δ ℓ₀ ℓ₁ = J.bridgeFrame δ := by
  funext η
  simp only [Diagram.TailSystem.bridgeFrame, ArcJunction.bridgeFrame]
  rw [h.botFrame, h.topFrame, h.x₀, h.x₁, h.botSpeed, h.topSpeed, ← h.chart]

/-- **The window of the bottom corner.** For all the paths of the family and all small widths,
the arc spliced with the curve of the chart over the path crosses the bottom base monotonically
in a window of the time of the leg, and its spliced framing is not tangent to it on the arc of
the splice. -/
theorem exists_window_bot (h : J.IsJunctionOf τ ℓ₀ ℓ₁) :
    ∃ ηb > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ δ, 0 < δ → 2 * δ ≤ ηb →
      (∀ t ∈ Icc (-ηb) ηb, 0 < τ.legForm ℓ₀ (deriv (spliced δ J.botArc
        fun t => J.K (J.path u (J.lo + t * J.botLen))) t)) ∧
      ∀ t ∈ Icc 0 (2 * δ), LinearIndependent ℝ ![deriv (spliced δ J.botArc
          fun t => J.K (J.path u (J.lo + t * J.botLen))) t,
        spliced δ J.botFrame (fun t => chartNormal J.K (J.path u (J.lo + t * J.botLen))) t] := by
  have hĈ : ContDiff ℝ ∞ fun z : ℝ × ℝ => J.path z.1 (J.lo + z.2 * J.botLen) :=
    J.contDiff_path.comp
      (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.mul contDiff_const)))
  have key := τ.exists_window_mono_frame_of_chartFamily ℓ₀ hĈ (fun u _ => by
    show J.path u (J.lo + 0 * J.botLen) = W.legBase ℓ₀
    rw [zero_mul, add_zero, J.path_lo, Diagram.legBase, h.x₀, h.bot]
    simp [level]) (fun u _ => by
    rw [h.bot, h.botSpeed]
    simpa [outward] using J.deriv_path_bot_snd u)
  rw [h.botArc, h.botFrame, ← h.chart] at key
  exact key

/-- **The window of the top corner.** -/
theorem exists_window_top (h : J.IsJunctionOf τ ℓ₀ ℓ₁) :
    ∃ ηt > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ δ, 0 < δ → 2 * δ ≤ ηt →
      (∀ t ∈ Icc (-ηt) ηt, 0 < τ.legForm ℓ₁ (deriv (spliced δ J.topArc
        fun t => J.K (J.path u (J.hi - t * J.topLen))) t)) ∧
      ∀ t ∈ Icc 0 (2 * δ), LinearIndependent ℝ ![deriv (spliced δ J.topArc
          fun t => J.K (J.path u (J.hi - t * J.topLen))) t,
        spliced δ J.topFrame (fun t => chartNormal J.K (J.path u (J.hi - t * J.topLen))) t] := by
  have hĈ : ContDiff ℝ ∞ fun z : ℝ × ℝ => J.path z.1 (J.hi - z.2 * J.topLen) :=
    J.contDiff_path.comp
      (contDiff_fst.prodMk (contDiff_const.sub (contDiff_snd.mul contDiff_const)))
  have hK : J.K = (τ ℓ₁.coupon).chart := by
    rw [h.coupon]
    exact h.chart
  have key := τ.exists_window_mono_frame_of_chartFamily ℓ₁ hĈ (fun u _ => by
    show J.path u (J.hi - 0 * J.topLen) = W.legBase ℓ₁
    rw [zero_mul, sub_zero, J.path_hi, Diagram.legBase, h.x₁, h.top]
    simp [level]) (fun u _ => by
    rw [h.top, h.topSpeed]
    simpa [outward] using J.deriv_path_top_snd u)
  rw [h.topArc, h.topFrame, ← hK] at key
  exact key

/-- **The junction of a chord with two legs of a system of tails, as an isotopy.** Let the
junction `J` match the legs `ℓ₀`, `ℓ₁` of a coupon of a diagram with the system of tails `τ`.
Then there is a margin `η > 0`, as small as we please, such that for every `ε > 0` and all small
widths `δ` the following holds. Let `E` be a diagram without coupons between centred boundaries
and `ρ` a ribbon of `E`, not an annulus, that on a window `[a, b]` of its parameters is the arc
of `J` run through a change of parameter `w`, injective with non-zero derivative, where the
window contains the parameters at which `w` is within `η` of the arc. If the points of `E` in
the image of the unit square or `ε`-near one of the two ends of the arc are points of `ρ` at
which `w` is within `η` of the arc, then there is a diagram with the same graph and colours
whose ribbons are those of `E`, except that on `ρ` the arc is replaced by the bridge of width
`δ` between the two legs, run at the height `J.H` and framed by the framing of the bridge; and
its tangles are fixed-end isotopic to those of `E`. -/
theorem exists_fixedEndIsotopic (h : J.IsJunctionOf τ ℓ₀ ℓ₁) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ η > (0 : ℝ), η ≤ η₀ ∧ ∀ ε > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀,
      ∀ {A' B' : Boundary C} (_ : A'.IsCentred) (_ : B'.IsCentred) (E : Diagram A' B')
        (_ : E.graph.coupons = 0) (ρ : Fin E.graph.ribbons)
        (_ : E.graph.annular ρ = false) {w : ℝ → ℝ} (_ : ContDiff ℝ ∞ w) {a b : ℝ}
        (_ : 0 < a) (_ : b < 1)
        (_ : ∀ s ∈ Icc a b, E.strand ρ s = J.γ (w s) ∧ E.framing ρ s = J.ν (w s))
        (_ : ∀ s ∈ Icc a b, deriv w s ≠ 0) (_ : InjOn w (Icc a b))
        (_ : ∀ s, w s ∈ Icc (J.lo - η) (J.hi + η) → s ∈ Ioo a b)
        (_ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (E.strand r s ∈ J.K '' unitSquare ∨
            dist (E.strand r s) (J.γ J.lo) < ε ∨ dist (E.strand r s) (J.γ J.hi) < ε) →
          r = ρ ∧ w s ∈ Icc (J.lo - η) (J.hi + η)),
        ∃ E' : Diagram A' B', ∃ h : E'.HasStrands E.graph
            (Function.update E.strand ρ fun s =>
              E.strand ρ s + (τ.bridge δ ℓ₀ ℓ₁ (J.H (w s)) - J.γ (w s)))
            (Function.update E.framing ρ fun s =>
              E.framing ρ s + (τ.bridgeFrame δ ℓ₀ ℓ₁ (J.H (w s)) - J.ν (w s))),
          (∀ r, E'.colouring.ribbon (h.ribbon r) = E.colouring.ribbon r) ∧
          ∀ {n k : ℕ} {T T' : FramedTangleB n k}, E.IsTangle T → E'.IsTangle T' →
            T.FixedEndIsotopic T' := by
  obtain ⟨ηb, hηb, hb⟩ := h.exists_window_bot
  obtain ⟨ηt, hηt, ht⟩ := h.exists_window_top
  simp only [h.bridge_eq, h.bridgeFrame_eq]
  exact J.exists_fixedEndIsotopic hηb hηt hb ht hη₀

end IsJunctionOf

end ArcJunction

end RibbonGraphB

end
