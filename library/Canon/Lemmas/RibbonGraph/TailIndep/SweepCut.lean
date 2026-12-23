/-
The ribbons cut along the systems of a sweep of the core of a ruled tail.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.CutLoose
import Canon.Lemmas.RibbonGraph.TailIndep.SweepSystem

/-!
# The ribbons cut along the systems of a sweep

The systems of tails of a sweep (`RibbonGraphB.Diagram.TailSystem.Sweep.system`) need not be
separated: at the time of an event the moving cable passes through a ribbon or through a
continuation. This file describes the ribbons cut along these systems, for one splicing width
and all times.

* `cutStrand_system`, `cutFraming_system`: at the parameters that are not loose the cut ribbons
  and their framings are those of the given system of tails, at all times.
* `cutStrand_system_of_isLooseAt`: at the loose parameters the cut ribbons lie on the moving
  cable.
* `cutStrand_system_inj`: two parameters at which the cut ribbons of one time meet are equal,
  or exactly one of them is loose.
* `exists_forall_isFine_system`: the splicing widths that are fine at all the times of a
  compact set at which the moving cable does not pass through the points where the ribbons are
  attached to the coupons.
* `cut_family`: for a splicing width that is fine at all the times of an interval, the cut
  ribbons are a smooth family of framed curves with the ends of the diagram cut at one time.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

/-- The annular ribbons of a diagram cut along a system of tails are periodic. -/
theorem periodic_cutStrand (τ : D.TailSystem) (δ : ℝ) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = true) :
    Function.Periodic (τ.cutStrand δ r) 1 ∧ Function.Periodic (τ.cutFraming δ r) 1 := by
  rw [τ.cutStrand_of_annular δ hr, τ.cutFraming_of_annular δ hr]
  exact D.annular_periodic r hr

namespace Sweep

variable {τ : D.TailSystem} {c : Fin D.graph.coupons} (S : τ.Sweep c)

/-! ### The parts of the cut ribbons that do not move and that move -/

/-- At the parameters that are not loose, the ribbons cut along the systems of a sweep are the
ribbons cut along the given system of tails. -/
theorem cutStrand_system (μ₀ s : ℝ) {δ : ℝ} (hδ : 0 < δ) {r : Fin D.graph.ribbons} {t : ℝ}
    (hn : ¬τ.IsLooseAt c S.a S.z₁ r (τ.cutParam r t)) :
    (S.system μ₀ s).cutStrand δ r t = τ.cutStrand δ r t := by
  unfold system
  split_ifs with hμ
  · exact cutStrand_update_rule _ _ _ _ _ _ _ _ _ hδ hn
  · rfl

/-- At the parameters that are not loose, the framings of the ribbons cut along the systems of
a sweep are those of the ribbons cut along the given system of tails. -/
theorem cutFraming_system (μ₀ s : ℝ) {δ : ℝ} (hδ : 0 < δ) {r : Fin D.graph.ribbons} {t : ℝ}
    (hn : ¬τ.IsLooseAt c S.a S.z₁ r (τ.cutParam r t)) :
    (S.system μ₀ s).cutFraming δ r t = τ.cutFraming δ r t := by
  unfold system
  split_ifs with hμ
  · exact cutFraming_update_rule _ _ _ _ _ _ _ _ _ hδ hn
  · rfl

/-- At the loose parameters the ribbons cut along a system of a sweep lie on the moving cable:
on the graph of the core of the time and of the shortened rows over the heights between `a` and
`z₁`, with the offset of the column of a leg of the coupon. -/
theorem cutStrand_system_of_isLooseAt {μ₀ : ℝ} (h0 : 0 < μ₀) (h1 : μ₀ ≤ S.bound) (s : ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hδz : ∀ ℓ : D.graph.Leg, ℓ.coupon = c → S.z₁ ≤ τ.legLevel ℓ (2 * δ))
    {r : Fin D.graph.ribbons} {t : ℝ} (ht : τ.IsLooseAt c S.a S.z₁ r (τ.cutParam r t)) :
    ∃ ℓ : D.graph.Leg, ℓ.coupon = c ∧ ∃ z ∈ Icc S.a S.z₁, (S.system μ₀ s).cutStrand δ r t =
      atHeight (S.A (s, z) + (τ.legColumn ℓ - (τ c).column) • S.rows μ₀ (s, z)) z := by
  rw [S.system_eq h0 h1]
  exact cutStrand_update_rule_of_isLooseAt _ _ _ _ _ _ _ _ _ hδ hδz ht

/-- At a loose parameter the ribbon cut along a system of a sweep lies on the moving cable, and
the ribbon cut along the given system of tails on the cable of the tail, over the same height
between `a` and `z₁` and with the offset of the column of the same leg of the coupon. -/
theorem exists_cutStrand_system_eq_of_isLooseAt {μ₀ : ℝ} (h0 : 0 < μ₀) (h1 : μ₀ ≤ S.bound)
    (s : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hδz : ∀ ℓ : D.graph.Leg, ℓ.coupon = c → S.z₁ ≤ τ.legLevel ℓ (2 * δ))
    {r : Fin D.graph.ribbons} {t : ℝ} (ht : τ.IsLooseAt c S.a S.z₁ r (τ.cutParam r t)) :
    ∃ ℓ : D.graph.Leg, ℓ.coupon = c ∧ ∃ z ∈ Icc S.a S.z₁,
      (S.system μ₀ s).cutStrand δ r t =
        atHeight (S.A (s, z) + (τ.legColumn ℓ - (τ c).column) • S.rows μ₀ (s, z)) z ∧
      τ.cutStrand δ r t = atHeight (S.K z + (τ.legColumn ℓ - (τ c).column) • S.w z) z := by
  rw [S.system_eq h0 h1]
  exact exists_cutStrand_eq_of_isLooseAt _ _ _ _ _ _ _ _ _ hδ hδz ht

/-- **Where the ribbons cut along a system of a sweep meet.** Let the system of tails be
separated and let the splicing width `δ` be fine for it, with the splices above the height
`z₁` of the sweep. If the ribbons cut along the system of a time meet at two parameters, then
the two parameters are equal, or exactly one of them is loose. -/
theorem cutStrand_system_inj (μ₀ s : ℝ) {δ η : ℝ} (hτ : τ.IsSeparated) (hf : τ.IsFine δ η)
    (hδz : ∀ ℓ : D.graph.Leg, ℓ.coupon = c → S.z₁ ≤ τ.legLevel ℓ (2 * δ))
    {r r' : Fin D.graph.ribbons} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (he : (S.system μ₀ s).cutStrand δ r t = (S.system μ₀ s).cutStrand δ r' t') :
    (r = r' ∧ (t = t' ∨ D.graph.annular r = true ∧ |t - t'| = 1)) ∨
      (τ.IsLooseAt c S.a S.z₁ r (τ.cutParam r t) ∧
        ¬τ.IsLooseAt c S.a S.z₁ r' (τ.cutParam r' t')) ∨
      (¬τ.IsLooseAt c S.a S.z₁ r (τ.cutParam r t) ∧
        τ.IsLooseAt c S.a S.z₁ r' (τ.cutParam r' t')) := by
  by_cases hμ : 0 < μ₀ ∧ μ₀ ≤ S.bound
  · rw [S.system_eq hμ.1 hμ.2] at he
    exact cutStrand_update_rule_inj _ _ _ _ _ _ _ _ _ hτ hf hδz ht ht' he
  · have e : S.system μ₀ s = τ := dif_neg hμ
    rw [e] at he
    obtain ⟨rfl, h⟩ := cutPath_inj hτ hf (τ.cutParam_mem r ht) (τ.cutParam_mem r' ht') he
    refine Or.inl ⟨rfl, ?_⟩
    rcases h with h | ⟨hr, h⟩
    · exact Or.inl (τ.cutParam_injective r h)
    · rw [τ.cutParam_of_annular hr, τ.cutParam_of_annular hr] at h
      exact Or.inr ⟨hr, h⟩

/-- Near their two ends the ribbons cut along the systems of a sweep at two times are equal,
with their framings. -/
theorem cutStrand_system_eventuallyEq (μ₀ s s' : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (r : Fin D.graph.ribbons) (e : Bool) :
    (S.system μ₀ s).cutStrand δ r =ᶠ[𝓝 (level e)] (S.system μ₀ s').cutStrand δ r ∧
      (S.system μ₀ s).cutFraming δ r =ᶠ[𝓝 (level e)] (S.system μ₀ s').cutFraming δ r := by
  have key : ∀ᶠ t in 𝓝 (level e), ¬τ.IsLooseAt c S.a S.z₁ r (τ.cutParam r t) :=
    eventually_not_isLooseAt τ c S.z₁ S.a_pos r e
  constructor
  · filter_upwards [key] with t ht
    rw [S.cutStrand_system μ₀ s hδ ht, S.cutStrand_system μ₀ s' hδ ht]
  · filter_upwards [key] with t ht
    rw [S.cutFraming_system μ₀ s hδ ht, S.cutFraming_system μ₀ s' hδ ht]

/-! ### The family of the cut ribbons -/

/-- **Fine splicing widths for the systems of a sweep.** Let the system of tails be separated.
On a compact set of times at which the moving cable does not pass through the points where the
ribbons are attached to the coupons, all splicing widths below one bound are fine. The systems
of the sweep need not be separated. -/
theorem exists_forall_isFine_system (hτ : τ.IsSeparated) {μ₀ : ℝ} (h0 : 0 < μ₀)
    (h1 : μ₀ ≤ S.bound) {Z : Set ℝ} (hZ : IsCompact Z)
    (hjun : ∀ s ∈ Z, ∀ ℓ ℓ' : D.graph.Leg, ℓ'.coupon = c → ∀ z ∈ Icc S.a S.z₁,
      atHeight (S.A (s, z) + (τ.legColumn ℓ' - (τ c).column) • S.rows μ₀ (s, z)) z ≠
        D.legPath ℓ 0) :
    ∃ δ₁ > 0, ∀ s ∈ Z, ∀ δ ∈ Ioc 0 δ₁, ∃ η, (S.system μ₀ s).IsFine δ η := by
  obtain ⟨δ₁, hδ₁, h⟩ := exists_forall_isFine_ruleFamily S.isRuled S.contDiff
    (S.contDiff_rows μ₀) S.z₁_lt (S.htop μ₀) S.a_pos (S.hfoot μ₀)
    (S.hrow h0 (h1.trans S.bound_le)) (S.hsq h0 h1) hτ hZ hjun
  refine ⟨δ₁, hδ₁, fun s hs δ hδ => ?_⟩
  rw [S.system_eq h0 h1]
  exact h s hs δ hδ

/-- The ribbons cut along the systems of a sweep are jointly smooth in the time and the
parameter of the ribbon. -/
theorem contDiffOn_cutStrand_system (μ₀ : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (U : Set ℝ)
    (r : Fin D.graph.ribbons) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (S.system μ₀ p.1).cutStrand δ r p.2) (U ×ˢ univ) :=
  (S.isSmoothOn_system μ₀ U).contDiffOn_cutStrand contDiffOn_const (fun _ _ => hδ) r

/-- The framings of the ribbons cut along the systems of a sweep are jointly smooth in the time
and the parameter of the ribbon. -/
theorem contDiffOn_cutFraming_system (μ₀ : ℝ) {δ : ℝ} (hδ : δ ≠ 0) {U : Set ℝ} (hU : IsOpen U)
    (r : Fin D.graph.ribbons) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (S.system μ₀ p.1).cutFraming δ r p.2) (U ×ˢ univ) :=
  (S.isSmoothOn_system μ₀ U).contDiffOn_cutFraming hU contDiffOn_const (fun _ _ => hδ) r

/-- **The family of the ribbons cut along the systems of a sweep.** Let the splicing width `δ`
be fine for the systems of a sweep at all the times between `a` and `b`, and let `E` be the
diagram cut along the system of a time `s₂` with this width. Then the ribbons cut along the
systems of the times between `a` and `b`, numbered by the ribbons of `E`, are a smooth family of
framed curves: they and their framings are jointly smooth in the time and the parameter, the
annular ones are periodic, near their ends they are the ribbons of `E` with their framings,
their velocities and framing vectors are independent, and they lie in the open cube. -/
theorem cut_family (μ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) {a b : ℝ}
    (hfine : ∀ s ∈ Ioo a b, ∃ η, (S.system μ₀ s).IsFine δ η) {A' : Boundary C}
    {E : Diagram A' B} {s₂ : ℝ}
    (hE : E.HasStrands D.graph.cut ((S.system μ₀ s₂).cutStrand δ)
      ((S.system μ₀ s₂).cutFraming δ)) :
    (∀ r', ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (S.system μ₀ p.1).cutStrand δ
      (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r') p.2) (Ioo a b ×ˢ univ)) ∧
    (∀ r', ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (S.system μ₀ p.1).cutFraming δ
      (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r') p.2) (Ioo a b ×ˢ univ)) ∧
    (∀ s ∈ Ioo a b, ∀ r', E.graph.annular r' = true →
      Function.Periodic (fun t => (S.system μ₀ s).cutStrand δ
        (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r') t) 1 ∧
      Function.Periodic (fun t => (S.system μ₀ s).cutFraming δ
        (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r') t) 1) ∧
    (∀ s ∈ Ioo a b, ∀ r', E.graph.annular r' = false → ∀ top : Bool,
      (fun t => (S.system μ₀ s).cutStrand δ
        (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r') t) =ᶠ[𝓝 (level top)] E.strand r' ∧
      (fun t => (S.system μ₀ s).cutFraming δ
        (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r') t) =ᶠ[𝓝 (level top)]
          E.framing r') ∧
    (∀ s ∈ Ioo a b, ∀ r', ∀ t ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![deriv (fun t => (S.system μ₀ s).cutStrand δ
        (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r') t) t,
        (S.system μ₀ s).cutFraming δ (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r') t]) ∧
    ∀ s ∈ Ioo a b, ∀ r', ∀ t ∈ Icc (0 : ℝ) 1,
      (E.graph.annular r' = false → t ∈ Ioo (0 : ℝ) 1) →
        (S.system μ₀ s).cutStrand δ (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r') t ∈
          openCube := by
  -- the annular ribbons of `E` are those of `D`
  have hann : ∀ (Γ : RibbonGraphB) (h : Γ = D.graph.cut) (r' : Fin Γ.ribbons),
      Γ.annular r' = D.graph.annular (Fin.cast (congrArg RibbonGraphB.ribbons h :) r') := by
    rintro Γ rfl r'
    rfl
  -- the ribbons of `E` are the ribbons cut at the time `s₂`
  have hstr : ∀ r', E.strand r' = (S.system μ₀ s₂).cutStrand δ
      (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r') := fun r' =>
    funext fun t => (hE.2 (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r') t).1
  have hfr : ∀ r', E.framing r' = (S.system μ₀ s₂).cutFraming δ
      (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r') := fun r' =>
    funext fun t => (hE.2 (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r') t).2
  refine ⟨fun r' => S.contDiffOn_cutStrand_system μ₀ hδ.ne' _ _,
    fun r' => S.contDiffOn_cutFraming_system μ₀ hδ.ne' isOpen_Ioo _,
    fun s _ r' hr => periodic_cutStrand _ δ ((hann _ hE.1 r').symm.trans hr),
    fun s _ r' _ top => ?_, fun s hs r' t ht => ?_, fun s hs r' t ht h => ?_⟩
  · rw [hstr, hfr]
    exact S.cutStrand_system_eventuallyEq μ₀ s s₂ hδ _ top
  · obtain ⟨η, hf⟩ := hfine s hs
    exact linearIndependent_cutStrand hf _ ht
  · obtain ⟨η, hf⟩ := hfine s hs
    exact cutStrand_mem_openCube hf _ ht fun hr => h ((hann _ hE.1 r').trans hr)

end Sweep

end TailSystem

end Diagram

end RibbonGraphB

end
