/-
Tails of a diagram that contains copies of the coupons of other diagrams.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.StackHalf
import Canon.Lemmas.RibbonGraph.Tail.Transfer
import Canon.Lemmas.RibbonGraph.Tail.CutFigure
import Canon.Lemmas.RibbonGraph.EvalLaws.CutValue
import Canon.Lemmas.RibbonGraph.Tail.RaiseSystem
import Canon.Lemmas.RibbonGraph.EvalLaws.RelabelLegs

/-!
# Tails along copies of coupons

Let the coupons of a ribbon diagram `D` be coupons of a diagram `H`, with the same squares and
the same ribbons near their bases (`RibbonGraphB.Diagram.CouponCopy`). Then a tail of a coupon
of `D` is a tail of the same coupon of `H`, and everything that the cut along the tails reads
off near the coupon is the same in the two diagrams.

* `RibbonGraphB.Diagram.TailSystem.IsCopy`: a system of tails of `H` that is, at the coupons of
  `D`, a given system of tails of `D`.
* `RibbonGraphB.Diagram.TailSystem.IsCopy.eventually_spliceFigure_eq`: the spliced
  continuations of the legs are the same.
* `RibbonGraphB.Diagram.TailSystem.copyUnion`: when the coupons of `H` are those of two
  diagrams, two systems of tails of these give a system of tails of `H`.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A₁ B₁ A₂ B₂ A B : Boundary C}

/-- The sign of the direction of a ribbon at one of its bases: the ribbon leaves the base
downwards exactly when it passes the bottom face upwards. -/
theorem outward_dir_mul_outward_eq (Γ : RibbonGraphB) (b : Fin Γ.ribbons × Bool) :
    outward (Γ.dir b.1) * outward b.2 = -outward (Γ.upward b false) := by
  unfold RibbonGraphB.upward
  generalize Γ.dir b.1 = d
  cases b.2 <;> cases d <;> simp [outward]

namespace CouponMap

variable {D : Diagram A₁ B₁} {H : Diagram A B} (h : D.CouponCopy H)

/-- A coupon of the part has the same square in the large diagram. -/
theorem plaque_copy (c : Fin D.graph.coupons) : H.plaque (h.coupon c) = D.plaque c :=
  funext (h.plaque_eq c)

/-- The ribbons are attached to a coupon of the part at the same positions in the large
diagram. -/
theorem legPos_copy (c : Fin D.graph.coupons) (top : Bool) :
    H.legPos (h.coupon c) top = D.legPos c top :=
  legPos_congr (h.plaque_copy c) (h.length_legs c top)
    fun i => (h.legPath_eq ⟨c, top, i⟩).eq_of_nhds

/-- If the coupon `c` of the part is the coupon `c'` of the large diagram, the two coupons have the
same square. -/
theorem plaque_copy_of_eq {c : Fin D.graph.coupons} {c' : Fin H.graph.coupons}
    (hc : h.coupon c = c') : H.plaque c' = D.plaque c := by
  subst hc
  exact h.plaque_copy c

/-- If the coupon `c` of the part is the coupon `c'` of the large diagram, the ribbons are attached
to the two coupons at the same positions. -/
theorem legPos_copy_of_eq {c : Fin D.graph.coupons} {c' : Fin H.graph.coupons}
    (hc : h.coupon c = c') (top : Bool) : H.legPos c' top = D.legPos c top := by
  subst hc
  exact h.legPos_copy c top

/-- A coupon of the part has the same column for its tails in the large diagram. -/
theorem tailColumn_copy (c : Fin D.graph.coupons) :
    H.tailColumn (h.coupon c) = D.tailColumn c := by
  rw [tailColumn, tailColumn, h.legPos_copy]

/-- The velocity of the ribbon of a leg at its base is the same in the large diagram. -/
theorem deriv_legPath_copy (ℓ : D.graph.Leg) :
    deriv (H.legPath (h.leg ℓ)) 0 = deriv (D.legPath ℓ) 0 :=
  (h.legPath_eq ℓ).deriv_eq

end CouponMap

section Copy

variable {A₀ B₀ : Boundary C} {D : Diagram A₀ B₀} {f L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {D₁ : Diagram A₁ B₁} {D₂ : Diagram A₂ B₂}

/-- Two diagrams that contain the coupons of a third diagram, moved by the same map, the first
of them with no other coupons: the coupons of the first are coupons of the second. -/
def CouponMap.copy (h₁ : D.CouponMap f L D₁) (hs : Function.Surjective h₁.coupon)
    (h₂ : D.CouponMap f L D₂) : D₁.CouponCopy D₂ :=
  let e := Equiv.ofBijective h₁.coupon (And.intro h₁.coupon_injective hs)
  have he : ∀ c₁, h₁.coupon (e.symm c₁) = c₁ := fun c₁ => e.apply_symm_apply c₁
  have hlen : ∀ c₁ top, (D₂.graph.legs (h₂.coupon (e.symm c₁)) top).length =
      (D₁.graph.legs c₁ top).length := fun c₁ top => by
    rw [h₂.length_legs, ← h₁.length_legs, he]
  have hleg : ∀ ℓ₁ : D₁.graph.Leg, ∃ ℓ : D.graph.Leg, h₁.leg ℓ = ℓ₁ ∧
      h₂.leg ℓ = ⟨h₂.coupon (e.symm ℓ₁.coupon), ℓ₁.top,
        Fin.cast (hlen ℓ₁.coupon ℓ₁.top).symm ℓ₁.idx⟩ := fun ℓ₁ => by
    obtain ⟨ℓ, hℓc, rfl⟩ := h₁.exists_leg_eq (c := e.symm ℓ₁.coupon) (he _).symm
    exact ⟨ℓ, rfl, Leg.ext' (congrArg h₂.coupon (e.symm_apply_apply ℓ.coupon).symm) rfl rfl⟩
  { coupon := fun c₁ => h₂.coupon (e.symm c₁)
    coupon_injective := h₂.coupon_injective.comp e.symm.injective
    plaque_eq := fun c₁ q => by
      rw [h₂.plaque_eq, ← h₁.plaque_eq, he]
      rfl
    arrow_eq := fun c₁ => by rw [h₂.arrow_eq, ← h₁.arrow_eq, he]
    length_legs := hlen
    legPath_eq := fun ℓ₁ => by
      obtain ⟨ℓ, rfl, e₂⟩ := hleg ℓ₁
      rw [← e₂]
      exact (h₂.legPath_eq ℓ).trans (h₁.legPath_eq ℓ).symm
    legFramePath_eq := fun ℓ₁ => by
      obtain ⟨ℓ, rfl, e₂⟩ := hleg ℓ₁
      rw [← e₂]
      exact (h₂.legFramePath_eq ℓ).trans (h₁.legFramePath_eq ℓ).symm
    colour_eq := fun ℓ₁ => by
      obtain ⟨ℓ, rfl, e₂⟩ := hleg ℓ₁
      rw [← e₂]
      exact (h₂.colour_eq ℓ).trans (h₁.colour_eq ℓ).symm
    upward_eq := fun ℓ₁ => by
      obtain ⟨ℓ, rfl, e₂⟩ := hleg ℓ₁
      rw [← e₂]
      exact (h₂.upward_eq ℓ).trans (h₁.upward_eq ℓ).symm }

/-- The copy `h₁.copy hs h₂` sends the coupon `h₁.coupon c` of the first diagram to the coupon
`h₂.coupon c` of the second. -/
theorem CouponMap.copy_coupon (h₁ : D.CouponMap f L D₁) (hs : Function.Surjective h₁.coupon)
    (h₂ : D.CouponMap f L D₂) (c : Fin D.graph.coupons) :
    (h₁.copy hs h₂).coupon (h₁.coupon c) = h₂.coupon c := by
  exact congrArg h₂.coupon
    ((Equiv.ofBijective h₁.coupon (And.intro h₁.coupon_injective hs)).symm_apply_apply c)

end Copy

namespace TailSystem

variable {D : Diagram A₁ B₁} {H : Diagram A B}

/-- `τ'.IsCopy τ h`: at the coupons of the part `D` of the diagram `H`, the system of tails
`τ'` of `H` is the system of tails `τ` of `D`: the tails have the same charts, columns, widths,
depths and shifts. -/
structure IsCopy (τ' : H.TailSystem) (τ : D.TailSystem) (h : D.CouponCopy H) : Prop where
  chart : ∀ c, (τ' (h.coupon c)).chart = (τ c).chart
  column : ∀ c, (τ' (h.coupon c)).column = (τ c).column
  halfWidth : ∀ c, (τ' (h.coupon c)).halfWidth = (τ c).halfWidth
  depth : ∀ c, (τ' (h.coupon c)).depth = (τ c).depth
  shift : ∀ c, (τ' (h.coupon c)).shift = (τ c).shift

namespace IsCopy

variable {τ' : H.TailSystem} {τ : D.TailSystem} {h : D.CouponCopy H} (hc : τ'.IsCopy τ h)

include hc

/-- For a copy `τ'` of the system of tails `τ`, the relation `IsCopyAt` holds between every leg `ℓ`
of the part and the leg `h.leg ℓ` of the large diagram. -/
theorem isCopyAt (ℓ : D.graph.Leg) : τ'.IsCopyAt τ (h.leg ℓ) ℓ where
  top := rfl
  idx := rfl
  legPos := h.legPos_copy ℓ.coupon
  chart := hc.chart ℓ.coupon
  column := hc.column ℓ.coupon
  halfWidth := hc.halfWidth ℓ.coupon
  depth := hc.depth ℓ.coupon

/-- For a copy `τ'` of the system of tails `τ`, the tails of a coupon of the part have the same band
in the two systems. -/
theorem band_eq (c : Fin D.graph.coupons) : (τ' (h.coupon c)).band = (τ c).band := by
  rw [Tail.band, Tail.band, hc.column, hc.halfWidth, hc.depth]

/-- For a copy `τ'` of the system of tails `τ`, a coupon of the part has the same fan in the two
systems. -/
theorem fan_eq (c : Fin D.graph.coupons) : τ'.fan (h.coupon c) = τ.fan c :=
  fan_eq_of_isCopyAt (h.legPos_copy c) (hc.chart c) (hc.column c) (hc.halfWidth c) (hc.depth c)

/-- For a copy `τ'` of the system of tails `τ`, the tail of `τ'` at a coupon of the part is monotone
when the tail of `τ` is. -/
theorem isMonotone {c : Fin D.graph.coupons} (hm : (τ c).IsMonotone) :
    (τ' (h.coupon c)).IsMonotone := by
  intro q hq
  rw [hc.chart]
  exact hm q (hc.band_eq c ▸ hq)

/-- For a copy `τ'` of the system of tails `τ`, a coupon of the part has the same left foot in the
two systems. -/
theorem footLeft_eq (c : Fin D.graph.coupons) : τ'.footLeft (h.coupon c) = τ.footLeft c := by
  rw [footLeft, footLeft, hc.shift, hc.column, hc.halfWidth]

/-- For a copy `τ'` of the system of tails `τ`, a coupon of the part has the same right foot in the
two systems. -/
theorem footRight_eq (c : Fin D.graph.coupons) : τ'.footRight (h.coupon c) = τ.footRight c := by
  rw [footRight, footRight, hc.shift, hc.column, hc.halfWidth]

/-- For a copy `τ'` of the system of tails `τ`, a leg of the part has the same lead in the two
systems. -/
theorem lead_eq (ℓ : D.graph.Leg) : τ'.lead (h.leg ℓ) = τ.lead ℓ :=
  (hc.isCopyAt ℓ).lead_eq (h.deriv_legPath_copy ℓ)

/-- For a copy `τ'` of the system of tails `τ`, a leg of the part has the same foot in the two
systems. -/
theorem foot_eq (ℓ : D.graph.Leg) : τ'.foot (h.leg ℓ) = τ.foot ℓ :=
  (hc.isCopyAt ℓ).foot (hc.shift ℓ.coupon) (h.colour_eq ℓ) (h.upward_eq ℓ)

/-- For small splicing widths the spliced continuations of the legs of the part are the same
in the large diagram. -/
theorem eventually_spliceFigure_eq :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ℓ, τ'.spliceFigure δ (h.leg ℓ) = τ.spliceFigure δ ℓ := by
  obtain ⟨δ₀, hδ₀, hs⟩ := exists_forall_splice_eq h.leg hc.isCopyAt
    (fun ℓ => h.legPath_eq ℓ) (fun ℓ => h.legFramePath_eq ℓ)
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ ℓ
  refine spliceFigure_congr (fun t ht => (hs δ hδ.1 hδ.2 ℓ t (by linarith)).1)
    (fun t ht => (hs δ hδ.1 hδ.2 ℓ t (by linarith)).2) (hc.lead_eq ℓ) (h.colour_eq ℓ) ?_
  rw [outward_dir_mul_outward_eq, outward_dir_mul_outward_eq]
  exact congrArg (fun b => -outward b) (h.upward_eq ℓ)

end IsCopy

/-! ### The tails of a diagram whose coupons are those of two diagrams -/

section Union

variable {P : Diagram A₁ B₁} {Q : Diagram A₂ B₂} {H : Diagram A B}
  (K₁ : P.CouponCopy H) (K₂ : Q.CouponCopy H)
  (hcov : ∀ c', (∃ c, K₁.coupon c = c') ∨ ∃ c, K₂.coupon c = c')

open Classical in
/-- The system of tails of a diagram whose coupons are the coupons of two diagrams, made of a
system of tails of each of them. -/
def copyUnion (τ₁ : P.TailSystem) (τ₂ : Q.TailSystem) : H.TailSystem := fun c' =>
  if h : ∃ c, K₁.coupon c = c' then
    (τ₁ h.choose).transfer c' (K₁.plaque_copy_of_eq h.choose_spec)
      (K₁.legPos_copy_of_eq h.choose_spec false)
  else
    (τ₂ ((hcov c').resolve_left h).choose).transfer c'
      (K₂.plaque_copy_of_eq ((hcov c').resolve_left h).choose_spec)
      (K₂.legPos_copy_of_eq ((hcov c').resolve_left h).choose_spec false)

variable (τ₁ : P.TailSystem) (τ₂ : Q.TailSystem)

/-- At a coupon of the first diagram the system of tails `copyUnion K₁ K₂ hcov τ₁ τ₂` is the
transfer of the tail of `τ₁`. -/
theorem copyUnion_left (c : Fin P.graph.coupons) :
    ∃ hpl hpos, copyUnion K₁ K₂ hcov τ₁ τ₂ (K₁.coupon c) =
      (τ₁ c).transfer (K₁.coupon c) hpl hpos := by
  have h : ∃ c₀, K₁.coupon c₀ = K₁.coupon c := ⟨c, rfl⟩
  have hc : h.choose = c := K₁.coupon_injective h.choose_spec
  have key : ∀ (c₀ : Fin P.graph.coupons) (_ : c₀ = c) hpl hpos, ∃ hpl' hpos',
      (τ₁ c₀).transfer (K₁.coupon c) hpl hpos = (τ₁ c).transfer (K₁.coupon c) hpl' hpos' := by
    rintro c₀ rfl hpl hpos
    exact ⟨hpl, hpos, rfl⟩
  unfold copyUnion
  rw [dif_pos h]
  exact key h.choose hc _ _

/-- When the two diagrams share no coupon of the large diagram, the system of tails `copyUnion K₁ K₂
hcov τ₁ τ₂` is at a coupon of the second diagram the transfer of the tail of `τ₂`. -/
theorem copyUnion_right (hne : ∀ c c', K₁.coupon c ≠ K₂.coupon c')
    (c : Fin Q.graph.coupons) :
    ∃ hpl hpos, copyUnion K₁ K₂ hcov τ₁ τ₂ (K₂.coupon c) =
      (τ₂ c).transfer (K₂.coupon c) hpl hpos := by
  have hn : ¬∃ c₀, K₁.coupon c₀ = K₂.coupon c := fun ⟨c₀, h⟩ => hne c₀ c h
  have h : ∃ c₀, K₂.coupon c₀ = K₂.coupon c := (hcov (K₂.coupon c)).resolve_left hn
  have hc : h.choose = c := K₂.coupon_injective h.choose_spec
  have key : ∀ (c₀ : Fin Q.graph.coupons) (_ : c₀ = c) hpl hpos, ∃ hpl' hpos',
      (τ₂ c₀).transfer (K₂.coupon c) hpl hpos = (τ₂ c).transfer (K₂.coupon c) hpl' hpos' := by
    rintro c₀ rfl hpl hpos
    exact ⟨hpl, hpos, rfl⟩
  unfold copyUnion
  rw [dif_neg hn]
  exact key h.choose hc _ _

/-- At the coupons of the first diagram, the system of tails made of two systems is the first
system. -/
theorem isCopy_copyUnion_left : (copyUnion K₁ K₂ hcov τ₁ τ₂).IsCopy τ₁ K₁ := by
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩ <;>
  · obtain ⟨hpl, hpos, e⟩ := copyUnion_left K₁ K₂ hcov τ₁ τ₂ c
    rw [e]
    rfl

/-- At the coupons of the second diagram, the system of tails made of two systems is the second
system. -/
theorem isCopy_copyUnion_right (hne : ∀ c c', K₁.coupon c ≠ K₂.coupon c') :
    (copyUnion K₁ K₂ hcov τ₁ τ₂).IsCopy τ₂ K₂ := by
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩ <;>
  · obtain ⟨hpl, hpos, e⟩ := copyUnion_right K₁ K₂ hcov τ₁ τ₂ hne c
    rw [e]
    rfl

variable {K₁ K₂} {τ₁ τ₂} {τ : H.TailSystem}

include hcov in
/-- Every leg of a diagram whose coupons are those of two diagrams is a leg of one of them. -/
theorem exists_leg_of_cover (ℓ' : H.graph.Leg) :
    (∃ ℓ, K₁.leg ℓ = ℓ') ∨ ∃ ℓ, K₂.leg ℓ = ℓ' := by
  rcases hcov ℓ'.coupon with ⟨c, hc⟩ | ⟨c, hc⟩
  · obtain ⟨ℓ, -, h⟩ := K₁.exists_leg_eq hc.symm
    exact Or.inl ⟨ℓ, h⟩
  · obtain ⟨ℓ, -, h⟩ := K₂.exists_leg_eq hc.symm
    exact Or.inr ⟨ℓ, h⟩

include hcov in
/-- The feet of the system of tails made of two systems are the feet of the two systems. -/
theorem IsCopy.feet_union (h₁ : τ.IsCopy τ₁ K₁) (h₂ : τ.IsCopy τ₂ K₂) :
    τ.feet = τ₁.feet ∪ τ₂.feet := by
  ext a
  constructor
  · rintro ⟨ℓ', rfl⟩
    rcases exists_leg_of_cover hcov ℓ' with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
    · exact Or.inl ⟨ℓ, (h₁.foot_eq ℓ).symm⟩
    · exact Or.inr ⟨ℓ, (h₂.foot_eq ℓ).symm⟩
  · rintro (⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩)
    · exact ⟨K₁.leg ℓ, h₁.foot_eq ℓ⟩
    · exact ⟨K₂.leg ℓ, h₂.foot_eq ℓ⟩

include hcov in
/-- The tails of the system made of two systems of descending tails descend. -/
theorem IsCopy.isMonotone_union (h₁ : τ.IsCopy τ₁ K₁) (h₂ : τ.IsCopy τ₂ K₂)
    (hm₁ : ∀ c, (τ₁ c).IsMonotone) (hm₂ : ∀ c, (τ₂ c).IsMonotone) (c' : Fin H.graph.coupons) :
    (τ c').IsMonotone := by
  rcases hcov c' with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact h₁.isMonotone (hm₁ c)
  · exact h₂.isMonotone (hm₂ c)

include hcov in
/-- The tails of the system made of two systems on the columns of the coupons are on the
columns of the coupons. -/
theorem IsCopy.column_union (h₁ : τ.IsCopy τ₁ K₁) (h₂ : τ.IsCopy τ₂ K₂)
    (hc₁ : ∀ c, (τ₁ c).column = P.tailColumn c) (hc₂ : ∀ c, (τ₂ c).column = Q.tailColumn c)
    (c' : Fin H.graph.coupons) : (τ c').column = H.tailColumn c' := by
  rcases hcov c' with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · rw [h₁.column, hc₁, K₁.tailColumn_copy]
  · rw [h₂.column, hc₂, K₂.tailColumn_copy]

include hcov in
/-- The feet of the system made of two systems lie to the right of a set of points that the
feet of both systems lie to the right of. -/
theorem IsCopy.footLeft_union (h₁ : τ.IsCopy τ₁ K₁) (h₂ : τ.IsCopy τ₂ K₂) {y : ℝ}
    (hy₁ : ∀ c, y < τ₁.footLeft c) (hy₂ : ∀ c, y < τ₂.footLeft c)
    (c' : Fin H.graph.coupons) : y < τ.footLeft c' := by
  rcases hcov c' with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · rw [h₁.footLeft_eq]
    exact hy₁ c
  · rw [h₂.footLeft_eq]
    exact hy₂ c

include hcov in
/-- The coupons of the system made of two systems, in the order of their feet: those of the
first system, then those of the second, when the feet of the first lie to the left of the feet
of the second. -/
theorem IsCopy.isFootOrder_union (h₁ : τ.IsCopy τ₁ K₁) (h₂ : τ.IsCopy τ₂ K₂)
    {σ₁ : List (Fin P.graph.coupons)} {σ₂ : List (Fin Q.graph.coupons)}
    (hσ₁ : τ₁.IsFootOrder σ₁) (hσ₂ : τ₂.IsFootOrder σ₂)
    (hlt : ∀ c c', τ₁.footRight c < τ₂.footLeft c') :
    τ.IsFootOrder (σ₁.map K₁.coupon ++ σ₂.map K₂.coupon) := by
  refine ⟨fun c' => ?_, ?_⟩
  · rcases hcov c' with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact List.mem_append_left _ (List.mem_map_of_mem (hσ₁.1 c))
    · exact List.mem_append_right _ (List.mem_map_of_mem (hσ₂.1 c))
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact hσ₁.2.imp fun {a b} hab => by rwa [h₁.footRight_eq, h₁.footLeft_eq]
    · rw [List.pairwise_map]
      exact hσ₂.2.imp fun {a b} hab => by rwa [h₂.footRight_eq, h₂.footLeft_eq]
    · intro a ha b hb
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨c', -, rfl⟩ := List.mem_map.1 hb
      rw [h₁.footRight_eq, h₂.footLeft_eq]
      exact hlt c c'

include hcov in
/-- The three conditions of clearness for the system of tails made of two systems, with the
plane sets `S` in the place of the continuations: they pass from the two systems to the system
made of them when the images of the used parts of the charts of the two systems lie in two
disjoint sets of space, in each of which the ribbons of the large diagram are ribbons of the
corresponding part. -/
theorem IsCopy.clear_union (h₁ : τ.IsCopy τ₁ K₁) (h₂ : τ.IsCopy τ₂ K₂)
    {S₁ : Fin P.graph.coupons → Set (ℝ × ℝ)} {S₂ : Fin Q.graph.coupons → Set (ℝ × ℝ)}
    {S : Fin H.graph.coupons → Set (ℝ × ℝ)}
    (hS₁ : ∀ c, S (K₁.coupon c) = S₁ c) (hS₂ : ∀ c, S (K₂.coupon c) = S₂ c)
    (hsub₁ : ∀ c, S₁ c ⊆ (τ₁ c).region) (hsub₂ : ∀ c, S₂ c ⊆ (τ₂ c).region)
    (hst₁ : ∀ c r, ∀ s ∈ Icc (0 : ℝ) 1, P.strand r s ∉ (τ₁ c).chart '' (τ₁ c).band)
    (hd₁ : ∀ c c', c ≠ c' →
      Disjoint ((τ₁ c).chart '' (τ₁ c).band) ((τ₁ c').chart '' S₁ c'))
    (hi₁ : ∀ c, InjOn (τ₁ c).chart (S₁ c ∪ (τ₁ c).band))
    (hst₂ : ∀ c r, ∀ s ∈ Icc (0 : ℝ) 1, Q.strand r s ∉ (τ₂ c).chart '' (τ₂ c).band)
    (hd₂ : ∀ c c', c ≠ c' →
      Disjoint ((τ₂ c).chart '' (τ₂ c).band) ((τ₂ c').chart '' S₂ c'))
    (hi₂ : ∀ c, InjOn (τ₂ c).chart (S₂ c ∪ (τ₂ c).band))
    {U₁ U₂ : Set (ℝ × ℝ × ℝ)} (hU : Disjoint U₁ U₂)
    (hr₁ : ∀ c, (τ₁ c).chart '' (τ₁ c).region ⊆ U₁)
    (hr₂ : ∀ c, (τ₂ c).chart '' (τ₂ c).region ⊆ U₂)
    (hs₁ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, H.strand r s ∈ U₁ →
      ∃ r', ∃ s' ∈ Icc (0 : ℝ) 1, H.strand r s = P.strand r' s')
    (hs₂ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, H.strand r s ∈ U₂ →
      ∃ r', ∃ s' ∈ Icc (0 : ℝ) 1, H.strand r s = Q.strand r' s') :
    (∀ c r, ∀ s ∈ Icc (0 : ℝ) 1, H.strand r s ∉ (τ c).chart '' (τ c).band) ∧
      (∀ c c', c ≠ c' → Disjoint ((τ c).chart '' (τ c).band) ((τ c').chart '' S c')) ∧
      ∀ c, InjOn (τ c).chart (S c ∪ (τ c).band) := by
  have hb₁ : ∀ c, (τ (K₁.coupon c)).chart '' (τ (K₁.coupon c)).band ⊆ U₁ := fun c => by
    rw [h₁.chart, h₁.band_eq]
    exact (image_mono subset_union_right).trans (hr₁ c)
  have hb₂ : ∀ c, (τ (K₂.coupon c)).chart '' (τ (K₂.coupon c)).band ⊆ U₂ := fun c => by
    rw [h₂.chart, h₂.band_eq]
    exact (image_mono subset_union_right).trans (hr₂ c)
  have hS₁' : ∀ c, (τ (K₁.coupon c)).chart '' S (K₁.coupon c) ⊆ U₁ := fun c => by
    rw [h₁.chart, hS₁]
    exact (image_mono (hsub₁ c)).trans (hr₁ c)
  have hS₂' : ∀ c, (τ (K₂.coupon c)).chart '' S (K₂.coupon c) ⊆ U₂ := fun c => by
    rw [h₂.chart, hS₂]
    exact (image_mono (hsub₂ c)).trans (hr₂ c)
  refine ⟨fun c' r s hs hmem => ?_, fun c' c'' hne => ?_, fun c' => ?_⟩
  · rcases hcov c' with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · obtain ⟨r', s', hs', e⟩ := hs₁ r s hs (hb₁ c hmem)
      rw [e, h₁.chart, h₁.band_eq] at hmem
      exact hst₁ c r' s' hs' hmem
    · obtain ⟨r', s', hs', e⟩ := hs₂ r s hs (hb₂ c hmem)
      rw [e, h₂.chart, h₂.band_eq] at hmem
      exact hst₂ c r' s' hs' hmem
  · rcases hcov c' with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> rcases hcov c'' with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · rw [h₁.chart, h₁.band_eq, h₁.chart, hS₁]
      exact hd₁ c d fun e => hne (congrArg K₁.coupon e)
    · exact hU.mono (hb₁ c) (hS₂' d)
    · exact (hU.mono (hS₁' d) (hb₂ c)).symm
    · rw [h₂.chart, h₂.band_eq, h₂.chart, hS₂]
      exact hd₂ c d fun e => hne (congrArg K₂.coupon e)
  · rcases hcov c' with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rw [h₁.chart, h₁.band_eq, hS₁]
      exact hi₁ c
    · rw [h₂.chart, h₂.band_eq, hS₂]
      exact hi₂ c

include hcov in
/-- **The system of tails made of two systems that are clear for all narrower bands is clear
for all narrower bands**, under the same condition. -/
theorem IsCopy.isFanClear_union (h₁ : τ.IsCopy τ₁ K₁) (h₂ : τ.IsCopy τ₂ K₂)
    (hτ₁ : τ₁.IsFanClear) (hτ₂ : τ₂.IsFanClear)
    {U₁ U₂ : Set (ℝ × ℝ × ℝ)} (hU : Disjoint U₁ U₂)
    (hr₁ : ∀ c, (τ₁ c).chart '' (τ₁ c).region ⊆ U₁)
    (hr₂ : ∀ c, (τ₂ c).chart '' (τ₂ c).region ⊆ U₂)
    (hs₁ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, H.strand r s ∈ U₁ →
      ∃ r', ∃ s' ∈ Icc (0 : ℝ) 1, H.strand r s = P.strand r' s')
    (hs₂ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, H.strand r s ∈ U₂ →
      ∃ r', ∃ s' ∈ Icc (0 : ℝ) 1, H.strand r s = Q.strand r' s') : τ.IsFanClear := by
  obtain ⟨a, b, c⟩ := h₁.clear_union hcov h₂ (S := τ.fan) h₁.fan_eq h₂.fan_eq
    τ₁.fan_subset_region τ₂.fan_subset_region hτ₁.strand_notMem hτ₁.disjoint hτ₁.injOn
    hτ₂.strand_notMem hτ₂.disjoint hτ₂.injOn hU hr₁ hr₂ hs₁ hs₂
  exact ⟨a, b, c⟩

end Union

end TailSystem

end Diagram

end RibbonGraphB

end
