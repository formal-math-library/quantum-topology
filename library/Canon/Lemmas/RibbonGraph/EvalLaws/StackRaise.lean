/-
A cutting, with raised tails, of a ribbon diagram stacked on vertical ribbons.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.StackHalf
import Canon.Lemmas.RibbonGraph.EvalLaws.UprightTails
import Canon.Lemmas.RibbonGraph.EvalLaws.CuttingExists
import Canon.Lemmas.RibbonGraph.Tail.RaiseSystem
import Canon.Lemmas.RibbonGraph.Tail.CutUpright

/-!
# Raised cuttings of a diagram stacked on vertical ribbons

Let `G'` be a stack of vertical ribbons below a ribbon diagram `G`, whose coupons are the
coupons of `G` retracted to the upper half of the cube, with the retracted ribbons near their
bases (`RibbonGraphB.Diagram.HalfOf`). A cutting of `G` whose feet lie far to the right gives a
cutting of `G'`: its tails are the raised tails, which pass the lower half of the cube as
vertical strips.

* `RibbonGraphB.Diagram.CouponMap.legPos_eq`: the coupons of a part of a diagram, moved by an
  injective map, carry their ribbons at the same positions.
* `RibbonGraphB.Diagram.IsStack.strand_eq_squeeze_or_of_isVertical`: a point of a ribbon of a
  stack of vertical ribbons below a diagram is a retracted point of a ribbon of the diagram, or
  lies in the lower half of the cube over a point of the bottom.
* `RibbonGraphB.Diagram.CouponMap.exists_cutting_isUpright`: the cutting of the stack, with
  its feet to the right of a given line and its tails upright up to a height above `1 / 2`.
-/

open CategoryTheory MonoidalCategory Set

universe v u

noncomputable section

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

namespace Diagram

variable {A₁ B₁ A B M : Boundary V}

namespace CouponMap

variable {D : Diagram A₁ B₁} {f L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {H : Diagram A B}

/-- The ribbons are attached to a coupon of a part of a diagram, moved by an injective map, at
the same positions in the large diagram. -/
theorem legPos_eq (h : D.CouponMap f L H) (hf : Function.Injective f)
    (c : Fin D.graph.coupons) (top : Bool) : H.legPos (h.coupon c) top = D.legPos c top := by
  refine List.ext_get ?_ fun n h1 h2 => ?_
  · rw [H.length_legPos, D.length_legPos, h.length_legs]
  · have hn : n < (D.graph.legs c top).length := by
      rw [← D.length_legPos]
      exact h2
    have e := (h.legPath_eq ⟨c, top, ⟨n, hn⟩⟩).eq_of_nhds
    rw [legPath_zero, legPath_zero, H.strand_legEnd, D.strand_legEnd, h.plaque_eq] at e
    have hq := (D.plaque_injective c c _ _ (H.legBase_mem_unitSquare _)
      (D.legBase_mem_unitSquare _) (hf e)).2
    have hx := congrArg Prod.fst hq
    simp only [legBase] at hx
    rw [legX_eq_get, legX_eq_get] at hx
    exact hx

/-- A coupon of a part of a diagram, moved by an injective map, has the same column for its
tails in the large diagram. -/
theorem tailColumn_eq (h : D.CouponMap f L H) (hf : Function.Injective f)
    (c : Fin D.graph.coupons) : H.tailColumn (h.coupon c) = D.tailColumn c := by
  rw [tailColumn, tailColumn, h.legPos_eq hf]

end CouponMap

/-- A point of a ribbon of a stack of vertical ribbons below a diagram `G` is a retracted point
of a ribbon of `G`, or it lies in the lower half of the cube over a point of the bottom. -/
theorem IsStack.strand_eq_squeeze_or_of_isVertical {W : Diagram M M} {G G' : Diagram M B}
    (hS : W.IsStack G G') (hW : W.IsVertical) (r' : Fin G'.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (∃ r, ∃ u ∈ Icc (0 : ℝ) 1, G'.strand r' s = squeeze true (G.strand r u)) ∨
      ((G'.strand r' s).2.2 ≤ 1 / 2 ∧
        ∃ a ∈ M.pts, ((G'.strand r' s).1, (G'.strand r' s).2.1) = a.1) := by
  have hz : (G'.strand r' s, ((1 : ℝ) * outward (G'.graph.dir r')) • deriv (G'.strand r') s,
      (1 : ℝ) • G'.framing r' s + (0 : ℝ) • deriv (G'.strand r') s, G'.colouring.ribbon r') ∈
      G'.figure.1 := ⟨r', s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
  rw [hS.1] at hz
  rcases hz with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
  · right
    have hW' : W.figure = M.cylinder := hW
    rw [hW'] at hz
    obtain ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩ := hz
    have e1 : squeeze false (a.1.1, a.1.2, t) = G'.strand r' s := congrArg Prod.fst e
    rw [← e1]
    refine ⟨?_, a, ha, rfl⟩
    simp only [squeeze, level, Bool.false_eq_true, if_false]
    linarith [ht.2]
  · left
    obtain ⟨r, u, hu, a, -, b, -, c, rfl⟩ := hz
    exact ⟨r, u, hu, (congrArg Prod.fst e).symm⟩

/-- **A raised cutting of a diagram stacked on vertical ribbons.** Let `G'` be a stack of
vertical ribbons below a diagram `G`, whose coupons are exactly the retracted coupons of `G`
with the retracted ribbons near their bases. For every `b < 1` the diagram `G'` has a cutting
whose feet lie to the right of the line `y = b` and whose tails are upright up to a height above
`1 / 2`: the raised tails of a cutting of `G`. -/
theorem CouponMap.exists_cutting_isUpright {G : Diagram M B} {W : Diagram M M}
    {G' : Diagram M B} (hW : W.IsVertical) (hS : W.IsStack G G') (h : G.HalfOf true G')
    (hs : Function.Surjective h.coupon) {b : ℝ} (hb : b < 1) :
    ∃ X : G'.Cutting, (∀ c, b < X.tails.footLeft c) ∧
      ∃ ε > 0, X.tails.IsUpright (1 / 2 + ε) := by
  -- a cutting of `G` with its feet to the right of `b` and of the points of the bottom
  obtain ⟨m, hm0, hm1, hm⟩ := M.exists_forall_snd_lt
  have ha1 : max b m < 1 := max_lt hb hm1
  have hma : m ≤ max b m := le_max_right b m
  obtain ⟨X₀, hX₀⟩ := G.exists_cutting (a := max b m) (b := (max b m + 1) / 2)
    (fun p hp => (hm p hp).trans_le hma) (by linarith) (by linarith) (by linarith)
  -- its raised tails
  let ι : Fin G.graph.coupons ≃ Fin G'.graph.coupons :=
    Equiv.ofBijective h.coupon ⟨h.coupon_injective, hs⟩
  have hpos : ∀ c top, G'.legPos (ι c) top = G.legPos c top := fun c top =>
    h.legPos_eq (squeeze_injective true) c top
  obtain ⟨τ', hR, hfan, hmono⟩ := X₀.tails.exists_raise ι (fun c => funext (h.plaque_eq c)) hpos
    (fun r' s hs' => hS.strand_eq_squeeze_or_of_isVertical hW r' hs') X₀.isFanClear
    X₀.isMonotone (fun a ha c => X₀.isRightFooted a ha c)
  have hfootL : ∀ c, τ'.footLeft (ι c) = X₀.tails.footLeft c := fun c => by
    rw [TailSystem.footLeft, TailSystem.footLeft, hR.shift, hR.column, hR.halfWidth]
  have hfootR : ∀ c, τ'.footRight (ι c) = X₀.tails.footRight c := fun c => by
    rw [TailSystem.footRight, TailSystem.footRight, hR.shift, hR.column, hR.halfWidth]
  -- the cutting along the raised tails
  have hsep := hfan.isClear.isSeparated
  have hr : τ'.IsRightFooted := fun a ha c' => by
    obtain ⟨c, rfl⟩ := ι.surjective c'
    rw [hfootL]
    exact X₀.isRightFooted a ha c
  have hσ : τ'.IsFootOrder (X₀.order.map ι) := by
    refine ⟨fun c' => ?_, ?_⟩
    · obtain ⟨c, rfl⟩ := ι.surjective c'
      exact List.mem_map_of_mem (X₀.isFootOrder.1 c)
    · rw [List.pairwise_map]
      exact X₀.isFootOrder.2.imp fun {c c'} hcc => by
        rw [hfootR, hfootL]
        exact hcc
  obtain ⟨E, hE⟩ := TailSystem.exists_isCut_bottom hsep
  have hcol : ∀ c', (τ' c').column = G'.tailColumn c' := fun c' => by
    obtain ⟨c, rfl⟩ := ι.surjective c'
    rw [hR.column, X₀.column_eq]
    exact (h.tailColumn_eq (squeeze_injective true) c).symm
  refine ⟨⟨τ', X₀.order.map ι, τ'.bottom hsep, E, hfan, hmono, hcol, hr, hσ, hE,
    τ'.colWord_eq hσ hr rfl⟩, fun c' => ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := ι.surjective c'
    show b < τ'.footLeft (ι c)
    rw [hfootL]
    exact (le_max_left b m).trans_lt (hX₀ c).1
  · obtain ⟨ε, hε, hup⟩ := hR.exists_upright
    refine ⟨ε / 2, half_pos hε, fun c' => ?_⟩
    obtain ⟨y₁, hy₁, hv, hrow⟩ := hup c'
    exact ⟨y₁, hy₁, hv, fun x _ => by rw [hrow x]; linarith⟩

end Diagram

end RibbonGraphB

end
