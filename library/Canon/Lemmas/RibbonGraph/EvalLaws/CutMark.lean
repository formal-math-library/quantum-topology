/-
The value of a diagram whose only coupon is a mark, cut off the square of the mark.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CutMarkJoin
import Canon.Lemmas.RibbonGraph.EvalLaws.CutOrder
import Canon.Lemmas.RibbonGraph.EvalLaws.FootWord
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentationStack
import Canon.Lemmas.RibbonGraph.EvalLaws.ValFree
import Canon.Lemmas.RibbonGraph.Examples

/-!
# A diagram whose only coupon is a mark

Let `W` be a ribbon diagram without annuli whose only coupon is a mark, with its two legs on
different ribbons. The value of a cutting of `W` is the value of a diagram `Y` without coupons,
with one ribbon less, in which the two ribbons of the mark are joined across the square of the
mark. If `W` lies in a plane `x = const` and is framed by the first coordinate direction, so
does `Y`, up to the parametrisation of its framing.

## Main statements

* `RibbonGraphB.Diagram.IsMark.exists_joined`: the statement.
* `RibbonGraphB.Diagram.ncard_isFree`: the free bases of a diagram are as many as the points of
  its two boundaries.
* `RibbonGraphB.Diagram.IsMark.ribbons_eq`: a diagram without coupons over the boundaries of a
  diagram with one mark has one ribbon less.
* `RibbonGraphB.Diagram.chartNormal_plaque_fst_pos`: the normal vector of a coupon in a plane
  `x = const` of a diagram framed by the first coordinate direction points in that direction.
* `RibbonGraphB.Diagram.TailSystem.cutStrand_planar`: the ribbons of a planar diagram cut along
  tails stay in the plane until they leave the squares of the coupons.
-/

open CategoryTheory MonoidalCategory Set Autonomous Autonomous.WordCat
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

section Count

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- **The free bases of a diagram are as many as the points of its bottom and its top.** -/
theorem ncard_isFree (D : Diagram A B) :
    {b | D.graph.IsFree b}.ncard = A.pts.ncard + B.pts.ncard := by
  classical
  -- the ends of the free bases are the points over the points of the boundaries
  have hA : ((fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool => ((a.1.1, a.1.2, (0 : ℝ)) : ℝ × ℝ × ℝ)) ''
      A.pts).ncard = A.pts.ncard :=
    Set.InjOn.ncard_image fun a ha b hb h =>
      A.position_injective a ha b hb (Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) h)
        (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h))
  have hB : ((fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool => ((a.1.1, a.1.2, (1 : ℝ)) : ℝ × ℝ × ℝ)) ''
      B.pts).ncard = B.pts.ncard :=
    Set.InjOn.ncard_image fun a ha b hb h =>
      B.position_injective a ha b hb (Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) h)
        (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h))
  have hdisj : Disjoint
      ((fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool => ((a.1.1, a.1.2, (0 : ℝ)) : ℝ × ℝ × ℝ)) '' A.pts)
      ((fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool => ((a.1.1, a.1.2, (1 : ℝ)) : ℝ × ℝ × ℝ)) ''
        B.pts) := by
    rw [Set.disjoint_left]
    rintro p ⟨a, -, rfl⟩ ⟨b, -, h⟩
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    simp at this
  have himg : (fun b : Fin D.graph.ribbons × Bool => D.strand b.1 (level b.2)) ''
      {b | D.graph.IsFree b} =
      ((fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool => ((a.1.1, a.1.2, (0 : ℝ)) : ℝ × ℝ × ℝ)) ''
        A.pts) ∪
      ((fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool => ((a.1.1, a.1.2, (1 : ℝ)) : ℝ × ℝ × ℝ)) ''
        B.pts) := by
    ext p
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨top, a, ha, -, -, hv, -⟩ := D.free_end b hb
      cases top
      · exact Or.inl ⟨a, ha, by simpa [level] using hv.symm⟩
      · exact Or.inr ⟨a, ha, by simpa [level] using hv.symm⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · obtain ⟨b, hb, e⟩ := D.boundary_covered false a ha
        exact ⟨b, hb, by simpa [level] using e⟩
      · obtain ⟨b, hb, e⟩ := D.boundary_covered true a ha
        exact ⟨b, hb, by simpa [level] using e⟩
  have hinj : InjOn (fun b : Fin D.graph.ribbons × Bool => D.strand b.1 (level b.2))
      {b | D.graph.IsFree b} := by
    intro b hb b' hb' h
    obtain ⟨h1, h2⟩ := D.strand_injective b.1 b'.1 (level b.2) (level b'.2)
      (level_mem_Icc b.2) (level_mem_Icc b'.2) h
    rcases h2 with h2 | h2
    · refine Prod.ext h1 ?_
      have : ∀ e e' : Bool, level e = level e' → e = e' := by
        intro e e' he
        cases e <;> cases e' <;> simp [level] at he ⊢
      exact this _ _ h2
    · exact absurd h2.1 (by rw [hb.1]; simp)
  rw [← Set.InjOn.ncard_image hinj, himg,
    Set.ncard_union_eq hdisj (A.finite.image _) (B.finite.image _), hA, hB]

/-- In a diagram without annuli the points of the two boundaries and the places of attachment of
the ribbons to the coupons are together twice as many as the ribbons. -/
theorem ncard_pts_add_sum_length_legs (D : Diagram A B)
    (hann : ∀ r, D.graph.annular r = false) :
    A.pts.ncard + B.pts.ncard + ∑ c, ∑ top, (D.graph.legs c top).length =
      2 * D.graph.ribbons := by
  have h := D.graph.ncard_isFree_add_two_mul_ncard_annular_add_sum_length_legs
  have h0 : {r | D.graph.annular r = true} = ∅ := by
    ext r
    simp [hann r]
  rw [h0, Set.ncard_empty, mul_zero, add_zero, D.ncard_isFree] at h
  exact h

/-- **A diagram without coupons over the boundaries of a diagram with one mark has one ribbon
less**, if neither has an annulus. -/
theorem IsMark.ribbons_eq {W : Diagram A B} {c : Fin W.graph.coupons} {x₀ x₁ : ℝ}
    (hm : W.IsMark c x₀ x₁) (h1 : W.graph.coupons = 1) (hann : ∀ r, W.graph.annular r = false)
    {Y : Diagram A B} (h0 : Y.graph.coupons = 0) (hannY : ∀ r, Y.graph.annular r = false) :
    Y.graph.ribbons + 1 = W.graph.ribbons := by
  have hW := W.ncard_pts_add_sum_length_legs hann
  have hY := Y.ncard_pts_add_sum_length_legs hannY
  have hsub : Subsingleton (Fin W.graph.coupons) := by
    rw [h1]
    infer_instance
  have hemp : IsEmpty (Fin Y.graph.coupons) := by
    rw [h0]
    infer_instance
  rw [Fintype.sum_subsingleton _ c, Fintype.sum_bool, hm.length_legs true,
    hm.length_legs false] at hW
  rw [Finset.sum_of_isEmpty] at hY
  omega

end Diagram

end Count

/-! ### Planar coupons -/

/-- The normal vector of a chart that lies in a plane `x = const` is a multiple of the first
coordinate direction. -/
theorem chartNormal_eq_smul_of_fst_eq {K : ℝ × ℝ → ℝ × ℝ × ℝ} (hK : ContDiff ℝ ∞ K) {x : ℝ}
    (h : ∀ q, (K q).1 = x) (q : ℝ × ℝ) :
    chartNormal K q = (chartNormal K q).1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  have hd : ∀ v, (fderiv ℝ K q v).1 = 0 := by
    intro v
    have hK' : DifferentiableAt ℝ K q := hK.differentiable (by simp) q
    have h1 : HasFDerivAt (fun q => (K q).1)
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (fderiv ℝ K q)) q :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp q hK'.hasFDerivAt
    have h2 : HasFDerivAt (fun q => (K q).1) (0 : ℝ × ℝ →L[ℝ] ℝ) q := by
      rw [show (fun q => (K q).1) = fun _ => x from funext h]
      exact hasFDerivAt_const x q
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) (h1.unique h2)
  simp only [chartNormal, cross3, hd]
  ext <;> simp

/-- **A jet in a plane.** If a framed curve passes through the plane `x = const` at a parameter
where its framing is a positive multiple of the first coordinate direction, then a jet of the
curve there is a point of the plane, and its framing vector is a positive multiple of the first
coordinate direction up to a multiple of its tangent vector. -/
theorem fst_eq_and_exists_of_mem_jetSet {C : Type u} {γ ν : ℝ → ℝ × ℝ × ℝ} {ε o : ℝ} {X X' : C}
    {t : ℝ} {p v f : ℝ × ℝ × ℝ} (hε : ε ≠ 0) (hz : (p, o • v, f, X') ∈ jetSet γ ν ε X t)
    {x J : ℝ} (hx : (γ t).1 = x) (hJ : 0 < J) (hν : ν t = J • ((1 : ℝ), (0 : ℝ), (0 : ℝ))) :
    p.1 = x ∧ ∃ b > (0 : ℝ), ∃ a : ℝ, f = b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + a • v := by
  obtain ⟨a', ha', b, hb, c, h⟩ := hz
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, -⟩ := h
  have hd : deriv γ t = ((a' * ε)⁻¹ * o) • v := by
    rw [mul_smul, h2, smul_smul, inv_mul_cancel₀ (mul_ne_zero ha'.ne' hε), one_smul]
  refine ⟨by rw [h1, hx], b * J, mul_pos hb hJ, c * ((a' * ε)⁻¹ * o), ?_⟩
  rw [h3, hν, hd, smul_smul, smul_smul]

section Planar

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {W : Diagram A B}

/-- **The normal vector of a planar coupon.** If the square of the coupon of a leg lies in a
plane `x = const` and the ribbon of the leg is framed, at the coupon, by the first coordinate
direction, then the first coordinate of the normal vector of the square is positive at every
point of the square. -/
theorem chartNormal_plaque_fst_pos (W : Diagram A B) (ℓ : W.graph.Leg) {x : ℝ}
    (hp : ∀ q, (W.plaque ℓ.coupon q).1 = x)
    (hf : W.framing (W.graph.legEnd ℓ).1 (level (W.graph.legEnd ℓ).2) = (1, 0, 0)) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) : 0 < (chartNormal (W.plaque ℓ.coupon) q).1 := by
  have hcont : ContinuousOn (fun q => (chartNormal (W.plaque ℓ.coupon) q).1) unitSquare :=
    (continuous_fst.comp
      (contDiff_chartNormal (W.plaque_contDiff ℓ.coupon)).continuous).continuousOn
  have hne : ∀ q ∈ unitSquare, (chartNormal (W.plaque ℓ.coupon) q).1 ≠ 0 := by
    intro q hq h0
    have hpos := det3_cross3_pos (linearIndependent_partials (W.plaque_immersion ℓ.coupon q hq))
    have hN := chartNormal_eq_smul_of_fst_eq (W.plaque_contDiff ℓ.coupon) hp q
    rw [h0, zero_smul] at hN
    rw [chartNormal] at hN
    rw [hN] at hpos
    simp [det3] at hpos
  rcases forall_lt_or_forall_gt_of_isPreconnected isPreconnected_unitSquare hcont hne with
    hneg | hpos
  · have h3 := (W.isLegAt_leg ℓ).2.2
    rw [hf] at h3
    have h4 := hneg _ (W.legBase_mem_unitSquare ℓ)
    simp only [chartNormal, cross3, legBase] at h4
    simp only [det3] at h3
    linarith
  · exact hpos q hq

namespace TailSystem

variable (τ : W.TailSystem) {δ : ℝ}

/-- Between the splices the bridge of two legs lies on the square of the coupon, framed by the
normal vector of the square. -/
theorem exists_bridge_eq_plaque (hδ : 0 < δ) (ℓ₀ ℓ₁ : W.graph.Leg) {η : ℝ}
    (hη : η ∈ Icc (2 * δ * τ.legSpeed ℓ₀) (1 - 2 * δ * τ.legSpeed ℓ₁)) :
    ∃ q ∈ unitSquare, τ.bridge δ ℓ₀ ℓ₁ η = W.plaque ℓ₀.coupon q ∧
      τ.bridgeFrame δ ℓ₀ ℓ₁ η = chartNormal (W.plaque ℓ₀.coupon) q := by
  have h0 := W.legX_mem_Ioo ℓ₀
  have h1 := W.legX_mem_Ioo ℓ₁
  have hs0 := smoothStep_nonneg (1 / 3) (2 / 3) η
  have hs1 := smoothStep_le_one (1 / 3) (2 / 3) η
  have hη0 : 0 ≤ η := le_trans (by have := τ.legSpeed_pos ℓ₀; positivity) hη.1
  have hη1 : η ≤ 1 := hη.2.trans (by have := τ.legSpeed_pos ℓ₁; nlinarith)
  have hq : (chordCol (W.legX ℓ₀) (W.legX ℓ₁) η, η) ∈ unitSquare := by
    refine ⟨⟨?_, ?_⟩, hη0, hη1⟩
    · show 0 ≤ W.legX ℓ₀ + (W.legX ℓ₁ - W.legX ℓ₀) * smoothStep (1 / 3) (2 / 3) η
      nlinarith [h0.1, h1.1]
    · show W.legX ℓ₀ + (W.legX ℓ₁ - W.legX ℓ₀) * smoothStep (1 / 3) (2 / 3) η ≤ 1
      nlinarith [h0.2, h1.2]
  refine ⟨_, hq, ?_, ?_⟩
  · rw [τ.bridge_of_mem hδ ℓ₀ ℓ₁ hη, (τ ℓ₀.coupon).chart_eq_plaque hq]
  · rw [τ.bridgeFrame_of_mem hδ ℓ₀ ℓ₁ hη, chartNormal, (τ ℓ₀.coupon).fderiv_chart_of_mem hq]
    rfl

/-- Until it crosses the bottom base, the continuation of a leg lies on the square of the
coupon, framed by the normal vector of the square. -/
theorem exists_cont_eq_plaque (ℓ : W.graph.Leg) {t : ℝ} (h0 : 0 ≤ t)
    (ht : τ.legSpeed ℓ * t ≤ τ.legTime ℓ - (τ ℓ.coupon).depth) :
    ∃ q ∈ unitSquare, τ.cont ℓ t = W.plaque ℓ.coupon q ∧
      τ.contFrame ℓ t = chartNormal (W.plaque ℓ.coupon) q := by
  have hq := τ.legCurve_mem_unitSquare ℓ (mul_nonneg (τ.legSpeed_pos ℓ).le h0) ht
  refine ⟨_, hq, (τ ℓ.coupon).chart_eq_plaque hq, ?_⟩
  rw [contFrame, chartNormal, (τ ℓ.coupon).fderiv_chart_of_mem hq]
  rfl

/-- **The ribbons of a planar diagram cut along tails stay in the plane inside the squares.**
Let the ribbons and the squares of the coupons of a diagram lie in the plane `x = const`, with
the ribbons framed by the first coordinate direction, and let the splices end before the
continuations leave the squares. Then a point of a ribbon of the cut diagram that is not a point
of a continuation after its splice lies in the plane, and the framing there is a positive
multiple of the first coordinate direction. -/
theorem cutStrand_planar (hδ : 0 < δ) {x : ℝ} (hstr : ∀ r s, (W.strand r s).1 = x)
    (hfr : ∀ r s, W.framing r s = (1, 0, 0)) (hp : ∀ c q, (W.plaque c q).1 = x)
    (hsmall : ∀ ℓ, τ.legSpeed ℓ * (2 * δ) ≤ τ.legTime ℓ - (τ ℓ.coupon).depth)
    (r : Fin W.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hnot : ∀ ℓ, τ.cutStrand δ r s ∉ τ.cont ℓ '' Ioc (2 * δ) (τ.lead ℓ)) :
    (τ.cutStrand δ r s).1 = x ∧
      ∃ J > (0 : ℝ), τ.cutFraming δ r s = J • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  rcases τ.cutStrand_cases hδ r hs with ⟨u, hu, hE, hF⟩ | ⟨ℓ, hℓ, t, ht, -, hE, hF⟩
  · exact ⟨by rw [hE]; exact hstr r u, 1, one_pos, by rw [hF, hfr r u, one_smul]⟩
  · rcases lt_or_ge (2 * δ) t with h2 | h2
    · exact absurd ⟨t, ⟨h2, ht.2⟩, by rw [hE, τ.splice_of_ge hδ ℓ h2.le]⟩ (hnot ℓ)
    · obtain ⟨q, hq, hc, hcf⟩ := τ.exists_cont_eq_plaque ℓ ht.1.le
        (le_trans (mul_le_mul_of_nonneg_left h2 (τ.legSpeed_pos ℓ).le) (hsmall ℓ))
      have hJ := W.chartNormal_plaque_fst_pos ℓ (hp ℓ.coupon) (hfr _ _) hq
      have hN := chartNormal_eq_smul_of_fst_eq (W.plaque_contDiff ℓ.coupon) (hp ℓ.coupon) q
      have hw0 := smoothStep_nonneg δ (2 * δ) t
      have hw1 := smoothStep_le_one δ (2 * δ) t
      have hpos : 0 < (1 - smoothStep δ (2 * δ) t) +
          smoothStep δ (2 * δ) t * (chartNormal (W.plaque ℓ.coupon) q).1 := by
        rcases hw1.lt_or_eq with h | h
        · have := mul_nonneg hw0 hJ.le
          linarith
        · rw [h]
          linarith
      refine ⟨?_, _, hpos, ?_⟩
      · rw [hE, splice, hc]
        simp [legPath, hstr, hp]
      · rw [hF, spliceFrame, hcf, hN, legFramePath, hfr]
        ext <;> simp
        ring

end TailSystem

end Diagram

end Planar

/-! ### The value -/

section Value

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **The value of a diagram whose only coupon is a mark, cut off the square of the mark.** Let
`W` be a diagram without annuli whose only coupon is a mark, with its two legs on different
ribbons, and let `X` be a cutting of `W` whose band does not come back to the square of the mark.
Then the value of `X` is the value of a diagram `Y` without coupons and without annuli, with one
ribbon less than `W`: the two ribbons of the mark are joined across its square. If the ribbons
and the square of the mark of `W` lie in a plane `x = const`, with the ribbons framed by the
first coordinate direction, then the ribbons of `Y` lie in that plane and are framed by positive
multiples of that direction, up to multiples of their velocities. -/
theorem IsMark.exists_joined {W : Diagram A B} {c : Fin W.graph.coupons} {x₀ x₁ : ℝ}
    (hm : W.IsMark c x₀ x₁) (h1 : W.graph.coupons = 1)
    (hann : ∀ ρ, W.graph.annular ρ = false)
    (hne : ∀ b t : Fin W.graph.ribbons × Bool, W.graph.legs c false = [b] →
      W.graph.legs c true = [t] → b.1 ≠ t.1)
    (X : W.Cutting)
    (hoff : ∀ q ∈ (X.tails c).band, q.2 < 0 → (X.tails c).chart q ∉ W.plaque c '' unitSquare)
    (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ (Y : Diagram A B) (h0 : Y.graph.coupons = 0),
      X.val hθ (W.plug θ) hA hB = Y.freeVal hθ h0 hA hB ∧
      Y.graph.ribbons + 1 = W.graph.ribbons ∧ (∀ ρ, Y.graph.annular ρ = false) ∧
      ∀ x : ℝ, (∀ r s, (W.strand r s).1 = x) → (∀ r s, W.framing r s = (1, 0, 0)) →
        (∀ q, (W.plaque c q).1 = x) →
        ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, (Y.strand ρ s).1 = x ∧ ∃ b > (0 : ℝ), ∃ a : ℝ,
          Y.framing ρ s = b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + a • deriv (Y.strand ρ) s := by
  have hsub : Subsingleton (Fin W.graph.coupons) := by
    rw [h1]
    infer_instance
  have hi : 0 < (W.graph.legs c false).length := by
    rw [hm.length_legs false]
    exact one_pos
  have hj : 0 < (W.graph.legs c true).length := by
    rw [hm.length_legs true]
    exact one_pos
  obtain ⟨i, j⟩ : Fin (W.graph.legs c false).length × Fin (W.graph.legs c true).length :=
    (⟨0, hi⟩, ⟨0, hj⟩)
  -- the list of the coupons of the cutting is the mark alone
  have hσ : X.order = [] ++ c :: [] := by
    have hlen : X.order.length ≤ 1 := by
      have := X.order_nodup.length_le_card
      simpa [h1] using this
    obtain ⟨d, hd⟩ := List.length_eq_one_iff.1
      (le_antisymm hlen (List.length_pos_of_mem (X.isFootOrder.1 c)))
    rw [hd, Subsingleton.elim d c]
    rfl
  have hoff' : ∀ c₁ c₂ (q : ℝ × ℝ), q ∈ (X.tails c₁).band → q.2 < 0 →
      (X.tails c₁).chart q ∉ W.plaque c₂ '' unitSquare := by
    intro c₁ c₂
    rw [Subsingleton.elim c₁ c, Subsingleton.elim c₂ c]
    exact hoff
  -- the two legs of the mark are joined
  obtain ⟨δ₀, hδ₀, hP1⟩ := hm.exists_joined_of_order hθ hann hne X hoff' hσ i j hA hB
  obtain ⟨-, δ₁, hwidth, δ', hδ', -⟩ := X.isCut
  have hδ₁ : 0 < δ₁ := hδ'.1.trans hδ'.2
  -- the legs of the diagram are the two legs of the mark
  have hleg : ∀ ℓ : W.graph.Leg, ℓ = ⟨c, false, i⟩ ∨ ℓ = ⟨c, true, j⟩ := fun ℓ =>
    hm.leg_eq i j (Subsingleton.elim _ _)
  -- a small splicing width
  obtain ⟨δ, hδ, hδ0, hδ1, hsmall⟩ : ∃ δ > (0 : ℝ), δ < δ₀ ∧ δ < δ₁ ∧
      ∀ ℓ : W.graph.Leg, X.tails.legSpeed ℓ * (2 * δ) ≤ 1 / 3 := by
    have h0 := X.tails.legSpeed_pos ⟨c, false, i⟩
    have h1' := X.tails.legSpeed_pos ⟨c, true, j⟩
    obtain ⟨m, hm', hm0, hm1, hm2, hm3⟩ : ∃ m > (0 : ℝ), m ≤ δ₀ ∧ m ≤ δ₁ ∧
        m ≤ 1 / (6 * X.tails.legSpeed ⟨c, false, i⟩) ∧
        m ≤ 1 / (6 * X.tails.legSpeed ⟨c, true, j⟩) :=
      ⟨min (min δ₀ δ₁) (min (1 / (6 * X.tails.legSpeed ⟨c, false, i⟩))
        (1 / (6 * X.tails.legSpeed ⟨c, true, j⟩))),
        lt_min (lt_min hδ₀ hδ₁) (lt_min (by positivity) (by positivity)),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    refine ⟨m / 2, half_pos hm', (half_lt_self hm').trans_le hm0,
      (half_lt_self hm').trans_le hm1, fun ℓ => ?_⟩
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    rcases hleg ℓ with rfl | rfl
    · have h6 : X.tails.legSpeed ⟨c, false, i⟩ *
          (1 / (6 * X.tails.legSpeed ⟨c, false, i⟩)) = 1 / 6 := by
        field_simp
      have := mul_le_mul_of_nonneg_left hm2 h0.le
      linarith
    · have h6 : X.tails.legSpeed ⟨c, true, j⟩ *
          (1 / (6 * X.tails.legSpeed ⟨c, true, j⟩)) = 1 / 6 := by
        field_simp
      have := mul_le_mul_of_nonneg_left hm3 h1'.le
      linarith
  have hsmall' : ∀ ℓ : W.graph.Leg,
      X.tails.legSpeed ℓ * (2 * δ) ≤ X.tails.legTime ℓ - (X.tails ℓ.coupon).depth := by
    intro ℓ
    have h2 := hm.le_legTime X.tails (ℓ := ℓ) (Subsingleton.elim _ _)
    have h3 : (X.tails ℓ.coupon).depth = (X.tails c).depth := by
      rw [Subsingleton.elim ℓ.coupon c]
    linarith [hsmall ℓ]
  obtain ⟨G, hG⟩ := hwidth δ ⟨hδ, hδ1⟩
  -- the bottom of the diagram is the bottom of the cut diagram without the two feet
  have hpts : ∀ a, a ∈ A.pts ↔ a ∈ X.bottom.pts ∧ a.1 ≠ (X.tails.foot ⟨c, false, i⟩).1 ∧
      a.1 ≠ (X.tails.foot ⟨c, true, j⟩).1 := by
    intro a
    have hfoot : ∀ ℓ : W.graph.Leg, a ∈ A.pts → a.1 ≠ (X.tails.foot ℓ).1 := by
      intro ℓ ha h
      have h2 := X.tails.footLeft_lt_foot ℓ
      rw [← h] at h2
      exact lt_asymm h2 (X.isRightFooted a ha ℓ.coupon)
    constructor
    · intro ha
      exact ⟨by rw [X.isCut.pts_eq]; exact Or.inl ha, hfoot _ ha, hfoot _ ha⟩
    · rintro ⟨ha, hn0, hn1⟩
      rw [X.isCut.pts_eq] at ha
      rcases ha with ha | ⟨ℓ, rfl⟩
      · exact ha
      · rcases hleg ℓ with rfl | rfl
        · exact absurd rfl hn0
        · exact absurd rfl hn1
  have hw : A.colWord = A.colWord ++ W.footWords ([] ++ []) := (List.append_nil _).symm
  obtain ⟨Y, h0, hval, hannY, hfig⟩ := hP1 δ ⟨hδ, hδ0⟩ G hG hA hpts hw
  refine ⟨Y, h0, ?_, hm.ribbons_eq h1 hann h0 hannY, hannY, ?_⟩
  · rw [hval]
    exact (congrArg (· ≫ Y.freeVal hθ h0 hA hB) (W.plugInsert_nil (W.plug θ) hw)).trans
      (Category.id_comp _)
  · intro x hstr hfr hp ρ s hs
    have hp' : ∀ c' q, (W.plaque c' q).1 = x := fun c' q => by
      rw [Subsingleton.elim c' c]
      exact hp q
    have hz : ((Y.strand ρ s, outward (Y.graph.dir ρ) • deriv (Y.strand ρ) s, Y.framing ρ s,
        Y.colouring.ribbon ρ) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V) ∈ Y.figure.1 :=
      Y.mem_figure_fst_iff.2 ⟨ρ, s, hs, 1, one_pos, 1, one_pos, 0, by
        rw [one_mul, one_smul, zero_smul, add_zero]⟩
    rcases hfig _ hz with ⟨hzG, hn0, hn1⟩ | ⟨η, hη, hjet⟩
    · obtain ⟨r', s', hs', hjet⟩ := G.mem_figure_fst_iff.1 hzG
      obtain ⟨r, rfl⟩ := hG.exists_ribbon_eq r'
      rw [hG.strand_ribbon, hG.framing_ribbon] at hjet
      have hpt : Y.strand ρ s = X.tails.cutStrand δ r s' := by
        obtain ⟨a, -, b, -, c', h⟩ := hjet
        exact congrArg Prod.fst h
      obtain ⟨hx, J, hJ, hν⟩ := X.tails.cutStrand_planar hδ hstr hfr hp' hsmall' r hs'
        (fun ℓ => by
          rw [← hpt]
          rcases hleg ℓ with rfl | rfl
          · exact hn0
          · exact hn1)
      exact fst_eq_and_exists_of_mem_jetSet (outward_ne_zero _) hjet hx hJ hν
    · obtain ⟨q, hq, hb, hbf⟩ :=
        X.tails.exists_bridge_eq_plaque hδ ⟨c, false, i⟩ ⟨c, true, j⟩ hη
      have hJ := W.chartNormal_plaque_fst_pos ⟨c, false, i⟩ hp (hfr _ _) hq
      have hN := chartNormal_eq_smul_of_fst_eq (W.plaque_contDiff c) hp q
      exact fst_eq_and_exists_of_mem_jetSet (outward_ne_zero _) hjet (by rw [hb]; exact hp q) hJ
        (by rw [hbf]; exact hN)


end Diagram

end Value

end RibbonGraphB

end
