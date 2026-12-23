/-
Planar networks made of one circle or of no curve, and the boundary of the annulus of planar
algebras.
-/
import Canon.Skein.Planar.Tangle
import Canon.Lemmas.Planar.CircleArc
import Canon.Lemmas.Planar.MultiplicationTangle
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Planar networks made of one circle, and networks without curves

The planar network `PlanarAlgebra.roundNetwork c ρ w` has no box and one closed curve, the
circle with centre `c` and radius `ρ`, run anticlockwise when `w = 2π` and clockwise when
`w = -2π`.  Its regions have exactly one coherent orientation: the inside of the circle is the
positive region when the circle is run anticlockwise, and the outside when it is run clockwise
(`PlanarAlgebra.PlanarNetwork.IsRound.isCoherent_pos_iff`, `isCoherent_neg_iff`).

The networks `PlanarAlgebra.voidNetwork`, `PlanarAlgebra.quarterBoxNetwork c` and
`PlanarAlgebra.diamondNetwork` have no curves: the first has no box, the others one square box
without marked points, with horizontal sides or standing on a corner.

The file also describes the boundary of the annulus `PlanarAlgebra.annulus j k`, which is made
of the boundaries of its outer rectangle and of the standard `j`-box
(`PlanarAlgebra.mem_frontier_annulus`), and computes how some circles and a square meet the
annuli `A_{1,0}`, `A_{0,1}` and `A_{0,0}`.
-/

open Set Metric Filter Topology Complex PlanarCurve
open scoped ContDiff Real

noncomputable section

namespace PlanarAlgebra

/-! ### One circle as a curve system -/

/-- The curve system made of the circle with centre `c` and radius `ρ`, run anticlockwise when
`w = 2π` and clockwise when `w = -2π`. -/
def roundSystem (c : ℂ) (ρ w : ℝ) (hρ : 0 < ρ) (hw : w = 2 * π ∨ w = -(2 * π)) :
    CurveSystem where
  m := 0
  l := 1
  curve := fun _ => circleArc c ρ 0 w
  smooth := fun _ => contDiff_circleArc c ρ 0 w
  regular := fun _ => deriv_circleArc_ne_zero c 0 hρ.ne' (by
    rcases hw with h | h <;> rw [h] <;> simp [Real.pi_ne_zero])
  injOn_arc := fun a => a.elim0
  periodic := fun _ => by
    rcases hw with h | h <;> rw [h]
    · exact circleArc_periodic c ρ 0
    · exact circleArc_periodic_neg c ρ 0
  injOn_loop := fun _ => injOn_circleArc_Ico c 0 hρ.ne' (by
    rcases hw with h | h <;> rw [h] <;> simp [Real.pi_ne_zero]) (by
    rcases hw with h | h <;> rw [h] <;> simp [abs_of_pos Real.pi_pos])
  disjoint := by
    rintro (a | a) (a' | a') h
    · exact a.elim0
    · exact a.elim0
    · exact a'.elim0
    · exact absurd (congrArg Sum.inr (Subsingleton.elim a a')) h

variable (c : ℂ) (ρ w : ℝ) (hρ : 0 < ρ) (hw : w = 2 * π ∨ w = -(2 * π))

/-- The curve of a one-circle system covers exactly the circle. -/
theorem support_roundSystem : (roundSystem c ρ w hρ hw).support = sphere c ρ := by
  have hs : (roundSystem c ρ w hρ hw).support = circleArc c ρ 0 w '' Icc 0 1 := by
    apply Subset.antisymm
    · exact iUnion_subset fun _ => Subset.rfl
    · exact subset_iUnion (fun _ : Fin 0 ⊕ Fin 1 => circleArc c ρ 0 w '' Icc 0 1) (Sum.inr 0)
  rw [hs]
  rcases hw with rfl | rfl
  · exact image_circleArc_Icc c 0 hρ.le
  · exact image_circleArc_neg_Icc c 0 hρ.le

/-- A one-circle system has no end points. -/
theorem range_endpoint_roundSystem : range (roundSystem c ρ w hρ hw).endpoint = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨x, -⟩
  exact x.1.elim0

/-- The vertical component of the velocity of the curve on a circle. -/
theorem deriv_circleArc_im (θ t : ℝ) :
    (deriv (circleArc c ρ θ w) t).im = w * (circleArc c ρ θ w t - c).re := by
  rw [deriv_circleArc, circleArc, add_sub_cancel_left]
  simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im]
  ring

/-- The horizontal component of the velocity of the curve on a circle. -/
theorem deriv_circleArc_re (θ t : ℝ) :
    (deriv (circleArc c ρ θ w) t).re = -(w * (circleArc c ρ θ w t - c).im) := by
  rw [deriv_circleArc, circleArc, add_sub_cancel_left]
  simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im]
  ring

/-! ### The orientation of the two regions -/

/-- The inside of an anticlockwise circle is the positive region of a coherent orientation. -/
theorem isCoherent_roundSystem_ball :
    (roundSystem c ρ (2 * π) hρ (Or.inl rfl)).IsCoherent ∅ (ball c ρ) := by
  have hsupp := support_roundSystem c ρ (2 * π) hρ (Or.inl rfl)
  refine ⟨?_, ?_, ?_⟩
  · rintro z hz (h | h)
    · rw [hsupp] at h
      exact (mem_ball.1 hz).ne (mem_sphere.1 h)
    · exact h
  · intro x hx
    refine connectedComponentIn_subset_ball (K := _ ∪ ∅) ?_ hx
    rw [hsupp]
    exact subset_union_left
  · rintro (a | a) t - -
    · exact a.elim0
    · filter_upwards [eventually_circleArc_sides c 0 hρ Real.two_pi_pos isClosed_empty
        (notMem_empty (circleArc c ρ 0 (2 * π) t))] with r hr
      refine ⟨hr.1.1, ?_, fun h => hr.2.1 (ball_subset_closedBall h)⟩
      rintro (h | h)
      · rw [hsupp] at h
        exact hr.2.1 (sphere_subset_closedBall h)
      · exact h

/-- The outside of a clockwise circle is the positive region of a coherent orientation. -/
theorem isCoherent_roundSystem_compl :
    (roundSystem c ρ (-(2 * π)) hρ (Or.inr rfl)).IsCoherent ∅ (closedBall c ρ)ᶜ := by
  have hsupp := support_roundSystem c ρ (-(2 * π)) hρ (Or.inr rfl)
  refine ⟨?_, ?_, ?_⟩
  · rintro z hz (h | h)
    · rw [hsupp] at h
      exact hz (sphere_subset_closedBall h)
    · exact h
  · intro x hx
    refine connectedComponentIn_subset_compl_closedBall (K := _ ∪ ∅) ?_ hx
    rw [hsupp]
    exact subset_union_left
  · rintro (a | a) t - -
    · exact a.elim0
    · filter_upwards [eventually_circleArc_sides_neg c 0 hρ
        (neg_neg_of_pos Real.two_pi_pos) isClosed_empty
        (notMem_empty (circleArc c ρ 0 (-(2 * π)) t))] with r hr
      refine ⟨hr.1.1, ?_, fun h => h (ball_subset_closedBall hr.2.1)⟩
      rintro (h | h)
      · rw [hsupp] at h
        exact (mem_ball.1 hr.2.1).ne (mem_sphere.1 h)
      · exact h

/-- The only coherent orientation of the regions of an anticlockwise circle has the inside of
the circle as its positive region. -/
theorem eq_ball_of_isCoherent_roundSystem {P : Set ℂ}
    (h : (roundSystem c ρ (2 * π) hρ (Or.inl rfl)).IsCoherent ∅ P) : P = ball c ρ := by
  have hsupp := support_roundSystem c ρ (2 * π) hρ (Or.inl rfl)
  obtain ⟨h1, h2, h3⟩ := h
  rw [hsupp, union_empty] at h1 h2
  have h3' := h3 (Sum.inr (0 : Fin 1)) 0 ⟨le_rfl, zero_le_one⟩ (by
    rw [range_endpoint_roundSystem]
    exact notMem_empty _)
  rw [hsupp, union_empty] at h3'
  obtain ⟨r, ⟨hrP, hrQ⟩, hrb⟩ := (h3'.and (eventually_circleArc_sides c 0 hρ Real.two_pi_pos
    isClosed_empty (notMem_empty (circleArc c ρ 0 (2 * π) 0)))).exists
  have hball : ball c ρ ⊆ (sphere c ρ)ᶜ := fun z hz hs => (mem_ball.1 hz).ne (mem_sphere.1 hs)
  apply Subset.antisymm
  · intro y hy
    by_contra hyb
    have hyc : y ∉ closedBall c ρ := fun hc => by
      rcases (mem_closedBall.1 hc).lt_or_eq with hlt | heq
      · exact hyb (mem_ball.2 hlt)
      · exact h1 hy (mem_sphere.2 heq)
    exact hrQ.2 (h2 y hy (compl_closedBall_subset_connectedComponentIn hρ.le
      sphere_subset_closedBall hyc hrb.2.1))
  · exact fun y hy => h2 _ hrP (((convex_ball c ρ).isPreconnected).subset_connectedComponentIn
      hrb.1.1 hball hy)

/-- The only coherent orientation of the regions of a clockwise circle has the outside of the
circle as its positive region. -/
theorem eq_compl_of_isCoherent_roundSystem {P : Set ℂ}
    (h : (roundSystem c ρ (-(2 * π)) hρ (Or.inr rfl)).IsCoherent ∅ P) :
    P = (closedBall c ρ)ᶜ := by
  have hsupp := support_roundSystem c ρ (-(2 * π)) hρ (Or.inr rfl)
  obtain ⟨h1, h2, h3⟩ := h
  rw [hsupp, union_empty] at h1 h2
  have h3' := h3 (Sum.inr (0 : Fin 1)) 0 ⟨le_rfl, zero_le_one⟩ (by
    rw [range_endpoint_roundSystem]
    exact notMem_empty _)
  rw [hsupp, union_empty] at h3'
  obtain ⟨r, ⟨hrP, hrQ⟩, hrb⟩ := (h3'.and (eventually_circleArc_sides_neg c 0 hρ
    (neg_neg_of_pos Real.two_pi_pos) isClosed_empty
    (notMem_empty (circleArc c ρ 0 (-(2 * π)) 0)))).exists
  have hball : ball c ρ ⊆ (sphere c ρ)ᶜ := fun z hz hs => (mem_ball.1 hz).ne (mem_sphere.1 hs)
  apply Subset.antisymm
  · intro y hy hc
    rcases (mem_closedBall.1 hc).lt_or_eq with hlt | heq
    · exact hrQ.2 (h2 y hy (((convex_ball c ρ).isPreconnected).subset_connectedComponentIn
        (mem_ball.2 hlt) hball hrb.2.1))
    · exact h1 hy (mem_sphere.2 heq)
  · exact fun y hy => h2 _ hrP (compl_closedBall_subset_connectedComponentIn hρ.le
      sphere_subset_closedBall hrb.1.1 hy)

/-! ### One circle as a planar network -/

/-- Without boxes, the union of the boxes is empty. -/
theorem boxUnion_fin_zero (size : Fin 0 → ℕ) (chart : Fin 0 → ℂ ≃ₜ ℂ) :
    boxUnion size chart = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨i, -⟩ := mem_iUnion.1 hz
  exact i.elim0

/-- The planar network without boxes whose only curve is the circle with centre `c` and radius
`ρ`, run anticlockwise when `w = 2π` and clockwise when `w = -2π`. -/
def roundNetwork : PlanarNetwork where
  b := 0
  size := fun i => i.elim0
  chart := fun i => i.elim0
  chart_diffeo := fun i => i.elim0
  disjoint := fun i => i.elim0
  curves := roundSystem c ρ w hρ hw
  interior := by
    rw [boxUnion_fin_zero]
    exact disjoint_empty _
  transversal := fun x => x.1.elim0
  ends := ⟨fun x => x.1.elim0, fun x => x.1.elim0, fun _ ⟨i, _⟩ => i.elim0⟩
  exits := fun a => a.elim0
  coherent := by
    rw [boxUnion_fin_zero]
    rcases hw with rfl | rfl
    · exact ⟨_, isCoherent_roundSystem_ball c ρ hρ⟩
    · exact ⟨_, isCoherent_roundSystem_compl c ρ hρ⟩

/-- A one-circle network has no boxes. -/
theorem boxUnion_roundNetwork :
    boxUnion (roundNetwork c ρ w hρ hw).size (roundNetwork c ρ w hρ hw).chart = ∅ :=
  boxUnion_fin_zero _ _

/-- The curves of a one-circle network cover exactly the circle. -/
theorem support_roundNetwork : (roundNetwork c ρ w hρ hw).curves.support = sphere c ρ :=
  support_roundSystem c ρ w hρ hw

/-- A one-circle network has no end points. -/
theorem range_endpoint_roundNetwork : range (roundNetwork c ρ w hρ hw).curves.endpoint = ∅ :=
  range_endpoint_roundSystem c ρ w hρ hw

/-! ### Networks made of one circle -/

/-- `N.IsRound c ρ w` says that the planar network `N` has no box and no arc, and one closed
curve, which is the circle with centre `c` and radius `ρ` run with angular speed `w`. -/
def PlanarNetwork.IsRound (N : PlanarNetwork) (c : ℂ) (ρ w : ℝ) : Prop :=
  N.b = 0 ∧ N.curves.m = 0 ∧ N.curves.l = 1 ∧
    ∀ s, N.curves.curve (.inr s) = circleArc c ρ 0 w

/-- The network `roundNetwork c ρ w` is made of one circle. -/
theorem isRound_roundNetwork : (roundNetwork c ρ w hρ hw).IsRound c ρ w :=
  ⟨rfl, rfl, rfl, fun _ => rfl⟩

namespace PlanarNetwork.IsRound

variable {c ρ w} {N : PlanarNetwork}

/-- A network made of one circle has no boxes. -/
theorem boxUnion_eq (h : N.IsRound c ρ w) : boxUnion N.size N.chart = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨i, -⟩ := mem_iUnion.1 hz
  exact absurd (lt_of_lt_of_eq i.2 h.1) (Nat.not_lt_zero _)

/-- A network made of one circle has no end points. -/
theorem range_endpoint (h : N.IsRound c ρ w) : range N.curves.endpoint = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨x, -⟩
  exact absurd (lt_of_lt_of_eq x.1.2 h.2.1) (Nat.not_lt_zero _)

/-- Every curve of a network made of one circle is that circle. -/
theorem curve_eq (h : N.IsRound c ρ w) (s : Fin N.curves.m ⊕ Fin N.curves.l) :
    N.curves.curve s = circleArc c ρ 0 w := by
  rcases s with a | s
  · exact absurd (lt_of_lt_of_eq a.2 h.2.1) (Nat.not_lt_zero _)
  · exact h.2.2.2 s

/-- A network made of one circle has a curve. -/
theorem nonempty_index (h : N.IsRound c ρ w) : Nonempty (Fin N.curves.m ⊕ Fin N.curves.l) :=
  ⟨Sum.inr ⟨0, by rw [h.2.2.1]; exact one_pos⟩⟩

/-- The curves of a network made of one circle cover exactly the circle. -/
theorem support_eq (h : N.IsRound c ρ w) (hρ : 0 < ρ) (hw : w = 2 * π ∨ w = -(2 * π)) :
    N.curves.support = sphere c ρ := by
  have hs : N.curves.support = circleArc c ρ 0 w '' Icc 0 1 := by
    apply Subset.antisymm
    · exact iUnion_subset fun s => by rw [h.curve_eq s]
    · obtain ⟨s⟩ := h.nonempty_index
      have hsub := subset_iUnion (fun s => N.curves.curve s '' Icc (0 : ℝ) 1) s
      rwa [h.curve_eq s] at hsub
  rw [hs]
  rcases hw with rfl | rfl
  · exact image_circleArc_Icc c 0 hρ.le
  · exact image_circleArc_neg_Icc c 0 hρ.le

/-- The coherent orientations of the regions of a network made of one circle are those of the
circle. -/
theorem isCoherent_iff (h : N.IsRound c ρ w) (hρ : 0 < ρ) (hw : w = 2 * π ∨ w = -(2 * π))
    {P : Set ℂ} :
    N.curves.IsCoherent (boxUnion N.size N.chart) P ↔
      (roundSystem c ρ w hρ hw).IsCoherent ∅ P := by
  unfold CurveSystem.IsCoherent
  rw [h.boxUnion_eq, h.support_eq hρ hw, support_roundSystem, h.range_endpoint,
    range_endpoint_roundSystem]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun H s t ht _ => ?_, fun H s t ht _ => ?_⟩)
  · obtain ⟨s'⟩ := h.nonempty_index
    have := H s' t ht (notMem_empty _)
    rw [h.curve_eq s'] at this
    rcases s with a | s
    · exact a.elim0
    · exact this
  · have := H (Sum.inr (0 : Fin 1)) t ht (notMem_empty _)
    rw [h.curve_eq s]
    exact this

/-- The coherent orientation of the regions of an anticlockwise circle is unique: its positive
region is the inside of the circle. -/
theorem isCoherent_pos_iff (h : N.IsRound c ρ (2 * π)) (hρ : 0 < ρ) {P : Set ℂ} :
    N.curves.IsCoherent (boxUnion N.size N.chart) P ↔ P = ball c ρ := by
  rw [h.isCoherent_iff hρ (Or.inl rfl)]
  exact ⟨eq_ball_of_isCoherent_roundSystem c ρ hρ,
    fun h => h ▸ isCoherent_roundSystem_ball c ρ hρ⟩

/-- The coherent orientation of the regions of a clockwise circle is unique: its positive
region is the outside of the circle. -/
theorem isCoherent_neg_iff (h : N.IsRound c ρ (-(2 * π))) (hρ : 0 < ρ) {P : Set ℂ} :
    N.curves.IsCoherent (boxUnion N.size N.chart) P ↔ P = (closedBall c ρ)ᶜ := by
  rw [h.isCoherent_iff hρ (Or.inr rfl)]
  exact ⟨eq_compl_of_isCoherent_roundSystem c ρ hρ,
    fun h => h ▸ isCoherent_roundSystem_compl c ρ hρ⟩

end PlanarNetwork.IsRound

/-! ### The boundary of the annulus -/

/-- The annulus `A_{j,k}` is a closed rectangle without an open rectangle. -/
theorem annulus_eq_diff (j k : ℕ) :
    annulus j k =
      (Icc (-(1 / 2) : ℝ) (((j : ℝ) + 2) * ((k : ℝ) + 1) - 1 / 2) ×ℂ
          Icc (-(1 / 2) : ℝ) ((j : ℝ) + 3 / 2)) \
        (Ioo (0 : ℝ) ((j : ℝ) + 1) ×ℂ Ioo (0 : ℝ) 1) := by
  have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  ext z
  simp only [annulus, standardBox, Set.mem_sdiff, mem_ofPred_eq, mem_reProdIm, mem_Icc, smul_re,
    smul_im, add_re, add_im, smul_eq_mul]
  refine and_congr (and_congr (and_congr ?_ ?_) (and_congr ?_ ?_)) Iff.rfl
  · rw [inv_mul_eq_div, le_div_iff₀ hj]
    constructor <;> intro h <;> linarith
  · rw [inv_mul_eq_div, div_le_iff₀ hj]
    constructor <;> intro h <;> linarith
  · rw [inv_mul_eq_div, le_div_iff₀ hj]
    constructor <;> intro h <;> linarith
  · rw [inv_mul_eq_div, div_le_iff₀ hj]
    constructor <;> intro h <;> linarith

/-- The boundary of a closed set without an open set whose closure lies in its interior is made
of the two boundaries. -/
theorem frontier_diff_of_closure_subset_interior {X : Type*} [TopologicalSpace X] {R U : Set X}
    (hR : IsClosed R) (hU : IsOpen U) (h : closure U ⊆ interior R) :
    frontier (R \ U) = frontier R ∪ frontier U := by
  have hcl : closure (R \ U) = R \ U := (hR.sdiff hU).closure_eq
  have hint : interior (R \ U) = interior R \ closure U := by
    rw [sdiff_eq, interior_inter, interior_compl, sdiff_eq]
  rw [frontier, hcl, hint, frontier, frontier, hR.closure_eq, hU.interior_eq]
  ext z
  simp only [Set.mem_sdiff, mem_union, not_and, not_not]
  constructor
  · rintro ⟨⟨hzR, hzU⟩, hz⟩
    by_cases hzi : z ∈ interior R
    · exact Or.inr ⟨hz hzi, hzU⟩
    · exact Or.inl ⟨hzR, hzi⟩
  · rintro (⟨hzR, hzi⟩ | ⟨hzc, hzU⟩)
    · exact ⟨⟨hzR, fun hU' => hzi (h (subset_closure hU'))⟩, fun hi => absurd hi hzi⟩
    · exact ⟨⟨interior_subset (h hzc), hzU⟩, fun _ => hzc⟩

/-- The boundary of the annulus `A_{j,k}`: the points of its outer rectangle on one of the four
edges, and the points of the standard `j`-box on one of its four edges. -/
theorem mem_frontier_annulus {j k : ℕ} {z : ℂ} :
    z ∈ frontier (annulus j k) ↔
      (z.re ∈ Icc (-(1 / 2) : ℝ) (((j : ℝ) + 2) * ((k : ℝ) + 1) - 1 / 2) ∧
          z.im ∈ Icc (-(1 / 2) : ℝ) ((j : ℝ) + 3 / 2) ∧
          (z.re = -(1 / 2) ∨ z.re = ((j : ℝ) + 2) * ((k : ℝ) + 1) - 1 / 2 ∨
            z.im = -(1 / 2) ∨ z.im = (j : ℝ) + 3 / 2)) ∨
        (z.re ∈ Icc (0 : ℝ) ((j : ℝ) + 1) ∧ z.im ∈ Icc (0 : ℝ) 1 ∧
          (z.re = 0 ∨ z.re = (j : ℝ) + 1 ∨ z.im = 0 ∨ z.im = 1)) := by
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have ha : (j : ℝ) + 1 < ((j : ℝ) + 2) * ((k : ℝ) + 1) - 1 / 2 := by nlinarith
  have hcl : closure (Ioo (0 : ℝ) ((j : ℝ) + 1) ×ℂ Ioo (0 : ℝ) 1) =
      Icc (0 : ℝ) ((j : ℝ) + 1) ×ℂ Icc (0 : ℝ) 1 := by
    rw [closure_reProdIm, closure_Ioo (by linarith), closure_Ioo zero_ne_one]
  have hint : interior (Icc (-(1 / 2) : ℝ) (((j : ℝ) + 2) * ((k : ℝ) + 1) - 1 / 2) ×ℂ
      Icc (-(1 / 2) : ℝ) ((j : ℝ) + 3 / 2)) =
      Ioo (-(1 / 2) : ℝ) (((j : ℝ) + 2) * ((k : ℝ) + 1) - 1 / 2) ×ℂ
        Ioo (-(1 / 2) : ℝ) ((j : ℝ) + 3 / 2) := by
    rw [interior_reProdIm, interior_Icc, interior_Icc]
  rw [annulus_eq_diff, frontier_diff_of_closure_subset_interior
    (isClosed_Icc.reProdIm isClosed_Icc) (isOpen_Ioo.reProdIm isOpen_Ioo) (by
      rw [hcl, hint]
      intro w hw
      rw [mem_reProdIm] at hw ⊢
      exact ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
        ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩)]
  rw [mem_union, frontier, frontier, (isClosed_Icc.reProdIm isClosed_Icc).closure_eq, hint, hcl,
    (isOpen_Ioo.reProdIm isOpen_Ioo).interior_eq]
  simp only [Set.mem_sdiff, mem_reProdIm, mem_Icc, mem_Ioo, not_and, not_lt]
  constructor
  · rintro (⟨⟨⟨h1, h2⟩, h3, h4⟩, h⟩ | ⟨⟨⟨h1, h2⟩, h3, h4⟩, h⟩)
    · refine Or.inl ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ?_⟩
      by_contra hne
      push Not at hne
      have h5 := h ⟨lt_of_le_of_ne h1 (Ne.symm hne.1), lt_of_le_of_ne h2 hne.2.1⟩
        (lt_of_le_of_ne h3 (Ne.symm hne.2.2.1))
      exact hne.2.2.2 (le_antisymm h4 h5)
    · refine Or.inr ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ?_⟩
      by_contra hne
      push Not at hne
      have h5 := h ⟨lt_of_le_of_ne h1 (Ne.symm hne.1), lt_of_le_of_ne h2 hne.2.1⟩
        (lt_of_le_of_ne h3 (Ne.symm hne.2.2.1))
      exact hne.2.2.2 (le_antisymm h4 h5)
  · rintro (⟨⟨h1, h2⟩, ⟨h3, h4⟩, h⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h⟩)
    · refine Or.inl ⟨⟨⟨h1, h2⟩, h3, h4⟩, fun h5 h6 => ?_⟩
      rcases h with h | h | h | h
      · exact absurd h5.1 (by rw [h]; exact lt_irrefl _)
      · exact absurd h5.2 (by rw [h]; exact lt_irrefl _)
      · exact absurd h6 (by rw [h]; exact lt_irrefl _)
      · exact h.ge
    · refine Or.inr ⟨⟨⟨h1, h2⟩, h3, h4⟩, fun h5 h6 => ?_⟩
      rcases h with h | h | h | h
      · exact absurd h5.1 (by rw [h]; exact lt_irrefl _)
      · exact absurd h5.2 (by rw [h]; exact lt_irrefl _)
      · exact absurd h6 (by rw [h]; exact lt_irrefl _)
      · exact h.ge

/-- The boundary of the annulus `A_{j,k}`, with the sides of its two rectangles given by their
values. -/
theorem mem_frontier_annulus' {j k : ℕ} {a b d : ℝ}
    (ha : a = ((j : ℝ) + 2) * ((k : ℝ) + 1) - 1 / 2) (hb : b = (j : ℝ) + 3 / 2)
    (hd : d = (j : ℝ) + 1) {z : ℂ} :
    z ∈ frontier (annulus j k) ↔
      (z.re ∈ Icc (-(1 / 2) : ℝ) a ∧ z.im ∈ Icc (-(1 / 2) : ℝ) b ∧
          (z.re = -(1 / 2) ∨ z.re = a ∨ z.im = -(1 / 2) ∨ z.im = b)) ∨
        (z.re ∈ Icc (0 : ℝ) d ∧ z.im ∈ Icc (0 : ℝ) 1 ∧
          (z.re = 0 ∨ z.re = d ∨ z.im = 0 ∨ z.im = 1)) := by
  subst ha hb hd
  exact mem_frontier_annulus

/-- The points of the annulus `A_{j,k}`, with the sides of its two rectangles given by their
values. -/
theorem mem_annulus' {j k : ℕ} {a b d : ℝ}
    (ha : a = ((j : ℝ) + 2) * ((k : ℝ) + 1) - 1 / 2) (hb : b = (j : ℝ) + 3 / 2)
    (hd : d = (j : ℝ) + 1) {z : ℂ} :
    z ∈ annulus j k ↔
      (z.re ∈ Icc (-(1 / 2) : ℝ) a ∧ z.im ∈ Icc (-(1 / 2) : ℝ) b) ∧
        ¬(z.re ∈ Ioo (0 : ℝ) d ∧ z.im ∈ Ioo (0 : ℝ) 1) := by
  subst ha hb hd
  rw [annulus_eq_diff, Set.mem_sdiff, mem_reProdIm, mem_reProdIm]

/-- The annulus is closed. -/
theorem isClosed_annulus (j k : ℕ) : IsClosed (annulus j k) := by
  rw [annulus_eq_diff]
  exact (isClosed_Icc.reProdIm isClosed_Icc).sdiff (isOpen_Ioo.reProdIm isOpen_Ioo)

/-! ### Marked points of small annuli -/

/-- The standard `0`-box has no marked points. -/
theorem range_standardBoxMark_zero : range (standardBoxMark 0) = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨i, -⟩
  exact i.elim0

/-- An annulus `A_{j,0}` has no marked points on its outer boundary. -/
theorem range_annulusOuterMark_zero (j : ℕ) : range (annulusOuterMark j 0) = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨i, -⟩
  exact i.elim0

/-- The marked points of the standard `1`-box are `(1, 1)` and `(1, 0)`. -/
theorem range_standardBoxMark_one : range (standardBoxMark 1) = {⟨1, 1⟩, ⟨1, 0⟩} := by
  ext z
  simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · left
      simp [standardBoxMark]
    · right
      simp [standardBoxMark]
  · rintro (rfl | rfl)
    · exact ⟨0, by simp [standardBoxMark]⟩
    · exact ⟨1, by simp [standardBoxMark]⟩

/-- The marked points on the outer boundary of `A_{0,1}` are `(3/2, 3/2)` and `(3/2, -1/2)`. -/
theorem range_annulusOuterMark_zero_one :
    range (annulusOuterMark 0 1) = {⟨3 / 2, 3 / 2⟩, ⟨3 / 2, -(1 / 2)⟩} := by
  ext z
  simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · left
      apply Complex.ext <;> simp [annulusOuterMark, standardBoxMark]
      all_goals norm_num
    · right
      apply Complex.ext <;> simp [annulusOuterMark, standardBoxMark]
      all_goals norm_num
  · rintro (rfl | rfl)
    · refine ⟨0, ?_⟩
      apply Complex.ext <;> simp [annulusOuterMark, standardBoxMark]
      all_goals norm_num
    · refine ⟨1, ?_⟩
      apply Complex.ext <;> simp [annulusOuterMark, standardBoxMark]
      all_goals norm_num

/-! ### Circles by their equations -/

/-- The equation of a circle. -/
theorem mem_sphere_iff_sq {c z : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    z ∈ sphere c ρ ↔ (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 = ρ ^ 2 := by
  rw [mem_sphere, Complex.dist_eq, ← sq_eq_sq₀ (norm_nonneg _) hρ, Complex.sq_norm,
    Complex.normSq_apply, sub_re, sub_im]
  constructor <;> intro h <;> linarith

/-- The inequality of a closed disc. -/
theorem mem_closedBall_iff_sq {c z : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    z ∈ closedBall c ρ ↔ (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 ≤ ρ ^ 2 := by
  rw [mem_closedBall, Complex.dist_eq, ← sq_le_sq₀ (norm_nonneg _) hρ, Complex.sq_norm,
    Complex.normSq_apply, sub_re, sub_im]
  constructor <;> intro h <;> linarith

/-- The inequality of an open disc. -/
theorem mem_ball_iff_sq {c z : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    z ∈ ball c ρ ↔ (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 < ρ ^ 2 := by
  rw [mem_ball, Complex.dist_eq, ← sq_lt_sq₀ (norm_nonneg _) hρ, Complex.sq_norm,
    Complex.normSq_apply, sub_re, sub_im]
  constructor <;> intro h <;> linarith

/-! ### Four circles and the annuli `A_{1,0}`, `A_{0,1}` and `A_{0,0}` -/

/-- The circle with centre `(61/40, 1/2)` and radius `29/40` meets the boundary of `A_{1,0}`
exactly at the two marked points of the standard `1`-box. -/
theorem frontier_annulus_inter_sphere_closure :
    frontier (annulus 1 0) ∩ sphere (⟨61 / 40, 1 / 2⟩ : ℂ) (29 / 40) = {⟨1, 1⟩, ⟨1, 0⟩} := by
  ext z
  rw [mem_inter_iff, mem_frontier_annulus' (j := 1) (k := 0) (a := 5 / 2) (b := 5 / 2) (d := 2)
    (by norm_num) (by norm_num) (by norm_num), mem_sphere_iff_sq (by norm_num), mem_insert_iff,
    mem_singleton_iff, Complex.ext_iff, Complex.ext_iff]
  simp only [mem_Icc]
  constructor
  · rintro ⟨(⟨-, -, h⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h⟩), hs⟩
    · rcases h with h | h | h | h <;> rw [h] at hs <;>
        nlinarith [sq_nonneg (z.re - 61 / 40), sq_nonneg (z.im - 1 / 2)]
    · rcases h with h | h | h | h
      · rw [h] at hs
        nlinarith [sq_nonneg (z.im - 1 / 2)]
      · rw [h] at hs
        nlinarith [mul_nonneg h3 (sub_nonneg.2 h4)]
      · rw [h] at hs
        have h5 : (z.re - 1) * (z.re - 82 / 40) = 0 := by nlinarith
        rcases mul_eq_zero.1 h5 with h6 | h6
        · exact Or.inr ⟨by linarith, h⟩
        · linarith
      · rw [h] at hs
        have h5 : (z.re - 1) * (z.re - 82 / 40) = 0 := by nlinarith
        rcases mul_eq_zero.1 h5 with h6 | h6
        · exact Or.inl ⟨by linarith, h⟩
        · linarith
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inr ⟨by rw [h1]; norm_num, by rw [h2]; norm_num, Or.inr (Or.inr (Or.inr h2))⟩,
        by rw [h1, h2]; norm_num⟩
    · exact ⟨Or.inr ⟨by rw [h1]; norm_num, by rw [h2]; norm_num, Or.inr (Or.inr (Or.inl h2))⟩,
        by rw [h1, h2]; norm_num⟩

/-- The part in `A_{1,0}` of the circle with centre `(61/40, 1/2)` and radius `29/40` is its
arc to the right of the line `x = 1`. -/
theorem sphere_closure_inter_annulus :
    sphere (⟨61 / 40, 1 / 2⟩ : ℂ) (29 / 40) ∩ annulus 1 0 =
      {z | z ∈ sphere (⟨61 / 40, 1 / 2⟩ : ℂ) (29 / 40) ∧ 1 ≤ z.re} := by
  ext z
  rw [mem_inter_iff, mem_annulus' (j := 1) (k := 0) (a := 5 / 2) (b := 5 / 2) (d := 2)
    (by norm_num) (by norm_num) (by norm_num), mem_ofPred_eq, mem_sphere_iff_sq (by norm_num)]
  simp only [mem_Icc, mem_Ioo]
  refine and_congr_right fun hs => ⟨fun h => ?_, fun h => ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · by_contra hlt
    push Not at hlt
    refine h.2 ⟨⟨?_, by linarith⟩, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg (z.re - 61 / 40), sq_nonneg (z.im - 1 / 2)]
  · linarith
  · nlinarith [sq_nonneg (z.re - 61 / 40), sq_nonneg (z.im - 1 / 2)]
  · nlinarith [sq_nonneg (z.re - 61 / 40), sq_nonneg (z.im - 1 / 2)]
  · nlinarith [sq_nonneg (z.re - 61 / 40), sq_nonneg (z.im - 1 / 2)]
  · rintro ⟨⟨-, h2⟩, h3, h4⟩
    nlinarith [mul_pos h3 (sub_pos.2 h4), sq_nonneg (z.re - 61 / 40)]

/-- The corner `(-1/2, -1/2)` lies outside the circle with centre `(61/40, 1/2)` and radius
`29/40`. -/
theorem corner_notMem_closedBall_closure :
    (⟨-1/2, -1/2⟩ : ℂ) ∉ closedBall (⟨61 / 40, 1 / 2⟩ : ℂ) (29 / 40) := by
  rw [mem_closedBall_iff_sq (by norm_num)]
  norm_num

/-- The origin lies outside the circle with centre `(61/40, 1/2)` and radius `29/40`. -/
theorem zero_notMem_closedBall_closure :
    (0 : ℂ) ∉ closedBall (⟨61 / 40, 1 / 2⟩ : ℂ) (29 / 40) := by
  rw [mem_closedBall_iff_sq (by norm_num)]
  norm_num

/-- The circle with centre `(1, 1/2)` and radius `1/2` meets the boundary of `A_{1,0}` exactly
at the two marked points of the standard `1`-box, where it touches the box from inside. -/
theorem frontier_annulus_inter_sphere_tangent :
    frontier (annulus 1 0) ∩ sphere (⟨1, 1 / 2⟩ : ℂ) (1 / 2) = {⟨1, 1⟩, ⟨1, 0⟩} := by
  ext z
  rw [mem_inter_iff, mem_frontier_annulus' (j := 1) (k := 0) (a := 5 / 2) (b := 5 / 2) (d := 2)
    (by norm_num) (by norm_num) (by norm_num), mem_sphere_iff_sq (by norm_num), mem_insert_iff,
    mem_singleton_iff, Complex.ext_iff, Complex.ext_iff]
  simp only [mem_Icc]
  constructor
  · rintro ⟨(⟨-, -, h⟩ | ⟨-, -, h⟩), hs⟩
    · rcases h with h | h | h | h <;> rw [h] at hs <;>
        nlinarith [sq_nonneg (z.re - 1), sq_nonneg (z.im - 1 / 2)]
    · rcases h with h | h | h | h
      · rw [h] at hs
        nlinarith [sq_nonneg (z.im - 1 / 2)]
      · rw [h] at hs
        nlinarith [sq_nonneg (z.im - 1 / 2)]
      · rw [h] at hs
        have h5 : (z.re - 1) ^ 2 = 0 := by nlinarith
        exact Or.inr ⟨by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 h5], h⟩
      · rw [h] at hs
        have h5 : (z.re - 1) ^ 2 = 0 := by nlinarith
        exact Or.inl ⟨by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 h5], h⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inr ⟨by rw [h1]; norm_num, by rw [h2]; norm_num, Or.inr (Or.inr (Or.inr h2))⟩,
        by rw [h1, h2]; norm_num⟩
    · exact ⟨Or.inr ⟨by rw [h1]; norm_num, by rw [h2]; norm_num, Or.inr (Or.inr (Or.inl h2))⟩,
        by rw [h1, h2]; norm_num⟩

/-- The corner `(-1/2, -1/2)` and the origin lie outside the circle with centre `(1, 1/2)` and
radius `1/2`. -/
theorem corners_notMem_closedBall_tangent :
    (⟨-1/2, -1/2⟩ : ℂ) ∉ closedBall (⟨1, 1 / 2⟩ : ℂ) (1 / 2) ∧
      (0 : ℂ) ∉ closedBall (⟨1, 1 / 2⟩ : ℂ) (1 / 2) := by
  rw [mem_closedBall_iff_sq (by norm_num), mem_closedBall_iff_sq (by norm_num)]
  norm_num

/-- The point `(7/4, 1)`, which is not a marked point, lies on the boundary of `A_{1,0}` and on
the circle with centre `(11/8, 1/2)` and radius `5/8`. -/
theorem mem_frontier_annulus_inter_sphere_third :
    (⟨7 / 4, 1⟩ : ℂ) ∈ frontier (annulus 1 0) ∩ sphere (⟨11 / 8, 1 / 2⟩ : ℂ) (5 / 8) := by
  rw [mem_inter_iff, mem_frontier_annulus' (j := 1) (k := 0) (a := 5 / 2) (b := 5 / 2) (d := 2)
    (by norm_num) (by norm_num) (by norm_num), mem_sphere_iff_sq (by norm_num)]
  norm_num

/-- The marked points `(1, 1)` and `(1, 0)` of `A_{1,0}` lie on its boundary and on the circle
with centre `(11/8, 1/2)` and radius `5/8`. -/
theorem marks_subset_frontier_annulus_inter_sphere_third :
    ({⟨1, 1⟩, ⟨1, 0⟩} : Set ℂ) ⊆
      frontier (annulus 1 0) ∩ sphere (⟨11 / 8, 1 / 2⟩ : ℂ) (5 / 8) := by
  rintro z (rfl | rfl) <;>
    rw [mem_inter_iff, mem_frontier_annulus' (j := 1) (k := 0) (a := 5 / 2) (b := 5 / 2) (d := 2)
      (by norm_num) (by norm_num) (by norm_num), mem_sphere_iff_sq (by norm_num)] <;>
    norm_num

/-- The corner `(-1/2, -1/2)` and the origin lie outside the circle with centre `(11/8, 1/2)`
and radius `5/8`. -/
theorem corners_notMem_closedBall_third :
    (⟨-1/2, -1/2⟩ : ℂ) ∉ closedBall (⟨11 / 8, 1 / 2⟩ : ℂ) (5 / 8) ∧
      (0 : ℂ) ∉ closedBall (⟨11 / 8, 1 / 2⟩ : ℂ) (5 / 8) := by
  rw [mem_closedBall_iff_sq (by norm_num), mem_closedBall_iff_sq (by norm_num)]
  norm_num

/-- The circle with centre `(17/6, 1/2)` and radius `5/3` meets the boundary of `A_{0,1}`
exactly at the two marked points of its outer boundary. -/
theorem frontier_annulus_inter_sphere_cap :
    frontier (annulus 0 1) ∩ sphere (⟨17 / 6, 1 / 2⟩ : ℂ) (5 / 3) =
      {⟨3 / 2, 3 / 2⟩, ⟨3 / 2, -(1 / 2)⟩} := by
  ext z
  rw [mem_inter_iff, mem_frontier_annulus' (j := 0) (k := 1) (a := 7 / 2) (b := 3 / 2) (d := 1)
    (by norm_num) (by norm_num) (by norm_num), mem_sphere_iff_sq (by norm_num), mem_insert_iff,
    mem_singleton_iff, Complex.ext_iff, Complex.ext_iff]
  simp only [mem_Icc]
  constructor
  · rintro ⟨(⟨⟨h1, h2⟩, ⟨h3, h4⟩, h⟩ | ⟨⟨h1, h2⟩, -, -⟩), hs⟩
    · rcases h with h | h | h | h
      · rw [h] at hs
        nlinarith [sq_nonneg (z.im - 1 / 2)]
      · rw [h] at hs
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ z.im + 1 / 2) (sub_nonneg.2 h4)]
      · rw [h] at hs
        have h5 : (z.re - 3 / 2) * (z.re - 25 / 6) = 0 := by nlinarith
        rcases mul_eq_zero.1 h5 with h6 | h6
        · exact Or.inr ⟨by linarith, h⟩
        · linarith
      · rw [h] at hs
        have h5 : (z.re - 3 / 2) * (z.re - 25 / 6) = 0 := by nlinarith
        rcases mul_eq_zero.1 h5 with h6 | h6
        · exact Or.inl ⟨by linarith, h⟩
        · linarith
    · nlinarith [sq_nonneg (z.im - 1 / 2)]
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inl ⟨by rw [h1]; norm_num, by rw [h2]; norm_num, Or.inr (Or.inr (Or.inr h2))⟩,
        by rw [h1, h2]; norm_num⟩
    · exact ⟨Or.inl ⟨by rw [h1]; norm_num, by rw [h2]; norm_num, Or.inr (Or.inr (Or.inl h2))⟩,
        by rw [h1, h2]; norm_num⟩

/-- The part in `A_{0,1}` of the circle with centre `(17/6, 1/2)` and radius `5/3` is its arc
to the left of the line `x = 3/2`. -/
theorem sphere_cap_inter_annulus :
    sphere (⟨17 / 6, 1 / 2⟩ : ℂ) (5 / 3) ∩ annulus 0 1 =
      {z | z ∈ sphere (⟨17 / 6, 1 / 2⟩ : ℂ) (5 / 3) ∧ z.re ≤ 3 / 2} := by
  ext z
  rw [mem_inter_iff, mem_annulus' (j := 0) (k := 1) (a := 7 / 2) (b := 3 / 2) (d := 1)
    (by norm_num) (by norm_num) (by norm_num), mem_ofPred_eq, mem_sphere_iff_sq (by norm_num)]
  simp only [mem_Icc, mem_Ioo]
  refine and_congr_right fun hs => ⟨fun h => ?_, fun h => ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := h
    by_contra hlt
    push Not at hlt
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ z.im + 1 / 2) (sub_nonneg.2 h4),
      mul_pos (sub_pos.2 hlt) (by linarith : (0 : ℝ) < 25 / 6 - z.re)]
  · nlinarith [sq_nonneg (z.re - 17 / 6), sq_nonneg (z.im - 1 / 2)]
  · linarith
  · nlinarith [sq_nonneg (z.re - 17 / 6), sq_nonneg (z.im - 1 / 2)]
  · nlinarith [sq_nonneg (z.re - 17 / 6), sq_nonneg (z.im - 1 / 2)]
  · rintro ⟨⟨-, h2⟩, -⟩
    nlinarith [sq_nonneg (z.im - 1 / 2)]

/-- The corner `(-1/2, -1/2)` and the origin lie outside the circle with centre `(17/6, 1/2)`
and radius `5/3`. -/
theorem corners_notMem_closedBall_cap :
    (⟨-1/2, -1/2⟩ : ℂ) ∉ closedBall (⟨17 / 6, 1 / 2⟩ : ℂ) (5 / 3) ∧
      (0 : ℂ) ∉ closedBall (⟨17 / 6, 1 / 2⟩ : ℂ) (5 / 3) := by
  rw [mem_closedBall_iff_sq (by norm_num), mem_closedBall_iff_sq (by norm_num)]
  norm_num

/-- The circle with centre `(1/2, 1/2)` and radius `4/5` does not meet the boundary of
`A_{0,0}`: it runs around the standard `0`-box inside the annulus. -/
theorem frontier_annulus_inter_sphere_around :
    frontier (annulus 0 0) ∩ sphere (⟨1 / 2, 1 / 2⟩ : ℂ) (4 / 5) = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  rw [mem_inter_iff, mem_frontier_annulus' (j := 0) (k := 0) (a := 3 / 2) (b := 3 / 2) (d := 1)
    (by norm_num) (by norm_num) (by norm_num), mem_sphere_iff_sq (by norm_num)] at hz
  simp only [mem_Icc] at hz
  obtain ⟨(⟨-, -, h⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h⟩), hs⟩ := hz
  · rcases h with h | h | h | h <;> rw [h] at hs <;>
      nlinarith [sq_nonneg (z.re - 1 / 2), sq_nonneg (z.im - 1 / 2)]
  · rcases h with h | h | h | h <;> rw [h] at hs <;>
      nlinarith [mul_nonneg h1 (sub_nonneg.2 h2), mul_nonneg h3 (sub_nonneg.2 h4)]

/-- The origin lies inside the circle with centre `(1/2, 1/2)` and radius `4/5`, and the
corner `(-1/2, -1/2)` lies outside. -/
theorem zero_mem_ball_around_and_corner_notMem :
    (0 : ℂ) ∈ ball (⟨1 / 2, 1 / 2⟩ : ℂ) (4 / 5) ∧
      (⟨-1/2, -1/2⟩ : ℂ) ∉ closedBall (⟨1 / 2, 1 / 2⟩ : ℂ) (4 / 5) := by
  rw [mem_ball_iff_sq (by norm_num), mem_closedBall_iff_sq (by norm_num)]
  norm_num

/-! ### Networks without curves -/

/-- A curve system without arcs and without closed curves covers nothing. -/
theorem CurveSystem.support_eq_empty (C : CurveSystem) (hm : C.m = 0) (hl : C.l = 0) :
    C.support = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨s, -⟩ := mem_iUnion.1 hz
  rcases s with a | a
  · exact absurd (lt_of_lt_of_eq a.2 hm) (Nat.not_lt_zero _)
  · exact absurd (lt_of_lt_of_eq a.2 hl) (Nat.not_lt_zero _)

/-- Without curves, the whole complement of a set `B` may be taken as the positive region. -/
theorem CurveSystem.isCoherent_compl (C : CurveSystem) (hm : C.m = 0) (hl : C.l = 0)
    (B : Set ℂ) : C.IsCoherent B Bᶜ := by
  have hs := C.support_eq_empty hm hl
  refine ⟨?_, fun x _ => ?_, fun s => ?_⟩
  · rw [hs, empty_union]
  · rw [hs, empty_union]
    exact connectedComponentIn_subset _ _
  · rcases s with a | a
    · exact absurd (lt_of_lt_of_eq a.2 hm) (Nat.not_lt_zero _)
    · exact absurd (lt_of_lt_of_eq a.2 hl) (Nat.not_lt_zero _)

/-- The curve system without curves. -/
def voidSystem : CurveSystem where
  m := 0
  l := 0
  curve := fun _ _ => 0
  smooth := fun s => s.elim Fin.elim0 Fin.elim0
  regular := fun s => s.elim Fin.elim0 Fin.elim0
  injOn_arc := fun a => a.elim0
  periodic := fun a => a.elim0
  injOn_loop := fun a => a.elim0
  disjoint := fun s => s.elim Fin.elim0 Fin.elim0

/-- The planar network without boxes and without curves. -/
def voidNetwork : PlanarNetwork where
  b := 0
  size := fun i => i.elim0
  chart := fun i => i.elim0
  chart_diffeo := fun i => i.elim0
  disjoint := fun i => i.elim0
  curves := voidSystem
  interior := by
    rw [boxUnion_fin_zero]
    exact disjoint_empty _
  transversal := fun x => x.1.elim0
  ends := ⟨fun x => x.1.elim0, fun x => x.1.elim0, fun _ ⟨i, _⟩ => i.elim0⟩
  exits := fun a => a.elim0
  coherent := ⟨_, voidSystem.isCoherent_compl rfl rfl _⟩

/-- The network without boxes and without curves has no boxes. -/
theorem boxUnion_voidNetwork : boxUnion voidNetwork.size voidNetwork.chart = ∅ :=
  boxUnion_fin_zero _ _

/-- The planar network without curves whose only box is the square with lower left corner `c`
and side `1 / 4`, a box without marked points. -/
def quarterBoxNetwork (c : ℂ) : PlanarNetwork where
  b := 1
  size := fun _ => 0
  chart := fun _ => MulPicture.quarterAt c
  chart_diffeo := fun _ => MulPicture.isOrientedDiffeo_quarterAt c
  disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  curves := voidSystem
  interior := by
    rw [voidSystem.support_eq_empty rfl rfl, empty_sdiff]
    exact empty_disjoint _
  transversal := fun x => x.1.elim0
  ends := ⟨fun x => x.1.elim0, fun x => x.1.elim0, fun _ ⟨_, j, _⟩ => j.elim0⟩
  exits := fun a => a.elim0
  coherent := ⟨_, voidSystem.isCoherent_compl rfl rfl _⟩

/-- The box of the network `quarterBoxNetwork c` is a square with side `1 / 4`. -/
theorem boxUnion_quarterBoxNetwork (c : ℂ) :
    boxUnion (quarterBoxNetwork c).size (quarterBoxNetwork c).chart =
      Icc c.re (c.re + 1 / 4) ×ℂ Icc c.im (c.im + 1 / 4) := by
  have hb : boxUnion (quarterBoxNetwork c).size (quarterBoxNetwork c).chart =
      MulPicture.quarterAt c '' standardBox 0 := by
    apply Subset.antisymm
    · exact iUnion_subset fun _ => Subset.rfl
    · exact subset_iUnion (fun _ : Fin 1 => MulPicture.quarterAt c '' standardBox 0) 0
  rw [hb]
  ext z
  simp only [mem_image, standardBox, mem_ofPred_eq, mem_reProdIm, mem_Icc, Nat.cast_zero,
    zero_add]
  constructor
  · rintro ⟨x, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    rw [MulPicture.quarterAt_apply]
    simp only [add_re, add_im, mul_re, mul_im, one_div, inv_re, inv_im]
    norm_num
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨4 * (z - c), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · simp
      linarith
    · simp
      linarith
    · simp
      linarith
    · simp
      linarith
    · rw [MulPicture.quarterAt_apply]
      ring

/-- The square with corners `(-3/8, -3/8)` and `(-1/8, -1/8)` lies in the annulus `A_{0,0}`
and does not meet its boundary. -/
theorem quarterBox_subset_annulus :
    Icc (-(3 / 8) : ℝ) (-(1 / 8)) ×ℂ Icc (-(3 / 8) : ℝ) (-(1 / 8)) ⊆ annulus 0 0 ∧
      frontier (annulus 0 0) ∩ (Icc (-(3 / 8) : ℝ) (-(1 / 8)) ×ℂ Icc (-(3 / 8) : ℝ) (-(1 / 8))) =
        ∅ := by
  constructor
  · intro z hz
    rw [mem_reProdIm, mem_Icc, mem_Icc] at hz
    rw [mem_annulus' (j := 0) (k := 0) (a := 3 / 2) (b := 3 / 2) (d := 1)
      (by norm_num) (by norm_num) (by norm_num)]
    simp only [mem_Icc, mem_Ioo]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · linarith [hz.1.1]
    · linarith [hz.1.2]
    · linarith [hz.2.1]
    · linarith [hz.2.2]
    · rintro ⟨⟨h1, -⟩, -⟩
      linarith [hz.1.2]
  · refine eq_empty_of_forall_notMem fun z hz => ?_
    rw [mem_inter_iff, mem_frontier_annulus' (j := 0) (k := 0) (a := 3 / 2) (b := 3 / 2) (d := 1)
      (by norm_num) (by norm_num) (by norm_num), mem_reProdIm, mem_Icc, mem_Icc] at hz
    simp only [mem_Icc] at hz
    obtain ⟨(⟨-, -, h⟩ | ⟨⟨h1, -⟩, -, -⟩), ⟨h5, h6⟩, h7, h8⟩ := hz
    · rcases h with h | h | h | h <;> linarith
    · linarith

/-! ### A square box standing on a corner -/

/-- The chart `z ↦ (1/2 - i/2) z + (1/2 + i/2)`, which carries the unit square onto the square
with corners `(1/2, 1/2)`, `(1, 0)`, `(3/2, 1/2)` and `(1, 1)`. -/
def diamondChart : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ (⟨1 / 2, -(1 / 2)⟩ : ℂ) (fun h => by
    have h' := congrArg re h
    norm_num at h')).trans (Homeomorph.addRight ⟨1 / 2, 1 / 2⟩)

theorem diamondChart_apply (z : ℂ) :
    diamondChart z = ⟨1 / 2, -(1 / 2)⟩ * z + ⟨1 / 2, 1 / 2⟩ := rfl

theorem diamondChart_symm_apply (w : ℂ) :
    diamondChart.symm w = ⟨1, 1⟩ * (w - ⟨1 / 2, 1 / 2⟩) := by
  rw [Homeomorph.symm_apply_eq, diamondChart_apply]
  apply Complex.ext <;> simp <;> ring

/-- The chart `diamondChart` is an orientation-preserving diffeomorphism. -/
theorem isOrientedDiffeo_diamondChart : IsOrientedDiffeo diamondChart := by
  have hs : ⇑diamondChart.symm = fun w => (⟨1, 1⟩ : ℂ) * (w - ⟨1 / 2, 1 / 2⟩) :=
    funext diamondChart_symm_apply
  refine ⟨(contDiff_const.mul contDiff_id).add contDiff_const, ?_, fun z => ?_⟩
  · rw [hs]
    exact contDiff_const.mul (contDiff_id.sub contDiff_const)
  · have h : fderiv ℝ (⇑diamondChart) z = ContinuousLinearMap.mul ℝ ℂ ⟨1 / 2, -(1 / 2)⟩ := by
      show fderiv ℝ (fun w : ℂ => (⟨1 / 2, -(1 / 2)⟩ : ℂ) * w + ⟨1 / 2, 1 / 2⟩) z = _
      rw [fderiv_add_const]
      exact (ContinuousLinearMap.mul ℝ ℂ (⟨1 / 2, -(1 / 2)⟩ : ℂ)).hasFDerivAt.fderiv
    have h' : ((ContinuousLinearMap.mul ℝ ℂ (⟨1 / 2, -(1 / 2)⟩ : ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
        LinearMap.mul ℝ ℂ ⟨1 / 2, -(1 / 2)⟩ := rfl
    rw [h, h', ← Algebra.coe_lmul_eq_mul, ← Algebra.norm_apply, Algebra.norm_complex_apply]
    exact Complex.normSq_pos.2 (fun h => by
      have h' := congrArg re h
      norm_num at h')

/-- The planar network without curves whose only box is the square with corners `(1/2, 1/2)`,
`(1, 0)`, `(3/2, 1/2)` and `(1, 1)`, a box without marked points. -/
def diamondNetwork : PlanarNetwork where
  b := 1
  size := fun _ => 0
  chart := fun _ => diamondChart
  chart_diffeo := fun _ => isOrientedDiffeo_diamondChart
  disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  curves := voidSystem
  interior := by
    rw [voidSystem.support_eq_empty rfl rfl, empty_sdiff]
    exact empty_disjoint _
  transversal := fun x => x.1.elim0
  ends := ⟨fun x => x.1.elim0, fun x => x.1.elim0, fun _ ⟨_, j, _⟩ => j.elim0⟩
  exits := fun a => a.elim0
  coherent := ⟨_, voidSystem.isCoherent_compl rfl rfl _⟩

/-- The box of the network `diamondNetwork`, by inequalities. -/
theorem boxUnion_diamondNetwork :
    boxUnion diamondNetwork.size diamondNetwork.chart =
      {w | w.re - w.im ∈ Icc (0 : ℝ) 1 ∧ w.re + w.im ∈ Icc (1 : ℝ) 2} := by
  have hb : boxUnion diamondNetwork.size diamondNetwork.chart =
      diamondChart '' standardBox 0 := by
    apply Subset.antisymm
    · exact iUnion_subset fun _ => Subset.rfl
    · exact subset_iUnion (fun _ : Fin 1 => diamondChart '' standardBox 0) 0
  rw [hb]
  ext w
  simp only [mem_image, standardBox, mem_ofPred_eq, mem_Icc, Nat.cast_zero, zero_add]
  constructor
  · rintro ⟨x, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    rw [diamondChart_apply]
    simp only [add_re, add_im, mul_re, mul_im]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨1, 1⟩ * (w - ⟨1 / 2, 1 / 2⟩), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · simp
      linarith
    · simp
      linarith
    · simp
      linarith
    · simp
      linarith
    · rw [diamondChart_apply]
      apply Complex.ext <;> simp <;> ring

/-- The box of `diamondNetwork` meets the boundary of the annulus `A_{1,0}` exactly at the two
marked points `(1, 1)` and `(1, 0)`. -/
theorem frontier_annulus_inter_diamond :
    frontier (annulus 1 0) ∩ boxUnion diamondNetwork.size diamondNetwork.chart =
      {⟨1, 1⟩, ⟨1, 0⟩} := by
  rw [boxUnion_diamondNetwork]
  ext z
  rw [mem_inter_iff, mem_frontier_annulus' (j := 1) (k := 0) (a := 5 / 2) (b := 5 / 2) (d := 2)
    (by norm_num) (by norm_num) (by norm_num), mem_insert_iff, mem_singleton_iff,
    Complex.ext_iff, Complex.ext_iff]
  simp only [mem_Icc, mem_ofPred_eq]
  constructor
  · rintro ⟨(⟨-, -, h⟩ | ⟨-, -, h⟩), ⟨h1, h2⟩, h3, h4⟩
    · rcases h with h | h | h | h <;> linarith
    · rcases h with h | h | h | h
      · linarith
      · linarith
      · exact Or.inr ⟨by linarith, h⟩
      · exact Or.inl ⟨by linarith, h⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [h1, h2]
      norm_num
    · rw [h1, h2]
      norm_num

/-- The corner `(-1/2, -1/2)` and the origin lie outside the box of `diamondNetwork`. -/
theorem corners_notMem_diamond :
    (⟨-1/2, -1/2⟩ : ℂ) ∉ boxUnion diamondNetwork.size diamondNetwork.chart ∧
      (0 : ℂ) ∉ boxUnion diamondNetwork.size diamondNetwork.chart := by
  rw [boxUnion_diamondNetwork]
  simp only [mem_ofPred_eq, mem_Icc]
  norm_num

end PlanarAlgebra
