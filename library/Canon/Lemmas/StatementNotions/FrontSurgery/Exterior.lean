/-
The exterior of a tangle that surgery in the cube leaves, in pieces.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Exists
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryWinding
import Canon.Lemmas.StatementNotions.FrontSurgery.Pieces

/-!
# The exterior of a tangle in pieces

Surgery along the circles of a framed tangle in the cube leaves a tangle of its arcs.  Its exterior
is made of the cube off the tubes, of the solid tori of the surgery, and of the margins of the tubes
of the arcs, which are half rings times circles: plugged rings are folded into these.

## Main results

* `StatementNotions.FrontSurgery.isPieced_exterior`: the pieces.
* `StatementNotions.FrontSurgery.range_exterior`: they cover the exterior.
-/

open Set Topology FiniteTypeFoundations FiniteTypeFoundations.BottomTopTangle Metric
open scoped unitInterval Real

noncomputable section

namespace StatementNotions.FrontSurgery

/-- The point of the margin of a tube with a point of the half ring for its parameter and its
distance from the core, and a point of the circle for its direction. -/
def marginPoint (z : halfRing) (b : Circle) : TubeDomain :=
  (⟨halfTurns z, halfTurns_mem z⟩, ⟨((‖(z : ℂ)‖ / 2 : ℝ) : ℂ) * b, by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith [z.2.2.2]⟩)

theorem norm_marginPoint (z : halfRing) (b : Circle) :
    ‖((marginPoint z b).2 : ℂ)‖ = ‖(z : ℂ)‖ / 2 := by
  show ‖((‖(z : ℂ)‖ / 2 : ℝ) : ℂ) * b‖ = _
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem continuous_marginPoint :
    Continuous fun p : halfRing × Circle => marginPoint p.1 p.2 := by
  have h : Continuous fun p : halfRing × Circle => halfTurns p.1 := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    exact (continuousAt_halfTurns (ne_zero_of_one_le (one_le_two.trans p.1.2.2.1))).comp
      (f := fun p : halfRing × Circle => (p.1 : ℂ)) (by fun_prop)
  exact (h.subtype_mk _).prodMk (Continuous.subtype_mk (by fun_prop) _)

theorem marginPoint_inj {z z' : halfRing} {b b' : Circle}
    (h : marginPoint z b = marginPoint z' b') : z = z' ∧ b = b' := by
  have hn : ‖(z : ℂ)‖ = ‖(z' : ℂ)‖ := by
    have := congrArg (fun p : TubeDomain => ‖(p.2 : ℂ)‖) h
    simp only [norm_marginPoint] at this
    linarith
  have ht : halfTurns z = halfTurns z' := congrArg (fun p : TubeDomain => (p.1 : ℝ)) h
  have hz : (z : ℂ) = z' := by
    rw [← norm_mul_exp_halfTurns z.2.1, ← norm_mul_exp_halfTurns z'.2.1, hn, ht]
  obtain rfl : z = z' := Subtype.ext hz
  refine ⟨rfl, Circle.ext (mul_left_cancel₀ ?_ (congrArg (fun p : TubeDomain => (p.2 : ℂ)) h))⟩
  exact Complex.ofReal_ne_zero.2 (by linarith [z.2.2.1])

/-- The points off the open unit tube make the margin. -/
theorem exists_marginPoint {p : TubeDomain} (hp : 1 ≤ ‖(p.2 : ℂ)‖) :
    ∃ z b, marginPoint z b = p := by
  have h2 := mem_closedBall_zero_iff.1 p.2.2
  have h0 : (0 : ℝ) < 2 * ‖(p.2 : ℂ)‖ := by linarith
  have hn := norm_mul_exp h0 (π * p.1)
  have him : 0 ≤ (((2 * ‖(p.2 : ℂ)‖ : ℝ) : ℂ) * Circle.exp (π * p.1)).im := by
    rw [Complex.im_ofReal_mul, im_exp]
    exact mul_nonneg h0.le (Real.sin_nonneg_of_nonneg_of_le_pi (pi_mul_mem p.1.2).1
      (pi_mul_mem p.1.2).2)
  refine ⟨⟨((2 * ‖(p.2 : ℂ)‖ : ℝ) : ℂ) * Circle.exp (π * p.1), him, by rw [hn]; linarith,
    by rw [hn]; linarith⟩, Circle.exp (p.2 : ℂ).arg, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · exact halfTurns_mul_exp h0 p.1.2
  · show ((‖((2 * ‖(p.2 : ℂ)‖ : ℝ) : ℂ) * Circle.exp (π * p.1)‖ / 2 : ℝ) : ℂ) *
      Circle.exp (p.2 : ℂ).arg = _
    rw [hn, mul_div_cancel_left₀ _ two_ne_zero, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

variable {s t k : ℕ} {S : FramedTangleB (t + s) k} {K : ArcIndex t s → ℝ × ℂ → Space}
  {J : Fin k → ℝ × ℂ → Space} {B : BottomTopTangle t s}
  {h : C(cubeExterior J, B.carrier)} {ν : Fin k → C(Circle × closedBall (0 : ℂ) 1, B.carrier)}

theorem arc_mem_cubeExterior (hT : AreTubesOf S K J) (a : ArcIndex t s) (p : TubeDomain) :
    K a ((p.1 : ℝ), (p.2 : ℂ)) ∈ cubeExterior J := by
  have h2 := mem_closedBall_zero_iff.1 p.2.2
  refine ⟨arc_mem_standardCube hT a p.1.2 h2, fun hm => ?_⟩
  obtain ⟨j, ⟨x, w⟩, hw, e⟩ := mem_iUnion.1 hm
  exact hT.2.2.2.2.2.2.2 a j _ _ x w p.1.2 h2 ((le_of_lt hw).trans one_le_two) e.symm

/-- Only the points of a tube go to the tube. -/
theorem filling_eq_tube_iff (hT : AreTubesOf S K J) (hh : Function.Injective h)
    (htube : ∀ (q : cubeExterior J) (a : ArcIndex t s) (p : TubeDomain),
      (q : Space) = K a ((p.1 : ℝ), (p.2 : ℂ)) → h q = B.tube a p)
    (q : cubeExterior J) (a : ArcIndex t s) (p : TubeDomain) :
    h q = B.tube a p ↔ (q : Space) = K a ((p.1 : ℝ), (p.2 : ℂ)) :=
  ⟨fun e => congrArg Subtype.val
    (hh (e.trans (htube ⟨_, arc_mem_cubeExterior hT a p⟩ a p rfl).symm)), htube q a p⟩

/-- The cube off the tubes is compact. -/
theorem compactSpace_offTubes (hT : AreTubesOf S K J) : CompactSpace (offTubes K J) := by
  obtain ⟨B, h, ν, hh, -, -, -, -, htube, -⟩ := hT.exists_isFilledBy
  have : CompactSpace (cubeExterior J) := isCompact_iff_compactSpace.1
    ((isCompact_iff_compactSpace.2 compactSpace_standardCube).diff
      (isOpen_iUnion fun j => hT.isOpen_image_tube j))
  have e : offTubes K J = h ⁻¹' (⋃ a, range (B.tube a ∘ margin))ᶜ := by
    ext q
    simp only [offTubes, mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_iUnion, mem_range,
      not_exists]
    constructor
    · intro hq a p e
      exact hq a (margin p) (mem_ball_zero_iff.1 p.2.2)
        ((filling_eq_tube_iff hT hh htube q a _).1 e.symm)
    · intro hq a p hp e
      exact hq a (p.1, ⟨p.2, mem_ball_zero_iff.2 hp⟩) (htube q a p e).symm
  rw [← isCompact_iff_compactSpace, e]
  exact ((isOpen_iUnion fun a => (B.isOpenMap_margin a).isOpen_range).isClosed_compl.preimage
    h.continuous).isCompact

/-- The cube meets a solid torus of the surgery in the boundary of a tube. -/
theorem filling_eq_torus_iff (hT : AreTubesOf S K J) (hh : Function.Injective h)
    (hoff : ∀ q j p, h q = ν j p → ‖(p.2 : ℂ)‖ = 1)
    (htor : ∀ (q : cubeExterior J) (j : Fin k) (x θ : ℝ),
      (q : Space) = J j (x, Circle.exp θ) → h q = ν j (torusPoint x θ))
    (q : cubeExterior J) (j : Fin k) (p : Circle × closedBall (0 : ℂ) 1) :
    h q = ν j p ↔ ∃ x θ, (q : Space) = J j (x, Circle.exp θ) ∧ p = torusPoint x θ := by
  refine ⟨fun e => ?_, fun ⟨x, θ, hq, hp⟩ => hp ▸ htor q j x θ hq⟩
  obtain ⟨x, θ, rfl⟩ := exists_angles (hoff q j p e)
  exact ⟨x, θ, congrArg Subtype.val (hh (e.trans (htor
    ⟨_, hT.circle_mem_cubeExterior j x (Circle.norm_coe _)⟩ j x θ rfl).symm)), rfl⟩

/-- The tubes of the arcs are disjoint from the solid tori of the surgery. -/
theorem tube_ne_torus (hT : AreTubesOf S K J) (hh : Function.Injective h)
    (hoff : ∀ q j p, h q = ν j p → ‖(p.2 : ℂ)‖ = 1)
    (htube : ∀ (q : cubeExterior J) (a : ArcIndex t s) (p : TubeDomain),
      (q : Space) = K a ((p.1 : ℝ), (p.2 : ℂ)) → h q = B.tube a p)
    (htor : ∀ (q : cubeExterior J) (j : Fin k) (x θ : ℝ),
      (q : Space) = J j (x, Circle.exp θ) → h q = ν j (torusPoint x θ))
    (a : ArcIndex t s) (p : TubeDomain) (j : Fin k) (y : Circle × closedBall (0 : ℂ) 1) :
    B.tube a p ≠ ν j y := fun e => by
  obtain ⟨x, θ, hq, -⟩ := (filling_eq_torus_iff hT hh hoff htor ⟨_, arc_mem_cubeExterior hT a p⟩ j
    y).1 ((htube _ a p rfl).trans e)
  exact hT.2.2.2.2.2.2.2 a j _ _ x _ p.1.2 (mem_closedBall_zero_iff.1 p.2.2)
    ((Circle.norm_coe _).trans_le one_le_two) hq

/-- The plugged ring times a circle, folded into the margin of a tube. -/
def foldedMargin (B : BottomTopTangle t s) (x : ArcIndex t s × pluggedRing × Circle) : B.carrier :=
  B.tube x.1 (marginPoint ⟨fold x.2.1, fold_mem x.2.1.2⟩ x.2.2)

theorem continuous_foldedMargin (B : BottomTopTangle t s) : Continuous (foldedMargin B) := by
  have hf : Continuous fun p : pluggedRing × Circle =>
      ((⟨fold p.1, fold_mem p.1.2⟩, p.2) : halfRing × Circle) :=
    ((continuous_fold.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      continuous_snd
  have hm := continuous_marginPoint.comp hf
  exact continuous_prod_of_discrete_left.2 fun a => (B.tube a).continuous.comp hm

theorem foldedMargin_injective (B : BottomTopTangle t s) :
    Function.Injective (foldedMargin B) := by
  rintro ⟨a, z, b⟩ ⟨a', z', b'⟩ e
  obtain ⟨rfl, e⟩ := Prod.mk.inj (B.isEmbedding_tube.injective (a₁ := (a, _)) (a₂ := (a', _)) e)
  obtain ⟨e, e'⟩ := marginPoint_inj e
  exact Prod.ext rfl (Prod.ext (Subtype.ext (fold_injective (congrArg Subtype.val e))) e')

/-- **The exterior of the tangle is made of the pieces.** -/
theorem isPieced_exterior (hT : AreTubesOf S K J) (hh : Function.Injective h)
    (hν : Function.Injective fun p : Fin k × Circle × closedBall (0 : ℂ) 1 => ν p.1 p.2)
    (hoff : ∀ q j p, h q = ν j p → ‖(p.2 : ℂ)‖ = 1)
    (htube : ∀ (q : cubeExterior J) (a : ArcIndex t s) (p : TubeDomain),
      (q : Space) = K a ((p.1 : ℝ), (p.2 : ℂ)) → h q = B.tube a p)
    (htor : ∀ (q : cubeExterior J) (j : Fin k) (x θ : ℝ),
      (q : Space) = J j (x, Circle.exp θ) → h q = ν j (torusPoint x θ)) :
    IsPieced (fun q : offTubes K J => h q) (foldedMargin B) fun y => ν y.1 y.2 where
  continuous_base := h.continuous.comp continuous_subtype_val
  base_injective := hh.comp Subtype.val_injective
  continuous_ring := continuous_foldedMargin B
  ring_injective := foldedMargin_injective B
  continuous_torus := continuous_prod_of_discrete_left.2 fun j => (ν j).continuous
  torus_injective := hν
  base_eq_ring_iff := fun q a z b => by
    refine (filling_eq_tube_iff hT hh htube q a _).trans ⟨fun e => ?_, fun ⟨h4, e⟩ => ?_⟩
    · have h2 := not_lt.1 fun hlt => q.2 a _ hlt e
      rw [norm_marginPoint] at h2
      have h4 : ‖fold z‖ = 4 := le_antisymm (fold_mem z.2).2.2 (by linarith)
      have hz := eq_fold_of_norm_fold_eq_four z.2 h4
      rw [hz] at h4
      refine ⟨h4, e.trans ?_⟩
      show K a (halfTurns (fold z), ((‖fold z‖ / 2 : ℝ) : ℂ) * b) = _
      rw [hz, h4]
      norm_num
    · have hz := fold_of_norm_eq_four h4 (z.2.2.resolve_right (by rw [h4]; norm_num))
      refine e.trans ?_
      show _ = K a (halfTurns (fold z), ((‖fold z‖ / 2 : ℝ) : ℂ) * b)
      rw [hz, h4]
      norm_num
  base_eq_torus_iff := fun q j p => filling_eq_torus_iff hT hh hoff htor q j p
  ring_ne_torus := fun x y => tube_ne_torus hT hh hoff htube htor x.1 _ y.1 y.2

/-- The pieces cover the exterior of the tangle. -/
theorem range_exterior (hT : AreTubesOf S K J) (hh : Function.Injective h)
    (hall : (range h ∪ ⋃ j, range (ν j)) = univ)
    (hoff : ∀ q j p, h q = ν j p → ‖(p.2 : ℂ)‖ = 1)
    (htube : ∀ (q : cubeExterior J) (a : ArcIndex t s) (p : TubeDomain),
      (q : Space) = K a ((p.1 : ℝ), (p.2 : ℂ)) → h q = B.tube a p)
    (htor : ∀ (q : cubeExterior J) (j : Fin k) (x θ : ℝ),
      (q : Space) = J j (x, Circle.exp θ) → h q = ν j (torusPoint x θ)) :
    range (fun q : offTubes K J => h q) ∪ (range (foldedMargin B) ∪
      range fun y : Fin k × Circle × closedBall (0 : ℂ) 1 => ν y.1 y.2) = B.exterior := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ (⟨q, rfl⟩ | ⟨⟨a, z, b⟩, rfl⟩ | ⟨⟨j, y⟩, rfl⟩)
    · intro hm
      obtain ⟨a, p, hp, e⟩ := mem_iUnion.1 hm
      exact q.2 a p (lt_trans (show ‖(p.2 : ℂ)‖ < 1 from hp) one_lt_two)
        ((filling_eq_tube_iff hT hh htube q a p).1 e.symm)
    · refine (B.tube_mem_exterior_iff a _).2 ?_
      rw [norm_marginPoint]
      linarith [(fold_mem z.2).2.1]
    · intro hm
      obtain ⟨a, p, -, e⟩ := mem_iUnion.1 hm
      exact tube_ne_torus hT hh hoff htube htor a p j y e
  · rcases hall.ge (mem_univ x) with ⟨q, rfl⟩ | hx'
    · by_cases hq : q ∈ offTubes K J
      · exact Or.inl ⟨⟨q, hq⟩, rfl⟩
      · simp only [offTubes, mem_ofPred_eq, not_forall, not_not] at hq
        obtain ⟨a, p, -, e⟩ := hq
        rw [htube q a p e, B.tube_mem_exterior_iff] at hx
        obtain ⟨z, b, hz⟩ := exists_marginPoint hx
        refine Or.inr (Or.inl ⟨(a, ⟨unfold z, unfold_mem z.2⟩, b), ?_⟩)
        rw [htube q a p e, ← hz]
        exact congrArg (fun z => B.tube a (marginPoint z b)) (Subtype.ext (fold_unfold z))
    · obtain ⟨j, y, rfl⟩ := mem_iUnion.1 hx'
      exact Or.inr (Or.inr ⟨(j, y), rfl⟩)

end StatementNotions.FrontSurgery

end
