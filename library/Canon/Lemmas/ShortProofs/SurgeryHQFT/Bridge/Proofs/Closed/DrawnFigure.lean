/-
The figure in space of the drawing of a coloured graph by a surgery presentation.
-/
import Canon.Bridge.Proofs.CGP.PresentationLink
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.DrawnStrands
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Sphere.BandLayout
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Value
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Ribbons
import Canon.FieldTheoryResults.SurgeryHQFT.Presentation

/-!
# The drawn figure of a presented graph

A surgery presentation draws every arc and coupon of its graph in space.  The surgery map carries
the figure of this drawing, framed upwards, onto that of the coloured graph, and the drawing keeps
off the link.

## Main definitions

* `ShortProofs.SurgeryHQFT.drawnFigure`: the figure of the drawing.

## Main results

* `ShortProofs.SurgeryHQFT.image_drawnFigure`: its image is the figure of the graph.
* `ShortProofs.SurgeryHQFT.drawnFigure_off_link`: it keeps off the link.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT RibbonGraphB FieldTheoryResults.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook (linkStrand)
open scoped Manifold ContDiff Real

universe w w' v' v u v₁ u₁

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P)

/-- The middle line of a drawn arc. -/
def arcCurve (a : P.graph.Arc) (s : ℝ) : ℝ × ℝ × ℝ :=
  Knot.coords3 (drawnArc Q.word (Q.slot a) (Q.turns a) (1 / 2, s, 0))

/-- The square of a drawn coupon. -/
def couponSquare (c : Fin P.graph.coupons) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  Knot.coords3 (drawnCoupon Q.slots (P.firstSlot Q.segments c) (P.graph.size c) (q.1, q.2, 0))

/-- A drawn arc is smooth in the coordinates of its box. -/
theorem contDiff_coords_drawnArc (a : P.graph.Arc) : ContDiff ℝ ∞ fun p =>
    Knot.coords3 (drawnArc Q.word (Q.slot a) (Q.turns a) p) :=
  Knot.coords3.contDiff.comp (Exact.contDiff_drawnArc Q.word _ _)

theorem hasDerivAt_arcCurve (a : P.graph.Arc) (s : ℝ) :
    HasDerivAt (arcCurve Q a)
      (fderiv ℝ (fun p => Knot.coords3 (drawnArc Q.word (Q.slot a) (Q.turns a) p))
        (1 / 2, s, 0) (0, 1, 0)) s :=
  ((contDiff_coords_drawnArc Q a).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk ((hasDerivAt_id s).prodMk (hasDerivAt_const s 0)))

/-- Across its box along the framing a drawn arc rises at the rate `1/8`. -/
theorem fderiv_drawnArc_framing (a : P.graph.Arc) (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p => Knot.coords3 (drawnArc Q.word (Q.slot a) (Q.turns a) p)) p (0, 0, 1) =
      ((0 : ℝ), (0 : ℝ), (1 / 8 : ℝ)) := by
  set g := fun p => Knot.coords3 (drawnArc Q.word (Q.slot a) (Q.turns a) p)
  have h₁ : HasDerivAt (fun t : ℝ => g (p + t • (0, 0, 1))) (fderiv ℝ g p (0, 0, 1)) 0 :=
    ((contDiff_coords_drawnArc Q a).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), (0 : ℝ), (1 : ℝ))).const_add p).congr_deriv
        (one_smul _ _)) (by simp)
  have e : (fun t : ℝ => g (p + t • (0, 0, 1))) =
      fun t => g p + t • ((0 : ℝ), (0 : ℝ), (1 / 8 : ℝ)) := funext fun t => by
    obtain ⟨p₁, p₂, p₃⟩ := p
    simp [g, drawnArc, spacePoint, Knot.coords3_apply, Braid.ClosedBraid.cyl,
      Braid.ClosedBraid.pagePos]
    ring
  rw [e] at h₁
  exact h₁.unique (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add (g p) |>.congr_deriv
    (one_smul _ _))

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [RightRigidCategory A]

/-- **The figure of the drawing** of a coloured graph: the middle lines of the arcs, directed
upwards and framed by the vertical vector, and the squares of the coupons. -/
def drawnFigure (γ : GraphColours P.graph A) : Figure A :=
  (⋃ a, (curveFigure (arcCurve Q a) (fun _ => (0, 0, 1)) 1 (γ.colour a)).1,
    range fun c => (unitSquare.domRestrict (couponSquare Q c), Arrow.mk (γ.hom c)))

omit [MonoidalCategory A] [RightRigidCategory A] in
/-- The points of a drawn arc are off the link. -/
theorem arcCurve_ne_linkStrand (a : P.graph.Arc) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (c : Fin Q.components) (t : ℝ) : arcCurve Q a s ≠ linkStrand Q.link c t := fun e =>
  Exact.drawnArc_ne_drawnLoop Q.word (not_sameCycle_slot Q c a) (Q.turns a)
    (Exact.box_subset_arcDomain (midline_mem_box hs)) (2 * π * t)
    ((Knot.coords3_injective e).trans (Q.link_eq c _))

/-- The squares of the drawn coupons are off the link. -/
theorem couponSquare_ne_linkStrand (j : Fin P.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (c : Fin Q.components) (t : ℝ) : couponSquare Q j q ≠ linkStrand Q.link c t := fun e => by
  obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := hq
  have hπ := Real.pi_pos
  have e' := (Knot.coords3_injective e).trans (Q.link_eq c (2 * π * t))
  set ψ := (Function.minimalPeriod (Braid.strandPerm Q.word) (Q.componentSlot c) : ℝ) * (2 * π * t)
  have hlast : P.firstSlot Q.segments j + P.graph.size j ≤ Q.slots := by
    have h := (Q.slot ⟨j, P.graph.size j - 1, Nat.sub_lt (P.graph.size_pos j) one_pos⟩).isLt
    rw [Q.slot_eq] at h
    have := P.graph.size_pos j
    dsimp only at h
    omega
  have hs1 : (1 : ℝ) ≤ P.graph.size j := by exact_mod_cast P.graph.size_pos j
  have hps : (P.firstSlot Q.segments j : ℝ) + P.graph.size j ≤ Q.slots := by exact_mod_cast hlast
  rw [drawnCoupon] at e'
  simp only [zero_div, Complex.ofReal_zero, zero_mul, sub_zero] at e'
  obtain ⟨hz, i, hi⟩ := eq_of_spacePoint_eq
    (by simp only [Complex.ofReal_re]; nlinarith) (by
      linarith [(Exact.drawnPoint_re_mem Q.word (Q.componentSlot c) ψ).2]) e'
  rw [show ψ = π / 4 * (1 - 2 * q.2) + ((-i : ℤ) : ℝ) * (2 * π) by push_cast; linarith,
    Exact.drawnPoint_add_int_mul, Exact.drawnPoint_of_abs_le Q.word _ (abs_le.2
      ⟨by nlinarith, by nlinarith⟩)] at hz
  have hre := congrArg Complex.re hz
  simp only [Complex.ofReal_re, Complex.natCast_re] at hre
  set m := (Braid.strandPerm Q.word ^ (-i)) (Q.componentSlot c)
  have hlo : P.firstSlot Q.segments j ≤ m.val := by
    have : (P.firstSlot Q.segments j : ℝ) < m.val + 1 := by nlinarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hhi : m.val < P.firstSlot Q.segments j + P.graph.size j := by
    have : (m.val : ℝ) < P.firstSlot Q.segments j + P.graph.size j := by nlinarith
    exact_mod_cast this
  have hm : Q.slot ⟨j, m.val - P.firstSlot Q.segments j, by omega⟩ = m :=
    Fin.ext (by rw [Q.slot_eq]; dsimp only; omega)
  exact not_sameCycle_slot Q c ⟨j, _, by omega⟩ ⟨-i, hm.symm⟩

omit [RightRigidCategory A] in
/-- **The drawing keeps off the link.** -/
theorem drawnFigure_off_link (γ : GraphColours P.graph A) :
    (∀ z ∈ (drawnFigure Q γ).1, ∀ c t, z.1 ≠ linkStrand Q.link c t) ∧
      ∀ q ∈ (drawnFigure Q γ).2, ∀ e c t, q.1 e ≠ linkStrand Q.link c t := by
  refine ⟨fun z hz c t => ?_, ?_⟩
  · obtain ⟨a, s, hs, -, -, -, -, -, rfl⟩ := mem_iUnion.1 hz
    exact arcCurve_ne_linkStrand Q a hs c t
  · rintro _ ⟨j, rfl⟩ e c t
    exact couponSquare_ne_linkStrand Q j e.2 c t

/-- The chart of space after the surgery map is differentiable off the link. -/
theorem mdifferentiableAt_surgery {p : ℝ × ℝ × ℝ} (hp : ∀ c t, p ≠ linkStrand Q.link c t) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Q.surgery ∘ CGP.sphereChart) p := by
  obtain ⟨-, -, -, -, -, -, hgs, -⟩ := Q.isSurgeryMap
  refine MDifferentiableAt.comp (I' := 𝓡 3)
    (M' := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) _ ?_ ?_
  · have hy : CGP.sphereChart p ∈ Q.link.toSphere.complement := by
      simp only [Knot.Link.mem_complement]
      intro c u e
      have e' := (Knot.stereoInv_injective (e.trans (CGP.sphereChart_eq_stereoInv _)) :
        Q.link c u = _)
      refine hp c (u / (2 * π)) ?_
      rw [linkStrand, mul_div_cancel₀ _ (by positivity), e', Skein.coords3_ofCoords3]
    exact (contMDiffAt_subtype_iff.1 (hgs ⟨_, hy⟩)).mdifferentiableAt (by simp)
  · rw [funext CGP.sphereChart_eq_stereoInv]
    exact (contMDiff_stereoInv_ofCoords3 _).mdifferentiableAt (by simp)

/-- The surgery map carries a drawn arc to the arc. -/
theorem arc_eq_comp (a : P.graph.Arc) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    P.graph.arc a p = (Q.surgery ∘ CGP.sphereChart)
      (Knot.coords3 (drawnArc Q.word (Q.slot a) (Q.turns a) p)) := by
  rw [Function.comp_apply, CGP.sphereChart_eq_stereoInv, Skein.ofCoords3_coords3, Q.arc_eq a p hp]

/-- The differential of an arc on its middle line through that of the drawn arc. -/
theorem mfderiv_arc_drawn (a : P.graph.Arc) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (P.graph.arc a) (1 / 2, s, 0) v :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Q.surgery ∘ CGP.sphereChart) (arcCurve Q a s)
        (fderiv ℝ (fun p => Knot.coords3 (drawnArc Q.word (Q.slot a) (Q.turns a) p))
          (1 / 2, s, 0) v) := by
  have hg := ((contDiff_coords_drawnArc Q a).differentiable (by simp)
    (1 / 2, s, 0)).hasFDerivAt
  have hf := mdifferentiableAt_surgery Q (p := arcCurve Q a s)
    fun c t => arcCurve_ne_linkStrand Q a hs c t
  refine Eq.trans ?_ (mfderiv_comp_fderiv hg rfl hf v)
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) box (1 / 2, s, 0) :=
    (((uniqueDiffOn_Icc zero_lt_one).prod ((uniqueDiffOn_Icc zero_lt_one).prod
      (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)))) _
        (midline_mem_box hs)).uniqueMDiffWithinAt
  have hd := hf.comp (1 / 2, s, 0) hg.differentiableAt.mdifferentiableAt
  refine congrArg (fun L : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L v) ?_
  exact (mfderivWithin_eq_mfderiv hu (IsBoxEmbedding.mdifferentiableAt
    (P.graph.isBoxEmbedding_arc a) (midline_mem_box hs))).symm.trans
      ((mfderivWithin_congr (fun p hp => arc_eq_comp Q a hp)
        (arc_eq_comp Q a (midline_mem_box hs))).trans (mfderivWithin_eq_mfderiv hu hd))

omit [Category.{v₁} A] [MonoidalCategory A] [RightRigidCategory A] in
/-- Equal points with equal vectors and colours are equal framed points. -/
private theorem framed_eq {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] {y y' : M}
    {v v' w w' : EuclideanSpace ℝ (Fin (2 + 1))} (Y : A) (hy : y = y') (hv : v = v')
    (hw : w = w') :
    (⟨y, v, w, Y⟩ : Σ x : M, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × A) =
      ⟨y', v', w', Y⟩ := by
  subst hy hv hw
  rfl

omit [RightRigidCategory A] in
/-- **The surgery map carries the drawing onto the graph.** -/
theorem image_drawnFigure (γ : GraphColours P.graph A) :
    Figure.image (𝓡∂ (2 + 1)) (Q.surgery ∘ CGP.sphereChart) (drawnFigure Q γ) = γ.figure := by
  set f := Q.surgery ∘ CGP.sphereChart
  have key : ∀ (a : P.graph.Arc) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ α β e : ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (arcCurve Q a s)
          ((α * 1) • deriv (arcCurve Q a) s) : EuclideanSpace ℝ (Fin (2 + 1))) =
        α • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (P.graph.arc a) (1 / 2, s, 0) (0, 1, 0) :
          EuclideanSpace ℝ (Fin (2 + 1))) ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (arcCurve Q a s)
          (β • (0, 0, 1) + e • deriv (arcCurve Q a) s) : EuclideanSpace ℝ (Fin (2 + 1))) =
        (8 * β) • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (P.graph.arc a) (1 / 2, s, 0) (0, 0, 1) :
          EuclideanSpace ℝ (Fin (2 + 1))) +
        e • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (P.graph.arc a) (1 / 2, s, 0) (0, 1, 0) :
          EuclideanSpace ℝ (Fin (2 + 1))) := by
    intro a s hs α β e
    let L : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (arcCurve Q a s)
    have h₁ := mfderiv_arc_drawn Q a hs (0, 1, 0)
    have h₂ := mfderiv_arc_drawn Q a hs (0, 0, 1)
    rw [← (hasDerivAt_arcCurve Q a s).deriv] at h₁
    rw [fderiv_drawnArc_framing] at h₂
    rw [h₁, h₂]
    refine ⟨?_, ?_⟩
    · show L ((α * 1) • deriv (arcCurve Q a) s) = α • L (deriv (arcCurve Q a) s)
      rw [mul_one, map_smul]
    · show L (β • (0, 0, 1) + e • deriv (arcCurve Q a) s) =
        (8 * β) • L (0, 0, 1 / 8) + e • L (deriv (arcCurve Q a) s)
      rw [map_add, map_smul, map_smul, ← map_smul L (8 * β), show
        (8 * β) • ((0 : ℝ), (0 : ℝ), (1 / 8 : ℝ)) = β • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by
          simp; ring, map_smul]
  have hmid : ∀ (a : P.graph.Arc) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      f (arcCurve Q a s) = midline P.graph a s := fun a s hs =>
    (arc_eq_comp Q a (midline_mem_box hs)).symm
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ?_)
  · rintro ⟨_, hz, rfl⟩
    obtain ⟨a, s, hs, α, hα, β, hβ, e, rfl⟩ := mem_iUnion.1 hz
    exact ⟨a, s, hs, α, hα, 8 * β, by positivity, e,
      framed_eq (γ.colour a) (hmid a hs) (key a hs α β e).1 (key a hs α β e).2⟩
  · rintro ⟨a, s, hs, α, hα, β, hβ, e, rfl⟩
    refine ⟨_, mem_iUnion.2 ⟨a, s, hs, α, hα, β / 8, by positivity, e, rfl⟩,
      framed_eq (γ.colour a) (hmid a hs) (key a hs α (β / 8) e).1
        ((key a hs α (β / 8) e).2.trans ?_)⟩
    exact congrArg (fun r : ℝ => r • _ + _) (mul_div_cancel₀ β (by norm_num : (8 : ℝ) ≠ 0))
  · have hsq : ∀ c, f ∘ unitSquare.domRestrict (couponSquare Q c) =
        unitSquare.domRestrict (square P.graph c) := fun c => funext fun q => by
      show Q.surgery (CGP.sphereChart (Knot.coords3 _)) = P.graph.coupon c _
      rw [CGP.sphereChart_eq_stereoInv, Skein.ofCoords3_coords3,
        Q.coupon_eq c _ (square_mem_box q.2)]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, h₁, h₂⟩
      exact ⟨c, h₁, hsq c ▸ h₂⟩
    · rintro ⟨c, h₁, h₂⟩
      exact ⟨_, ⟨c, rfl⟩, h₁, (hsq c).symm ▸ h₂⟩

end ShortProofs.SurgeryHQFT

end
