/-
A coloured ribbon graph of thickened pieces as ribbons and coupons in a bordism.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Drawing.Reading
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.Manifold.ModelSpaceOrientation
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Boxes
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Colours
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Outlet

/-!
# Thickened pieces as ribbons in a bordism

The middle lines of the arcs, framed across their boxes, and the squares of the coupons form
ribbons and coupons in the bordism under a cobordism with empty incoming base.

## Main definitions

* `ShortProofs.SurgeryHQFT.GraphColours.figure`: the coloured figure of the graph.
* `ShortProofs.SurgeryHQFT.GraphColours.ribbons`: the ribbons and coupons.

## Main results

* `ShortProofs.SurgeryHQFT.GraphColours.figure_ribbons`,
  `ShortProofs.SurgeryHQFT.GraphColours.points_ribbons`: their figure and their points.
-/

open Set Filter CategoryTheory MonoidalCategory FieldTheoryResults.SurgeryHQFT RibbonGraphB DGGPR
open DefectTQFT HQFT
open scoped Manifold ContDiff Topology

noncomputable section

universe v' v u

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {V : XCobordism.{0} X x 2}
  {Γ : RibbonGraph V.toCobordism} {A : Type u} [Category.{v} A] [MonoidalCategory A]

/-- The core of the ribbon of an arc. -/
def midline (Γ : RibbonGraph V.toCobordism) (a : Γ.Arc) (s : ℝ) : V.W :=
  Γ.arc a (1 / 2, s, 0)

/-- The coupon square. -/
def square (Γ : RibbonGraph V.toCobordism) (c : Fin Γ.coupons) (q : ℝ × ℝ) : V.W :=
  Γ.coupon c (q.1, q.2, 0)

/-- The figure of a coloured ribbon graph: the points of the middle lines, each with a positive
multiple of the upward direction and a frame across it along the box, and the coupon squares. -/
def GraphColours.figure (γ : GraphColours Γ A) : BordismFigure A V.W :=
  ({z | ∃ a, ∃ s ∈ Icc (0 : ℝ) 1, ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ ε : ℝ,
      z = ⟨midline Γ a s,
        α • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
          ((0 : ℝ), (1 : ℝ), (0 : ℝ)),
        β • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
            ((0 : ℝ), (0 : ℝ), (1 : ℝ)) +
          ε • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
            ((0 : ℝ), (1 : ℝ), (0 : ℝ)),
        γ.colour a⟩},
    {w | ∃ c, w.2 = Arrow.mk (γ.hom c) ∧ IsSameCoupon (unitSquare.domRestrict (square Γ c)) w.1})

/-- The affine map along the middle of a box. -/
theorem hasFDerivAt_midline (s : ℝ) : HasFDerivAt (fun t : ℝ => ((1 / 2 : ℝ), t, (0 : ℝ)))
    ((0 : ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).prod 0)) s :=
  (hasFDerivAt_const _ s).prodMk ((hasFDerivAt_id s).prodMk (hasFDerivAt_const _ s))

/-- The affine map onto the square of a box. -/
theorem hasFDerivAt_square (q : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => (p.1, p.2, (0 : ℝ)))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) q :=
  hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ q))

/-- The velocity of a middle line. -/
theorem mfderivWithin_midline (a : Γ.Arc) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (midline Γ a) (Icc 0 1) s (1 : ℝ) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
        ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
  have hf := IsBoxEmbedding.mdifferentiableAt (Γ.isBoxEmbedding_arc a) (midline_mem_box hs)
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (midline Γ a) s :=
    hf.comp s (hasFDerivAt_midline s).differentiableAt.mdifferentiableAt
  rw [mfderivWithin_eq_mfderiv
    ((uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt) hd]
  exact mfderiv_comp_fderiv (hasFDerivAt_midline s) rfl hf 1

/-- The differential of a coupon square. -/
theorem mfderiv_square (c : Fin Γ.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (square Γ c) q v : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.coupon c) (q.1, q.2, 0)
        (v.1, v.2, (0 : ℝ)) :=
  mfderiv_comp_fderiv (hasFDerivAt_square q) rfl
    (IsBoxEmbedding.mdifferentiableAt (Γ.isBoxEmbedding_coupon c) (square_mem_box hq)) v

/-- The middle lines meet the squares only at their ends, at their ports. -/
theorem exists_port_of_midline_eq_square {a : Γ.Arc} {c : Fin Γ.coupons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (h : midline Γ a s = square Γ c q) :
    (s = 1 ∧ c = a.1 ∧ q.2 = 0) ∨ (s = 0 ∧ c = (Γ.perm a).1 ∧ q.2 = 1) := by
  have hbox := square_mem_box hq
  rcases Γ.arc_coupon a c _ (midline_mem_box hs) _ hbox h with ⟨h1, rfl⟩ | ⟨h0, rfl⟩
  · have h1' : s = 1 := h1
    subst h1'
    have e := (arc_start_apply Γ a).symm.trans h
    have := IsBoxEmbedding.injOn (Γ.isBoxEmbedding_coupon a.1)
      (by simpa [level] using port_mem_box a.2 false) hbox e
    exact Or.inl ⟨rfl, rfl, (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) this).symm⟩
  · have h0' : s = 0 := h0
    subst h0'
    have e := (arc_end_apply Γ a).symm.trans h
    have := IsBoxEmbedding.injOn (Γ.isBoxEmbedding_coupon (Γ.perm a).1)
      (by simpa [level] using port_mem_box (Γ.perm a).2 true) hbox e
    exact Or.inr ⟨rfl, rfl, (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) this).symm⟩

/-- The middle line of an arc, with its framing, is a smooth framed curve. -/
theorem contMDiffOn_framedMidline (a : Γ.Arc) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞
      (fun s => (⟨midline Γ a s, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
        ((0 : ℝ), (0 : ℝ), (1 : ℝ))⟩ : TangentBundle (𝓡∂ (2 + 1)) V.W)) (Icc 0 1) := by
  obtain ⟨U, hU, hb, hsm, -⟩ := Γ.isBoxEmbedding_arc a
  have hT := hsm.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hU.uniqueMDiffOn
  have hline : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ × ℝ)).tangent ∞
      (fun s : ℝ => (⟨((1 / 2 : ℝ), s, (0 : ℝ)), ((0 : ℝ), (0 : ℝ), (1 : ℝ))⟩ :
        TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))) := by
    have hp : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun s : ℝ => ((1 / 2 : ℝ), s, (0 : ℝ)) :=
      (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contMDiff
    intro s
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨hp s, ?_⟩
    simp only [trivializationAt_model_space_apply]
    exact contMDiffAt_const
  refine (hT.comp hline.contMDiffOn fun s hs => hb (midline_mem_box hs)).congr fun s hs => ?_
  exact (tangentMapWithin_eq_tangentMap
    (p := (⟨((1 / 2 : ℝ), s, (0 : ℝ)), ((0 : ℝ), (0 : ℝ), (1 : ℝ))⟩ :
      TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)))
    (hU.uniqueMDiffWithinAt (hb (midline_mem_box hs)))
    (IsBoxEmbedding.mdifferentiableAt (Γ.isBoxEmbedding_arc a) (midline_mem_box hs))).symm

/-- A coupon, moved to a port, is a frame there that preserves the orientations. -/
theorem exists_portFrame (c : Fin Γ.coupons) {x₀ : ℝ × ℝ × ℝ} (hx : x₀ ∈ box) :
    ∃ φ : ℝ × ℝ × ℝ → V.W, φ 0 = Γ.coupon c x₀ ∧
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        V.orientation.toOrientation φ 0 ∧
      ∀ v, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 v : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.coupon c) x₀ v := by
  have hψ : HasFDerivAt (fun w : ℝ × ℝ × ℝ => x₀ + w) (ContinuousLinearMap.id ℝ _) 0 :=
    (hasFDerivAt_id _).const_add _
  have hp : (fun w : ℝ × ℝ × ℝ => x₀ + w) 0 = x₀ := add_zero _
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.coupon c)
      ((fun w : ℝ × ℝ × ℝ => x₀ + w) 0) :=
    hp.symm ▸ IsBoxEmbedding.mdifferentiableAt (Γ.isBoxEmbedding_coupon c) hx
  have hψo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      (fun w : ℝ × ℝ × ℝ => x₀ + w) 0 := by
    refine (Manifold.exists_linearEquiv_mfderiv_map_eq_iff _ _ _ _).2 (Or.inl ⟨?_, rfl⟩)
    rw [hψ.fderiv]
    simp
  have hφo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      V.orientation.toOrientation (Γ.coupon c) ((fun w : ℝ × ℝ × ℝ => x₀ + w) 0) := by
    rw [hp]
    exact IsBoxEmbedding.preservesAt (Γ.isBoxEmbedding_coupon c) hx
  refine ⟨Γ.coupon c ∘ fun w => x₀ + w, congrArg _ hp,
    hd.comp 0 hψ.differentiableAt.mdifferentiableAt,
    Manifold.Orientation.PreservesAt.comp hφo hψo hd hψ.differentiableAt.mdifferentiableAt,
    fun v => ?_⟩
  exact mfderiv_comp_fderiv hψ hp (IsBoxEmbedding.mdifferentiableAt (Γ.isBoxEmbedding_coupon c) hx) v

variable [RightRigidCategory A] {F : BordismB.ClosedOrientedManifold 2} (O : Outlet V F)
  (L : Submodule ℝ (AlgebraicTopology.singularCohomologyB ℝ F.carrier ℝ 1))
  (hL : F.IsLagrangianB L)

/-- The attachment of the arc `b` to the coupon `c` at the place `y` of a base. -/
private def IsAttachedAt (Γ : RibbonGraph V.toCobordism) (c : Fin Γ.coupons) (top : Bool)
    (b : Γ.Arc × Bool) (y : ℝ) : Prop :=
  midline Γ b.1 (level b.2) = square Γ c (y, level top) ∧
    ∃ (a : ℝ) (β : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin (2 + 1))),
      v₁ = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (square Γ c) (y, level top) ((1 : ℝ), (0 : ℝ)) ∧
      v₂ = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (square Γ c) (y, level top) ((0 : ℝ), (1 : ℝ)) ∧
      0 < β ∧ (-outward b.2) •
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (midline Γ b.1) (Icc 0 1)
          (level b.2) (1 : ℝ) : EuclideanSpace ℝ (Fin (2 + 1))) =
            a • v₁ + (β * outward top) • v₂ ∧
      ∃ φ : ℝ × ℝ × ℝ → V.W, φ 0 = midline Γ b.1 (level b.2) ∧
        MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          V.orientation.toOrientation φ 0 ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = v₁ ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = v₂ ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (0 : ℝ), (1 : ℝ)) =
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc b.1) (1 / 2, level b.2, 0)
            ((0 : ℝ), (0 : ℝ), (1 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1)))

/-- The threefold of the lengthwise vector. -/
private theorem three_smul_lengthwise :
    ((0 : ℝ), 3 * (1 : ℝ), (0 : ℝ)) = (3 : ℝ) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
  simp

/-- An arc whose end `e` is at a port, where it has the differential of a third of the coupon, is
attached there in its frame. -/
private theorem isAttachedAt_of_port (c : Fin Γ.coupons) (top e : Bool) (i : Fin (Γ.size c))
    (a : Γ.Arc) (he : outward e = -outward top)
    (hpt : Γ.arc a (1 / 2, level e, 0) =
      Γ.coupon c (portPlace (Γ.size c) i (1 / 2), level top, 0))
    (hd : ∀ α β : ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, level e, 0)
        (0, α, β) : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.coupon c)
        (portPlace (Γ.size c) i (1 / 2), level top, 0) (0, 3 * α, β)) :
    IsAttachedAt Γ c top (a, e) (portPlace (Γ.size c) i (1 / 2)) := by
  have hq : (portPlace (Γ.size c) i (1 / 2), level top) ∈ unitSquare :=
    ⟨(port_mem_box i top).1, (port_mem_box i top).2.1⟩
  have hl : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> norm_num [level]
  obtain ⟨φ, hφ, hφd, hφo, hφv⟩ := exists_portFrame c (Γ := Γ) (port_mem_box i top)
  have h3 := (hd 0 1).trans (show _ = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.coupon c)
    (portPlace (Γ.size c) i (1 / 2), level top, 0) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by rw [mul_zero])
  refine ⟨hpt, 0, 3, _, _, rfl, rfl, three_pos, ?_, φ, hφ.trans hpt.symm, hφd, hφo,
    (hφv _).trans (mfderiv_square c hq ((1 : ℝ), (0 : ℝ))).symm,
    (hφv _).trans (mfderiv_square c hq ((0 : ℝ), (1 : ℝ))).symm,
    (hφv _).trans h3.symm⟩
  have key : ∀ (Λ : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)))
      (u v : EuclideanSpace ℝ (Fin (2 + 1))) (w : ℝ × ℝ × ℝ), v = Λ w →
      outward top • Λ ((3 : ℝ) • w) = (0 : ℝ) • u + (3 * outward top) • v := by
    intro Λ u v w hv
    rw [hv, map_smul]
    module
  rw [mfderivWithin_midline _ hl, hd 1 0, three_smul_lengthwise, he, neg_neg]
  exact key _ _ _ _ (mfderiv_square c hq ((0 : ℝ), (1 : ℝ)))

/-- The legs of a coupon sit at their ports, a third as fast as the coupon, in its frame. -/
private theorem exists_places_arcLegs (c : Fin Γ.coupons) (top : Bool) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ y ∈ xs, y ∈ Ioo (0 : ℝ) 1) ∧
    List.Forall₂ (fun b y => IsAttachedAt Γ c top ((arcIndex Γ).symm b.1, b.2) y)
      (arcLegs Γ c top) xs := by
  refine ⟨List.ofFn fun i : Fin (Γ.size c) => portPlace (Γ.size c) i (1 / 2),
    List.sortedLT_ofFn_iff.2 (strictMono_portPlace_half _),
    fun y hy => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy; exact portPlace_half_mem_Ioo i,
    List.forall₂_iff_get.2 ⟨by cases top <;> simp [arcLegs], fun i h₁ h₂ => ?_⟩⟩
  have hi : i < Γ.size c := by simpa using h₂
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn]
  cases top
  · have h : (arcLegs Γ c false)[i] = (arcIndex Γ ⟨c, ⟨i, hi⟩⟩, true) := by simp [arcLegs]
    rw [h, Equiv.symm_apply_apply]
    exact isAttachedAt_of_port c false true ⟨i, hi⟩ ⟨c, ⟨i, hi⟩⟩ (by norm_num [outward])
      (arc_start_apply Γ ⟨c, ⟨i, hi⟩⟩) (mfderiv_arc_start Γ ⟨c, ⟨i, hi⟩⟩)
  · have h : (arcLegs Γ c true)[i] = (arcIndex Γ (Γ.perm.symm ⟨c, ⟨i, hi⟩⟩), false) := by
      simp [arcLegs]
    have hpt := arc_end_apply Γ (Γ.perm.symm ⟨c, ⟨i, hi⟩⟩)
    have hd := mfderiv_arc_end Γ (Γ.perm.symm ⟨c, ⟨i, hi⟩⟩)
    generalize hp : Γ.perm (Γ.perm.symm ⟨c, ⟨i, hi⟩⟩) = q at hpt hd
    rw [Equiv.apply_symm_apply] at hp
    subst hp
    rw [h, Equiv.symm_apply_apply]
    exact isAttachedAt_of_port c true false ⟨i, hi⟩ _ (by norm_num [outward]) hpt hd

/-- The velocity and the framing of a middle line are independent. -/
private theorem independent_midline (a : Γ.Arc) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ
      ![(mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (midline Γ a) (Icc 0 1) s (1 : ℝ) :
          EuclideanSpace ℝ (Fin (2 + 1))),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
          ((0 : ℝ), (0 : ℝ), (1 : ℝ))] := by
  rw [mfderivWithin_midline a hs]
  refine LinearIndependent.pair_iff.2 fun α β h => ?_
  have h' := IsBoxEmbedding.injective_mfderiv (Γ.isBoxEmbedding_arc a) (midline_mem_box hs)
    (a₁ := α • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + β • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) (a₂ := 0)
    (((map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))).trans
      (h.trans (map_zero _).symm))
  have e : (α • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + β • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) : ℝ × ℝ × ℝ) =
    0 := h'
  simpa [Prod.ext_iff] using e

/-- A coupon square is immersed. -/
private theorem injective_mfderiv_square (c : Fin Γ.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (square Γ c) q) := fun v w h => by
  have := IsBoxEmbedding.injective_mfderiv (Γ.isBoxEmbedding_coupon c) (square_mem_box hq)
    (((mfderiv_square c hq v).symm.trans h).trans (mfderiv_square c hq w))
  exact Prod.ext (congrArg Prod.fst this :) (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) this :)

/-- The graph with its colours as ribbons and coupons in the bordism. -/
def GraphColours.ribbons (γ : GraphColours Γ A) :
    BordismRibbons (DecoratedSurface.empty : DecoratedSurface A) (DecoratedSurface.ofExtended ⟨F, L, hL⟩)
      O.bordism where
  graph := combinatorialGraph Γ
  colouring := γ.colouring
  strand r := midline Γ ((arcIndex Γ).symm r)
  framing r s := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc ((arcIndex Γ).symm r)) (1 / 2, s, 0)
    ((0 : ℝ), (0 : ℝ), (1 : ℝ))
  plaque := square Γ
  annular_eq _ := rfl
  strand_contMDiffOn r s hs :=
    (Bundle.contMDiff_proj _).contMDiffAt.comp_contMDiffWithinAt s
      (contMDiffOn_framedMidline _ s hs)
  framing_contMDiffOn r := contMDiffOn_framedMidline _
  framing_independent r s hs := independent_midline _ hs
  plaque_contMDiffOn c := by
    obtain ⟨U, hU, hb, hsm, -⟩ := Γ.isBoxEmbedding_coupon c
    exact ⟨(fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ))) ⁻¹' U, hU.preimage (by fun_prop),
      fun q hq => hb (square_mem_box hq), hsm.comp
        ((contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contMDiff.contMDiffOn)
        fun q hq => hq⟩
  plaque_immersion c q hq := injective_mfderiv_square c hq
  plaque_interior c q hq :=
    IsBoxEmbedding.mem_interior (Γ.isBoxEmbedding_coupon c) (square_mem_box hq)
  strand_interior r s hs _ :=
    IsBoxEmbedding.mem_interior (Γ.isBoxEmbedding_arc _) (midline_mem_box hs)
  strand_injective r r' s hs s' hs' h := by
    by_cases ha : (arcIndex Γ).symm r = (arcIndex Γ).symm r'
    · obtain rfl := (arcIndex Γ).symm.injective ha
      exact ⟨rfl, congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (IsBoxEmbedding.injOn
        (Γ.isBoxEmbedding_arc _) (midline_mem_box hs) (midline_mem_box hs') h)⟩
    · exact absurd h ((Γ.arc_disjoint _ _ ha).ne_of_mem (mem_image_of_mem _ (midline_mem_box hs))
        (mem_image_of_mem _ (midline_mem_box hs')))
  plaque_injective c c' q hq q' hq' h := by
    by_cases hc : c = c'
    · subst hc
      have := IsBoxEmbedding.injOn (Γ.isBoxEmbedding_coupon c) (square_mem_box hq)
        (square_mem_box hq') h
      exact ⟨rfl, Prod.ext (congrArg Prod.fst this :) (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) this :)⟩
    · exact absurd h ((Γ.coupon_disjoint c c' hc).ne_of_mem
        (mem_image_of_mem _ (square_mem_box hq)) (mem_image_of_mem _ (square_mem_box hq')))
  strand_plaque r c s hs q hq h := by
    obtain ⟨a, rfl⟩ := (arcIndex Γ).surjective r
    rw [Equiv.symm_apply_apply] at h
    rcases exists_port_of_midline_eq_square hs hq h with ⟨hs1, rfl, hq0⟩ | ⟨hs0, rfl, hq1⟩
    · exact ⟨true, false, (mem_arcLegs_false Γ).2 ⟨a.2, rfl⟩, hs1, hq0⟩
    · exact ⟨false, true, (mem_arcLegs_true Γ).2 ⟨(Γ.perm a).2, by simp⟩, hs0, hq1⟩
  legs_attached c top := exists_places_arcLegs c top
  free_end b hb := (not_isFree Γ b hb).elim
  marks_bottom p hp := absurd hp (notMem_empty p)
  marks_top p hp := absurd hp (notMem_empty p)

/-- A point of a figure with the frame made of a velocity and a framing. -/
private def framedPoint (y : V.W) (α β ε : ℝ) (v w : EuclideanSpace ℝ (Fin (2 + 1))) (Y : A) :
    Σ p : V.W, TangentSpace (𝓡∂ (2 + 1)) p × TangentSpace (𝓡∂ (2 + 1)) p × A :=
  ⟨y, (α • v : EuclideanSpace ℝ (Fin (2 + 1))), (β • w + ε • v : EuclideanSpace ℝ (Fin (2 + 1))),
    Y⟩

omit [Category.{v} A] [MonoidalCategory A] [RightRigidCategory A] in
/-- A point of an upward ribbon in the two figures. -/
private theorem point_eq (a : Γ.Arc) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (α β ε : ℝ) (Y : A) :
    framedPoint (midline Γ a s) (α * outward true) β ε
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (midline Γ a) (Icc 0 1) s (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
          ((0 : ℝ), (0 : ℝ), (1 : ℝ))) Y =
      framedPoint (midline Γ a s) α β ε
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
          ((0 : ℝ), (1 : ℝ), (0 : ℝ)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
          ((0 : ℝ), (0 : ℝ), (1 : ℝ))) Y :=
  congrArg₂ (fun (a' : ℝ) (v : EuclideanSpace ℝ (Fin (2 + 1))) =>
    framedPoint (midline Γ a s) a' β ε v _ Y) (by simp [outward]) (mfderivWithin_midline a hs)

/-- The figure of the ribbons is that of the coloured graph. -/
theorem GraphColours.figure_ribbons (γ : GraphColours Γ A) :
    (γ.ribbons O L hL).figure = γ.figure := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ?_)
  · rintro ⟨r, s, hs, α, hα, β, hβ, ε, -, rfl⟩
    exact ⟨(arcIndex Γ).symm r, s, hs, α, hα, β, hβ, ε, point_eq _ hs α β ε _⟩
  · rintro ⟨a, s, hs, α, hα, β, hβ, ε, rfl⟩
    obtain ⟨r, rfl⟩ := (arcIndex Γ).symm.surjective a
    exact ⟨r, s, hs, α, hα, β, hβ, ε,
      IsBoxEmbedding.mem_interior (Γ.isBoxEmbedding_arc _) (midline_mem_box hs),
      (point_eq _ hs α β ε _).symm⟩
  · exact exists_congr fun c => and_congr_left' (by
      rw [show Arrow.mk ((γ.ribbons O L hL).colouring.coupon c) = Arrow.mk (γ.hom c) from
        γ.arrow_coupon c])

/-- The points of the ribbons are those of the graph. -/
theorem GraphColours.points_ribbons (γ : GraphColours Γ A) :
    (γ.ribbons O L hL).points = Γ.support := by
  have h₁ : ∀ a, Γ.arc a '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0}) = midline Γ a '' Icc 0 1 := fun a => by
    simp only [singleton_prod, prod_singleton, image_image]
    rfl
  have h₂ : ∀ c, Γ.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) = square Γ c '' unitSquare := fun c => by
    ext y
    constructor
    · rintro ⟨⟨p₁, p₂, p₃⟩, ⟨h₁, h₂, rfl : p₃ = 0⟩, rfl⟩
      exact ⟨(p₁, p₂), ⟨h₁, h₂⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q.1, q.2, 0), ⟨hq.1, hq.2, rfl⟩, rfl⟩
  simp only [RibbonGraph.support, h₁, h₂]
  rw [union_comm]
  show (⋃ r, midline Γ ((arcIndex Γ).symm r) '' Icc (0 : ℝ) 1) ∪ _ = _
  rw [(arcIndex Γ).symm.surjective.iUnion_comp fun a => midline Γ a '' Icc (0 : ℝ) 1]
  rfl

end ShortProofs.SurgeryHQFT

end
