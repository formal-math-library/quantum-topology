/-
The cuts of decorated cobordisms along spheres with which the proofs compute, and the official ones.
-/
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.Links5.Proofs.SphereCut.Reading
import Canon.Lemmas.Links5.Proofs.SphereSum.Rescale
import Canon.Lemmas.Published5.CouponBall.Support
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.BallPicture
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.CollarPicture
import Canon.Published5.SphereCut

/-!
# Cuts along spheres in the proofs

A decorated cobordism `W'` comes from `W` by cutting along a sphere in the interior and gluing a
ball to each of the two new boundary spheres. Officially this is
`Published5.DecoratedCobordism.IsSphereCut`, for a sphere that the graph crosses in two points of an
edge: each ball holds a straight arc. The proofs cut the cobordisms of their own with which they
read `W` and `W'`, by `Canon.DecoratedCobordism.IsSphereCut`, along spheres that the graph crosses
in a row of points. The row lies in a half plane, and the graph in a ball joins its points to the
centre. So two points of a row never lie opposite to each other, and there is a coupon in each ball.
Hence no cut is of both kinds, and this file proves that both kinds are cases of one notion,
`Links5.SphereCut.IsCut`, which differs from the official one as follows.

* In the coordinates of each ball, the graph is any set that is star-shaped about the centre.
  Officially it is a straight arc with constant framing.
* The framings of the ribbons of `W` and of `W'` outside the balls agree up to deformation, because
  the proofs record a vector across the ribbon, which determines the normal vectors up to
  deformation. Officially they agree.
* The map from `W'` without the balls to `W` respects the parametrisations of the boundary.
  Officially it respects those of collars of the boundary.

## Main definitions and results

* `Links5.SphereCut.IsCut W W'`: the common notion.
* `Links5.SphereCut.isCut_of_isSphereCut`: **the cuts of the proofs are cuts of this kind**.
* `Links5.SphereCut.isCut_of_official`: **the official cuts are cuts of this kind**.
-/

open AlgebraicTopology CGP Function Metric QuantumGroup.UnrolledSl2 RibbonGraphB Set
open Published5.IsSphereSum (IsArc outside)
open Canon (collarModel collarShell sphereTurn)
open Canon.Skein (RibbonPicture IsPositiveEmbedding)
open Links5.SphereSum (rescale)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.SphereCut

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {S S' : DecoratedSurface r}
  {W W' : DecoratedCobordism S S'} {M M' : Canon.DecoratedCobordism S.toOther S'.toOther}
  {J : W.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), collarModel 2⟯ M.Carrier}
  {J' : W'.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), collarModel 2⟯ M'.Carrier}

/-- Every ribbon of `R` is a ribbon of `R'` with the same direction and colour and with a framing
into which its own can be deformed. -/
def RibbonsLie {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    (R R' : Set (Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x ×
      WeightModuleB r)) : Prop :=
  ∀ z ∈ R, ∃ ν : EuclideanSpace ℝ (Fin (2 + 1)), ⟨z.1, z.2.1, ν, z.2.2.2⟩ ∈ R' ∧
    IsDeformable z.2.1 z.2.2.1 ν

/-- The figures `T` and `T'` show the same graph with framings that can be deformed into each
other. -/
def IsAlike {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    (T T' : ManifoldFigure r X) : Prop :=
  RibbonsLie T.1 T'.1 ∧ RibbonsLie T'.1 T.1 ∧
    (∀ w ∈ T.2, ∃ w' ∈ T'.2, w'.2 = w.2 ∧ IsSameCoupon w.1 w'.1) ∧
    ∀ w' ∈ T'.2, ∃ w ∈ T.2, w'.2 = w.2 ∧ IsSameCoupon w.1 w'.1

/-- The cobordism `W'` comes from `W` by cutting along a sphere and gluing a ball to each of the two
new boundary spheres. The graph is star-shaped in each ball, and outside the balls it is the graph
of `W` up to a deformation of the framings. The classes agree outside the balls, and the weights are
equal. -/
def IsCut (W W' : DecoratedCobordism S S') : Prop :=
  ∃ (i₁ i₂ : E3 → W'.toBordismB.carrier) (f : W'.toBordismB.carrier → W.toBordismB.carrier),
    Published5.IsSelfSum.IsGluing W'.toBordismB.orientation W.toBordismB.orientation i₁ i₂ f ∧
    (∀ y, f (W'.toBordismB.inEnd y) = W.toBordismB.inEnd y) ∧
    (∀ y, f (W'.toBordismB.outEnd y) = W.toBordismB.outEnd y) ∧
    StarConvex ℝ 0 {v ∈ ball 0 1 | i₁ v ∈ W'.graph.support} ∧
    StarConvex ℝ 0 {v ∈ ball 0 1 | i₂ v ∈ W'.graph.support} ∧
    IsAlike (outside (𝓡∂ (2 + 1)) W'.graph.figure (i₁ '' ball 0 1 ∪ i₂ '' ball 0 1) f)
      W.graph.figure ∧
    (∃ c : relativeCohomology ℤ ↥(W'.graph.support ∪ (i₁ '' ball 0 1 ∪ i₂ '' ball 0 1))ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' (W'.toBordismB.inEnd '' range S.base ∪
          W'.toBordismB.outEnd '' range S'.base)) 1,
      relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id c
        W'.cohomologyClass ∧
      relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f c
        W.cohomologyClass) ∧
    W.weight = W'.weight

variable {φ₁ φ₂ : E3 → M'.Carrier} {e : M'.Carrier → M.Carrier}
  {t : List (Canon.TangleEnd (Canon.UnrolledWeightModule r))} {x : Fin t.length → ℝ}
  {P₁ P₂ : Canon.Skein.SpacePicture (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r))}

/-- A cut of the proofs gives balls and a gluing map in the sense of the official text. The gluing
map is the one of the proofs but for a neighbourhood of the balls of radius one. -/
theorem exists_isGluing (h : M.IsSphereCut M' φ₁ φ₂ e t x P₁ P₂) (hW : W.IsPlainReading M J)
    (hW' : W'.IsPlainReading M' J') :
    ∃ (σ : E3 → E3) (f : W'.toBordismB.carrier → W.toBordismB.carrier),
      Published5.IsSelfSum.IsGluing W'.toBordismB.orientation W.toBordismB.orientation
        (J'.symm ∘ φ₁ ∘ rescale false ∘ σ) (J'.symm ∘ φ₂ ∘ rescale true ∘ σ) f ∧
      (∀ v, ‖v‖ ≤ 6 / 5 → σ v = v) ∧
      ∀ p, J' p ∉ φ₁ '' closedBall 0 (5 / 3) ∪ φ₂ '' closedBall 0 (5 / 3) →
        f p = J.symm (e (J' p)) := by
  have hc : ∀ b : Bool, IsPositiveEmbedding M'.bordism.orientation (bif b then φ₂ else φ₁) := by
    rintro (_ | _)
    exacts [h.chart₁, h.chart₂]
  have hB : ∀ c : ℝ, (J'.symm ∘ φ₁) '' closedBall 0 c ∪ (J'.symm ∘ φ₂) '' closedBall 0 c =
      J' ⁻¹' (φ₁ '' closedBall 0 c ∪ φ₂ '' closedBall 0 c) := fun c => by
    rw [image_comp, image_comp, ← image_union]
    exact J'.toEquiv.symm.image_eq_preimage_symm _
  have hJ : W.toBordismB.orientation.Preserves (.ofOther M.bordism.orientation) J :=
    preserves_reading hW
  have hJ' : W'.toBordismB.orientation.Preserves (.ofOther M'.bordism.orientation) J' :=
    preserves_reading hW'
  have hgl : SphereSum.IsCollarGluing W'.toBordismB.orientation W.toBordismB.orientation
      (fun b => (J'.symm ∘ bif b then φ₂ else φ₁) ∘ rescale b) (J.symm ∘ e ∘ J') := by
    refine SphereSum.isCollarGluing_rescale (φ := fun b => J'.symm ∘ bif b then φ₂ else φ₁)
      (fun b v => ?_) (fun b => J'.symm.injective.comp (hc b).1.injective) (fun b v => ?_) ?_ ?_ ?_
      ?_ ?_
    · exact IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_chart (hc b) v)
        (J'.symm.isLocalDiffeomorph _)
    · have hp := (hc b).isOrientationPreserving v
      rw [← Manifold.Orientation.toOther_euclidean] at hp
      exact (hJ'.diffeomorph_symm _).comp
        ((Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 hp)
        (J'.symm.mdifferentiable (by simp) _) ((hc b).2.1.mdifferentiableAt (by simp))
    · change Disjoint ((J'.symm ∘ φ₁) '' closedBall 0 4) ((J'.symm ∘ φ₂) '' closedBall 0 4)
      rw [image_comp, image_comp]
      exact (disjoint_image_iff J'.symm.injective).2 h.disjoint
    · intro p hp
      replace hp : J' p ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 := fun hm =>
        hp ((hB 1).superset hm)
      have he := h.exterior.isLocalDiffeomorphAt _ hp
      refine ⟨IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
        (J'.isLocalDiffeomorph p) he) (J.symm.isLocalDiffeomorph _), ?_⟩
      exact (hJ.diffeomorph_symm _).comp (((Manifold.Orientation.preservesAt_iff_other
        (.ofOther M'.bordism.orientation) (.ofOther M.bordism.orientation) _ _).2
          (h.exterior.positive _ hp)).comp (hJ' p) (he.mdifferentiableAt (by simp))
            (J'.mdifferentiable (by simp) p))
        (J.symm.mdifferentiable (by simp) _)
        ((he.mdifferentiableAt (by simp)).comp p (J'.mdifferentiable (by simp) p))
    · refine eq_univ_of_forall fun q => ?_
      obtain ⟨p, hp, hpq⟩ := h.exterior.image_compl.superset (mem_univ (J q))
      refine ⟨J'.symm p, fun hm => hp ?_, ?_⟩
      · exact J'.apply_symm_apply p ▸ (hB 1).subset hm
      · change J.symm (e (J' (J'.symm p))) = q
        rw [J'.apply_symm_apply, hpq, J.symm_apply_apply]
    · intro v hv
      change J.symm (e (J' (J'.symm (φ₁ v)))) = J.symm (e (J' (J'.symm (φ₂ (sphereTurn v)))))
      rw [J'.apply_symm_apply, J'.apply_symm_apply, h.turn v hv]
    · intro p hp q hq hpq
      have he := h.eq_iff (J' p) (fun hm => hp ((hB 1).superset hm)) (J' q)
        (fun hm => hq ((hB 1).superset hm)) (J.symm.injective hpq)
      have hs : ∀ {p : W'.toBordismB.carrier} {y : M'.Carrier}, J' p = y → p = J'.symm y :=
        fun {p y} hy => hy ▸ (J'.symm_apply_apply p).symm
      refine he.imp (fun h0 => J'.injective h0) ?_
      rintro ⟨v, hv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      exacts [⟨v, hv, Or.inl ⟨hs h1, hs h2⟩⟩, ⟨v, hv, Or.inr ⟨hs h1, hs h2⟩⟩]
  obtain ⟨σ, j, hij, hσ, hj⟩ := hgl.exists_isGluing
  refine ⟨σ, j, hij, hσ, fun p hp => hj p fun hm => hp ?_⟩
  obtain ⟨b, hb⟩ := mem_iUnion.1 hm
  rw [image_comp, SphereSum.image_rescale] at hb
  norm_num only at hb
  refine (hB (5 / 3)).subset ?_
  cases b
  exacts [Or.inl hb, Or.inr hb]

/-- A point at a distance less than two lies in the unit ball or in the collar. -/
theorem mem_closedBall_or_mem_collarShell {v : E3} (hv : v ∈ ball 0 2) :
    v ∈ closedBall 0 1 ∨ v ∈ collarShell :=
  (le_or_gt ‖v‖ 1).imp mem_closedBall_zero_iff.2 fun h =>
    ⟨h, (mem_ball_zero_iff.1 hv).trans (by norm_num)⟩

/-- The part outside the balls of radius two covers the cut cobordism. -/
theorem image_compl_balls (h : M.IsSphereCut M' φ₁ φ₂ e t x P₁ P₂) :
    e '' (φ₁ '' ball 0 2 ∪ φ₂ '' ball 0 2)ᶜ = univ := by
  refine eq_univ_of_forall fun q => ?_
  obtain ⟨p, hp, rfl⟩ := h.exterior.image_compl.superset (mem_univ q)
  have key : ∀ {φ ψ : E3 → M'.Carrier}, Injective φ →
      Disjoint (φ '' closedBall 0 4) (ψ '' closedBall 0 4) → ∀ v ∈ collarShell, ‖v‖ < 2 →
        φ (sphereTurn v) ∉ φ '' ball 0 2 ∪ ψ '' ball 0 2 := by
    rintro φ ψ hφ hd v hv h2 (⟨w, hw, hwv⟩ | hw)
    · have h3 := mem_ball_zero_iff.1 hw
      rw [hφ hwv, Canon.norm_sphereTurn, div_lt_iff₀ (one_pos.trans hv.1)] at h3
      linarith
    · exact disjoint_left.1 hd ⟨_, mem_closedBall_zero_iff.2
        (Canon.sphereTurn_mem_collarShell hv).2.le, rfl⟩
          (image_mono (ball_subset_closedBall.trans
            (closedBall_subset_closedBall (by norm_num))) hw)
  by_cases hm : p ∈ φ₁ '' ball 0 2 ∪ φ₂ '' ball 0 2
  · rcases hm with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · have hv' := (mem_closedBall_or_mem_collarShell hv).resolve_left fun h1 =>
        hp (.inl ⟨v, h1, rfl⟩)
      exact ⟨φ₂ (sphereTurn v), union_comm (φ₁ '' _) _ ▸ key h.chart₂.1.injective h.disjoint.symm v
        hv' (mem_ball_zero_iff.1 hv), (h.turn v hv').symm⟩
    · have hv' := (mem_closedBall_or_mem_collarShell hv).resolve_left fun h1 =>
        hp (.inr ⟨v, h1, rfl⟩)
      refine ⟨φ₁ (sphereTurn v), key h.chart₁.1.injective h.disjoint v hv'
        (mem_ball_zero_iff.1 hv), ?_⟩
      rw [h.turn _ (Canon.sphereTurn_mem_collarShell hv'), Canon.sphereTurn_sphereTurn]
  · exact ⟨p, hm, rfl⟩

/-- Outside the balls of a cut of the proofs the two graphs agree up to a deformation of the
framings. -/
theorem isAlike_outside (h : M.IsSphereCut M' φ₁ φ₂ e t x P₁ P₂) (hW : W.IsReading M J)
    (hW' : W'.IsReading M' J') {f : W'.toBordismB.carrier → W.toBordismB.carrier}
    (hf : ∀ p, J' p ∉ φ₁ '' ball 0 2 ∪ φ₂ '' ball 0 2 →
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f p ∧
        W'.toBordismB.orientation.PreservesAt W.toBordismB.orientation f p ∧
          J ∘ f =ᶠ[𝓝 p] e ∘ J') :
    IsAlike (outside (𝓡∂ (2 + 1)) W'.graph.figure (J' ⁻¹' (φ₁ '' ball 0 2 ∪ φ₂ '' ball 0 2)) f)
      W.graph.figure := by
  have hB : (φ₁ '' ball 0 2 ∪ φ₂ '' ball 0 2)ᶜ ⊆ (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1)ᶜ :=
    compl_subset_compl.2 (union_subset_union (image_mono (closedBall_subset_ball (by norm_num)))
      (image_mono (closedBall_subset_ball (by norm_num))))
  have hpic := h.picture_image hB
  rw [image_compl_balls h] at hpic
  have he : ∀ p ∉ φ₁ '' ball 0 2 ∪ φ₂ '' ball 0 2,
      IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ e p := fun p hp =>
    h.exterior.isLocalDiffeomorphAt p (hB hp)
  have hsq : unitSquare = Icc (0 : ℝ × ℝ) 1 := (Icc_prod_eq (0 : ℝ × ℝ) 1).symm
  have hcoup : ∀ {u u' c c'}, IsSquareOf J u c → IsSquareOf J' u' c' →
      (∀ q ∈ Icc (0 : ℝ × ℝ) 1, M'.graph.coupon c' q ∉ φ₁ '' ball 0 2 ∪ φ₂ '' ball 0 2) →
      ((fun q : Icc (0 : ℝ × ℝ) 1 => M.graph.coupon c q, M.graph.label c) =
        (e ∘ fun q : Icc (0 : ℝ × ℝ) 1 => M'.graph.coupon c' q, M'.graph.label c')) →
      u.2 = u'.2 ∧ IsSameCoupon (f ∘ u'.1) u.1 := fun {u u' c c'} hu hu' hoff he =>
    isSameCoupon_of_squares hu hu' (congrArg Prod.snd he).symm fun q hq => by
      have h1 := hf (J'.symm (M'.graph.coupon c' q)) (by
        rw [J'.apply_symm_apply]
        exact hoff q hq)
      have h2 : J (f _) = e (J' _) := h1.2.2.self_of_nhds
      rw [h2, J'.apply_symm_apply]
      exact congrFun (congrArg Prod.fst he) ⟨q, hq⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z', ⟨hz', hp⟩, rfl⟩
    obtain ⟨w', hd', hb'⟩ := exists_mem_ribbons hW' hz'
    obtain ⟨z, hz, w, hzw, hb⟩ := exists_of_mem_ribbons hW
      ((congrArg RibbonPicture.ribbons hpic).subset ⟨_, ⟨hd', hp⟩, rfl⟩).1
      (((he _ hp).isInteriorPoint_iff (by simp)).1 (((J'.isLocalDiffeomorph
        z'.1).isInteriorPoint_iff (by simp)).1 (isInteriorPoint_of_mem_figure _ hz')))
    obtain ⟨ν, rfl, hν⟩ := exists_of_map_eq hz (hf _ hp).1 (hf _ hp).2.1
      ((he _ hp).mdifferentiableAt (by simp)) (hf _ hp).2.2 hb hb' hzw
    exact ⟨ν, hz, hν⟩
  · intro z hz
    obtain ⟨w, hd, hb⟩ := exists_mem_ribbons hW hz
    obtain ⟨d', ⟨hd', hp⟩, hdd'⟩ := (congrArg RibbonPicture.ribbons hpic).superset
      (show ribbonAt J z w ∈ ((RibbonPicture.ofGraph M.graph).restrict univ).ribbons from
        ⟨hd, mem_univ _⟩)
    have hi : (collarModel 2).IsInteriorPoint (e d'.framed.proj) := by
      have : e d'.framed.proj = J z.1 := congrArg (fun d => d.1.proj) hdd'
      rw [this]
      exact ((J.isLocalDiffeomorph z.1).isInteriorPoint_iff (by simp)).1
        (isInteriorPoint_of_mem_figure _ hz)
    obtain ⟨z', hz', w', rfl, hb'⟩ := exists_of_mem_ribbons hW' hd'
      (((he _ hp).isInteriorPoint_iff (by simp)).2 hi)
    obtain ⟨ν, rfl, hν⟩ := exists_of_map_eq hz (hf _ hp).1 (hf _ hp).2.1
      ((he _ hp).mdifferentiableAt (by simp)) (hf _ hp).2.2 hb hb' hdd'
    exact ⟨_, ⟨z', ⟨hz', hp⟩, rfl⟩, hν.symm⟩
  · rintro _ ⟨u', ⟨hu', hd⟩, rfl⟩
    obtain ⟨c', hc'⟩ := exists_coupon hW' hu'
    have hoff : ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
        M'.graph.coupon c' q ∉ φ₁ '' ball 0 2 ∪ φ₂ '' ball 0 2 := fun q hq hm => by
      obtain ⟨p, hp⟩ := hc'.1.range_eq.subset ⟨⟨q, hsq.superset hq⟩, rfl⟩
      exact disjoint_left.1 hd ⟨p, rfl⟩ (mem_preimage.2 (mem_of_eq_of_mem hp hm))
    obtain ⟨⟨c, hc⟩, -⟩ := (congrArg RibbonPicture.coupons hpic).subset
      ⟨_, ⟨⟨c', rfl⟩, 0, hoff 0 (left_mem_Icc.2 zero_le_one)⟩, rfl⟩
    obtain ⟨u, hu, hcu⟩ := exists_square hW c
    exact ⟨u, hu, hcoup hcu hc' hoff hc⟩
  · intro u hu
    obtain ⟨c, hc⟩ := exists_coupon hW hu
    obtain ⟨_, ⟨⟨c', rfl⟩, q, hq⟩, hcc⟩ := (congrArg RibbonPicture.coupons hpic).superset
      (show (fun q : Icc (0 : ℝ × ℝ) 1 => M.graph.coupon c q, M.graph.label c) ∈
        ((RibbonPicture.ofGraph M.graph).restrict univ).coupons from ⟨⟨c, rfl⟩, 0, mem_univ _⟩)
    obtain ⟨u', hu', hc'⟩ := exists_square hW' c'
    have hoff : ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
        M'.graph.coupon c' q ∉ φ₁ '' ball 0 2 ∪ φ₂ '' ball 0 2 := fun q' hq' hm => by
      have h1 := h.coupon_notMem_ball ⟨c', rfl⟩ ⟨q, hB hq⟩ ⟨q', hq'⟩
      have h2 := h.coupon_notMem_collar ⟨c', rfl⟩ ⟨q', hq'⟩
      rcases hm with ⟨v, hv, hvq⟩ | ⟨v, hv, hvq⟩
      · exact (mem_closedBall_or_mem_collarShell hv).elim (fun h => h1 (.inl ⟨v, h, hvq⟩))
          fun h => h2 (.inl ⟨v, h, hvq⟩)
      · exact (mem_closedBall_or_mem_collarShell hv).elim (fun h => h1 (.inr ⟨v, h, hvq⟩))
          fun h => h2 (.inr ⟨v, h, hvq⟩)
    refine ⟨_, ⟨u', ⟨hu', disjoint_left.2 ?_⟩, rfl⟩, hcoup hc hc' hoff hcc.symm⟩
    rintro _ ⟨p, rfl⟩ hp
    obtain ⟨q', hq'⟩ := hc'.1.range_eq.superset ⟨p, rfl⟩
    exact hoff q' (hsq.subset q'.2) (mem_of_eq_of_mem hq' hp)

/-- The classes of the two cobordisms agree outside the balls. -/
theorem exists_class (h : M.IsSphereCut M' φ₁ φ₂ e t x P₁ P₂) (hW : W.IsPlainReading M J)
    (hW' : W'.IsPlainReading M' J') {f : W'.toBordismB.carrier → W.toBordismB.carrier}
    (hf : ∀ p, J' p ∉ φ₁ '' ball 0 2 ∪ φ₂ '' ball 0 2 → J (f p) = e (J' p)) :
    ∃ c : relativeCohomology ℤ
        ↥(W'.graph.support ∪ J' ⁻¹' (φ₁ '' ball 0 2 ∪ φ₂ '' ball 0 2))ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' (W'.toBordismB.inEnd '' range S.base ∪
          W'.toBordismB.outEnd '' range S'.base)) 1,
      relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id c
        W'.cohomologyClass ∧
      relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f c
        W.cohomologyClass := by
  obtain ⟨g, hg, i, hi, hge, hii, hgi⟩ := h.exterior.exists_class
  obtain ⟨j, hj, hjJ, hω⟩ := hW.exists_complementMap
  obtain ⟨j', hj', hjJ', hω'⟩ := hW'.exists_complementMap
  let k : C(↥(W'.graph.support ∪ J' ⁻¹' (φ₁ '' ball 0 2 ∪ φ₂ '' ball 0 2))ᶜ,
      ↥(M'.graph.image ∪ (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1))ᶜ) :=
    ⟨fun p => ⟨J' p.1, fun hp => p.2 (hp.imp
      (fun h1 => (J'.injective.mem_set_image).1 (hW'.image ▸ h1))
      fun h1 => union_subset_union (image_mono (closedBall_subset_ball (by norm_num)))
        (image_mono (closedBall_subset_ball (by norm_num))) h1)⟩,
      (J'.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hk : MapsTo k (Subtype.val ⁻¹' (W'.toBordismB.inEnd '' range S.base ∪
      W'.toBordismB.outEnd '' range S'.base)) (Subtype.val ⁻¹' M'.basePoints) := by
    rintro p (⟨y, hy, hp⟩ | ⟨y, hy, hp⟩)
    exacts [.inl ⟨y, hy, (apply_inEnd hW' y).symm.trans (congrArg J' hp)⟩,
      .inr ⟨y, hy, (apply_outEnd hW' y).symm.trans (congrArg J' hp)⟩]
  refine ⟨_, ⟨(j'.comp i).comp k, hj'.comp (hi.comp hk), fun p => ?_, rfl⟩, (j.comp g).comp k,
    hj.comp (hg.comp hk), fun p => ?_, ?_⟩
  · refine J'.injective ((hjJ' _).trans ((hii _).trans ?_))
    rfl
  · refine J.injective ((hjJ _).trans ((hge _).trans (hf _ fun hp => p.2 (Or.inr hp)).symm))
  · refine (relativeCohomology.equivOther _).injective ?_
    rw [relativeCohomology.equivOther_map, relativeCohomology.equivOther_map,
      ← Canon.RelativeCohomologyOne.map_map k hk _ (hj.comp hg),
      ← Canon.RelativeCohomologyOne.map_map k hk _ (hj'.comp hi),
      ← Canon.RelativeCohomologyOne.map_map g hg j hj,
      ← Canon.RelativeCohomologyOne.map_map i hi j' hj']
    refine congrArg _ (neg_injective ?_)
    rw [← map_neg, ← map_neg, ← hω, ← hω', hgi]

/-- In a ball of a cut the graph is star-shaped. -/
theorem starConvex_ball (hW' : W'.IsPlainReading M' J') {φ : E3 → M'.Carrier} (hφ : Injective φ)
    {P : Canon.Skein.SpacePicture (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r))}
    (hP : ∀ v ∈ closedBall (0 : E3) 4, v ∈ P.points → ∀ s ∈ Icc (0 : ℝ) 1, s • v ∈ P.points)
    (hb : (RibbonPicture.ofGraph M'.graph).restrict (φ '' closedBall 0 4) =
      (P.map φ : RibbonPicture _ _ (collarModel 2) M'.Carrier)) {σ : E3 → E3}
    (hσ : ∀ v, ‖v‖ ≤ 6 / 5 → σ v = v) (b : Bool) :
    StarConvex ℝ 0 {v ∈ ball 0 1 | (J'.symm ∘ φ ∘ rescale b ∘ σ) v ∈ W'.graph.support} := by
  have h4 : ∀ v ∈ ball (0 : E3) 1, rescale b v ∈ closedBall (0 : E3) 4 := fun v hv => by
    rw [mem_closedBall_zero_iff, SphereSum.norm_rescale]
    linarith [mem_ball_zero_iff.1 hv]
  have key : ∀ v ∈ ball (0 : E3) 1, (J'.symm ∘ φ ∘ rescale b ∘ σ) v ∈ W'.graph.support ↔
      rescale b v ∈ P.points := fun v hv => by
    rw [← Canon.Skein.mem_image_iff_of_restrict hφ
      (RibbonPicture.restrict_image_of_subset hφ hb Subset.rfl) (h4 v hv), hW'.image, comp_apply,
      comp_apply, comp_apply, hσ v ((mem_ball_zero_iff.1 hv).le.trans (by norm_num))]
    exact (Set.ext_iff.1 (J'.toEquiv.image_eq_preimage_symm _) _).symm
  refine starConvex_zero_iff.2 fun v hv s h0 h1 => ?_
  have hs : s • v ∈ ball (0 : E3) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg v) h1).trans_lt (mem_ball_zero_iff.1 hv.1)
  exact ⟨hs, (key _ hs).2 (map_smul (rescale b) s v ▸ hP _ (h4 v hv.1) ((key v hv.1).1 hv.2) s
    ⟨h0, h1⟩)⟩

/-- **The cuts of the proofs are cuts**, between the cobordisms that they read. -/
theorem isCut_of_isSphereCut (h : M.IsSphereCut M' φ₁ φ₂ e t x P₁ P₂) (hW : W.IsReading M J)
    (hW' : W'.IsReading M' J') : IsCut W W' := by
  obtain ⟨σ, f, hg, hσ, hf⟩ := exists_isGluing h hW.toIsPlainReading hW'.toIsPlainReading
  have hi : ∀ (φ : E3 → M'.Carrier) b, (J'.symm ∘ φ ∘ rescale b ∘ σ) '' ball 0 1 =
      J' ⁻¹' (φ '' ball 0 2) := fun φ b => by
    have h1 : σ '' ball 0 1 = ball 0 1 := (EqOn.image_eq fun v hv =>
      hσ v ((mem_ball_zero_iff.1 hv).le.trans (by norm_num))).trans (image_id _)
    rw [image_comp, image_comp, image_comp, h1, SphereSum.image_rescale_ball, mul_one]
    exact J'.toEquiv.symm.image_eq_preimage_symm _
  have hK : (J'.symm ∘ φ₁ ∘ rescale false ∘ σ) '' ball 0 1 ∪
      (J'.symm ∘ φ₂ ∘ rescale true ∘ σ) '' ball 0 1 =
        J' ⁻¹' (φ₁ '' ball 0 2 ∪ φ₂ '' ball 0 2) := by
    rw [hi, hi, preimage_union]
  have hfar : ∀ {q : M'.Carrier}, q ∉ φ₁ '' ball 0 2 ∪ φ₂ '' ball 0 2 →
      q ∉ φ₁ '' closedBall 0 (5 / 3) ∪ φ₂ '' closedBall 0 (5 / 3) := fun hq hm =>
    hq (union_subset_union (image_mono (closedBall_subset_ball (by norm_num)))
      (image_mono (closedBall_subset_ball (by norm_num))) hm)
  have hJf : ∀ p, J' p ∉ φ₁ '' closedBall 0 (5 / 3) ∪ φ₂ '' closedBall 0 (5 / 3) →
      J (f p) = e (J' p) := fun p hp => by rw [hf p hp, J.apply_symm_apply]
  have hend : ∀ {q : M'.Carrier}, (collarModel 2).IsBoundaryPoint q →
      q ∉ φ₁ '' closedBall 0 (5 / 3) ∪ φ₂ '' closedBall 0 (5 / 3) := by
    rintro _ hq (⟨v, -, rfl⟩ | ⟨v, -, rfl⟩)
    exacts [(collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1
        (isInteriorPoint h.chart₁ v) hq,
      (collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1
        (isInteriorPoint h.chart₂ v) hq]
  refine ⟨_, _, f, hg, fun y => ?_, fun y => ?_,
    starConvex_ball hW'.toIsPlainReading h.chart₁.1.injective h.cap.star h.ball₁ hσ _,
    starConvex_ball hW'.toIsPlainReading h.chart₂.1.injective h.star h.ball₂ hσ _,
    hK ▸ isAlike_outside h hW hW' fun p hp => ?_,
    hK ▸ exists_class h hW.toIsPlainReading hW'.toIsPlainReading fun p hp => hJf p (hfar hp),
    hW.weight.symm.trans (h.exterior.weight.symm.trans hW'.weight)⟩
  · have h1 := apply_inEnd hW'.toIsPlainReading y
    rw [hf _ (h1 ▸ hend (M'.bordism.inFace_mem_boundary y)), h1, (h.exterior.inFace y).2,
      ← apply_inEnd hW.toIsPlainReading, J.symm_apply_apply]
  · have h1 := apply_outEnd hW'.toIsPlainReading y
    rw [hf _ (h1 ▸ hend (M'.bordism.outFace_mem_boundary y)), h1, (h.exterior.outFace y).2,
      ← apply_outEnd hW.toIsPlainReading, J.symm_apply_apply]
  · have hcen : ∀ (φ : E3 → M'.Carrier) b, (J'.symm ∘ φ ∘ rescale b ∘ σ) 0 = J'.symm (φ 0) :=
      fun φ b => by
        rw [comp_apply, comp_apply, comp_apply, hσ 0 (by norm_num), map_zero]
    have hp0 : p ∈ ({(J'.symm ∘ φ₁ ∘ rescale false ∘ σ) 0,
        (J'.symm ∘ φ₂ ∘ rescale true ∘ σ) 0}ᶜ : Set W'.toBordismB.carrier) := by
      rw [hcen, hcen]
      rintro (rfl | rfl) <;> rw [J'.apply_symm_apply] at hp
      exacts [hp (.inl ⟨0, by simp, rfl⟩), hp (.inr ⟨0, by simp, rfl⟩)]
    refine ⟨(hg.2.2.2.1 ⟨p, hp0⟩).mdifferentiableAt (by simp), hg.2.2.2.2.1 p hp0, ?_⟩
    have hcl : IsClosed (J' ⁻¹' (φ₁ '' closedBall 0 (5 / 3) ∪ φ₂ '' closedBall 0 (5 / 3))) :=
      ((((isCompact_closedBall _ _).image h.chart₁.2.1.continuous).union
        ((isCompact_closedBall _ _).image h.chart₂.2.1.continuous)).isClosed).preimage J'.continuous
    exact Filter.eventually_of_mem (hcl.isOpen_compl.mem_nhds (hfar hp)) fun q hq => hJf q hq

/-- A framing can be deformed into itself. -/
theorem isDeformable_self {T ν : EuclideanSpace ℝ (Fin (2 + 1))}
    (h : LinearIndependent ℝ ![T, ν]) : IsDeformable T ν ν := fun u _ => by
  rwa [← add_smul, sub_add_cancel, one_smul]

/-- Figures which are the same are alike. -/
theorem isAlike_of_isSame {B : BordismB S.surface S'.surface} {F : ManifoldFigure r B.carrier}
    {T : CobordismGraph (S := S) (S' := S') B} (h : F.IsSame T.figure) : IsAlike F T.figure := by
  have key : RibbonsLie T.figure.1 T.figure.1 := fun z hz =>
    ⟨z.2.2.1, hz, isDeformable_self (T.linearIndependent_of_mem_figure hz)⟩
  exact ⟨h.1 ▸ key, h.1 ▸ key, h.2⟩

/-- In a ball where it is a straight arc a graph is star-shaped. -/
theorem starConvex_of_isArc {B : BordismB S.surface S'.surface}
    (T : CobordismGraph (S := S) (S' := S') B) {i : E3 → B.carrier}
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ i) (hinj : Injective i)
    {X : Option (WeightModuleB r)} {p v : E3} (h : IsArc i T.figure X p v) :
    StarConvex ℝ 0 {x ∈ ball 0 1 | i x ∈ T.support} := by
  have hend : ∀ x, i x ∉ range (Sum.elim B.inEnd B.outEnd) := fun x hx =>
    (𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1
      (((hi x).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint)
      (B.range_sumElim_ends.subset hx)
  have key : ∀ x, i x ∈ T.support ↔ ∃ Y ∈ X, ∃ t : ℝ, x = t • p := fun x => by
    rw [T.support_eq]
    constructor
    · rintro (((⟨z, hz, hzx⟩ | hx) | ⟨y, -, hy⟩) | ⟨y, -, hy⟩)
      · obtain ⟨_, ⟨Y, hY, t, _, _, _, _, _, rfl⟩, hz'⟩ := h.1.subset ⟨hz, x, hzx.symm⟩
        exact ⟨Y, hY, t, hinj (hzx.symm.trans (congrArg Sigma.fst hz').symm)⟩
      · obtain ⟨w, hw, hx⟩ := mem_iUnion₂.1 hx
        exact (disjoint_left.1 (h.2 w hw) hx ⟨x, rfl⟩).elim
      · exact (hend x ⟨.inl y, hy⟩).elim
      · exact (hend x ⟨.inr y, hy⟩).elim
    · rintro ⟨Y, hY, t, rfl⟩
      exact .inl (.inl (.inl ⟨_, (h.1.superset ⟨_, ⟨Y, hY, t, 1, one_pos, 1, one_pos, 0, rfl⟩,
        rfl⟩).1, rfl⟩))
  refine starConvex_zero_iff.2 fun x hx s h0 h1 => ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg x) h1).trans_lt (mem_ball_zero_iff.1 hx.1)
  · obtain ⟨Y, hY, t, ht⟩ := (key x).1 hx.2
    exact (key _).2 ⟨Y, hY, s * t, ht ▸ smul_smul s t p⟩

/-- **The official cuts are cuts.** -/
theorem isCut_of_official {α : ℂ} (h : Published5.DecoratedCobordism.IsSphereCut α W W') :
    IsCut W W' := by
  obtain ⟨i₁, i₂, f, p, v, hg, hcol, h₁, h₂, hF, hc, hw⟩ := h
  have h0 : Manifold.halfLineMk 0 = 0 :=
    Manifold.halfLine_ext (Manifold.halfLineCoord_mk_of_nonneg le_rfl)
  have hcol' := hcol.self_of_nhds
  rw [← h0] at hcol'
  exact ⟨i₁, i₂, f, hg, hcol'.1, hcol'.2,
    starConvex_of_isArc _ hg.1.1 hg.1.2.1 h₁, starConvex_of_isArc _ hg.2.1.1 hg.2.1.2.1 h₂,
    isAlike_of_isSame hF, hc, hw⟩

end Links5.SphereCut
