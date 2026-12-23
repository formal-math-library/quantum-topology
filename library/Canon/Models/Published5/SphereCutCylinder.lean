/-
The cylinder over the 2-sphere with two marked points, cut to two balls.
-/
import Canon.Lemmas.CGP.CylinderComposition
import Canon.Lemmas.CGP.CylinderSupport
import Canon.Lemmas.CGP.EmptyEndChange
import Canon.Lemmas.CGP.SumCylinder
import Canon.Lemmas.CGP.UnitBall.Witness
import Canon.Lemmas.Published5.SphereCutUnion
import Canon.Models.Published5.CylinderBallsFigure

/-!
# Cutting the cylinder over the sphere with two marked points

The cylinder over the 2-sphere with two marked points of opposite signs is cut, along the middle
sphere, to two balls which contain one unknotted arc each.
-/

open AlgebraicTopology BordismB CGP CGP.UnitBall Filter Metric Published5.IsSphereSum
open Published5.CylinderBalls Published5.UnknotBalls QuantumGroup.UnrolledSl2 Set
open Published5.DecoratedCobordism
  (IsSphereCut eventually_apply_zero_lt isSphereCut_of_isDisjointUnion)
open scoped ContDiff Manifold Topology

noncomputable section

namespace Published5.CylinderBalls

variable {r : ℕ} [NeZero r] (B : UnitBall.Model)

/-- The class zero is pulled back to the class zero. -/
theorem isPullbackOn_zero {R : Type} [CommRing R]
    {X Y A : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup A] [Module R A] {k : ℕ}
    {P : Set X} {Q : Set Y} {S : Set ↥Pᶜ} {T : Set ↥Qᶜ} {f : X → Y} (hf : ContinuousOn f Pᶜ)
    (hfQ : ∀ x ∉ P, f x ∉ Q) (hfT : ∀ x : ↥Pᶜ, x ∈ S → (⟨f x, hfQ x x.2⟩ : ↥Qᶜ) ∈ T) :
    relativeCohomology.IsPullbackOn R A k f (0 : relativeCohomology R ↥Pᶜ A S k)
      (0 : relativeCohomology R ↥Qᶜ A T k) :=
  ⟨⟨fun x => ⟨f x, hfQ x x.2⟩, (continuousOn_iff_continuous_domRestrict.1 hf).subtype_mk _⟩,
    fun x hx => hfT x hx, fun _ => rfl, map_zero _⟩

/-- The graph of the unit ball read backwards (`false`) and of the unit ball (`true`). -/
def ballFigure (r : ℕ) [NeZero r] : Bool → ManifoldFigure r B.W.carrier
  | false => (B.coGraph r).figure
  | true => (B.graph r).figure

theorem image_ballFigure (b : Bool) : (fun z => (B.ι z.1,
    mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι z.1 z.2.1,
    mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι z.1 z.2.2.1, z.2.2.2)) '' (ballFigure B r b).1 =
      {z | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ γ : ℝ,
        z = ((((if b then -1 else 1) * (2 * s - 1), 0, 0) : ℝ × ℝ × ℝ),
          α • (((if b then -1 else 1) * 2, 0, 0) : ℝ × ℝ × ℝ),
          β • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + γ • (((if b then -1 else 1) * 2, 0, 0) : ℝ × ℝ × ℝ),
          typicalModule r 0)} := by
  cases b
  · exact (B.image_figure_coGraph (r := r)).1.trans (by simp)
  · have h := congrArg Prod.fst (B.image_figure_graph (r := r))
    simp only [deriv_diameter] at h
    simpa [ballFigure] using h

/-- The arc of the ball is a diameter. -/
theorem fst_ballFigure (b : Bool) : (ballFigure B r b).1 = move (𝓡∂ (2 + 1)) (𝓡 3) (point B)
    (ribbon (typicalModule r 0) ((if b then -1 else 1 : ℝ) • EuclideanSpace.single 0 1)
      (Ioo (-1) 1)) :=
  eq_move_point_ribbon B (by cases b <;> simp) (image_ballFigure B b)

theorem snd_ballFigure (b : Bool) : (ballFigure B r b).2 = ∅ := by
  cases b
  · exact (B.image_figure_coGraph (r := r)).2
  · exact image_eq_empty.1 (congrArg Prod.snd (B.image_figure_graph (r := r)))

theorem isArc_ballFigure (b : Bool) : IsArc (ballChart B) (ballFigure B r b)
    (some (typicalModule r 0)) ((if b then -1 else 1 : ℝ) • EuclideanSpace.single 0 1)
      (-EuclideanSpace.single 1 1) :=
  isArc_ballChart B (by cases b <;> simp) (fst_ballFigure B b) (snd_ballFigure B b)

/-- The cylinder over the sphere with two marked points is cut along the middle sphere to two balls
with an unknotted arc. -/
theorem isSphereCut_mappingCylinder (hr : Odd r) {m n : ℤ} (hmn : m + n = 0)
    {f : ((CGP.sphere r 0).sum (DecoratedSurface.empty r)).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      ((DecoratedSurface.empty r).sum (CGP.sphere r 0)).surface.carrier}
    (hf : ∀ x, f (Sum.inl x) = Sum.inr x)
    {M M' : DecoratedCobordism ((CGP.sphere r 0).sum (DecoratedSurface.empty r))
      ((DecoratedSurface.empty r).sum (CGP.sphere r 0))} (hM : M.IsMappingCylinder f)
    (hM' : (B.coCobordism r hr m).IsDisjointUnion (B.cobordism r n) M') :
    IsSphereCut 0 M M' := by
  obtain ⟨ψ, hψ, hfig, hcl, hw⟩ := hM
  set g := (DecoratedSurface.empty r).inrEmpty (CGP.sphere r 0) with hg
  set χ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡 2)⟯
      (Icc (0 : ℝ) 1 × (ClosedOrientedManifold.sphere 2).carrier) :=
    ψ.trans ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr g.symm) with hχ
  have hχs : ∀ a x, χ.symm (a, x) = ψ.symm (a, Sum.inr x) := fun a x => rfl
  obtain ⟨ho, ε, hε, hin, hout⟩ := id hψ
  -- the collars
  have hval : ∀ u : EuclideanHalfSpace 1, u.1 0 < 1 / 8 → radialHeight (1 - u.1 0) =
      u.1 0 / (1 + 2 * u.1 0) := fun u hu => by
    rw [radialHeight_of_ge (by linarith)]
    congr 1 <;> ring
  have hmem : ∀ u : EuclideanHalfSpace 1, u.1 0 < 1 / 8 → ∀ b, height b (1 - u.1 0) ∈ Icc 0 1 :=
    fun u hu b => height_mem_Icc (by linarith) (sub_le_self _ u.2)
  have hcol₁ : ∀ u : EuclideanHalfSpace 1, u.1 0 < 1 / 8 → u.1 0 < ε → ∀ x,
      embed B χ false (B.W.outCollar (u, x)) = M.toBordismB.inCollar (u, Sum.inl x) := by
    intro u hu hu' x
    rw [← point_polarMap B hu x]
    refine (embed_polar B χ false (p := (u, x)) (by linarith)).trans ?_
    rw [hχs]
    refine ψ.injective ((ψ.apply_symm_apply _).trans ?_)
    obtain ⟨h1, h2⟩ := hin (u, Sum.inl x) hu'
    exact Prod.ext (Subtype.ext ((congrArg Subtype.val (projIcc_of_mem zero_le_one
      (hmem u hu false))).trans ((hval u hu).trans h1.symm))) ((hf x).symm.trans h2.symm)
  have hcol₂ : ∀ u : EuclideanHalfSpace 1, u.1 0 < 1 / 8 → u.1 0 < ε → ∀ x,
      embed B χ true (B.W.outCollar (u, x)) = M.toBordismB.outCollar (u, Sum.inr x) := by
    intro u hu hu' x
    rw [← point_polarMap B hu x]
    refine (embed_polar B χ true (p := (u, x)) (by linarith)).trans ?_
    rw [hχs]
    refine ψ.injective ((ψ.apply_symm_apply _).trans ?_)
    obtain ⟨h1, h2⟩ := hout (u, Sum.inr x) hu'
    exact Prod.ext (Subtype.ext ((congrArg Subtype.val (projIcc_of_mem zero_le_one
      (hmem u hu true))).trans ((congrArg (1 - ·) (hval u hu)).trans h1.symm))) h2.symm
  have hnear := (eventually_apply_zero_lt (ε := 1 / 8) (by norm_num)).and
    (eventually_apply_zero_lt hε)
  -- the orientation of the two balls
  have hu₀ : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hcoord : coord B (B.W.outCollar (Manifold.halfLineMk 0, leftPole)) ≠ 0 := by
    rw [← point_polarMap B (by rw [hu₀]; norm_num) leftPole]
    show coord B (polar B (Manifold.halfLineMk 0, leftPole)) ≠ 0
    rw [coord_polar B (by rw [hu₀]; exact one_pos), ← norm_ne_zero_iff,
      norm_polarMap (by rw [hu₀]; exact one_pos), hu₀]
    norm_num
  have hor : ∀ b {o : Manifold.Orientation (𝓡∂ (2 + 1)) M.toBordismB.carrier}
      (K : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier → M.toBordismB.carrier),
      (halfLine.prod (ClosedOrientedManifold.sphere 2).orientation).Preserves o K →
      (∀ u : EuclideanHalfSpace 1, u.1 0 < 1 / 8 → u.1 0 < ε → ∀ x,
        embed B χ b (B.W.outCollar (u, x)) = K (u, x)) →
      (-B.W.orientation).PreservesAt o (embed B χ b)
        (B.W.outCollar (Manifold.halfLineMk 0, leftPole)) := by
    intro b o K hK hKb
    refine Manifold.Orientation.PreservesAt.of_comp_right (B.W.reverses_outCollar _)
      ((hK _).congr_of_eventuallyEq ?_)
      ((isLocalDiffeomorphAt_embed B χ b hcoord).mdifferentiableAt (by simp))
      ((B.W.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp))
    have hc : Continuous fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
        q.1.1 0 := Manifold.continuous_halfLineCoord.comp continuous_fst
    refine eventually_of_mem ((isOpen_lt hc continuous_const).mem_nhds
      (x := (Manifold.halfLineMk 0, leftPole))
      (show _ < min (1 / 8) ε by rw [hu₀]; exact lt_min (by norm_num) hε)) fun q hq => ?_
    exact (hKb q.1 (lt_of_lt_of_le hq (min_le_left _ _)) (lt_of_lt_of_le hq (min_le_right _ _))
      q.2).symm
  -- the classes are zero
  have hS0 : ((DecoratedSurface.empty r).sum (CGP.sphere r 0)).cohomologyClass = 0 := by
    obtain ⟨ι, hι, -, h⟩ := DecoratedSurface.isPullbackOn_emptySum (CGP.sphere r 0)
    rw [Model.sphere_cohomologyClass_eq_zero hr, map_zero] at h
    exact h.symm
  have hM0 : M.cohomologyClass = 0 := by
    obtain ⟨ι, hι, -, h⟩ := hcl
    rw [hS0, map_zero] at h
    exact h.symm
  have hmarks : f '' (MarkedPoint.pt '' ((CGP.sphere r 0).sum (DecoratedSurface.empty r)).marks) =
      MarkedPoint.pt '' ((DecoratedSurface.empty r).sum (CGP.sphere r 0)).marks := by
    ext y
    obtain y | y := y
    · exact isEmptyElim y
    constructor
    · rintro ⟨x | x, hx, hxy⟩
      · rw [hf] at hxy
        obtain rfl := Sum.inr_injective hxy
        exact (DecoratedSurface.inr_mem_pt_sumMarks _ _ _).2
          ((DecoratedSurface.inl_mem_pt_sumMarks _ _ _).1 hx)
      · exact isEmptyElim x
    · exact fun hy => ⟨Sum.inl y, (DecoratedSurface.inl_mem_pt_sumMarks _ _ _).2
        ((DecoratedSurface.inr_mem_pt_sumMarks _ _ _).1 hy), hf y⟩
  have hclass : ∀ b, ContinuousOn (embed B χ b) (ballChart B '' ball 0 1)ᶜ ∧
      ∀ x ∉ (B.graph r).support ∪ ballChart B '' ball 0 1, embed B χ b x ∉ M.graph.support := by
    intro b
    have h0 : ∀ x ∉ ballChart B '' ball 0 1, coord B x ≠ 0 := fun x hx =>
      (compl_ballChart_zero B).subset fun h => hx ⟨0, mem_ball_self one_pos, h.symm⟩
    refine ⟨fun x hx => (isLocalDiffeomorphAt_embed B χ b
      (h0 x hx)).contMDiffAt.continuousAt.continuousWithinAt, fun x hx h => hx (Or.inl ?_)⟩
    have hx0 := h0 x fun h => hx (Or.inr h)
    rw [DecoratedCobordism.mem_support_iff_of_isCylinderMap hψ hfig hmarks] at h
    have h1 : (ψ (embed B χ b x)).2 = Sum.inr (dir (coord B x)) :=
      congrArg Prod.snd (ψ.apply_symm_apply _)
    rw [h1] at h
    obtain ⟨q, hq, hqx⟩ := (DecoratedSurface.inr_mem_pt_sumMarks _ _ _).1 h
    have h2 : coord B x = ‖coord B x‖ • q.pt.1 := by
      rw [hqx, coe_dir hx0, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx0), one_smul]
    have h3 : q.pt.1 1 = 0 ∧ q.pt.1 2 = 0 := by
      rw [marks_sphere_zero] at hq
      rcases hq with rfl | rfl
      · constructor <;> simp [sphereLeftMark, sphereMark, leftPole]
      · constructor <;> simp [sphereRightMark, sphereMark, rightPole]
    rw [B.mem_support_graph_iff, ← Skein.coords3_ofCoords3 (B.ι x)]
    show (Knot.coords3 (coord B x)).2.1 = 0 ∧ (Knot.coords3 (coord B x)).2.2 = 0
    rw [h2]
    simp [Knot.coords3_apply, h3.1, h3.2]
  refine isSphereCut_of_isDisjointUnion hM' (i₁ := ballChart B) (i₂ := ballChart B)
    (j₁ := embed B χ false) (j₂ := embed B χ true) (p := EuclideanSpace.single 0 1)
    (v := -EuclideanSpace.single 1 1) (isGluing_embed B χ ?_ ?_)
    (hnear.mono fun u hu => ⟨hcol₁ u hu.1 hu.2, fun x => isEmptyElim x⟩)
    (hnear.mono fun u hu => ⟨fun x => isEmptyElim x, hcol₂ u hu.1 hu.2⟩) ?_ ?_ ?_ ?_ ?_
    (hw.trans hmn.symm)
  · refine ⟨_, hcoord, hor false (M.toBordismB.inCollar ∘ Prod.map id Sum.inl) (fun p => ?_) hcol₁⟩
    exact (M.toBordismB.preserves_inCollar _).comp
      ((Manifold.Orientation.preservesAt_id _ _).prodMap (Manifold.Orientation.preserves_inl _ _ _)
        mdifferentiableAt_id ((ContMDiff.inl (n := 1)).mdifferentiable (by simp) _))
      ((M.toBordismB.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMap ((ContMDiff.inl (n := 1)).mdifferentiable (by simp) _))
  · have h := hor true (o := -M.toBordismB.orientation)
      (M.toBordismB.outCollar ∘ Prod.map id Sum.inr) (fun p => ?_) hcol₂
    · have h' := h.neg
      rw [Manifold.Orientation.neg_neg, Manifold.Orientation.neg_neg] at h'
      exact ⟨_, hcoord, h'⟩
    exact (M.toBordismB.reverses_outCollar _).comp
      ((Manifold.Orientation.preservesAt_id _ _).prodMap (Manifold.Orientation.preserves_inr _ _ _)
        mdifferentiableAt_id ((ContMDiff.inr (n := 1)).mdifferentiable (by simp) _))
      ((M.toBordismB.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMap ((ContMDiff.inr (n := 1)).mdifferentiable (by simp) _))
  · have h := isArc_ballFigure (r := r) B false
    rwa [if_neg Bool.false_ne_true, one_smul] at h
  · have h := isArc_ballFigure (r := r) B true
    rwa [if_pos rfl, neg_one_smul] at h
  · refine ManifoldFigure.IsSame.of_eq ((outside_sup_outside B χ (F := ballFigure B r)
      (fst_ballFigure B) (snd_ballFigure B)).trans ?_)
    rw [hfig]
    refine verticalFigure_map_image_marks g (DecoratedSurface.map_inrEmpty_marks _ _)
      (fun t x => ψ.symm (projIcc 0 1 zero_le_one t, x)) fun t ht y => ?_
    exact ((ψ.symm.contMDiff.contMDiffAt).comp y ((contMDiffAt_projIcc_prodMk ht y).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id))).mdifferentiableAt (by simp)
  · obtain ⟨h1, h2⟩ := hclass false
    refine ⟨0, isPullbackOn_zero continuous_id.continuousOn
      (fun x hx h => hx (Or.inl h)) fun x hx => hx,
      hM0 ▸ isPullbackOn_zero (h1.mono fun x hx h => hx (Or.inr h))
        (fun x hx => h2 x (B.support_coGraph (r := r) ▸ hx)) ?_⟩
    rintro ⟨_, hx⟩ (⟨y, hy, rfl⟩ | ⟨y, -⟩)
    · exact Or.inl ⟨Sum.inl y, (DecoratedSurface.inl_mem_range_sumBase _ _ _).2 hy,
        (hcol₁ _ (by rw [hu₀]; norm_num) (by rwa [hu₀]) y).symm⟩
    · exact isEmptyElim y
  · obtain ⟨h1, h2⟩ := hclass true
    have hB0 : (B.cobordism r n).cohomologyClass = 0 := B.cohomologyClass_eq_zero hr
    refine ⟨0, hB0 ▸ isPullbackOn_zero continuous_id.continuousOn
      (fun x hx h => hx (Or.inl h)) fun x hx => hx,
      hM0 ▸ isPullbackOn_zero (h1.mono fun x hx h => hx (Or.inr h)) h2 ?_⟩
    rintro ⟨_, hx⟩ (⟨y, -⟩ | ⟨y, hy, rfl⟩)
    · exact isEmptyElim y
    · exact Or.inr ⟨Sum.inr y, (DecoratedSurface.inr_mem_range_sumBase _ _ _).2 hy,
        (hcol₂ _ (by rw [hu₀]; norm_num) (by rwa [hu₀]) y).symm⟩

end Published5.CylinderBalls
