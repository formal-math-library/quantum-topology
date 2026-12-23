/-
The vectors of the cobordisms of the disc without insertions.
-/
import Canon.DefectTQFT.FRS.Witnesses.DiscDouble
import Canon.Lemmas.CGP.UnitBall.ModelHalves
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereDrawing
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereVector

/-!
# The correlator of the disc without insertions

The unit ball is the connecting manifold of the disc, and a network in a chart of the disc is drawn
in it.  The ball closes to the 3-sphere, so the vector of the drawing is the vector of the ball
without graph times the value of the drawing.

## Main definitions

* `FurtherTheory.FRSCorrelator.plainDouble`: the double of the disc.
* `FurtherTheory.FRSCorrelator.discChart`: a ball of the unit ball over a chart of the disc.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Set Function DGGPR BordismB TensorCat
open AlgebraicTopology RibbonGraphB DefectTQFT DefectTQFT.FRS DefectTQFT.FRS.DiscWitness
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

section Double

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

/-- A round sphere without marked points is the double of the disc without insertions. -/
def plainDouble (M : Mod C A) : Double (plainDisc (k := k) M) where
  height := discHeight
  isBoundaryDefining := isBoundaryDefining_discHeight
  surface := BareSphere.unmarked
  incl := discIncl
  contMDiff_incl := contMDiff_discIncl
  injective_incl := injective_discIncl
  injective_mfderiv_incl := injective_mfderiv_discIncl
  range_incl := range_discIncl
  upper_orientation := upper_orientation_disc
  lower_orientation := lower_orientation_disc
  lagrangian_eq := by
    have h : Subsingleton (singularCohomologyB ℝ RoundSphere.S2 ℝ 1) :=
      subsingleton_singularCohomology_one_sphere ℝ ℝ (le_refl 2)
    exact SetLike.ext fun a => iff_of_true ((h.elim a 0) ▸ zero_mem _) ((h.elim a 0) ▸ zero_mem _)
  marks_bulk b := b.elim
  marks_bulk_opposite b := b.elim
  marks_bdry b := b.elim
  marks_over _ h := absurd h (notMem_empty _)

/-- The unit ball is the connecting manifold of the disc without insertions. -/
theorem isConnectingManifold_plainBall (M : Mod C A) (B : CGP.UnitBall.Model) :
    (plainDouble (k := k) M).IsConnectingManifold B.W (ballToSolid B) := by
  have h := isConnectingManifold_ball (k := k) (φ := (0 : bulkFields k A (𝟙_ C) (𝟙_ C)))
    (ψ := (0 : boundaryFields k M M (𝟙_ C))) (ψ' := (0 : boundaryFields k M M (𝟙_ C))) B
  exact ⟨h.contMDiff, h.injective, h.preserves, h.range_eq, h.outEnd⟩

end Double

section Chart

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {M : Mod C A}
  {Γ : ColumnChart (plainDisc (k := k) M)} {δ : ℝ}

/-- Space over a chart of the disc, inside the unit ball. -/
def discDomain (Γ : ColumnChart (plainDisc (k := k) M)) (δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.2 ∈ Γ.dom ∧ (spaceMap Γ δ p).2 ^ 2 < discHeight (spaceMap Γ δ p).1}

/-- A chart of the unit ball over a chart of the disc. -/
def discChart (B : CGP.UnitBall.Model) (Γ : ColumnChart (plainDisc (k := k) M)) (δ : ℝ)
    (p : ℝ × ℝ × ℝ) : B.W.carrier :=
  B.σ (toSpace (spaceMap Γ δ p))

/-- A point of the disc times the line in coordinates. -/
theorem sq_toSpace (p : Disc × ℝ) : (toSpace p).1 ^ 2 + (toSpace p).2.1 ^ 2 + (toSpace p).2.2 ^ 2 =
    1 - discHeight p.1 + p.2 ^ 2 := by
  have hp : ‖p.1.val‖ ^ 2 = p.1.val 0 ^ 2 + p.1.val 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  simp only [toSpace, discHeight, hp]
  ring

theorem injective_toSpace : Function.Injective toSpace := fun p q h => by
  obtain ⟨h1, h2, h3⟩ := by simpa [toSpace, Prod.ext_iff] using h
  exact Prod.ext (Manifold.ClosedBall.ext (PiLp.ext fun i => by fin_cases i <;> assumption)) h3

omit [RightRigidCategory C] in
theorem contMDiffOn_spaceMap {X : WorldSheet k A} {Γ : ColumnChart X} : ContMDiffOn
    𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (spaceMap Γ δ) {p | p.2 ∈ Γ.dom} :=
  (Γ.contMDiffOn.comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp).prodMk
    (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => δ * (2 * p.1 - 1)).contMDiff.contMDiffOn

omit [RightRigidCategory C] in
theorem isOpen_discDomain : IsOpen (discDomain Γ δ) :=
  (contMDiffOn_spaceMap (Γ := Γ) (δ := δ)).continuousOn.isOpen_inter_preimage
    (Γ.isOpen_dom.preimage continuous_snd)
    (isOpen_lt (continuous_snd.pow 2) (contMDiff_discHeight.continuous.comp continuous_fst))

omit [RightRigidCategory C] in
theorem toSpace_mem_ball {p : ℝ × ℝ × ℝ} (hp : p ∈ discDomain Γ δ) :
    (toSpace (spaceMap Γ δ p)).1 ^ 2 + (toSpace (spaceMap Γ δ p)).2.1 ^ 2 +
      (toSpace (spaceMap Γ δ p)).2.2 ^ 2 < 1 :=
  (sq_toSpace _).trans_lt (by linarith [hp.2])

variable {B : CGP.UnitBall.Model}

omit [RightRigidCategory C] in
theorem ballToSolid_discChart {p : ℝ × ℝ × ℝ} (hp : p ∈ discDomain Γ δ) :
    ballToSolid B (discChart B Γ δ p) = spaceMap Γ δ p :=
  injective_toSpace ((toSpace_ballToSolid B _).trans (B.ι_σ (toSpace_mem_ball hp).le))

omit [RightRigidCategory C] in
theorem contMDiffOn_discChart :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (discChart B Γ δ) (discDomain Γ δ) :=
  B.contMDiffOn_σ.comp (contMDiff_toSpace.comp_contMDiffOn
    (contMDiffOn_spaceMap.mono fun _ hp => hp.1)) fun _ hp => toSpace_mem_ball hp

omit [RightRigidCategory C] in
theorem injOn_discChart (hδ : 0 < δ) : InjOn (discChart B Γ δ) (discDomain Γ δ) :=
  fun p hp q hq e => by
  have h := (ballToSolid_discChart hp).symm.trans ((congrArg (ballToSolid B) e).trans
    (ballToSolid_discChart hq))
  have h2 := mul_left_cancel₀ hδ.ne' (congrArg Prod.snd h : δ * (2 * p.1 - 1) = δ * (2 * q.1 - 1))
  exact Prod.ext (by linarith) (Γ.injOn hp.1 hq.1 (congrArg Prod.fst h))

omit [RightRigidCategory C] in
theorem preservesAt_discChart (hδ : 0 < δ) {p : ℝ × ℝ × ℝ} (hp : p ∈ discDomain Γ δ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      B.W.orientation (discChart B Γ δ) p := by
  have hs := (contMDiffOn_discChart (B := B)).contMDiffAt (isOpen_discDomain.mem_nhds hp)
  refine Manifold.Orientation.PreservesAt.of_comp_left
    ((isConnectingManifold_plainBall (k := k) M B).preserves _) ?_
    ((contMDiff_ballToSolid B).mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  exact (preservesAt_spaceMap hδ hp.1).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_discDomain.mem_nhds hp) fun q hq =>
      (ballToSolid_discChart hq).symm)

omit [RightRigidCategory C] in
/-- The chart misses the boundary of the ball. -/
theorem discChart_ne_outEnd {p : ℝ × ℝ × ℝ} (hp : p ∈ discDomain Γ δ) (y) :
    discChart B Γ δ p ≠ B.W.outEnd y := fun e => by
  have h := (ballToSolid_discChart hp).symm.trans ((congrArg (ballToSolid B) e).trans
    ((isConnectingManifold_plainBall (k := k) M B).outEnd y))
  have h1 : discIncl y ∈ range discIncl := mem_range_self y
  rw [range_discIncl, mem_ofPred_eq] at h1
  have h2 := hp.2
  rw [h] at h2
  exact h2.ne h1

omit [RightRigidCategory C] in
theorem discHeight_chart_pos (Γ : ColumnChart (plainDisc (k := k) M)) {q : ℝ × ℝ}
    (hq : q ∈ Γ.dom) : 0 < discHeight (Γ q) :=
  (isBoundaryDefining_discHeight.nonneg _).lt_of_ne' fun h =>
    disjoint_left.1 ModelWithCorners.disjoint_interior_boundary (Γ.mapsTo_interior hq)
      ((isBoundaryDefining_discHeight.eq_zero_iff _).1 h)

omit [RightRigidCategory C] in
/-- Over a thin slab the chart is defined on the closed cube. -/
theorem exists_cube_subset_discDomain (Γ : ColumnChart (plainDisc (k := k) M)) :
    ∃ δ : ℝ, 0 < δ ∧ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ discDomain Γ δ := by
  have hd : unitSquare ⊆ Γ.dom := fun q hq => Γ.rect_subset (unitSquare_subset_columnRect hq)
  have hc : ContinuousOn (fun q => discHeight (Γ q)) unitSquare :=
    contMDiff_discHeight.continuous.comp_continuousOn (Γ.contMDiffOn.continuousOn.mono hd)
  obtain ⟨q, hq, hmin⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_isMinOn
    ⟨(0, 0), by simp⟩ hc
  have h0 := discHeight_chart_pos Γ (hd hq)
  have h1 : discHeight (Γ q) ≤ 1 := sub_le_self _ (sq_nonneg _)
  refine ⟨discHeight (Γ q) / 2, by positivity, fun p hp => ⟨hd hp.2, lt_of_lt_of_le ?_ (hmin hp.2)⟩⟩
  have h2 : (2 * p.1 - 1) ^ 2 ≤ 1 := by nlinarith [hp.1.1, hp.1.2]
  calc (discHeight (Γ q) / 2 * (2 * p.1 - 1)) ^ 2
      = (discHeight (Γ q) / 2) ^ 2 * (2 * p.1 - 1) ^ 2 := mul_pow ..
    _ ≤ (discHeight (Γ q) / 2) ^ 2 := mul_le_of_le_one_right (sq_nonneg _) h2
    _ < discHeight (Γ q) := by nlinarith

variable (hcube : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ discDomain Γ δ) (hδ : 0 < δ)

/-- A closed diagram in the unit ball, over a chart of the disc. -/
def discGraph (B : CGP.UnitBall.Model) (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    DecoratedCobordism DecoratedSurface.empty (plainDouble (k := k) M).surface :=
  ⟨B.W, chartGraph rfl rfl Λ isOpen_discDomain hcube contMDiffOn_discChart (injOn_discChart hδ)
    fun _ hp => preservesAt_discChart hδ hp, 0⟩

theorem figure_discGraph (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    (discGraph hcube hδ B Λ).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) (discChart B Γ δ) Λ.figure :=
  figure_chartGraph rfl rfl isOpen_discDomain hcube contMDiffOn_discChart (injOn_discChart hδ)
    fun _ hp => preservesAt_discChart hδ hp

/-- A network of the disc is read from its drawing in the unit ball. -/
theorem readFigure_discGraph {N : Network (plainDisc (k := k) M)}
    (h : IsStripPart Γ N (n := 0) (m := 0) Fin.elim0 Fin.elim0)
    (hup : IsUprightIn Γ N) (hT : N.trace ⊆ Γ '' openSquare)
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hΛ : Λ.figure = (closedPiece h hup).figure)
    {e : (discGraph hcube hδ B Λ).toBordismB.carrier → (plainDisc (k := k) M).carrier × ℝ}
    (he : e = ballToSolid B) : readFigure e (discGraph hcube hδ B Λ).graph.figure =
      (N.strandFigure (plainDouble M).height, N.couponFigure) := by
  have hm : ∀ p ∈ openCube, p ∈ discDomain Γ δ := fun p hp => hcube
    ⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2, Ioo_subset_Icc_self hp.2⟩
  refine (congrArg (readFigure e) (figure_discGraph hcube hδ Λ)).trans ((readFigure_image
    (f := spaceMap Γ δ) (he ▸ (contMDiff_ballToSolid B).mdifferentiable (by simp)) isOpen_discDomain
    contMDiffOn_discChart (fun p hp => he ▸ ballToSolid_discChart hp) _
    (fun z hz => hm _ ((figure_mem_openCube Λ).1 z hz))
    fun w hw q => hm _ ((figure_mem_openCube Λ).2 w hw q)).trans ?_)
  rw [hΛ]
  exact Prod.ext (strandFigure_eq h hup hδ hT fun q hq => discHeight_chart_pos Γ hq).symm
    (couponFigure_eq h hup δ hT).symm

/-- **A network of the disc drawn in the unit ball** is a cobordism of the construction. -/
theorem isFRSCobordism_discGraph {N : Network (plainDisc (k := k) M)}
    (hN : N.IsFRS (plainDouble M)) (h : IsStripPart Γ N (n := 0) (m := 0) Fin.elim0 Fin.elim0)
    (hup : IsUprightIn Γ N) (hT : N.trace ⊆ Γ '' openSquare)
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hΛ : Λ.figure = (closedPiece h hup).figure) :
    IsFRSCobordism (plainDouble M) (discGraph hcube hδ B Λ) :=
  have hr := readFigure_discGraph hcube hδ h hup hT hΛ (B := B) rfl
  ⟨rfl, ballToSolid B, N, isConnectingManifold_plainBall M B, hN, congrArg Prod.fst hr,
    congrArg Prod.snd hr⟩

end Chart

section Closing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The unit ball without graph. -/
def plainBall (B : CGP.UnitBall.Model) :
    DecoratedCobordism DecoratedSurface.empty (BareSphere.unmarked : DecoratedSurface C) :=
  DecoratedCobordism.plain rfl rfl B.W 0

/-- The 3-sphere without graph. -/
def plainSphere : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty :=
  DecoratedCobordism.plain rfl rfl (BordismB.sphere 2) 0

variable (C) in
/-- The unit ball closes to the 3-sphere. -/
theorem exists_isGluing_plainSphere : ∃ (B : CGP.UnitBall.Model)
    (N : DecoratedCobordism (BareSphere.unmarked : DecoratedSurface C) DecoratedSurface.empty),
    N.graph.figure = (∅, ∅) ∧ (plainBall B).IsGluing N plainSphere := by
  obtain ⟨B, -, j₁, j₂, -, -, -, -, hglue, -⟩ := CGP.UnitBall.exists_model_halves
  have : Subsingleton (singularCohomologyB ℝ
      (BareSphere.unmarked : DecoratedSurface C).surface.carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  obtain ⟨β, hβ, -⟩ := (BareSphere.unmarked : DecoratedSurface C).isLagrangian
  refine ⟨B, DecoratedCobordism.plain rfl rfl B.W.reverse 0,
    CobordismGraph.figure_withoutRibbons rfl rfl _,
    GraphRestriction.isGluing_plain (A := DecoratedSurface.empty) (B := BareSphere.unmarked)
      (T := DecoratedSurface.empty) rfl rfl rfl (W₁ := ⟨B.W, 0⟩) (W₂ := ⟨B.W.reverse, 0⟩)
      (X := ⟨BordismB.sphere 2, 0⟩) ⟨hglue, β, hβ, ?_⟩⟩
  rw [LinearMap.BilinForm.maslovIndex_of_subsingleton]
  rfl

end Closing

section Vector

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {d : k}

/-- The number of the 3-sphere without graph. -/
theorem closedValue_plainSphere (Z : RTTheory k θ d) :
    closedValue Z.map Z.unit plainSphere = d⁻¹ := by
  have hv : (Diagram.void rfl rfl : Diagram (Boundary.empty : Boundary C) Boundary.empty
      ).IsPresentedBy (RibbonDiagramB.id FreeMonoidalCategory.unit) := by
    refine ⟨Diagram.void rfl rfl, (Diagram.void_figure _ _).trans ?_, Diagram.IsDeformableTo.refl _⟩
    change (∅, ∅) = (Boundary.empty : Boundary C).cylinder
    simp [Boundary.cylinder, Boundary.empty_pts]
  have h := closedValue_sphere Z CGP.SphereUnknot.contMDiff_chart CGP.SphereUnknot.injective_chart
    CGP.SphereUnknot.preserves_chart (plainSphere (C := C)).graph
    ((CobordismGraph.figure_withoutRibbons rfl rfl _).trans ((Figure.image_empty _).symm.trans
      (congrArg (Figure.image _ _) (Diagram.void_figure rfl rfl).symm))) hv (a := 1)
    (by rw [RibbonDiagramB.eval_id, one_smul]; rfl)
  exact h.trans (_root_.mul_one _)

variable [IsAlgClosed k]

/-- The square root of a theory is not zero. -/
theorem root_ne_zero (Z : RTTheory k θ d) : d ≠ 0 := fun h0 => by
  obtain ⟨_, _, ⟨_, hz⟩, _⟩ := Z.isGraphTQFT.2.2 plainSphere connectedSpace_sphere_carrier
  exact hz.1.1.premodularDim_ne_zero k (by rw [← hz.2.1, h0]; simp)

variable [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C] {A : C} [FrobeniusObj A]
  {M : Mod C A} {Γ : ColumnChart (plainDisc (k := k) M)} {δ : ℝ}

/-- A closed diagram in the unit ball multiplies the vector of the ball by its value. -/
theorem fillingVector_discGraph (Z : RTTheory k θ d) {B : CGP.UnitBall.Model}
    {N : DecoratedCobordism (BareSphere.unmarked : DecoratedSurface C) DecoratedSurface.empty}
    (hN : N.graph.figure = (∅, ∅)) (hB : (plainBall B).IsGluing N plainSphere)
    (hcube : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ discDomain Γ δ) (hδ : 0 < δ)
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {G : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hG : Λ.IsPresentedBy G) {a : k} (ha : RibbonDiagramB.eval θ G = a • 𝟙 (𝟙_ C)) :
    fillingVector Z.map Z.unit (discGraph hcube hδ B Λ) =
      a • fillingVector Z.map Z.unit (plainBall B) := by
  have : ConnectedSpace (plainSphere (C := C)).toBordismB.carrier := connectedSpace_sphere_carrier
  exact fillingVector_chart Z rfl (finrank_obj_unmarked Z) hB
    (CobordismGraph.figure_withoutRibbons rfl rfl _) hN
    (by rw [closedValue_plainSphere]; exact inv_ne_zero (root_ne_zero Z)) isOpen_discDomain hcube
    contMDiffOn_discChart (injOn_discChart hδ) (fun p hp => preservesAt_discChart hδ hp)
    (fun p hp => discChart_ne_outEnd hp) (figure_discGraph hcube hδ Λ) hG ha

omit [IsAlgClosed k] [CharZero k] in
/-- The vector of the unit ball does not depend on the model. -/
theorem fillingVector_plainBall (Z : RTTheory k θ d) (M : Mod C A) (B B' : CGP.UnitBall.Model) :
    fillingVector Z.map Z.unit (plainBall (C := C) B) = fillingVector Z.map Z.unit (plainBall B') := by
  have hf : ∀ {B : CGP.UnitBall.Model} {e : (plainBall (C := C) B).toBordismB.carrier →
      (plainDisc (k := k) M).carrier × ℝ}, readFigure e (plainBall B).graph.figure = (∅, ∅) :=
    (congrArg (readFigure _) (CobordismGraph.figure_withoutRibbons rfl rfl _)).trans
      (Prod.ext (image_empty _) (image_empty _))
  have h : (plainBall (C := C) B).IsDiffeomorphic (plainBall B') :=
    isDiffeomorphic_of_readFigure (D := plainDouble (k := k) M) rfl
      (isConnectingManifold_plainBall M B) (isConnectingManifold_plainBall M B') (hf.trans hf.symm) rfl
  rw [fillingVector, fillingVector, show Z.map (plainBall B) = _ from Z.isGraphTQFT.1.map_congr _ _ h]

/-- **The vector of a cobordism of the disc**, if its network is the drawing of a closed diagram of
value `a`, is `a` times the vector of the unit ball. -/
theorem fillingVector_of_closedDiagram (Z : RTTheory k θ d) (B : CGP.UnitBall.Model)
    {W : DecoratedCobordism DecoratedSurface.empty (plainDouble (k := k) M).surface}
    {e : W.toBordismB.carrier → (plainDisc (k := k) M).carrier × ℝ}
    (he : (plainDouble (k := k) M).IsConnectingManifold W.toBordismB e) (hw : W.weight = 0)
    {N : Network (plainDisc (k := k) M)}
    (hr : readFigure e W.graph.figure = (N.strandFigure (plainDouble M).height, N.couponFigure))
    (h : IsStripPart Γ N (n := 0) (m := 0) Fin.elim0 Fin.elim0) (hup : IsUprightIn Γ N)
    (hT : N.trace ⊆ Γ '' openSquare) {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hΛ : Λ.figure = (closedPiece h hup).figure)
    {G : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hG : Λ.IsPresentedBy G) {a : k} (ha : RibbonDiagramB.eval θ G = a • 𝟙 (𝟙_ C)) :
    fillingVector Z.map Z.unit W = a • fillingVector Z.map Z.unit (plainBall B) := by
  obtain ⟨B', N', hN', hB'⟩ := exists_isGluing_plainSphere C
  obtain ⟨δ, hδ, hcube⟩ := exists_cube_subset_discDomain Γ
  have hi : W.IsDiffeomorphic (discGraph hcube hδ B' Λ) := isDiffeomorphic_of_readFigure rfl he
    (isConnectingManifold_plainBall M B')
    (hr.trans (readFigure_discGraph hcube hδ h hup hT hΛ rfl).symm) hw
  rw [fillingVector_plainBall Z M B B', ← fillingVector_discGraph Z hN' hB' hcube hδ hG ha,
    fillingVector, fillingVector, show Z.map W = _ from Z.isGraphTQFT.1.map_congr _ _ hi]

end Vector

end FurtherTheory.FRSCorrelator

end
