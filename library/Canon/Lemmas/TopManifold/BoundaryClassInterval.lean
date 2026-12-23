/-
The segment in the line with its two end points, as a pair in singular homology.
-/
import Canon.Lemmas.SingularHomology.ConsistentFamily
import Canon.Lemmas.SingularHomology.PairExcision
import Canon.Lemmas.TopManifold.IntervalCycle
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.TopManifold.Orientation

/-!
# The segment from `0` to `1` in the line

The segment `U` from `0` to `1` in `ℝ¹ = EuclideanSpace ℝ (Fin 1)` is the image of the affine
`1`-simplex `t ↦ t 1`.  Its frontier `S` consists of the two end points.  The line has an
orientation whose value at each point of the segment off `S` is the class of this simplex, the
class of the simplex is the only class of `H_1(U, S; ℤ)` with these restrictions, and its image
under the connecting map is the class of the end point minus that of the starting point.
-/

namespace TopManifold

open AlgebraicTopology CategoryTheory Set Metric Topology

/-- A locally consistent family of generators on Euclidean space comes from an orientation. -/
theorem exists_orientation_euclideanLine
    (μ : ∀ x : EuclideanSpace ℝ (Fin 1), homologyAlong ℤ ({x} : Set _) 1)
    (hgen : ∀ x, Submodule.span ℤ {μ x} = ⊤) (hμ : IsLocallyConsistent ℤ 1 μ) :
    manifoldInterior 1 (EuclideanSpace ℝ (Fin 1)) = univ ∧
      ∃ o : Orientation 1 (EuclideanSpace ℝ (Fin 1)),
        ∀ x : ↥(manifoldInterior 1 (EuclideanSpace ℝ (Fin 1))),
          (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x 1).hom
            (o.toFun x).val = μ x := by
  have hint : manifoldInterior 1 (EuclideanSpace ℝ (Fin 1)) = univ :=
    eq_univ_of_forall fun x => fun h =>
      Set.notMem_empty x (boundary_eq_empty_of_forall_exists_chart
        (fun y : EuclideanSpace ℝ (Fin 1) => ⟨OpenPartialHomeomorph.refl _, mem_univ y⟩) ▸ h)
  refine ⟨hint, ?_⟩
  have hopen : IsOpen (manifoldInterior 1 (EuclideanSpace ℝ (Fin 1))) := hint ▸ isOpen_univ
  have hemb : IsOpenEmbedding
      (Subtype.val : ↥(manifoldInterior 1 (EuclideanSpace ℝ (Fin 1))) → _) :=
    hopen.isOpenEmbedding_subtypeVal
  obtain ⟨ρ, hρ⟩ := ROrientation.exists_of_isLocallyConsistent μ hgen hμ
  obtain ⟨ρ', hρ'⟩ := ROrientation.exists_map_eq Subtype.val hemb ρ
  refine ⟨⟨ρ'.toFun, fun x => ?_⟩, fun x => (hρ' x).trans (hρ x.1)⟩
  have : Nonempty ↥(manifoldInterior 1 (EuclideanSpace ℝ (Fin 1))) := ⟨x⟩
  obtain ⟨e, hx, het⟩ := exists_chart_target_eq_univ (hemb.toOpenPartialHomeomorph _) (x := x)
    (mem_univ x)
  obtain ⟨r, hr, μB, hB, hμB⟩ := homologyAlong.exists_ball_of_isLocallyConsistent ℤ
    ρ'.isLocallyConsistent (fun y => (ρ'.toFun y).span_eq_top) e hx
  exact ⟨e, hx, het, r, hr, μB, hB, hμB⟩

/-- The affine simplex of the line with vertices `0` and `1`. -/
noncomputable def segmentSimplex : C(stdSimplex ℝ (Fin 2), EuclideanSpace ℝ (Fin 1)) :=
  ⟨fun t => (unitIntervalSimplex t : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), by fun_prop⟩

/-- The segment from `0` to `1` in the line. -/
def segmentSet : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (0 : ℝ) 1}

/-- The two end points of the segment. -/
def segmentEnds : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 = 0 ∨ x 0 = 1}

/-- The end points lie in the segment. -/
theorem segmentEnds_subset : segmentEnds ⊆ segmentSet := by
  rintro x (h | h) <;> show x 0 ∈ Icc (0 : ℝ) 1 <;> rw [h] <;>
    exact ⟨by norm_num, by norm_num⟩

/-- The value of the simplex in the coordinate of the line. -/
theorem segmentSimplex_apply (t : stdSimplex ℝ (Fin 2)) :
    segmentSimplex t 0 = (unitIntervalSimplex t : ℝ) := by
  simp [segmentSimplex]

/-- Two points of the line with the same coordinate are equal. -/
theorem euclideanLine_ext {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) : x = y := by
  ext i
  rw [Subsingleton.elim i 0]
  exact h

/-- The simplex lies in the segment. -/
theorem segmentSimplex_mem (t : stdSimplex ℝ (Fin 2)) : segmentSimplex t ∈ segmentSet := by
  show segmentSimplex t 0 ∈ Icc (0 : ℝ) 1
  rw [segmentSimplex_apply]
  exact (unitIntervalSimplex t).2

/-- Both vertices of the simplex are end points. -/
theorem segmentSimplex_vertex_mem :
    segmentSimplex (stdSimplex.vertex 0) ∈ segmentEnds ∧
      segmentSimplex (stdSimplex.vertex 1) ∈ segmentEnds := by
  constructor
  · left
    rw [segmentSimplex_apply, unitIntervalSimplex_vertex_zero]
    rfl
  · right
    rw [segmentSimplex_apply, unitIntervalSimplex_vertex_one]
    rfl

/-- The frontier of an interval of the line consists of its end points. -/
theorem frontier_lineInterval {a b : ℝ} (hab : a ≤ b) :
    frontier {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc a b} = {x | x 0 = a ∨ x 0 = b} := by
  let φ : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    { toFun := fun x => x 0
      invFun := fun r => r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
      left_inv := fun x => euclideanLine_ext (by simp)
      right_inv := fun r => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc a b} = φ ⁻¹' Icc a b := rfl
  rw [h, ← φ.preimage_frontier, frontier_Icc hab]
  ext x
  simp [φ]

/-- The frontier of the segment consists of its end points. -/
theorem frontier_segmentSet : frontier segmentSet = segmentEnds :=
  frontier_lineInterval zero_le_one

/-- An interval `[a, b]` of positive length in the line is homeomorphic to the unit interval, by
`x ↦ (x 0 - a) / (b - a)`. -/
noncomputable def lineIntervalHomeomorph {a b : ℝ} (hab : a < b) :
    {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc a b} ≃ₜ unitInterval where
  toFun x := iccHomeoI a b hab ⟨x.1 0, x.2⟩
  invFun t :=
    ⟨((iccHomeoI a b hab).symm t : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), by
      simpa using ((iccHomeoI a b hab).symm t).2⟩
  left_inv x := Subtype.ext (euclideanLine_ext (by simp))
  right_inv t :=
    (congrArg (iccHomeoI a b hab) (Subtype.ext (by simp))).trans
      ((iccHomeoI a b hab).apply_symm_apply t)
  continuous_toFun := (iccHomeoI a b hab).continuous.comp
    ((by fun_prop : Continuous fun x : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc a b} =>
      x.1 0).subtype_mk _)
  continuous_invFun := ((continuous_subtype_val.comp (iccHomeoI a b hab).symm.continuous).smul
    continuous_const).subtype_mk _

/-- An interval of the line is compact. -/
theorem isCompact_lineInterval {a b : ℝ} (hab : a < b) :
    IsCompact {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc a b} :=
  isCompact_iff_compactSpace.2 (lineIntervalHomeomorph hab).symm.compactSpace

/-- An interval of the line is a manifold of dimension one. -/
theorem isTopologicalManifold_lineInterval {a b : ℝ} (hab : a < b) :
    IsTopologicalManifold (0 + 1) {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc a b} :=
  isTopologicalManifold_unitInterval.of_homeomorph (lineIntervalHomeomorph hab).symm

/-- The boundary of an interval of the line consists of its end points. -/
theorem image_boundary_lineInterval {a b : ℝ} (hab : a < b) :
    Subtype.val '' boundary (0 + 1) {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc a b} =
      {x | x 0 = a ∨ x 0 = b} := by
  show Subtype.val '' boundary 1 _ = _
  rw [← preimage_boundary (lineIntervalHomeomorph hab), boundary_unitInterval]
  ext x
  constructor
  · rintro ⟨⟨y, hy⟩, h | h, rfl⟩
    · exact Or.inl (by
        have := congrArg (fun t => ((iccHomeoI a b hab).symm t : ℝ)) h
        simpa [lineIntervalHomeomorph] using this)
    · exact Or.inr (by
        have := congrArg (fun t => ((iccHomeoI a b hab).symm t : ℝ)) h
        simpa [lineIntervalHomeomorph] using this)
  · intro h
    have hx : x 0 ∈ Icc a b := by
      rcases h with h | h <;> rw [h]
      · exact left_mem_Icc.2 hab.le
      · exact right_mem_Icc.2 hab.le
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    rcases h with h | h
    · exact Or.inl (Subtype.ext (by simp [lineIntervalHomeomorph, iccHomeoI_apply_coe, h]))
    · exact Or.inr (Subtype.ext (by
        simp [lineIntervalHomeomorph, iccHomeoI_apply_coe, h, sub_ne_zero.2 hab.ne']))

/-- The faces of the simplex are end points. -/
theorem segmentSimplex_stdFace_mem (i : Fin 2) (x : stdSimplex ℝ (Fin 1)) :
    segmentSimplex (stdFace i x) ∈ segmentEnds := by
  rw [stdFace_zero_apply]
  fin_cases i
  · exact segmentSimplex_vertex_mem.2
  · exact segmentSimplex_vertex_mem.1

/-- The class of the segment in `H_1(U, S; ℤ)`. -/
noncomputable def segmentClass : relativeHomology ℤ segmentSet segmentEnds segmentEnds_subset 1 :=
  relativeHomology.ofSimplex ℤ segmentSet segmentEnds segmentEnds_subset 1 segmentSimplex

/-- The class of the end point minus that of the starting point in `H_0(S; ℤ)`. -/
noncomputable def segmentEndClass :
    relativeHomology ℤ segmentEnds ∅ (empty_subset segmentEnds) 0 :=
  relativeHomology.ofSimplex ℤ segmentEnds ∅ (empty_subset _) 0
      (ContinuousMap.const _ (segmentSimplex (stdSimplex.vertex 1))) -
    relativeHomology.ofSimplex ℤ segmentEnds ∅ (empty_subset _) 0
      (ContinuousMap.const _ (segmentSimplex (stdSimplex.vertex 0)))

/-- The connecting map carries the class of the segment to the end point minus the starting
point. -/
theorem boundary_segmentClass :
    (relativeHomology.fromAbsolute ℤ segmentEnds ∅ (empty_subset _) 0).hom
      ((relativeHomology.boundary ℤ segmentSet segmentEnds segmentEnds_subset 0).hom
        segmentClass) = segmentEndClass := by
  have key : ∀ (p : EuclideanSpace ℝ (Fin 1)) (hp : p ∈ segmentEnds),
      (relativeHomology.fromAbsolute ℤ segmentEnds ∅ (empty_subset _) 0).hom
          (cycleClass ℤ (singularChainComplexB ℤ segmentEnds) 0
            (singularChainComplexB.ofSimplex ℤ 0 (ContinuousMap.const _ (⟨p, hp⟩ : segmentEnds)))) =
        relativeHomology.ofSimplex ℤ segmentEnds ∅ (empty_subset _) 0 (ContinuousMap.const _ p) := by
    intro p hp
    rw [relativeHomology.ofSimplex_of_mem ℤ segmentEnds ∅ (empty_subset _) 0
      (ContinuousMap.const _ p) (fun _ => hp)]
    exact homologyMap_cycleClass ℤ (toRelativeChainComplex ℤ segmentEnds ∅ (empty_subset _)) 0 _
      (isCycle_zero ℤ _)
  unfold segmentClass segmentEndClass
  rw [relativeHomology.boundary_ofSimplex_one ℤ segmentSet segmentEnds segmentEnds_subset
    segmentSimplex segmentSimplex_mem segmentSimplex_vertex_mem.1 segmentSimplex_vertex_mem.2,
    map_sub, key _ segmentSimplex_vertex_mem.2, key _ segmentSimplex_vertex_mem.1]

/-- The class of the segment restricts at every point off the end points to the class of the
simplex. -/
theorem map_segmentClass {T : Set (EuclideanSpace ℝ (Fin 1))}
    (hm : MapsTo (ContinuousMap.id (EuclideanSpace ℝ (Fin 1))) segmentEnds T) :
    (relativeHomology.map ℤ (ContinuousMap.id _) segmentEnds_subset (subset_univ T)
        (mapsTo_univ _ _) hm 1).hom segmentClass =
      relativeHomology.ofSimplex ℤ univ T (subset_univ _) 1 segmentSimplex := by
  unfold segmentClass
  rw [relativeHomology.map_ofSimplex ℤ segmentEnds_subset 1 (ContinuousMap.id _) (subset_univ T)
    (mapsTo_univ _ _) hm segmentSimplex segmentSimplex_mem
    (isCycle_toRelativeChainComplex_ofSimplex ℤ segmentSet segmentEnds segmentEnds_subset 0
      segmentSimplex segmentSimplex_mem segmentSimplex_stdFace_mem), ContinuousMap.id_comp]

/-- **The orientation of the line along the segment.**  There are a point `x₀` of the segment off
the end points at which the class of the simplex is a free generator, and an orientation of the
line whose value at every point of the segment off the end points is that class. -/
theorem exists_orientation_segment :
    ∃ o : Orientation (0 + 1) (EuclideanSpace ℝ (Fin 1)),
      (∀ (x : ↥(manifoldInterior (0 + 1) (EuclideanSpace ℝ (Fin 1))))
          (_ : (x : EuclideanSpace ℝ (Fin 1)) ∈ segmentSet)
          (_ : (x : EuclideanSpace ℝ (Fin 1)) ∉ segmentEnds),
        (relativeHomology.map ℤ
          (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥(manifoldInterior (0 + 1) (EuclideanSpace ℝ (Fin 1))), EuclideanSpace ℝ (Fin 1)))
          (subset_univ ({x}ᶜ : Set _)) (subset_univ ({(x : EuclideanSpace ℝ (Fin 1))}ᶜ : Set _))
          (mapsTo_univ _ _) (fun _ hy hyx => hy (Subtype.ext hyx)) (0 + 1)).hom (o.toFun x).val =
        relativeHomology.ofSimplex ℤ univ ({(x : EuclideanSpace ℝ (Fin 1))}ᶜ : Set _)
          (subset_univ _) (0 + 1) segmentSimplex) ∧
      ∃ x₀ : ↥(manifoldInterior (0 + 1) (EuclideanSpace ℝ (Fin 1))),
        (x₀ : EuclideanSpace ℝ (Fin 1)) ∈ segmentSet ∧
          (x₀ : EuclideanSpace ℝ (Fin 1)) ∉ segmentEnds ∧
          Function.Bijective fun r : ℤ =>
            r • relativeHomology.ofSimplex ℤ univ ({(x₀ : EuclideanSpace ℝ (Fin 1))}ᶜ : Set _)
              (subset_univ _) (0 + 1) segmentSimplex := by
  obtain ⟨b, hb, hgen⟩ :=
    relativeHomology.exists_bijective_smul_ofSimplex_of_mem_nhds_of_commRing.{0, 0} ℤ 0
  have hinj : Function.Injective segmentSimplex := fun s t hst =>
    stdSimplexHomeomorphUnitInterval.injective (Subtype.ext
      ((segmentSimplex_apply s).symm.trans ((congrArg (fun p : EuclideanSpace ℝ (Fin 1) => p 0) hst).trans
        (segmentSimplex_apply t))))
  have hemb : IsEmbedding segmentSimplex :=
    (segmentSimplex.continuous.isClosedEmbedding hinj).isEmbedding
  set x₀ := segmentSimplex b with hx₀
  set V : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (0 : ℝ) 1} with hV
  have hVo : IsOpen V := isOpen_Ioo.preimage (by fun_prop)
  have hVrange : V ⊆ range segmentSimplex := by
    intro x hx
    obtain ⟨t, ht⟩ := stdSimplexHomeomorphUnitInterval.surjective ⟨x 0, hx.1.le, hx.2.le⟩
    exact ⟨t, euclideanLine_ext ((segmentSimplex_apply t).trans (congrArg Subtype.val ht))⟩
  have hx₀V : x₀ ∈ V := by
    have h01 := (unitIntervalSimplex b).2
    show segmentSimplex b 0 ∈ Ioo (0 : ℝ) 1
    rw [segmentSimplex_apply]
    refine ⟨lt_of_le_of_ne h01.1 fun h => ?_, lt_of_le_of_ne h01.2 fun h => ?_⟩
    · have hb0 : b = stdSimplex.vertex 0 := stdSimplexHomeomorphUnitInterval.injective
        ((Subtype.ext h.symm : unitIntervalSimplex b = 0).trans
          unitIntervalSimplex_vertex_zero.symm)
      exact hb 1 (by rw [hb0]; simp [stdSimplex.vertex])
    · have hb1 : b = stdSimplex.vertex 1 := stdSimplexHomeomorphUnitInterval.injective
        ((Subtype.ext h : unitIntervalSimplex b = 1).trans unitIntervalSimplex_vertex_one.symm)
      exact hb 0 (by rw [hb1]; simp [stdSimplex.vertex])
  have hbij := hgen segmentSimplex hemb (Filter.mem_of_superset (hVo.mem_nhds hx₀V) hVrange)
  obtain ⟨μ, hμa, hμ⟩ := homologyAlong.exists_family_of_singleton ℤ x₀ 1
    (relativeHomology.ofSimplex ℤ univ ({x₀}ᶜ : Set _) (subset_univ _) 1 segmentSimplex)
  -- the family is the class of the simplex on the open segment
  have hVconv : Convex ℝ V := by
    rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ s t hs ht hst
    show (s • x + t • y) 0 ∈ Ioo (0 : ℝ) 1
    have := (convex_Ioo (0 : ℝ) 1) ⟨hx0, hx1⟩ ⟨hy0, hy1⟩ hs ht hst
    simpa using this
  have hval : ∀ x ∈ V, μ x =
      relativeHomology.ofSimplex ℤ univ ({x}ᶜ : Set _) (subset_univ _) 1 segmentSimplex := by
    intro x hx
    have hKV : segment ℝ x₀ x ⊆ V := hVconv.segment_subset hx₀V hx
    have hKball : segment ℝ x₀ x ⊆ closedBall x₀ (dist x x₀) :=
      (convex_closedBall _ _).segment_subset (mem_closedBall_self dist_nonneg)
        (mem_closedBall.2 le_rfl)
    obtain ⟨z, hz⟩ := hμ (dist x x₀)
    set u := (homologyAlong.restrict ℤ hKball 1).hom z with hu
    set w := relativeHomology.ofSimplex ℤ univ (segment ℝ x₀ x)ᶜ (subset_univ _) 1
      segmentSimplex with hw
    have hdisj : ∀ y ∈ segmentEnds, y ∈ (segment ℝ x₀ x)ᶜ := by
      intro y hy hyK
      obtain ⟨h0, h1⟩ := hKV hyK
      rcases hy with h | h
      · linarith
      · linarith
    have hres : ∀ y (hy : y ∈ segment ℝ x₀ x),
        (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) 1).hom w =
          relativeHomology.ofSimplex ℤ univ ({y}ᶜ : Set _) (subset_univ _) 1 segmentSimplex := by
      intro y hy
      exact (relativeHomology.map_ofSimplex ℤ (subset_univ _) 1 (ContinuousMap.id _)
        (subset_univ _) (mapsTo_univ _ _)
        (fun _ hz => compl_subset_compl.2 (singleton_subset_iff.2 hy) hz) segmentSimplex
        (fun _ => mem_univ _)
        (isCycle_toRelativeChainComplex_ofSimplex ℤ univ _ (subset_univ _) 0 segmentSimplex
          (fun _ => mem_univ _) fun i t => hdisj _ (segmentSimplex_stdFace_mem i t))).trans
        (by rw [ContinuousMap.id_comp])
    have hresu : ∀ y (hy : y ∈ segment ℝ x₀ x),
        (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) 1).hom u = μ y := by
      intro y hy
      rw [hu, homologyAlong.restrict_restrict]
      exact hz y (hKball hy)
    have hiso : IsIso (homologyAlong.restrict ℤ
        (singleton_subset_iff.2 (left_mem_segment ℝ x₀ x)) 1) :=
      relativeHomology.isIso_map_compl_of_convex ℤ (convex_segment _ _)
        (isBounded_closedBall.subset hKball) (left_mem_segment ℝ x₀ x) _ 1
    have huw : u = w := by
      apply (ConcreteCategory.bijective_of_isIso (homologyAlong.restrict ℤ
        (singleton_subset_iff.2 (left_mem_segment ℝ x₀ x)) 1)).1
      rw [hresu _ (left_mem_segment ℝ x₀ x), hres _ (left_mem_segment ℝ x₀ x), hμa]
    rw [← hresu x (right_mem_segment ℝ x₀ x), huw, hres x (right_mem_segment ℝ x₀ x)]
  -- the family is an orientation
  have hloc : IsLocallyConsistent ℤ 1 μ := fun x => by
    obtain ⟨z, hz⟩ := hμ (dist x x₀ + 1)
    refine ⟨ball x₀ (dist x x₀ + 1), isOpen_ball, mem_ball.2 (lt_add_one _),
      (homologyAlong.restrict ℤ ball_subset_closedBall 1).hom z, fun y hy => ?_⟩
    rw [homologyAlong.restrict_restrict]
    exact hz y (ball_subset_closedBall hy)
  have hspan : ∀ x, Submodule.span ℤ {μ x} = ⊤ := by
    intro x
    obtain ⟨z, hz⟩ := hμ (dist x x₀)
    have hxa : x ∈ closedBall x₀ (dist x x₀) := mem_closedBall.2 le_rfl
    have haa : x₀ ∈ closedBall x₀ (dist x x₀) := mem_closedBall_self dist_nonneg
    have := homologyAlong.isIso_restrict_closedBall_singleton ℤ x₀ hxa 1
    have := homologyAlong.isIso_restrict_closedBall_singleton ℤ x₀ haa 1
    have h₀ : Submodule.span ℤ {μ x₀} = ⊤ := by
      rw [hμa]
      exact (span_singleton_eq_top_iff_bijective_smul hbij _).2 hbij
    rw [← hz x₀ haa] at h₀
    rw [← hz x hxa]
    exact (span_singleton_apply_eq_top_iff _ (ConcreteCategory.bijective_of_isIso
      (homologyAlong.restrict ℤ (singleton_subset_iff.2 hxa) 1)) z).2
      ((span_singleton_apply_eq_top_iff _ (ConcreteCategory.bijective_of_isIso
      (homologyAlong.restrict ℤ (singleton_subset_iff.2 haa) 1)) z).1 h₀)
  obtain ⟨hint, o, ho⟩ := exists_orientation_euclideanLine μ hspan hloc
  have hmem : x₀ ∈ manifoldInterior (0 + 1) (EuclideanSpace ℝ (Fin 1)) := by
    rw [show manifoldInterior (0 + 1) (EuclideanSpace ℝ (Fin 1)) = univ from hint]
    exact mem_univ x₀
  refine ⟨o, fun x hxU hxS => ?_, ⟨x₀, hmem⟩, Ioo_subset_Icc_self hx₀V, ?_, ?_⟩
  · have hxV : (x : EuclideanSpace ℝ (Fin 1)) ∈ V :=
      ⟨lt_of_le_of_ne hxU.1 fun h => hxS (Or.inl h.symm),
        lt_of_le_of_ne hxU.2 fun h => hxS (Or.inr h)⟩
    exact (ho x).trans (hval _ hxV)
  · rintro (h | h)
    · exact absurd hx₀V.1 (by rw [h]; exact lt_irrefl _)
    · exact absurd hx₀V.2 (by rw [h]; exact lt_irrefl _)
  · convert hbij using 2 with r
    exact (int_smul_eq_zsmul _ r _).symm

/-- A class of the pair of the segment and its end points is a multiple of the class of the
segment. -/
theorem exists_zsmul_segmentClass
    (z : relativeHomology ℤ segmentSet segmentEnds segmentEnds_subset 1) :
    ∃ c : ℤ, z = c • segmentClass := by
  let r : C(EuclideanSpace ℝ (Fin 1), unitInterval) :=
    ⟨fun x => projIcc (0 : ℝ) 1 zero_le_one (x 0), continuous_projIcc.comp (by fun_prop)⟩
  let ι : C(unitInterval, EuclideanSpace ℝ (Fin 1)) :=
    ⟨fun t => (t : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), by fun_prop⟩
  have hrB : MapsTo r segmentEnds (boundary 1 unitInterval) := by
    intro x hx
    rw [boundary_unitInterval]
    rcases hx with h | h
    · left
      apply Subtype.ext
      show (projIcc (0 : ℝ) 1 zero_le_one (x 0) : ℝ) = 0
      rw [h, projIcc_left]
    · right
      apply Subtype.ext
      show (projIcc (0 : ℝ) 1 zero_le_one (x 0) : ℝ) = 1
      rw [h, projIcc_right]
  have hιA : MapsTo ι univ segmentSet := fun t _ => by
    show ((t : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 ∈ Icc (0 : ℝ) 1
    simp
  have hιB : MapsTo ι (boundary 1 unitInterval) segmentEnds := by
    intro t ht
    rw [boundary_unitInterval] at ht
    rcases ht with rfl | ht
    · left
      simp [ι]
    · right
      rw [mem_singleton_iff.1 ht]
      simp [ι]
  have hιr : ∀ x ∈ segmentSet, ι (r x) = x := fun x hx => euclideanLine_ext (by
    simp [ι, r, projIcc_of_mem zero_le_one hx])
  have hcomp := relativeHomology.map_comp ℤ r ι segmentEnds_subset (subset_univ _)
    segmentEnds_subset (mapsTo_univ _ segmentSet) hrB hιA hιB 1
  have hA : restrictPair (ι.comp r) (hιA.comp (mapsTo_univ r segmentSet)) =
      restrictPair (ContinuousMap.id _) (mapsTo_id segmentSet) :=
    ContinuousMap.ext fun y => Subtype.ext (hιr y.1 y.2)
  have hB : restrictPair (ι.comp r) (hιB.comp hrB) =
      restrictPair (ContinuousMap.id _) (mapsTo_id segmentEnds) :=
    ContinuousMap.ext fun y => Subtype.ext (hιr y.1 (segmentEnds_subset y.2))
  have hid : relativeHomology.map ℤ (ι.comp r) segmentEnds_subset segmentEnds_subset
      (hιA.comp (mapsTo_univ r segmentSet)) (hιB.comp hrB) 1 = 𝟙 _ := by
    rw [← relativeHomology.map_id ℤ segmentEnds_subset (mapsTo_id segmentSet)
      (mapsTo_id segmentEnds) 1]
    unfold relativeHomology.map relativeChainMap
    congr 2 <;> first | rw [hA] | rw [hB]
  rw [hid] at hcomp
  have hmem : (relativeHomology.map ℤ r segmentEnds_subset (subset_univ _)
      (mapsTo_univ _ segmentSet) hrB 1).hom z ∈ Submodule.span ℤ {relativeHomology.ofSimplex ℤ
        (univ : Set unitInterval) (boundary 1 unitInterval) (subset_univ _) 1
        unitIntervalSimplex} := by
    rw [span_ofSimplex_unitIntervalSimplex]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  refine ⟨c, ?_⟩
  have e := congrArg (fun f => f.hom z) hcomp
  refine (show z = _ from e).trans ?_
  show (relativeHomology.map ℤ ι (subset_univ _) segmentEnds_subset hιA hιB 1).hom
    ((relativeHomology.map ℤ r segmentEnds_subset (subset_univ _)
      (mapsTo_univ _ segmentSet) hrB 1).hom z) = _
  rw [← hc]
  refine (LinearMap.map_smul _ c _).trans ?_
  rw [relativeHomology.map_ofSimplex ℤ (subset_univ _) 1 ι segmentEnds_subset hιA
    hιB unitIntervalSimplex (fun _ => mem_univ _) (isCycle_unitIntervalSimplex ℤ)]
  exact int_smul_eq_zsmul _ c _

/-- The end class of the segment is not its own negative. -/
theorem segmentEndClass_ne_neg : segmentEndClass ≠ -segmentEndClass := by
  intro h
  have h2 : (2 : ℤ) • segmentEndClass = 0 := by
    rw [two_zsmul]
    nth_rw 1 [h]
    exact neg_add_cancel _
  rw [← boundary_segmentClass, ← map_zsmul, ← map_zsmul] at h2
  have h3 := (relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ (empty_subset segmentEnds) 0).1
    (h2.trans (map_zero _).symm)
  obtain ⟨y, hy⟩ := (relativeHomology.boundary_eq_zero_iff ℤ segmentSet segmentEnds
    segmentEnds_subset 0 _).1 h3
  have hconv : Convex ℝ segmentSet := by
    intro x hx y hy s t hs ht hst
    show (s • x + t • y) 0 ∈ Icc (0 : ℝ) 1
    simpa using (convex_Icc (0 : ℝ) 1) hx hy hs ht hst
  have : ContractibleSpace ↥segmentSet :=
    hconv.contractibleSpace ⟨_, segmentSimplex_mem (stdSimplex.vertex 0)⟩
  have hsub : Subsingleton ((singularChainComplexB ℤ segmentSet).homology 1) :=
    subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ)) one_ne_zero
      segmentSet
  rw [hsub.elim y 0, map_zero] at hy
  obtain ⟨o, -, x₀, hxU, hxS, hbij⟩ := exists_orientation_segment
  have hm : MapsTo (ContinuousMap.id _) segmentEnds ({(x₀ : EuclideanSpace ℝ (Fin 1))}ᶜ : Set _) :=
    fun _ hy hyx => hxS (mem_singleton_iff.1 hyx ▸ hy)
  have h4 := congrArg (fun c => (relativeHomology.map ℤ (ContinuousMap.id _) segmentEnds_subset
    (subset_univ ({(x₀ : EuclideanSpace ℝ (Fin 1))}ᶜ : Set _)) (mapsTo_univ _ _) hm 1).hom c) hy.symm
  simp only [map_zsmul, map_zero] at h4
  have h5 : (2 : ℤ) = 0 := hbij.1 (((congrArg ((2 : ℤ) • ·) (map_segmentClass hm)).symm.trans
    h4).trans (zero_zsmul _).symm)
  norm_num at h5

end TopManifold
