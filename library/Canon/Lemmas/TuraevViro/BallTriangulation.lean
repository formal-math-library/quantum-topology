/-
The ball triangulated by one tetrahedron, as a cobordism that bounds the sphere.
-/
import Canon.Lemmas.Bordism.SignatureBall
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.PositiveOrdering
import Canon.Lemmas.SimplicialComplex.SimplexBoundaryManifold
import Canon.Lemmas.SimplicialComplex.TriangleDisc
import Canon.Lemmas.TuraevViro.RoundSimplex
import Canon.Lemmas.TuraevViro.SphereTriangulation

/-!
# The ball with one tetrahedron

The closed unit ball, as a cobordism from the empty surface to the sphere, is triangulated by one
tetrahedron, rounded so that its faces are the triangles of the sphere.  The vertices can be taken
in any order `σ`.  The triangulation is smooth inside, and the positive orderings are those of the
sign of `σ`.

## Main definitions

* `TuraevViro.BallTriangulation.IsBall`: a cobordism that is the unit ball.
* `TuraevViro.BallTriangulation.ballTriangulation`: its triangulation.
* `TuraevViro.BallTriangulation.relativeTo`, `relativeFrom`: the tetrahedron as a cobordism from its
  boundary and to its boundary.

## Main results

* `TuraevViro.BallTriangulation.exists_isBall`: there is a ball.
* `TuraevViro.BallTriangulation.toHomeomorph_ballTriangulation`: on the boundary the triangulation
  is that of the sphere, with the vertices in the order `σ`.
* `TuraevViro.BallTriangulation.setOf_isPositiveOrderingOver`: the positive orderings.
* `TuraevViro.BallTriangulation.eq_one_of_simplex_image`: only for `σ = 1` do the vertices in their
  order give those of the sphere.
-/

open Set Function Module Manifold AbstractSimplicialComplex
open scoped Manifold ContDiff

noncomputable section

namespace TuraevViro.BallTriangulation

open BordismB Manifold.RoundSimplex

/-! ### Closed simplices -/

/-- Where a map of spaces is given by an injective map of vertices in barycentric coordinates, it
carries closed simplices to closed simplices. -/
theorem simplex_image_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : TriangulationB X) (B : TriangulationB Y) {f : Fin A.numVertices → Fin B.numVertices}
    (hf : Function.Injective f)
    {g : X → Y} (hg : ∀ (x : stdSimplex ℝ (Fin A.numVertices))
      (hx : (x : Fin A.numVertices → ℝ) ∈ A.complex.stdRealization)
      (hy : (stdSimplex.map f x : Fin B.numVertices → ℝ) ∈ B.complex.stdRealization),
      B.toHomeomorph ⟨_, hy⟩ = g (A.toHomeomorph ⟨_, hx⟩))
    {s : Finset (Fin A.numVertices)} (hs : s ∈ A.faces) (hs' : s.image f ∈ B.faces) :
    B.simplex (s.image f) = g '' A.simplex s := by
  have hmem : ∀ x : stdSimplex ℝ (Fin A.numVertices),
      (x : Fin A.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace s →
        (stdSimplex.map f x : Fin B.numVertices → ℝ) ∈
          AbstractSimplicialComplex.closedFace (s.image f) := fun x hx => by
    refine ⟨(stdSimplex.map f x).2, fun j hj => ?_⟩
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    refine Finset.sum_eq_zero fun i hi => hx.2 i fun h => hj ?_
    rw [← (Finset.mem_filter.1 hi).2]
    exact Finset.mem_image_of_mem f h
  ext q
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : (y : Fin B.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace (s.image f) := hy
    have hsum : ∑ i, (y : Fin B.numVertices → ℝ) (f i) = 1 := by
      refine Eq.trans ?_ hy'.1.2
      refine (Finset.sum_image hf.injOn (g := f) (f := y.1)).symm.trans
        (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hy'.2 j fun h => hj ?_)
      exact Finset.image_subset_image (Finset.subset_univ s) h
    let x : stdSimplex ℝ (Fin A.numVertices) := ⟨fun i => y.1 (f i), fun i => hy'.1.1 _, hsum⟩
    have hx : (x : Fin A.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace s :=
      ⟨x.2, fun i hi => hy'.2 _ fun h => hi (by
        obtain ⟨j, hj, e⟩ := Finset.mem_image.1 h
        exact hf e ▸ hj)⟩
    have hxy : (stdSimplex.map f x : Fin B.numVertices → ℝ) = y := by
      funext j
      rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      by_cases h : ∃ i, f i = j
      · obtain ⟨i, rfl⟩ := h
        refine Finset.sum_eq_single i (fun k hk hki => absurd (hf (Finset.mem_filter.1 hk).2) hki)
          fun h => (h (by simp)).elim
      · refine Eq.trans (Finset.sum_eq_zero fun i hi => absurd ⟨i, (Finset.mem_filter.1 hi).2⟩ h)
          (hy'.2 j fun hj => h ?_).symm
        obtain ⟨i, -, e⟩ := Finset.mem_image.1 hj
        exact ⟨i, e⟩
    refine ⟨_, ⟨⟨x, Set.mem_biUnion hs hx⟩, hx, rfl⟩, ?_⟩
    refine (hg x (Set.mem_biUnion hs hx) (Set.mem_biUnion hs' (hmem x hx))).symm.trans ?_
    exact congrArg B.toHomeomorph (Subtype.ext hxy)
  · rintro ⟨_, ⟨⟨x, hx⟩, hxs, rfl⟩, rfl⟩
    have hxs' : x ∈ AbstractSimplicialComplex.closedFace s := hxs
    exact ⟨⟨_, Set.mem_biUnion hs' (hmem ⟨x, hxs'.1⟩ hxs')⟩, hmem ⟨x, hxs'.1⟩ hxs',
      hg ⟨x, hxs'.1⟩ hx _⟩

/-- The vertices of a triangulation are different points. -/
theorem eq_of_simplex_singleton_eq {X : Type} [TopologicalSpace X] (A : TriangulationB X)
    {i j : Fin A.numVertices} (h : A.simplex {i} = A.simplex {j}) : i = j := by
  have hi := single_mem_closedFace (Finset.mem_singleton_self i)
  have hm : A.toHomeomorph ⟨_, Set.mem_biUnion (A.singleton_mem i) hi⟩ ∈ A.simplex {j} :=
    h ▸ ⟨_, hi, rfl⟩
  obtain ⟨y, hy, he⟩ := hm
  obtain rfl := A.toHomeomorph.injective he
  by_contra hij
  have := hy.2 i (by simpa using hij)
  simp at this

/-! ### The tetrahedron rounded to the ball -/

/-- The realisation of the complex of all nonempty sets of four vertices. -/
abbrev realisation : Set (Fin 4 → ℝ) :=
  ⋃ s ∈ {s : Finset (Fin 4) | s.Nonempty}, closedFace s

/-- The realisation is the standard tetrahedron. -/
theorem realisation_eq : realisation = stdSimplex ℝ (Fin 4) := by
  ext x
  simp only [mem_iUnion₂]
  exact ⟨fun ⟨_, _, h⟩ => h.1, fun h => ⟨Finset.univ, Finset.univ_nonempty, h,
    fun i hi => (hi (Finset.mem_univ i)).elim⟩⟩

/-- The realisation is compact. -/
instance : CompactSpace realisation :=
  isCompact_iff_compactSpace.1 (realisation_eq ▸ isCompact_stdSimplex ℝ (Fin 4))

/-- A point of the realisation has barycentric coordinates. -/
theorem mem_stdSimplex (x : realisation) : x.1 ∈ stdSimplex ℝ (Fin 4) :=
  realisation_eq ▸ x.2

/-- The point of space with the barycentric coordinates `x` along the vertices in the order `σ`. -/
def point (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  ∑ i, x i • simplexVertex 2 (σ i)

theorem point_eq (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ) :
    point σ x = ∑ i, x (σ.symm i) • simplexVertex 2 i := by
  refine Eq.trans ?_ (Equiv.sum_comp σ fun i => x (σ.symm i) • simplexVertex 2 i)
  simp [point]

/-- The barycentric coordinates of the point. -/
theorem coord_point (σ : Equiv.Perm (Fin 4)) {x : Fin 4 → ℝ} (hx : ∑ i, x i = 1) :
    coord (point σ x) = x ∘ σ.symm := by
  rw [point_eq]
  exact coord_sum (n := 2) ((Equiv.sum_comp σ.symm x).trans hx)

/-- The tetrahedron rounded to the ball, with the vertices in the order `σ`. -/
def roundFace (σ : Equiv.Perm (Fin 4)) (x : realisation) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  round (point σ x.1)

theorem continuous_roundFace (σ : Equiv.Perm (Fin 4)) : Continuous (roundFace σ) := by
  refine contDiff_round.continuous.comp ?_
  unfold point
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

theorem injective_roundFace (σ : Equiv.Perm (Fin 4)) : Injective (roundFace σ) := fun x y h => by
  have hx := mem_stdSimplex x
  have hy := mem_stdSimplex y
  have he := eq_of_round_eq (n := 2) (fun i => by rw [coord_point σ hx.2]; exact hx.1 _)
    (fun i => by rw [coord_point σ hy.2]; exact hy.1 _) h
  have hc := congrArg coord he
  rw [coord_point σ hx.2, coord_point σ hy.2] at hc
  exact Subtype.ext (σ.symm.surjective.injective_comp_right hc)

theorem range_roundFace (σ : Equiv.Perm (Fin 4)) :
    range (roundFace σ) = Metric.closedBall 0 1 := by
  ext z
  rw [mem_closedBall_zero_iff]
  refine ⟨?_, fun hz => ?_⟩
  · rintro ⟨x, rfl⟩
    exact norm_round_le _
  · obtain ⟨y, hy, rfl⟩ := exists_round_eq hz
    have hm : coord y ∘ σ ∈ stdSimplex ℝ (Fin 4) :=
      ⟨fun i => hy _, (Equiv.sum_comp σ (coord y)).trans (sum_coord y)⟩
    refine ⟨⟨_, realisation_eq.symm.subset hm⟩, congrArg round ?_⟩
    rw [point_eq]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sum_coord_smul y)
    simp

/-! ### Positive orderings -/

/-- The vertices in integer coordinates. -/
def intVertex (i : Fin 4) (k : Fin 3) : ℤ :=
  if i = 0 then -1 else if i = k.succ then 1 else 0

theorem simplexVertex_apply (i : Fin 4) (k : Fin 3) :
    simplexVertex 2 i k = (intVertex i k : ℝ) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [simplexVertex, intVertex]
  · by_cases hk : j = k <;> simp [simplexVertex, intVertex, hk, Fin.succ_ne_zero, Ne.symm]

/-- Six times the signed volume of the tetrahedron with the vertices in the order `w`. -/
def volume (w : Fin 4 → Fin 4) : ℤ :=
  (Matrix.of fun i j : Fin 3 => intVertex (w j.succ) i - intVertex (w 0) i).det

theorem volume_eq : ∀ w : Equiv.Perm (Fin 4), volume w = 4 * Equiv.Perm.sign w := by
  decide +kernel

/-- The point with the coordinates `t` along the sides at the vertex `w 0`. -/
def corner (w : Fin 4 → Fin 4) (t : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  simplexVertex 2 (w 0) +
    ∑ k : Fin 3, t k • (simplexVertex 2 (w k.succ) - simplexVertex 2 (w 0))

/-- Its linear part. -/
def cornerLinear (w : Fin 4 → Fin 4) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
  ∑ k : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight
    (simplexVertex 2 (w k.succ) - simplexVertex 2 (w 0))

theorem hasFDerivAt_corner (w : Fin 4 → Fin 4) (t : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (corner w) (cornerLinear w) t :=
  (HasFDerivAt.fun_sum fun k _ => ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := t)).smul_const
    (simplexVertex 2 (w k.succ) - simplexVertex 2 (w 0))).const_add _

theorem det_cornerLinear (w : Fin 4 → Fin 4) :
    LinearMap.det (cornerLinear w : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      volume w := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, volume,
    ← eq_intCast (Int.castRingHom ℝ), RingHom.map_det]
  congr 1
  ext i j
  simp [cornerLinear, LinearMap.toMatrix_apply, simplexVertex_apply]

/-- The point of the open tetrahedron with the coordinates `t` along the order `v`. -/
theorem point_map_barycentric (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → Fin 4)
    (t : TriangulationB.openSimplex 3) :
    point σ (stdSimplex.map v (TriangulationB.barycentric t)) = corner (σ ∘ v) t.1 := by
  classical
  rw [point]
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl
    fun a (ha : a ∈ Finset.univ.filter fun a => v a = i) =>
      congrArg (fun b => TriangulationB.barycentric t a • simplexVertex 2 (σ b))
        (Finset.mem_filter.1 ha).2.symm) ?_
  rw [Finset.sum_fiberwise Finset.univ v
    fun a => TriangulationB.barycentric t a • simplexVertex 2 (σ (v a)), Fin.sum_univ_succ]
  show (1 - ∑ i, t.1 i) • simplexVertex 2 (σ (v 0)) +
    ∑ i, t.1 i • simplexVertex 2 (σ (v i.succ)) = _
  simp only [corner, Function.comp_apply, smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul,
    ← Finset.sum_smul]
  abel

/-- A point of the open tetrahedron has positive coordinates. -/
theorem coord_corner_pos (w : Equiv.Perm (Fin 4)) (t : TriangulationB.openSimplex 3)
    (i : Fin 4) : 0 < coord (corner w t.1) i := by
  have hc := coord_point 1 (stdSimplex.map w (TriangulationB.barycentric t)).2.2
  rw [← show point 1 _ = corner w t.1 from point_map_barycentric 1 w t]
  refine lt_of_lt_of_eq ?_ (congrFun hc i).symm
  obtain ⟨a, rfl⟩ := w.surjective i
  have hb : 0 < TriangulationB.barycentric t a := by
    refine Fin.cases ?_ (fun j => ?_) a
    · exact sub_pos.2 t.2.2
    · exact t.2.1 j
  show 0 < (stdSimplex.map w (TriangulationB.barycentric t) : Fin 4 → ℝ) (w a)
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_pos' (fun b _ => (TriangulationB.barycentric t).2.1 b) ⟨a, by simp, hb⟩

/-- Inside the tetrahedron the rounding preserves or reverses orientation as the order of the
vertices does. -/
theorem preservesAt_round_corner (w : Equiv.Perm (Fin 4)) (t : TriangulationB.openSimplex 3) :
    (Equiv.Perm.sign w = 1 → ((Orientation.euclidean 3).restrictOpens
      (TriangulationB.openSimplex 3)).PreservesAt (Orientation.euclidean 3)
        ((round ∘ corner w) ∘ Subtype.val) t) ∧
    (Equiv.Perm.sign w = -1 → ((Orientation.euclidean 3).restrictOpens
      (TriangulationB.openSimplex 3)).PreservesAt (-Orientation.euclidean 3)
        ((round ∘ corner w) ∘ Subtype.val) t) := by
  have hd := ((contDiff_round (n := 2)).differentiable (by simp) (corner w t.1)).hasFDerivAt.comp
    t.1 (hasFDerivAt_corner w t.1)
  have hdet : LinearMap.det (fderiv ℝ (round ∘ corner w) t.1 :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        LinearMap.det (fderiv ℝ round (corner w t.1) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) * volume w := by
    rw [hd.fderiv, ← det_cornerLinear]
    exact LinearMap.det_comp _ _
  have hpos := det_fderiv_round_pos (n := 2) (coord_corner_pos w t)
  have hval := Orientation.restrictOpens_preserves (Orientation.euclidean 3)
    (TriangulationB.openSimplex 3) t
  have hvd := (contMDiff_subtype_val (I := 𝓡 3) (n := 1)
    (U := TriangulationB.openSimplex 3)).mdifferentiableAt (x := t) one_ne_zero
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine Orientation.PreservesAt.comp ?_ hval hd.differentiableAt.mdifferentiableAt hvd
    refine Orientation.preservesAt_of_det_mfderiv_pos rfl rfl mfderiv_eq_fderiv ?_
    rw [hdet, volume_eq, h]
    exact mul_pos hpos (by norm_num)
  · refine Orientation.PreservesAt.comp ?_ hval hd.differentiableAt.mdifferentiableAt hvd
    refine Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl mfderiv_eq_fderiv ?_
    rw [hdet, volume_eq, h]
    exact mul_neg_of_pos_of_neg hpos (by norm_num)

/-! ### The ball as a cobordism -/

/-- The cobordism `V` from the empty surface to the sphere is the closed unit ball, by the map `ι`
to space, which preserves orientation and is the inclusion on the sphere. -/
def IsBall (V : TwoBordism (emptyBordism (ClosedOrientedManifold.empty 1)
      (ClosedOrientedManifold.empty 1)) (BordismB.sphere 1))
    (ι : V.carrier → EuclideanSpace ℝ (Fin (2 + 1))) : Prop :=
  IsSmoothDomain ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ι ∧
    V.orientation.Preserves (Orientation.euclidean (2 + 1)) ι ∧
    range ι = Metric.closedBall 0 1 ∧
    ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1,
      ι (V.targetCollar (⟨0, le_rfl⟩, z)) = z

/-- The ball is a cobordism from the empty surface to the sphere. -/
theorem exists_isBall : ∃ V ι, IsBall V ι := by
  obtain ⟨W, ι, hsm, ho, hr, hout⟩ := exists_spaceBall
  refine ⟨SignatureBall.toTwoBordism W, ι ∘ (SignatureBall.carrierDiffeomorph W).symm,
    hsm.comp_diffeomorph _, fun x => ?_, ?_, fun z => ?_⟩
  · have hp : (SignatureBall.carrierOrientation W).Preserves W.orientation
        (SignatureBall.carrierDiffeomorph W).symm := ModelChange.preserves_equiv_symm _ _ _
    exact Orientation.PreservesAt.comp (o := SignatureBall.carrierOrientation W) (ho _) (hp x)
      (hsm.contMDiff.mdifferentiable (by simp) _)
      ((SignatureBall.carrierDiffeomorph W).symm.mdifferentiable (by simp) _)
  · exact ((SignatureBall.carrierDiffeomorph W).symm.surjective.range_comp ι).trans hr
  · have h0 : (⟨0, le_rfl⟩ : EuclideanHalfSpace 1) = halfLineMk 0 :=
      (halfLine_ext (halfLineCoord_mk_of_nonneg le_rfl)).symm
    exact (congrArg (fun t => ι (W.outCollar (t, z))) h0).trans (hout z)

variable {V : TwoBordism (emptyBordism (ClosedOrientedManifold.empty 1)
    (ClosedOrientedManifold.empty 1)) (BordismB.sphere 1)}
  {ι : V.carrier → EuclideanSpace ℝ (Fin (2 + 1))} (h : IsBall V ι) (σ : Equiv.Perm (Fin 4))

/-- The ball as the realisation of one tetrahedron. -/
def ballHomeomorph : realisation ≃ₜ V.carrier :=
  (((continuous_roundFace σ).isClosedEmbedding
    (injective_roundFace σ)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr ((range_roundFace σ).trans h.2.2.1.symm))).trans
    (h.1.contMDiff.continuous.isClosedEmbedding h.1.injective).isEmbedding.toHomeomorph.symm

/-- In space the homeomorphism is the rounding. -/
theorem ballHomeomorph_apply (x : realisation) : ι (ballHomeomorph h σ x) = roundFace σ x :=
  congrArg Subtype.val
    ((h.1.contMDiff.continuous.isClosedEmbedding
      h.1.injective).isEmbedding.toHomeomorph.apply_symm_apply
        ((Homeomorph.setCongr ((range_roundFace σ).trans h.2.2.1.symm))
          (((continuous_roundFace σ).isClosedEmbedding
            (injective_roundFace σ)).isEmbedding.toHomeomorph x)))

variable (r : V.carrier → V.carrier → Prop) (hr : ∀ a b, ¬ r a b)

/-- The ball triangulated by one tetrahedron, with the vertices in the order `σ`, moved to a
quotient that collapses nothing. -/
def ballTriangulation : TriangulationB (Quot r) where
  numVertices := 4
  faces := {s | s.Nonempty}
  nonempty_of_mem _ hs := hs
  down_closed _ _ _ _ ht := ht
  singleton_mem := Finset.singleton_nonempty
  toHomeomorph := (ballHomeomorph h σ).trans (SphereTriangulation.homeomorphQuot r hr)

/-- The orders of the vertices of the tetrahedron with the sign `e`. -/
abbrev ordersOfSign (e : ℤˣ) : Set (Fin 4 → Fin 4) :=
  {v | ∃ π : Equiv.Perm (Fin 4), Equiv.Perm.sign π = e ∧ ⇑π = v}

/-- The positive orderings, for an orientation of the ball that corresponds to `o`: those whose sign
is that of the orders along which the rounding is positive for `o`. -/
theorem isPositiveOrderingOver_iff {oV : Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) V.carrier}
    {o : Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (hι : oV.Preserves o ι) {e : ℤˣ}
    (ho : ∀ (w : Equiv.Perm (Fin 4)) (t : TriangulationB.openSimplex 3),
      (Equiv.Perm.sign w = e → ((Orientation.euclidean 3).restrictOpens
        (TriangulationB.openSimplex 3)).PreservesAt o ((round ∘ corner w) ∘ Subtype.val) t) ∧
      (Equiv.Perm.sign w = -e → ((Orientation.euclidean 3).restrictOpens
        (TriangulationB.openSimplex 3)).PreservesAt (-o) ((round ∘ corner w) ∘ Subtype.val) t))
    (v : Fin 4 → Fin 4) :
    (ballTriangulation h σ r hr).IsPositiveOrderingOver oV (Quot.mk r) v ↔
      v ∈ ordersOfSign (e * Equiv.Perm.sign σ) := by
  have hr' : ∀ t, (stdSimplex.map v (TriangulationB.barycentric t) : Fin 4 → ℝ) ∈ realisation :=
    fun t => realisation_eq.symm.subset (stdSimplex.map v (TriangulationB.barycentric t)).2
  have hcomp : ∀ F : TriangulationB.openSimplex 3 → V.carrier,
      (∀ t, F t = ballHomeomorph h σ ⟨_, hr' t⟩) → ι ∘ F = (round ∘ corner (σ ∘ v)) ∘ Subtype.val :=
    fun F hF => funext fun t => by
      rw [comp_apply, hF t]
      exact (ballHomeomorph_apply h σ _).trans (congrArg round (point_map_barycentric σ v t))
  constructor
  · rintro ⟨hv, hm, F, hF, hp⟩
    obtain ⟨π, rfl⟩ : ∃ π : Equiv.Perm (Fin 4), ⇑π = v :=
      ⟨Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv), rfl⟩
    let t : TriangulationB.openSimplex 3 := ⟨WithLp.toLp 2 fun _ => 1 / 4, fun i => by
      show (0 : ℝ) < 1 / 4
      norm_num, by simp; norm_num⟩
    have h1 := Orientation.PreservesAt.comp (hι (F t)) (hp t)
      (h.1.contMDiff.mdifferentiable (by simp) _)
      (ShortProofs.TuraevViroExtended.mdifferentiableAt_of_preservesAt (hp t))
    rw [hcomp F fun t => (SphereTriangulation.homeomorphQuot r hr).injective (hF t)] at h1
    refine ⟨π, ?_, rfl⟩
    have hsign : ∀ a b e : ℤˣ, a * b ≠ -e → b = e * a := by decide
    refine hsign _ _ _ fun hs => h1.not_neg ((ho (σ * π) t).2 ?_)
    rw [Equiv.Perm.sign_mul, hs]
  · rintro ⟨π, hπ, rfl⟩
    let F : TriangulationB.openSimplex 3 → V.carrier := fun t => ballHomeomorph h σ ⟨_, hr' t⟩
    have hF : ι ∘ F = _ := hcomp F fun t => rfl
    refine ⟨π.injective, Finset.univ_nonempty.image π, F, fun t => rfl, fun t => ?_⟩
    have hcd : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ((round ∘ corner (σ ∘ π)) ∘ Subtype.val) t := by
      refine ContMDiffAt.comp t (ContDiffAt.contMDiffAt ?_) contMDiff_subtype_val.contMDiffAt
      refine contDiff_round.contDiffAt.comp _ (ContDiff.contDiffAt ?_)
      unfold corner
      fun_prop
    refine Orientation.PreservesAt.of_comp_left (hι _) ?_
      (h.1.contMDiff.mdifferentiable (by simp) _)
      ((h.1.lift (𝓡 3) F t ?_).mdifferentiableAt (by simp))
    · rw [hF]
      refine (ho (σ * π) t).1 ?_
      rw [Equiv.Perm.sign_mul, hπ, mul_comm, mul_assoc, Int.units_mul_self, mul_one]
    · exact hF ▸ hcd

/-- The positive orderings of the ball. -/
theorem setOf_isPositiveOrderingOver :
    {v | (ballTriangulation h σ r hr).IsPositiveOrderingOver V.orientation (Quot.mk r) v} =
      ordersOfSign (Equiv.Perm.sign σ) :=
  Set.ext fun v => (isPositiveOrderingOver_iff h σ r hr h.2.1 preservesAt_round_corner v).trans
    (Iff.of_eq (congrArg (v ∈ ordersOfSign ·) (one_mul _)))

/-- The positive orderings of the ball with the opposite orientation. -/
theorem setOf_isPositiveOrderingOver_neg :
    {v | (ballTriangulation h σ r hr).IsPositiveOrderingOver (-V.orientation) (Quot.mk r) v} =
      ordersOfSign (-Equiv.Perm.sign σ) :=
  Set.ext fun v => (isPositiveOrderingOver_iff h σ r hr (e := -1)
    (Orientation.preserves_neg_neg_iff.2 h.2.1) (fun w t =>
      ⟨(preservesAt_round_corner w t).2, fun hw => by
        rw [Orientation.neg_neg]
        exact (preservesAt_round_corner w t).1 (hw.trans (neg_neg _))⟩) v).trans
    (Iff.of_eq (congrArg (v ∈ ordersOfSign ·) (neg_one_mul _)))

/-- **The boundary.**  The faces of the tetrahedron triangulate the sphere, with the vertices in the
order `σ`. -/
theorem toHomeomorph_ballTriangulation (x : stdSimplex ℝ (Fin 4))
    (hx : (x : Fin 4 → ℝ) ∈ (BordismB.sphere.triangulation 1).complex.stdRealization)
    (hy : (stdSimplex.map σ.symm x : Fin 4 → ℝ) ∈
      (ballTriangulation h σ r hr).complex.stdRealization) :
    (ballTriangulation h σ r hr).toHomeomorph ⟨_, hy⟩ = Quot.mk r (V.targetCollar (⟨0, le_rfl⟩,
      (BordismB.sphere.triangulation 1).toHomeomorph ⟨_, hx⟩)) := by
  have hp : point σ (stdSimplex.map σ.symm x) = ∑ i, x.1 i • simplexVertex 2 i := by
    rw [point_eq]
    refine Finset.sum_congr rfl fun i _ => congrArg (· • simplexVertex 2 i) ?_
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_single i (fun k hk hki =>
      absurd (σ.symm.injective (Finset.mem_filter.1 hk).2) hki) fun h => (h (by simp)).elim
  obtain ⟨-, i, hi⟩ := mem_realization_simplexBoundary_iff.1 hx
  refine congrArg (Quot.mk r) (h.1.injective ?_)
  refine (ballHomeomorph_apply h σ ⟨_, hy⟩).trans (Eq.trans ?_ (h.2.2.2 _).symm)
  refine Eq.trans ?_ (coe_simplexBoundaryHomeomorphSphere 2 ⟨_, hx⟩).symm
  have h0 : coord (∑ i, x.1 i • simplexVertex 2 i) i = 0 :=
    (congrFun (coord_sum (n := 2) x.2.2) i).trans hi
  exact (congrArg round hp).trans (round_of_coord_eq_zero h0)

/-- Only with the vertices in their own order does an increasing map of vertices carry those of the
sphere to those of the ball. -/
theorem eq_one_of_simplex_image {f : Fin 4 → Fin 4} (hf : StrictMono f)
    (hc : ∀ i, (ballTriangulation h σ r hr).simplex (Finset.image f {i}) =
      (fun q => Quot.mk r (V.targetCollar (⟨0, le_rfl⟩, q))) ''
        (BordismB.sphere.triangulation 1).simplex {i}) : σ = 1 := by
  have hid : f = id := by
    have : ∀ g : Fin 4 → Fin 4, g 0 < g 1 → g 1 < g 2 → g 2 < g 3 → g = id := by decide +kernel
    exact this f (hf (by decide)) (hf (by decide)) (hf (by decide))
  refine Equiv.ext fun i => ?_
  have h2 := simplex_image_eq (BordismB.sphere.triangulation 1) (ballTriangulation h σ r hr)
    (g := fun q => Quot.mk r (V.targetCollar (⟨0, le_rfl⟩, q))) σ.symm.injective
    (toHomeomorph_ballTriangulation h σ r hr) ((BordismB.sphere.triangulation 1).singleton_mem i)
    ((Finset.singleton_nonempty i).image σ.symm)
  have h3 : f i = σ.symm i := eq_of_simplex_singleton_eq (ballTriangulation h σ r hr)
    ((congrArg (ballTriangulation h σ r hr).simplex (Finset.image_singleton f i)).symm.trans
      (((hc i).trans h2.symm).trans (congrArg (ballTriangulation h σ r hr).simplex
        (Finset.image_singleton σ.symm i))))
  rw [hid] at h3
  exact (σ.symm_apply_eq.1 h3.symm).symm

/-- So only then does it give the sphere in barycentric coordinates. -/
theorem eq_one_of_toHomeomorph {f : Fin 4 → Fin 4} (hf : StrictMono f)
    (hc : ∀ (x : stdSimplex ℝ (Fin 4))
      (hx : (x : Fin 4 → ℝ) ∈ (BordismB.sphere.triangulation 1).complex.stdRealization)
      (hy : (stdSimplex.map f x : Fin 4 → ℝ) ∈
        (ballTriangulation h σ r hr).complex.stdRealization),
      (ballTriangulation h σ r hr).toHomeomorph ⟨_, hy⟩ = Quot.mk r (V.targetCollar (⟨0, le_rfl⟩,
        (BordismB.sphere.triangulation 1).toHomeomorph ⟨_, hx⟩))) : σ = 1 :=
  eq_one_of_simplex_image h σ r hr hf fun i =>
    simplex_image_eq (BordismB.sphere.triangulation 1) (ballTriangulation h σ r hr)
      (g := fun q => Quot.mk r (V.targetCollar (⟨0, le_rfl⟩, q))) hf.injective hc
      ((BordismB.sphere.triangulation 1).singleton_mem i) ((Finset.singleton_nonempty i).image f)

/-! ### The tetrahedron relative to its boundary -/

open PreAbstractSimplicialComplex

/-- The orders of one sign orient the tetrahedron. -/
theorem isOrientation_ordersOfSign (e : ℤˣ) :
    (⊤ : PreAbstractSimplicialComplex (Fin 4)).IsOrientation (ordersOfSign e) := by
  refine ⟨fun v ⟨π, _, hv⟩ => ⟨hv ▸ π.injective, Finset.univ_nonempty.image v⟩, ?_, ?_,
    Set.toFinite _, fun s _ => (Finset.card_le_univ s).trans (by simp)⟩
  · intro v hv _ π
    obtain ⟨σ, rfl⟩ : ∃ σ : Equiv.Perm (Fin 4), ⇑σ = v :=
      ⟨Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv), rfl⟩
    have hmem : ∀ τ : Equiv.Perm (Fin 4), ⇑τ ∈ ordersOfSign e ↔ Equiv.Perm.sign τ = e := fun τ =>
      ⟨fun ⟨ρ, h, h'⟩ => DFunLike.coe_injective h' ▸ h, fun h => ⟨τ, h, rfl⟩⟩
    rw [show ⇑σ ∘ ⇑π = ⇑(σ * π) from rfl, hmem, hmem, map_mul]
    have : ∀ a b e : ℤˣ, (a * b = e ↔ (a = e ↔ b = 1)) := by decide
    exact this _ _ _
  · intro v w hv _ hw _ h0 hi
    obtain ⟨i, hi0⟩ := (Finite.injective_iff_surjective.1 hw) (v 0)
    by_cases h : i = 0
    · exact absurd (h ▸ hi0).symm h0
    · exact absurd ((hi i h).trans hi0) fun h' => h (hv h')

/-- The link of a vertex of the tetrahedron is the opposite triangle. -/
theorem exists_image_succAbove_iff : ∀ (k : Fin 4) (u : Finset (Fin 4)),
    (∃ w : Finset (Fin 3), w.Nonempty ∧ w.image k.succAbove = u) ↔
      u.Nonempty ∧ Disjoint {k} u ∧ ({k} ∪ u).Nonempty := by
  decide +kernel

/-- The tetrahedron is a manifold with boundary. -/
theorem isCombinatorialManifoldWithBoundary_tetrahedron (dec : DecidableEq (Fin 4 →₀ ℝ)) :
    @Geometry.SimplicialComplex.IsCombinatorialManifoldWithBoundary _ _ _ dec
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) (⊤ : PreAbstractSimplicialComplex (Fin 4)))
      3 := by
  obtain rfl : dec = fun a b => Finsupp.instDecidableEq a b := Subsingleton.elim _ _
  refine ⟨Geometry.SimplicialComplex.finite_faces_onFinsupp _, fun v hv => ?_⟩
  obtain ⟨k, -, rfl⟩ :=
    Geometry.SimplicialComplex.exists_single_eq_of_mem_vertices_onFinsupp hv
  rw [Geometry.SimplicialComplex.link_single_onFinsupp ⊤
    ((⊤ : PreAbstractSimplicialComplex (Fin 3)).map k.succAbove) k (exists_image_succAbove_iff k)]
  exact Or.inr (Geometry.SimplicialComplex.nonempty_plEquiv_onFinsupp_map ⊤
    (Fin.succAbove_right_injective (p := k)))

/-- The boundary of the tetrahedron consists of its proper faces. -/
theorem mem_boundary_tetrahedron_iff (dec : DecidableEq (Fin 4 →₀ ℝ)) (s : Finset (Fin 4)) :
    (@Finset.image _ _ dec (fun x => Finsupp.single x (1 : ℝ)) s) ∈
        ((Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ)
          (⊤ : PreAbstractSimplicialComplex (Fin 4))).boundary 3).faces ↔
      s.Nonempty ∧ s ≠ Finset.univ := by
  obtain rfl : dec = fun a b => Finsupp.instDecidableEq a b := Subsingleton.elim _ _
  have hi := Geometry.SimplicialComplex.single_one_injective (ι := Fin 4)
  open Geometry.SimplicialComplex in
  constructor
  · rintro ⟨ha, u, hu, hau, hcard, -⟩
    obtain ⟨b, hb, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hu
    rw [Finset.card_image_of_injective _ hi] at hcard
    rw [Finset.image_subset_image_iff hi] at hau
    refine ⟨(image_single_mem_faces_onFinsupp ⊤ s).1 ha, fun h => ?_⟩
    have := Finset.card_le_card (h ▸ hau)
    rw [hcard] at this
    exact absurd this (by decide)
  · rintro ⟨hs, hne⟩
    obtain ⟨x, hx⟩ : ∃ x, x ∉ s := by
      by_contra hcon
      push Not at hcon
      exact hne (Finset.eq_univ_iff_forall.2 hcon)
    have hcard : (Finset.univ.erase x).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x)]
      rfl
    refine ⟨(image_single_mem_faces_onFinsupp ⊤ s).2 hs, _,
      (image_single_mem_faces_onFinsupp ⊤ (Finset.univ.erase x)).2
        (Finset.card_pos.1 (hcard ▸ three_pos)), Finset.image_subset_image fun y hy =>
          Finset.mem_erase.2 ⟨fun h => hx (h ▸ hy), Finset.mem_univ y⟩,
      (Finset.card_image_of_injective _ hi).trans hcard, Finset.univ.image _,
      ⟨(image_single_mem_faces_onFinsupp ⊤ Finset.univ).2 Finset.univ_nonempty,
        Finset.image_subset_image (Finset.subset_univ _),
        (Finset.card_image_of_injective _ hi).trans rfl⟩, ?_⟩
    rintro w ⟨hw, -, hwcard⟩
    obtain ⟨c, hc, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hw
    rw [Finset.card_image_of_injective _ hi] at hwcard
    rw [Finset.eq_univ_of_card c hwcard]

/-- An increasing triangle of the boundary is positive when the tetrahedron, with the opposite
vertex last, is negative. -/
theorem mem_ordersOfSign_iff : ∀ (t : Fin 3 → Fin 4) (w : Fin 4), t 0 < t 1 → t 1 < t 2 →
    (∀ i, t i ≠ w) → (![t 0, t 1, t 2, w] ∈ ordersOfSign (-1) ↔ t ∈ positiveFacets 2) ∧
      (![t 0, t 1, t 2, w] ∈ ordersOfSign 1 ↔ t ∉ positiveFacets 2) := by
  decide +kernel

variable {K : PreAbstractSimplicialComplex (Fin 4)} {K' : PreAbstractSimplicialComplex (Fin 0)}
  {P' : Set (Fin 3 → Fin 0)} {v : Fin 0 → Fin 4} {v' : Fin 0 → Fin 0}
  {P : Set (Fin 3 → Fin 4)} {Q : Set (Fin 4 → Fin 4)}

/-- The tetrahedron as a cobordism from its boundary to the empty surface. -/
def relativeTo (S : DiscClosure K P v) (S' : DiscClosure K' P' v')
    (hK : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ) (hP : P = positiveFacets 2)
    (hQ : Q = ordersOfSign (-1)) : RelativeComplex S S' ⊤ Q where
  source := id
  target := Fin.elim0
  source_strictMono := strictMono_id
  target_strictMono a := a.elim0
  singleton_mem := Finset.singleton_nonempty
  isManifold := isCombinatorialManifoldWithBoundary_tetrahedron _
  isOrientation := hQ ▸ isOrientation_ordersOfSign (-1)
  boundary_faces s := (mem_boundary_tetrahedron_iff _ s).trans
    ⟨fun h => Or.inl ⟨s, (hK s).2 h, Finset.image_id⟩, by
      rintro (⟨a, ha, rfl⟩ | ⟨a, ha, -⟩)
      · rw [Finset.image_id]
        exact (hK a).1 ha
      · exact (K'.isRelLowerSet_faces ha).1.choose.elim0⟩
  common_faces a ha a' ha' := (K'.isRelLowerSet_faces ha').1.choose.elim0
  source_orientation t w ht _ hw _ := by
    rw [hQ, hP]
    exact (mem_ordersOfSign_iff t w (ht (by decide)) (ht (by decide)) fun i hi => hw ⟨i, hi⟩).1
  target_orientation t := (t 0).elim0
  disc_sides j := j.elim0

/-- The tetrahedron as a cobordism from the empty surface to its boundary. -/
def relativeFrom (S' : DiscClosure K' P' v') (S : DiscClosure K P v)
    (hK : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ) (hP : P = positiveFacets 2)
    (hQ : Q = ordersOfSign 1) : RelativeComplex S' S ⊤ Q where
  source := Fin.elim0
  target := id
  source_strictMono a := a.elim0
  target_strictMono := strictMono_id
  singleton_mem := Finset.singleton_nonempty
  isManifold := isCombinatorialManifoldWithBoundary_tetrahedron _
  isOrientation := hQ ▸ isOrientation_ordersOfSign 1
  boundary_faces s := (mem_boundary_tetrahedron_iff _ s).trans
    ⟨fun h => Or.inr ⟨s, (hK s).2 h, Finset.image_id⟩, by
      rintro (⟨a, ha, -⟩ | ⟨a, ha, rfl⟩)
      · exact (K'.isRelLowerSet_faces ha).1.choose.elim0
      · rw [Finset.image_id]
        exact (hK a).1 ha⟩
  common_faces a ha := (K'.isRelLowerSet_faces ha).1.choose.elim0
  source_orientation t := (t 0).elim0
  target_orientation t w ht _ hw _ := by
    rw [hQ, hP]
    exact (mem_ordersOfSign_iff t w (ht (by decide)) (ht (by decide)) fun i hi => hw ⟨i, hi⟩).2
  disc_sides j := j.elim0

end TuraevViro.BallTriangulation

end
