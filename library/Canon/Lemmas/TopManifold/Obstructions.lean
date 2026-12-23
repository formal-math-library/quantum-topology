/-
Necessary conditions for submanifolds and locally flat knots, and the non-examples they give.
-/
import Canon.Lemmas.TopManifold.SubmanifoldBasic
import Canon.Lemmas.Topology.CircleMaps
import Canon.Lemmas.Topology.BorsukUlam
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Surface.Curve
import Mathlib.Analysis.Normed.Module.Connected
import Canon.Lemmas.TopManifold.Obstructions.Basic

/-!
# Obstructions to being a submanifold or a knot

Further necessary conditions for the notions of `Canon/TopManifold/Submanifold.lean`, beside
those of `Canon/Lemmas/TopManifold/SubmanifoldBasic.lean`.

* A submanifold of positive dimension has no isolated point: every point has a companion
  (`IsSubmanifold.exists_ne`, from the three chart types).
* The image of a locally flat knot is connected and carries no injective continuous real
  function; the diameter of the closed unit ball of `ℝ³`, an arc, is a proper submanifold of
  dimension one that is not the image of a knot (`not_isKnotImage_flatArc`).  The image of a
  locally flat knot is the same as a simple closed curve, in the sense of
  `Canon/Surface/Curve.lean`, that is a proper submanifold of dimension one
  (`isKnotImage_iff_isSimpleClosedCurve`).
* A point of a set is not at once of type (α) and of type (γ), by invariance of domain in the
  dimension of the set (`HasFlatChartAt.not_hasInteriorBoundaryChartAt`).  So a proper
  submanifold has no point of type (γ) (`IsProperSubmanifold.not_hasInteriorBoundaryChartAt`),
  and the model half-planes of `ℝⁿ` are submanifolds that are not proper
  (`not_isProperSubmanifold_halfPlane`).
* A set that maps continuously and injectively to the plane, for instance a set homeomorphic to
  the closed unit disc, is not a proper submanifold of dimension `k ≥ 3`
  (`not_isProperSubmanifold_of_injOn_plane`, `not_isProperSubmanifold_of_homeomorph_disc`), by
  the Borsuk–Ulam theorem.
* A proper submanifold of dimension `k + 1` of an `(n + 1)`-manifold meets the boundary of the
  manifold in a proper submanifold of dimension `k` of the boundary
  (`IsProperSubmanifold.preimage_boundary`): a chart of type (β), restricted to the boundary, is
  a chart of type (α) there.
* A submanifold of dimension smaller than that of the ambient manifold has empty interior
  (`IsSubmanifold.interior_eq_empty`), and a proper submanifold of dimension zero does not meet
  the boundary of the ambient manifold (`IsProperSubmanifold.disjoint_boundary_of_dim_zero`).
-/

open Set Metric Topology

namespace TopManifold

section Basic

variable {M : Type*} [TopologicalSpace M]

/-- The multiples of the first basis vector lie in every model plane of positive dimension. -/
theorem coordPlane_single_zero_mem {n k : ℕ} [NeZero n] (hk : 0 < k) (t : ℝ) :
    EuclideanSpace.single (0 : Fin n) t ∈ coordPlane n k := by
  intro i hi
  have hi0 : i ≠ 0 := by
    rintro rfl
    simp at hi
    exact hk.not_ge hi.le
  simp [hi0]

/-- Moving a point of the model plane along the first coordinate keeps it in the plane. -/
theorem add_single_zero_mem_coordPlane {n k : ℕ} [NeZero n] (hk : 0 < k)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ coordPlane n k) (t : ℝ) :
    v + EuclideanSpace.single (0 : Fin n) t ∈ coordPlane n k := by
  intro i hi
  have h1 := coordPlane_single_zero_mem hk t i hi
  have h2 := hv i hi
  simp only [PiLp.add_apply, h1, h2, add_zero]

/-- Moving a point of `ℝⁿ` along the first coordinate by a non-zero amount changes it. -/
theorem add_single_zero_ne {n : ℕ} [NeZero n] (v : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht : t ≠ 0) : v + EuclideanSpace.single (0 : Fin n) t ≠ v := by
  intro h
  have h0 : EuclideanSpace.single (0 : Fin n) t = 0 := by
    simpa using h
  have h1 : (EuclideanSpace.single (0 : Fin n) t) 0 = 0 := by rw [h0]; rfl
  simp at h1
  exact ht h1

/-! ### Submanifolds of positive dimension have no isolated points -/

/-- A set with a chart of type (α) of positive dimension at one of its points `x` has a point
other than `x`. -/
theorem HasFlatChartAt.exists_ne {n k : ℕ} [NeZero n] {S : Set M} {x : M}
    (h : HasFlatChartAt n k S x) (hx : x ∈ S) (hk : 0 < k) : ∃ y ∈ S, y ≠ x := by
  obtain ⟨Φ, hxs, hΦ⟩ := h
  have hc : Φ x ∈ Φ.target ∩ coordPlane n k := hΦ ▸ mem_image_of_mem Φ ⟨hxs, hx⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Φ.open_target (Φ x) hc.1
  have hv : Φ x + EuclideanSpace.single (0 : Fin n) (r / 2) ∈ Φ.target ∩ coordPlane n k := by
    refine ⟨hball ?_, add_single_zero_mem_coordPlane hk hc.2 _⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.single, PiLp.norm_single,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  obtain ⟨y, hy, hyv⟩ : Φ x + EuclideanSpace.single (0 : Fin n) (r / 2) ∈ Φ '' (Φ.source ∩ S) :=
    hΦ ▸ hv
  refine ⟨y, hy.2, ?_⟩
  rintro rfl
  exact add_single_zero_ne _ (by positivity) hyv.symm

/-- A set with a chart of type (β) at one of its points `x` has a point other than `x`. -/
theorem HasBoundaryChartAt.exists_ne {n k : ℕ} [NeZero n] {S : Set M} {x : M}
    (h : HasBoundaryChartAt n k S x) (hx : x ∈ S) : ∃ y ∈ S, y ≠ x := by
  obtain ⟨hk, Φ, hxs, -, hΦ⟩ := h
  have hc : Φ x ∈ Φ.target ∩ {y | y.1 ∈ coordPlane n k} := hΦ ▸ mem_image_of_mem Φ ⟨hxs, hx⟩
  have hnonneg : ∀ t : ℝ, 0 ≤ ((Φ x).1 + EuclideanSpace.single (0 : Fin n) |t|) 0 := by
    intro t
    have h1 : ((Φ x).1 + EuclideanSpace.single (0 : Fin n) |t|) 0 = (Φ x).1 0 + |t| := by
      simp
    rw [h1]
    exact add_nonneg (Φ x).2 (abs_nonneg t)
  let j : ℝ → EuclideanHalfSpace n := fun t =>
    ⟨(Φ x).1 + EuclideanSpace.single (0 : Fin n) |t|, hnonneg t⟩
  have hjc : Continuous j := by
    refine Continuous.subtype_mk (continuous_const.add ?_) _
    have : Continuous fun t : ℝ => EuclideanSpace.single (0 : Fin n) |t| := by
      have h2 : (fun t : ℝ => EuclideanSpace.single (0 : Fin n) |t|) =
          fun t : ℝ => |t| • EuclideanSpace.single (0 : Fin n) (1 : ℝ) := by
        funext t
        ext i
        by_cases hi : i = 0 <;> simp [hi]
      rw [h2]
      fun_prop
    exact this
  have hj0 : j 0 = Φ x := by
    apply Subtype.ext
    simp [j]
  have hopen : IsOpen (j ⁻¹' Φ.target) := Φ.open_target.preimage hjc
  have h0mem : (0 : ℝ) ∈ j ⁻¹' Φ.target := by
    show j 0 ∈ Φ.target
    rw [hj0]
    exact hc.1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0mem
  have hin : r / 2 ∈ j ⁻¹' Φ.target := by
    apply hball
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hv : j (r / 2) ∈ Φ.target ∩ {y | y.1 ∈ coordPlane n k} :=
    ⟨hin, add_single_zero_mem_coordPlane hk hc.2 _⟩
  obtain ⟨y, hy, hyv⟩ : j (r / 2) ∈ Φ '' (Φ.source ∩ S) := hΦ ▸ hv
  refine ⟨y, hy.2, ?_⟩
  rintro rfl
  have h3 : (Φ y).1 + EuclideanSpace.single (0 : Fin n) |r / 2| = (Φ y).1 :=
    (congrArg Subtype.val hyv).symm
  exact add_single_zero_ne _ (abs_pos.2 (by positivity)).ne' h3

/-- A set with a chart of type (γ) at one of its points `x` has a point other than `x`. -/
theorem HasInteriorBoundaryChartAt.exists_ne {n k : ℕ} [NeZero n] {S : Set M} {x : M}
    (h : HasInteriorBoundaryChartAt n k S x) (hx : x ∈ S) : ∃ y ∈ S, y ≠ x := by
  obtain ⟨hk, Φ, hxs, hx0, hΦ⟩ := h
  have hc : Φ x ∈ Φ.target ∩ {y | y ∈ coordPlane n k ∧ 0 ≤ y 0} :=
    hΦ ▸ mem_image_of_mem Φ ⟨hxs, hx⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Φ.open_target (Φ x) hc.1
  have hv : Φ x + EuclideanSpace.single (0 : Fin n) (r / 2) ∈
      Φ.target ∩ {y | y ∈ coordPlane n k ∧ 0 ≤ y 0} := by
    refine ⟨hball ?_, add_single_zero_mem_coordPlane hk hc.2.1 _, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.single, PiLp.norm_single,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · have h1 : (Φ x + EuclideanSpace.single (0 : Fin n) (r / 2)) 0 = Φ x 0 + r / 2 := by
        simp
      rw [h1, hx0]
      positivity
  obtain ⟨y, hy, hyv⟩ : Φ x + EuclideanSpace.single (0 : Fin n) (r / 2) ∈ Φ '' (Φ.source ∩ S) :=
    hΦ ▸ hv
  refine ⟨y, hy.2, ?_⟩
  rintro rfl
  exact add_single_zero_ne _ (by positivity) hyv.symm

/-- A submanifold of positive dimension has no isolated point; in particular each of its points
has a companion. -/
theorem IsSubmanifold.exists_ne {n k : ℕ} {S : Set M} (h : IsSubmanifold n k S)
    (hk : 0 < k) {x : M} (hx : x ∈ S) : ∃ y ∈ S, y ≠ x := by
  have : NeZero n := ⟨by have := h.2.1; exact (hk.trans_le this).ne'⟩
  rcases h.2.2 x hx with h1 | ⟨_, h1 | h1⟩
  · exact h1.exists_ne hx hk
  · exact h1.exists_ne hx
  · exact h1.exists_ne hx

/-- A proper submanifold of positive dimension has no isolated point, whatever the ambient
space. -/
theorem IsProperSubmanifold.exists_ne {n k : ℕ} [NeZero n] {S : Set M}
    (h : IsProperSubmanifold n k S) (hk : 0 < k) {x : M} (hx : x ∈ S) : ∃ y ∈ S, y ≠ x :=
  (h.2.2 x hx).elim (fun h1 => h1.exists_ne hx hk) fun h1 => h1.exists_ne hx

/-- A point is not a proper submanifold of positive dimension. -/
theorem not_isProperSubmanifold_singleton {n k : ℕ} [NeZero n] (hk : 0 < k) (x : M) :
    ¬ IsProperSubmanifold n k ({x} : Set M) := fun h => by
  obtain ⟨y, hy, hyx⟩ := h.exists_ne hk (mem_singleton x)
  exact hyx hy

/-! ### Knots -/

variable {Y : Type*} [TopologicalSpace Y]

/-- The image of a locally flat knot is connected. -/
theorem IsKnotImage.isConnected {K : Set Y} (h : IsKnotImage K) : IsConnected K := by
  obtain ⟨-, ⟨e⟩⟩ := h
  have h1 : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank]
    simp
  have : ConnectedSpace K := e.symm.surjective.connectedSpace e.symm.continuous
  exact isConnected_iff_connectedSpace.2 this

/-- A set with a continuous injective real function, such as an arc, is not the image of a
locally flat knot: the circle has no such function. -/
theorem not_isKnotImage_of_injective_real {K : Set Y} (f : K → ℝ) (hf : Continuous f)
    (hinj : Function.Injective f) : ¬ IsKnotImage K := by
  rintro ⟨-, ⟨e⟩⟩
  refine Circle.not_injective_of_continuous
    (f := fun z => f (e.symm (Circle.homeomorphEuclideanSphere z))) ?_ ?_
  · exact hf.comp (e.symm.continuous.comp Circle.homeomorphEuclideanSphere.continuous)
  · exact hinj.comp (e.symm.injective.comp Circle.homeomorphEuclideanSphere.injective)

/-- The diameter of the closed unit ball of `ℝ³` along the first coordinate axis is not a locally
flat knot: it is an arc. -/
theorem not_isKnotImage_flatArc :
    ¬ IsKnotImage {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ∀ j : Fin 3, 1 ≤ (j : ℕ) → (x : EuclideanSpace ℝ (Fin 3)) j = 0} := by
  refine not_isKnotImage_of_injective_real
    (fun x => ((x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) 0)
    (by fun_prop) ?_
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  ext j
  by_cases hj : j = 0
  · rw [hj]
    exact hxy
  · have hj1 : 1 ≤ (j : ℕ) := by
      rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
      · exact absurd (Fin.ext h0) hj
      · exact h0
    rw [x.2 j hj1, y.2 j hj1]

/-! ### Knots and simple closed curves -/

section Curve

variable {X : Type*} [TopologicalSpace X]

/-- A set is homeomorphic to the round circle of the Euclidean plane exactly when it is a simple
closed curve, the image of an embedding of `Circle`. -/
theorem nonempty_homeomorph_sphere_iff_isSimpleClosedCurve {K : Set X} :
    Nonempty (K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ↔ Surface.IsSimpleClosedCurve K := by
  constructor
  · rintro ⟨e⟩
    refine ⟨fun z => (e.symm (Circle.homeomorphEuclideanSphere z) : X), ?_, ?_⟩
    · exact IsEmbedding.subtypeVal.comp
        (e.symm.isEmbedding.comp Circle.homeomorphEuclideanSphere.isEmbedding)
    · ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact (e.symm _).2
      · intro hy
        exact ⟨Circle.homeomorphEuclideanSphere.symm (e ⟨y, hy⟩), by simp⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨(Circle.homeomorphEuclideanSphere.symm.trans hγ.toHomeomorph).symm⟩

/-- The image of a locally flat knot is a simple closed curve. -/
theorem IsKnotImage.isSimpleClosedCurve {K : Set X} (h : IsKnotImage K) :
    Surface.IsSimpleClosedCurve K :=
  nonempty_homeomorph_sphere_iff_isSimpleClosedCurve.1 h.2

/-- The image of a locally flat knot is the same as a simple closed curve that is a proper
submanifold of dimension one. -/
theorem isKnotImage_iff_isSimpleClosedCurve {K : Set X} :
    IsKnotImage K ↔ IsProperSubmanifold 3 1 K ∧ Surface.IsSimpleClosedCurve K :=
  and_congr_right fun _ => nonempty_homeomorph_sphere_iff_isSimpleClosedCurve

end Curve

end Basic

section ChartTypes

/-! ### The projection onto the model plane -/

section Projection

variable {n k : ℕ}

/-- The projection of `ℝⁿ` onto the model `k`-plane: the coordinates of index `≥ k` are replaced
by zero. -/
noncomputable def planeProjection (n k : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => if (i : ℕ) < k then v i else 0

/-- The coordinates of the projection onto the model plane. -/
theorem planeProjection_apply (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    planeProjection n k v i = if (i : ℕ) < k then v i else 0 := rfl

/-- The projection onto the model plane is continuous. -/
theorem continuous_planeProjection : Continuous (planeProjection n k) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  by_cases h : (i : ℕ) < k
  · simp only [h, if_true]
    fun_prop
  · simp only [h, if_false]
    exact continuous_const

/-- The projection onto the model plane takes its values in the model plane. -/
theorem planeProjection_mem_coordPlane (v : EuclideanSpace ℝ (Fin n)) :
    planeProjection n k v ∈ coordPlane n k := by
  intro i hi
  rw [planeProjection_apply, if_neg (not_lt.2 hi)]

/-- The projection onto the model plane fixes the model plane. -/
theorem planeProjection_eq_self {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ coordPlane n k) :
    planeProjection n k v = v := by
  ext i
  rw [planeProjection_apply]
  split_ifs with h
  · rfl
  · exact (hv i (not_lt.1 h)).symm

end Projection

variable {M : Type*} [TopologicalSpace M] {n k : ℕ} [NeZero n] {S : Set M} {x : M}

/-! ### Charts of types (α) and (γ) exclude each other -/
/-- A point of a set is not at once a point of type (α) and of type (γ): the boundary points of
a submanifold are not interior points of it. -/
theorem HasFlatChartAt.not_hasInteriorBoundaryChartAt (h : HasFlatChartAt n k S x) (hxS : x ∈ S) :
    ¬ HasInteriorBoundaryChartAt n k S x := by
  rintro ⟨hk, Φ', hx', hx0, hΦ'⟩
  obtain ⟨Φ, hx, hΦ⟩ := h
  -- the change of charts, thickened by the identity in the directions normal to the model plane
  set W : Set (EuclideanSpace ℝ (Fin n)) := Φ.target ∩ Φ.symm ⁻¹' Φ'.source with hW
  have hWo : IsOpen W := Φ.isOpen_inter_preimage_symm Φ'.open_source
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun v =>
    Φ' (Φ.symm (planeProjection n k v)) + (v - planeProjection n k v)
  have hOo : IsOpen (planeProjection n k ⁻¹' W) := hWo.preimage continuous_planeProjection
  -- points of the model plane in `W` go to the model half-plane
  have hmem : ∀ v ∈ planeProjection n k ⁻¹' W,
      Φ' (Φ.symm (planeProjection n k v)) ∈ coordPlane n k ∧
        0 ≤ Φ' (Φ.symm (planeProjection n k v)) 0 := by
    intro v hv
    have h1 : Φ.symm (planeProjection n k v) ∈ S := by
      rw [mem_iff_of_image_source_inter_eq Φ hΦ (Φ.map_target hv.1), Φ.right_inv hv.1]
      exact planeProjection_mem_coordPlane v
    exact (mem_iff_of_image_source_inter_eq Φ' hΦ' hv.2).1 h1
  have hg0 : ∀ v ∈ planeProjection n k ⁻¹' W, ∀ i : Fin n, (i : ℕ) < k →
      g v i = Φ' (Φ.symm (planeProjection n k v)) i := by
    intro v _ i hi
    show Φ' (Φ.symm (planeProjection n k v)) i + (v i - planeProjection n k v i) = _
    rw [planeProjection_apply, if_pos hi, sub_self, add_zero]
  have hg1 : ∀ v ∈ planeProjection n k ⁻¹' W, ∀ i : Fin n, k ≤ (i : ℕ) → g v i = v i := by
    intro v hv i hi
    show Φ' (Φ.symm (planeProjection n k v)) i + (v i - planeProjection n k v i) = _
    rw [planeProjection_apply, if_neg (not_lt.2 hi), (hmem v hv).1 i hi, sub_zero, zero_add]
  have hgc : ContinuousOn g (planeProjection n k ⁻¹' W) := by
    refine ContinuousOn.add ?_ (continuous_id.sub continuous_planeProjection).continuousOn
    refine Φ'.continuousOn.comp (Φ.continuousOn_symm.comp
      continuous_planeProjection.continuousOn fun v hv => hv.1) fun v hv => hv.2
  have hginj : InjOn g (planeProjection n k ⁻¹' W) := by
    intro v hv w hw hvw
    have h1 : Φ' (Φ.symm (planeProjection n k v)) = Φ' (Φ.symm (planeProjection n k w)) := by
      ext i
      by_cases hi : (i : ℕ) < k
      · rw [← hg0 v hv i hi, ← hg0 w hw i hi, hvw]
      · rw [(hmem v hv).1 i (not_lt.1 hi), (hmem w hw).1 i (not_lt.1 hi)]
    have h2 : planeProjection n k v = planeProjection n k w :=
      Φ.symm.injOn hv.1 hw.1 (Φ'.injOn hv.2 hw.2 h1)
    ext i
    by_cases hi : (i : ℕ) < k
    · have := congrArg (fun u : EuclideanSpace ℝ (Fin n) => u i) h2
      simpa [planeProjection_apply, hi] using this
    · rw [← hg1 v hv i (not_lt.1 hi), ← hg1 w hw i (not_lt.1 hi), hvw]
  have hopen : IsOpen (g '' (planeProjection n k ⁻¹' W)) :=
    Brouwer.isOpen_image_of_injOn hOo hgc hginj
  -- the image contains the image point of `x` in the second chart
  have hp : Φ x ∈ coordPlane n k := (mem_iff_of_image_source_inter_eq Φ hΦ hx).1 hxS
  have hpW : Φ x ∈ planeProjection n k ⁻¹' W := by
    show planeProjection n k (Φ x) ∈ W
    rw [planeProjection_eq_self hp]
    refine ⟨Φ.map_source hx, ?_⟩
    show Φ.symm (Φ x) ∈ Φ'.source
    rw [Φ.left_inv hx]
    exact hx'
  have hgp : g (Φ x) = Φ' x := by
    show Φ' (Φ.symm (planeProjection n k (Φ x))) + (Φ x - planeProjection n k (Φ x)) = Φ' x
    rw [planeProjection_eq_self hp, Φ.left_inv hx, sub_self, add_zero]
  have hin : Φ' x ∈ g '' (planeProjection n k ⁻¹' W) := ⟨Φ x, hpW, hgp⟩
  -- but every point of the image has a non-negative first coordinate
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen (Φ' x) hin
  have hv : Φ' x + EuclideanSpace.single (0 : Fin n) (-(r / 2)) ∈ ball (Φ' x) r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.single, PiLp.norm_single,
      Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    linarith
  obtain ⟨v, hvO, hgv⟩ := hball hv
  have h0k : ((0 : Fin n) : ℕ) < k := by simpa using hk
  have h3 : 0 ≤ g v 0 := by
    rw [hg0 v hvO 0 h0k]
    exact (hmem v hvO).2
  rw [hgv] at h3
  have h4 : (Φ' x + EuclideanSpace.single (0 : Fin n) (-(r / 2))) 0 = Φ' x 0 + -(r / 2) := by
    simp
  rw [h4, hx0] at h3
  linarith

/-- A proper submanifold has no point of type (γ): its boundary points are boundary points of the
ambient space. -/
theorem IsProperSubmanifold.not_hasInteriorBoundaryChartAt (h : IsProperSubmanifold n k S)
    (hx : x ∈ S) : ¬ HasInteriorBoundaryChartAt n k S x := by
  intro hγ
  rcases h.2.2 x hx with hα | hβ
  · exact hα.not_hasInteriorBoundaryChartAt hx hγ
  · obtain ⟨-, Φ, hxs, -, -⟩ := hγ
    exact not_hasBoundaryChartAt_of_mem_source Φ hxs k S hβ

/-- A set with a point of type (γ) is not a proper submanifold. -/
theorem not_isProperSubmanifold_of_hasInteriorBoundaryChartAt (hx : x ∈ S)
    (h : HasInteriorBoundaryChartAt n k S x) : ¬ IsProperSubmanifold n k S :=
  fun hp => hp.not_hasInteriorBoundaryChartAt hx h

/-- The model half-plane `y ∈ coordPlane n k`, `0 ≤ y₀` is not a proper submanifold of `ℝⁿ`: the
origin is a point of type (γ). -/
theorem not_isProperSubmanifold_halfPlane (hk : 0 < k) :
    ¬ IsProperSubmanifold n k
      {y : EuclideanSpace ℝ (Fin n) | y ∈ coordPlane n k ∧ 0 ≤ y 0} := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
      {y : EuclideanSpace ℝ (Fin n) | y ∈ coordPlane n k ∧ 0 ≤ y 0} :=
    ⟨fun i _ => rfl, le_rfl⟩
  refine not_isProperSubmanifold_of_hasInteriorBoundaryChartAt h0
    ⟨hk, OpenPartialHomeomorph.refl _, mem_univ _, rfl, ?_⟩
  simp

end ChartTypes

/-! ### Sets that embed in the plane are not three-dimensional -/

section Plane

variable {X : Type*} [TopologicalSpace X]

/-- The linear embedding of `ℝ³` into `ℝⁿ` as the first three coordinates. -/
noncomputable def firstThree (n : ℕ) (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => if h : (i : ℕ) < 3 then w ⟨i, h⟩ else 0

/-- The coordinates of `firstThree n w`: those of `w` in the first three places, then zeros. -/
theorem firstThree_apply (n : ℕ) (w : EuclideanSpace ℝ (Fin 3)) (i : Fin n) :
    firstThree n w i = if h : (i : ℕ) < 3 then w ⟨i, h⟩ else 0 := rfl

/-- The embedding of `ℝ³` as the first three coordinates is continuous. -/
theorem continuous_firstThree (n : ℕ) : Continuous (firstThree n) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  by_cases h : (i : ℕ) < 3
  · simp only [h, dite_true]
    fun_prop
  · simp only [h, dite_false]
    exact continuous_const

/-- The embedding of `ℝ³` as the first three coordinates of `ℝⁿ` is injective for `n ≥ 3`. -/
theorem firstThree_injective {n : ℕ} (hn : 3 ≤ n) : Function.Injective (firstThree n) := by
  intro v w h
  ext j
  have := congrArg (fun u : EuclideanSpace ℝ (Fin n) => u ⟨j, lt_of_lt_of_le j.2 hn⟩) h
  simpa [firstThree_apply] using this

/-- The first three coordinate directions lie in the model `k`-plane for `k ≥ 3`. -/
theorem firstThree_mem_coordPlane {n k : ℕ} (hk : 3 ≤ k) (w : EuclideanSpace ℝ (Fin 3)) :
    firstThree n w ∈ coordPlane n k := by
  intro i hi
  rw [firstThree_apply, dif_neg ((hk.trans hi).not_gt)]

/-- The model plane is closed under addition. -/
theorem add_mem_coordPlane {n k : ℕ} {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∈ coordPlane n k)
    (hv : v ∈ coordPlane n k) : u + v ∈ coordPlane n k := by
  intro i hi
  simp [hu i hi, hv i hi]

/-- A set that is carried injectively and continuously into the plane contains no chart image of
an open piece of `ℝ³`: there is no continuous map `j`, injective on a non-empty open set `W` of
`ℝ³`, taking `W` into the part `Φ.target ∩ P` of a chart `Φ` that corresponds to the set. -/
theorem false_of_chart_of_injOn_plane {T : Type*} [TopologicalSpace T]
    (Φ : OpenPartialHomeomorph X T) {D : Set X} {P : Set T}
    (hΦ : Φ '' (Φ.source ∩ D) = Φ.target ∩ P) {π : X → EuclideanSpace ℝ (Fin 2)}
    (hπ : ContinuousOn π D) (hinj : InjOn π D) (j : EuclideanSpace ℝ (Fin 3) → T)
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) (hne : W.Nonempty)
    (hj : ContinuousOn j W) (hjinj : InjOn j W) (hjW : ∀ w ∈ W, j w ∈ Φ.target ∩ P) : False := by
  have hmem : ∀ w ∈ W, Φ.symm (j w) ∈ Φ.source ∩ D := by
    intro w hw
    obtain ⟨d, hd, hdw⟩ : j w ∈ Φ '' (Φ.source ∩ D) := hΦ ▸ hjW w hw
    rw [← hdw, Φ.left_inv hd.1]
    exact hd
  refine BorsukUlam.not_injOn_of_isOpen hW hne (fun w => π (Φ.symm (j w))) ?_ ?_
  · refine hπ.comp ?_ (fun w hw => (hmem w hw).2)
    exact Φ.continuousOn_symm.comp hj (fun w hw => (hjW w hw).1)
  · intro w hw w' hw' h
    have h1 : Φ.symm (j w) = Φ.symm (j w') := hinj (hmem w hw).2 (hmem w' hw').2 h
    have h2 : j w = j w' := Φ.symm.injOn (hjW w hw).1 (hjW w' hw').1 h1
    exact hjinj hw hw' h2

/-- A set that is carried injectively and continuously into the plane has no flat chart of
dimension `k ≥ 3`. -/
theorem not_hasFlatChartAt_of_injOn_plane {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) {D : Set X}
    {π : X → EuclideanSpace ℝ (Fin 2)} (hπ : ContinuousOn π D) (hinj : InjOn π D) {x : X}
    (hx : x ∈ D) : ¬ HasFlatChartAt n k D x := by
  rintro ⟨Φ, hxs, hΦ⟩
  have hc : Φ x ∈ Φ.target ∩ coordPlane n k := hΦ ▸ mem_image_of_mem Φ ⟨hxs, hx⟩
  have hjc : Continuous fun w : EuclideanSpace ℝ (Fin 3) => Φ x + firstThree n w :=
    continuous_const.add (continuous_firstThree n)
  refine false_of_chart_of_injOn_plane Φ hΦ hπ hinj (fun w => Φ x + firstThree n w)
    (W := (fun w => Φ x + firstThree n w) ⁻¹' Φ.target) (Φ.open_target.preimage hjc) ⟨0, ?_⟩
    hjc.continuousOn ?_ ?_
  · have h0 : firstThree n 0 = 0 := by
      ext i
      simp [firstThree_apply]
    simp [h0, hc.1]
  · intro w _ w' _ h
    exact firstThree_injective (le_trans hk hkn) (add_left_cancel h)
  · intro w hw
    exact ⟨hw, add_mem_coordPlane hc.2 (firstThree_mem_coordPlane hk w)⟩

/-- The map `(w₀, w₁, w₂) ↦ (|w₀|, w₁, w₂)` of `ℝ³`. -/
noncomputable def absFirst (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![|w 0|, w 1, w 2]

/-- Taking the absolute value of the first coordinate is continuous. -/
theorem continuous_absFirst : Continuous absFirst := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · show Continuous fun w : EuclideanSpace ℝ (Fin 3) => |w 0|
    fun_prop
  · show Continuous fun w : EuclideanSpace ℝ (Fin 3) => w 1
    fun_prop
  · show Continuous fun w : EuclideanSpace ℝ (Fin 3) => w 2
    fun_prop

/-- Taking the absolute value of the first coordinate is injective on the open half-space where
that coordinate is positive. -/
theorem absFirst_injOn : InjOn absFirst {w | 0 < w 0} := by
  intro v hv w hw h
  have h0 : absFirst v 0 = absFirst w 0 := by rw [h]
  have h1 : absFirst v 1 = absFirst w 1 := by rw [h]
  have h2 : absFirst v 2 = absFirst w 2 := by rw [h]
  change |v 0| = |w 0| at h0
  change v 1 = w 1 at h1
  change v 2 = w 2 at h2
  rw [abs_of_pos hv, abs_of_pos hw] at h0
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- A set that is carried injectively and continuously into the plane has no boundary chart of
dimension `k ≥ 3`. -/
theorem not_hasBoundaryChartAt_of_injOn_plane {n k : ℕ} [NeZero n] (hk : 3 ≤ k) (hkn : k ≤ n)
    {D : Set X} {π : X → EuclideanSpace ℝ (Fin 2)} (hπ : ContinuousOn π D) (hinj : InjOn π D)
    {x : X} (hx : x ∈ D) : ¬ HasBoundaryChartAt n k D x := by
  rintro ⟨-, Φ, hxs, hx0, hΦ⟩
  have hc : Φ x ∈ Φ.target ∩ {y | y.1 ∈ coordPlane n k} := hΦ ▸ mem_image_of_mem Φ ⟨hxs, hx⟩
  have hn : 3 ≤ n := le_trans hk hkn
  have hnonneg : ∀ w : EuclideanSpace ℝ (Fin 3),
      0 ≤ ((Φ x).1 + firstThree n (absFirst w)) 0 := by
    intro w
    have h1 : ((0 : Fin n) : ℕ) < 3 := by
      simp
    have h2 : firstThree n (absFirst w) 0 = |w 0| := by
      rw [firstThree_apply, dif_pos h1]
      have : (⟨((0 : Fin n) : ℕ), h1⟩ : Fin 3) = 0 := by
        apply Fin.ext
        simp
      rw [this]
      rfl
    have h3 : ((Φ x).1 + firstThree n (absFirst w)) 0 = (Φ x).1 0 + firstThree n (absFirst w) 0 :=
      rfl
    rw [h3, hx0, h2, zero_add]
    exact abs_nonneg _
  let j : EuclideanSpace ℝ (Fin 3) → EuclideanHalfSpace n := fun w =>
    ⟨(Φ x).1 + firstThree n (absFirst w), hnonneg w⟩
  have hjc : Continuous j :=
    Continuous.subtype_mk
      (continuous_const.add ((continuous_firstThree n).comp continuous_absFirst)) _
  have hj0 : j 0 = Φ x := by
    apply Subtype.ext
    have h0 : firstThree n (absFirst 0) = 0 := by
      ext i
      rw [firstThree_apply]
      split_ifs with h
      · have : absFirst 0 = 0 := by
          ext i
          fin_cases i <;> simp [absFirst]
        rw [this]
        rfl
      · rfl
    show (Φ x).1 + firstThree n (absFirst 0) = (Φ x).1
    rw [h0, add_zero]
  -- a point with positive first coordinate that `j` sends into the chart image
  have hopen : IsOpen (j ⁻¹' Φ.target) := Φ.open_target.preimage hjc
  have h0mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ j ⁻¹' Φ.target := by
    show j 0 ∈ Φ.target
    rw [hj0]
    exact hc.1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0mem
  have hpos : (0 : ℝ) < (EuclideanSpace.single (0 : Fin 3) (r / 2)) 0 := by
    simp
    exact hr
  have hin : EuclideanSpace.single (0 : Fin 3) (r / 2) ∈ j ⁻¹' Φ.target := by
    apply hball
    rw [mem_ball, dist_zero_right, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  refine false_of_chart_of_injOn_plane Φ hΦ hπ hinj j
    (W := {w | 0 < w 0} ∩ j ⁻¹' Φ.target) ?_ ⟨_, hpos, hin⟩ hjc.continuousOn ?_ ?_
  · refine IsOpen.inter ?_ hopen
    exact isOpen_lt continuous_const (by fun_prop)
  · intro w hw w' hw' h
    have h1 : (Φ x).1 + firstThree n (absFirst w) = (Φ x).1 + firstThree n (absFirst w') :=
      congrArg Subtype.val h
    exact absFirst_injOn hw.1 hw'.1 (firstThree_injective hn (add_left_cancel h1))
  · intro w hw
    exact ⟨hw.2, add_mem_coordPlane hc.2 (firstThree_mem_coordPlane hk _)⟩

/-- A non-empty set that is carried injectively and continuously into the plane is not a proper
submanifold of dimension `k ≥ 3`: a surface is not three-dimensional. -/
theorem not_isProperSubmanifold_of_injOn_plane {n k : ℕ} [NeZero n] (hk : 3 ≤ k) {D : Set X}
    {π : X → EuclideanSpace ℝ (Fin 2)} (hπ : ContinuousOn π D) (hinj : InjOn π D)
    (hne : D.Nonempty) : ¬ IsProperSubmanifold n k D := by
  rintro ⟨hkn, -, h⟩
  obtain ⟨x, hx⟩ := hne
  rcases h x hx with h1 | h1
  · exact not_hasFlatChartAt_of_injOn_plane hk hkn hπ hinj hx h1
  · exact not_hasBoundaryChartAt_of_injOn_plane hk hkn hπ hinj hx h1

/-- A non-empty set with a continuous injection into the plane is not a proper submanifold of
dimension `k ≥ 3`. -/
theorem not_isProperSubmanifold_of_injective_plane {n k : ℕ} [NeZero n] (hk : 3 ≤ k) {D : Set X}
    (f : D → EuclideanSpace ℝ (Fin 2)) (hf : Continuous f) (hinj : Function.Injective f)
    (hne : D.Nonempty) : ¬ IsProperSubmanifold n k D := by
  classical
  refine not_isProperSubmanifold_of_injOn_plane (π := fun x => if h : x ∈ D then f ⟨x, h⟩ else 0)
    hk ?_ ?_ hne
  · rw [continuousOn_iff_continuous_domRestrict]
    have : D.domRestrict (fun x => if h : x ∈ D then f ⟨x, h⟩ else 0) = f := by
      funext x
      simp [Set.domRestrict, x.2]
    rw [this]
    exact hf
  · intro x hx y hy h
    simp only [hx, hy, dite_true] at h
    exact congrArg Subtype.val (hinj h)

/-- A set homeomorphic to the closed unit disc of the plane is not a proper submanifold of
dimension `k ≥ 3`, whatever the ambient space. -/
theorem not_isProperSubmanifold_of_homeomorph_disc {n k : ℕ} [NeZero n] (hk : 3 ≤ k) {D : Set X}
    (h : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ D) : ¬ IsProperSubmanifold n k D := by
  refine not_isProperSubmanifold_of_injective_plane hk
    (fun x => (h.symm x : EuclideanSpace ℝ (Fin 2)))
    (continuous_subtype_val.comp h.symm.continuous)
    (fun x y hxy => h.symm.injective (Subtype.ext hxy)) ?_
  exact ⟨h ⟨0, by simp⟩, (h ⟨0, by simp⟩).2⟩

end Plane

/-! ### The boundary of a proper submanifold is a proper submanifold of the boundary -/

section BoundarySubmanifold

variable {X : Type*} [TopologicalSpace X] {n k : ℕ}

/-- A point of `ℝⁿ⁺¹` lies in the model plane of dimension `k + 1` if and only if the point of
`ℝⁿ` obtained by forgetting the coordinate of index `0` lies in the model plane of dimension
`k`. -/
theorem dropZero_mem_coordPlane_iff (y : EuclideanSpace ℝ (Fin (n + 1))) :
    dropZero n y ∈ coordPlane n k ↔ y ∈ coordPlane (n + 1) (k + 1) := by
  constructor
  · intro h i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro hi
      simp at hi
    · intro hj
      have := h j (by simpa using hj)
      rwa [dropZero_apply] at this
  · intro h j hj
    rw [dropZero_apply]
    exact h j.succ (by simpa using hj)

/-- At a boundary point with a chart of type (β) of dimension `k + 1`, the part of the set on the
boundary of the ambient space has a chart of type (α) of dimension `k` in the boundary: the
chart of type (β), restricted to the boundary, with the half-space coordinate forgotten. -/
theorem HasBoundaryChartAt.hasFlatChartAt_boundary {S : Set X}
    {x : boundary (n + 1) X} (h : HasBoundaryChartAt (n + 1) (k + 1) S (x : X)) :
    HasFlatChartAt n k (Subtype.val ⁻¹' S : Set (boundary (n + 1) X)) x := by
  obtain ⟨-, Φ, hxs, -, hΦ⟩ := h
  have h0 : ∀ z : X, z ∈ boundary (n + 1) X → z ∈ Φ.source → (Φ z).1 0 = 0 :=
    fun z hz hzs => (mem_boundary_iff_of_mem_source Φ hzs).1 hz
  -- the bounding hyperplane of the half-space, parametrised by `ℝⁿ`
  let c : EuclideanSpace ℝ (Fin n) → EuclideanHalfSpace (n + 1) := fun w =>
    ⟨consZero n w, (consZero_zero w).ge⟩
  have hc : Continuous c := continuous_consZero.subtype_mk _
  have hcd : ∀ y : EuclideanHalfSpace (n + 1), y.1 0 = 0 → c (dropZero n y.1) = y :=
    fun y hy => Subtype.ext (consZero_dropZero hy)
  let Ψ : OpenPartialHomeomorph (boundary (n + 1) X) (EuclideanSpace ℝ (Fin n)) :=
    subtypeChartTo (p := fun z => z ∈ boundary (n + 1) X)
      (fun z => dropZero n (Φ z).1) (fun w => Φ.symm (c w))
      Φ.source (c ⁻¹' Φ.target) x Φ.open_source (Φ.open_target.preimage hc)
      (fun z hz hzs => by
        rw [mem_preimage, hcd _ (h0 z hz hzs)]
        exact Φ.map_source hzs)
      (fun w hw => ⟨⟨Φ, Φ.map_target hw, by
        rw [Φ.right_inv hw]
        exact consZero_zero w⟩, Φ.map_target hw⟩)
      (fun z hz hzs => by
        rw [hcd _ (h0 z hz hzs)]
        exact Φ.left_inv hzs)
      (fun w hw => by
        rw [Φ.right_inv hw]
        exact dropZero_consZero w)
      (continuous_dropZero.comp_continuousOn
        (continuous_subtype_val.comp_continuousOn (Φ.continuousOn.mono inter_subset_right)))
      (Φ.continuousOn_symm.comp hc.continuousOn (fun w hw => hw))
  refine ⟨Ψ, hxs, image_source_inter_eq_of_mem_iff Ψ _ _ (fun z hz => ?_)⟩
  have hzs : (z : X) ∈ Φ.source := hz
  change (z : X) ∈ S ↔ dropZero n (Φ (z : X)).1 ∈ coordPlane n k
  rw [dropZero_mem_coordPlane_iff]
  exact mem_iff_of_image_source_inter_eq Φ hΦ hzs

/-- **The boundary of a proper submanifold is a proper submanifold of the boundary.**  A proper
submanifold of dimension `k + 1` of an `(n + 1)`-manifold meets the boundary of the manifold in a
proper submanifold of dimension `k` of the boundary, all of whose charts are of type (α). -/
theorem IsProperSubmanifold.preimage_boundary [NeZero n] {S : Set X}
    (h : IsProperSubmanifold (n + 1) (k + 1) S) :
    IsProperSubmanifold n k (Subtype.val ⁻¹' S : Set (boundary (n + 1) X)) := by
  refine ⟨by have := h.1; exact Nat.le_of_succ_le_succ this, h.2.1.preimage continuous_subtype_val,
      fun x hx => Or.inl ?_⟩
  rcases h.2.2 x hx with hα | hβ
  · exact absurd x.2 hα.notMem_boundary
  · exact hβ.hasFlatChartAt_boundary

end BoundarySubmanifold

/-! ### Submanifolds of positive codimension have empty interior -/

section Interior

variable {M : Type*} [TopologicalSpace M] {n k : ℕ}

/-- A model plane of dimension smaller than that of the space contains no non-empty open set. -/
theorem interior_coordPlane (hk : k < n) : interior (coordPlane n k) = ∅ := by
  by_contra hne
  obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
  have hmem : y + EuclideanSpace.single (⟨k, hk⟩ : Fin n) (ε / 2) ∈ ball y ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.single, PiLp.norm_single,
      Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have h1 := interior_subset (hball hmem) ⟨k, hk⟩ le_rfl
  have h2 := interior_subset hy ⟨k, hk⟩ le_rfl
  rw [PiLp.add_apply, h2, zero_add, EuclideanSpace.single, PiLp.single_apply, if_pos rfl] at h1
  linarith

/-- A non-empty open subset of the closed half-space is not contained in a model plane of
positive dimension smaller than that of the space. -/
theorem not_subset_coordPlane_of_isOpen_halfSpace [NeZero n] (hk0 : 0 < k) (hk : k < n)
    {W : Set (EuclideanHalfSpace n)} (hW : IsOpen W) (hne : W.Nonempty) :
    ¬ W ⊆ {y | y.1 ∈ coordPlane n k} := by
  intro hsub
  obtain ⟨y, hy⟩ := hne
  obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.1 hW
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW' y.1 hy
  have hk0' : (0 : Fin n) ≠ ⟨k, hk⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
    exact hk0.not_ge this.ge
  have hz : 0 ≤ (y.1 + EuclideanSpace.single (⟨k, hk⟩ : Fin n) (ε / 2)) 0 := by
    rw [PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply, if_neg hk0', add_zero]
    exact y.2
  have hmem : y.1 + EuclideanSpace.single (⟨k, hk⟩ : Fin n) (ε / 2) ∈ ball y.1 ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.single, PiLp.norm_single,
      Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have h1 : (y.1 + EuclideanSpace.single (⟨k, hk⟩ : Fin n) (ε / 2)) ⟨k, hk⟩ = 0 :=
    hsub (a := ⟨_, hz⟩) (hball hmem) ⟨k, hk⟩ le_rfl
  have h2 : y.1 ⟨k, hk⟩ = 0 := hsub hy ⟨k, hk⟩ le_rfl
  rw [PiLp.add_apply, h2, zero_add, EuclideanSpace.single, PiLp.single_apply, if_pos rfl] at h1
  linarith

/-- A set with a submanifold chart of dimension smaller than that of the ambient space at each of
its points has empty interior. -/
theorem interior_eq_empty_of_charts [NeZero n] {S : Set M}
    (h : ∀ x ∈ S, HasFlatChartAt n k S x ∨
      ∃ _ : NeZero n, HasBoundaryChartAt n k S x ∨ HasInteriorBoundaryChartAt n k S x)
    (hk : k < n) : interior S = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  rcases h x (interior_subset hx) with ⟨Φ, hxs, himg⟩ |
    ⟨_, ⟨hk0, Φ, hxs, -, himg⟩ | ⟨-, Φ, hxs, -, himg⟩⟩
  · have hopen : IsOpen (Φ '' (Φ.source ∩ interior S)) :=
      Φ.isOpen_image_of_subset_source (Φ.open_source.inter isOpen_interior) inter_subset_left
    have hsub : Φ '' (Φ.source ∩ interior S) ⊆ coordPlane n k :=
      (image_mono (inter_subset_inter_right _ interior_subset)).trans
        (himg.subset.trans inter_subset_right)
    have hmem := interior_maximal hsub hopen (mem_image_of_mem Φ ⟨hxs, hx⟩)
    rw [interior_coordPlane hk] at hmem
    exact hmem
  · have hopen : IsOpen (Φ '' (Φ.source ∩ interior S)) :=
      Φ.isOpen_image_of_subset_source (Φ.open_source.inter isOpen_interior) inter_subset_left
    have hsub : Φ '' (Φ.source ∩ interior S) ⊆ {y | y.1 ∈ coordPlane n k} :=
      (image_mono (inter_subset_inter_right _ interior_subset)).trans
        (himg.subset.trans inter_subset_right)
    exact not_subset_coordPlane_of_isOpen_halfSpace hk0 hk hopen
      ⟨_, mem_image_of_mem Φ ⟨hxs, hx⟩⟩ hsub
  · have hopen : IsOpen (Φ '' (Φ.source ∩ interior S)) :=
      Φ.isOpen_image_of_subset_source (Φ.open_source.inter isOpen_interior) inter_subset_left
    have hsub : Φ '' (Φ.source ∩ interior S) ⊆ coordPlane n k :=
      (image_mono (inter_subset_inter_right _ interior_subset)).trans
        (himg.subset.trans (inter_subset_right.trans fun y hy => hy.1))
    have hmem := interior_maximal hsub hopen (mem_image_of_mem Φ ⟨hxs, hx⟩)
    rw [interior_coordPlane hk] at hmem
    exact hmem

/-- A submanifold of dimension smaller than that of the ambient manifold has empty interior. -/
theorem IsSubmanifold.interior_eq_empty [NeZero n] {S : Set M} (h : IsSubmanifold n k S)
    (hk : k < n) : interior S = ∅ :=
  interior_eq_empty_of_charts h.2.2 hk

/-- A proper submanifold of dimension smaller than that of the ambient space has empty
interior. -/
theorem IsProperSubmanifold.interior_eq_empty [NeZero n] {S : Set M}
    (h : IsProperSubmanifold n k S) (hk : k < n) : interior S = ∅ :=
  interior_eq_empty_of_charts
    (fun x hx => (h.2.2 x hx).imp id fun h1 => ⟨inferInstance, Or.inl h1⟩) hk

/-- A proper submanifold of dimension zero does not meet the boundary of the ambient manifold:
its points only have charts of type (α). -/
theorem IsProperSubmanifold.disjoint_boundary_of_dim_zero [NeZero n] {S : Set M}
    (h : IsProperSubmanifold n 0 S) : Disjoint S (boundary n M) := by
  rw [Set.disjoint_left]
  intro x hx hxb
  rcases h.2.2 x hx with hα | hβ
  · exact hα.notMem_boundary hxb
  · exact absurd hβ.1 (lt_irrefl 0)

end Interior

end TopManifold
