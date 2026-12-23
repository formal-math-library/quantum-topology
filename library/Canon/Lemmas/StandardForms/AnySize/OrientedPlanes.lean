import Canon.Bordism.Higher.CobordismCategory
import Canon.Lemmas.Topology.InfiniteStiefel.Classifying
import Canon.Lemmas.Topology.PrincipalBundleOfSlice

/-!
# Universal oriented bundles

The orthonormal frames of the universal bundle over the infinite Grassmannian, up to rotations, are
the oriented planes of `ℝ^∞`.  They carry the universal oriented bundle.

## Main definitions and results

* `StandardForms.AnySize.OrientedPlanes n`: the oriented planes, with the bundle
  `StandardForms.AnySize.OrientedPlanes.bundle n`.
* `StandardForms.AnySize.OrientedPlanes.isOrientationBundle`: it classifies orientations.
* `StandardForms.AnySize.exists_orthonormalBasis`: a frame over any orientation bundle.
* `StandardForms.AnySize.pathConnectedSpace_of_isOrientationBundle`
-/

open Bundle Topology Set
open scoped RealInfinity BO.universalBundle

noncomputable section

namespace StandardForms.AnySize

variable {n : ℕ}

/-- The oriented Grassmannian: the orthonormal frames of planes in `ℝ^∞` up to rotations. -/
def OrientedPlanes (n : ℕ) : Type :=
  Quotient (MulAction.orbitRel (Matrix.rotationGroup n)
    (OrthonormalFrameB n (BO.universalBundle n)))

namespace OrientedPlanes

instance : TopologicalSpace (OrientedPlanes n) :=
  inferInstanceAs (TopologicalSpace (Quotient (MulAction.orbitRel (Matrix.rotationGroup n)
    (OrthonormalFrameB n (BO.universalBundle n)))))

/-- The plane without its orientation. -/
def plane : OrientedPlanes n → BO n :=
  Quotient.lift OrthonormalFrameB.proj (by
    rintro v w ⟨g, rfl⟩
    rfl)

/-- The plane depends continuously on the oriented plane. -/
theorem continuous_plane : Continuous (plane (n := n)) :=
  OrthonormalFrameB.continuous_proj.quotient_lift _

variable (n) in
/-- The vectors of an oriented plane. -/
def bundle (x : OrientedPlanes n) : Type := BO.universalBundle n x.plane

instance (x : OrientedPlanes n) : NormedAddCommGroup (bundle n x) :=
  inferInstanceAs (NormedAddCommGroup (BO.universalBundle n x.plane))

instance (x : OrientedPlanes n) : InnerProductSpace ℝ (bundle n x) :=
  inferInstanceAs (InnerProductSpace ℝ (BO.universalBundle n x.plane))

instance : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) (bundle n)) :=
  inferInstanceAs (TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n))
    ((⟨plane, continuous_plane⟩ : C(OrientedPlanes n, BO n)) *ᵖ (BO.universalBundle n))))

instance : FiberBundle (EuclideanSpace ℝ (Fin n)) (bundle n) :=
  inferInstanceAs (FiberBundle (EuclideanSpace ℝ (Fin n))
    ((⟨plane, continuous_plane⟩ : C(OrientedPlanes n, BO n)) *ᵖ (BO.universalBundle n)))

instance : VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) (bundle n) :=
  inferInstanceAs (VectorBundle ℝ (EuclideanSpace ℝ (Fin n))
    ((⟨plane, continuous_plane⟩ : C(OrientedPlanes n, BO n)) *ᵖ (BO.universalBundle n)))

/-- The vectors with given coordinates are those of the universal bundle. -/
theorem trivializationAt_symm {x₀ x : OrientedPlanes n} (v : EuclideanSpace ℝ (Fin n))
    (hx : x.plane ∈ (trivializationAt (EuclideanSpace ℝ (Fin n)) (BO.universalBundle n)
      x₀.plane).baseSet) :
    (trivializationAt (EuclideanSpace ℝ (Fin n)) (bundle n) x₀).symm x v =
      (trivializationAt (EuclideanSpace ℝ (Fin n)) (BO.universalBundle n) x₀.plane).symm
        x.plane v := by
  let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (BO.universalBundle n) x₀.plane
  have h := (trivializationAt (EuclideanSpace ℝ (Fin n)) (bundle n) x₀).symm_apply_apply_mk
    (b := x) hx (e.symm x.plane v)
  have h' : (trivializationAt (EuclideanSpace ℝ (Fin n)) (bundle n) x₀
      (TotalSpace.mk x (e.symm x.plane v))).2 = v :=
    congrArg Prod.snd (e.apply_mk_symm hx v)
  rwa [h'] at h

/-- The inner products of the oriented planes vary continuously. -/
instance : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (bundle n) := by
  refine ⟨fun x => innerSL ℝ, continuous_iff_continuousAt.2 fun x₀ => ?_, fun x v w => rfl⟩
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, continuousAt_clm_apply.2 fun v => continuousAt_clm_apply.2 fun w => ?_⟩
  let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (BO.universalBundle n) x₀.plane
  have hb : x₀.plane ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hs (u : EuclideanSpace ℝ (Fin n)) : ContinuousAt (fun x : OrientedPlanes n =>
      (⟨x.plane, e.symm x.plane u⟩ : TotalSpace (EuclideanSpace ℝ (Fin n))
        (BO.universalBundle n))) x₀ :=
    ContinuousAt.comp (f := fun x : OrientedPlanes n => (x.plane, u))
      (e.continuousOn_symm.continuousAt
        ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hb, trivial⟩))
      (continuous_plane.continuousAt.prodMk continuousAt_const)
  have h := ContinuousAt.inner_bundle (F := EuclideanSpace ℝ (Fin n)) (hs v) (hs w)
  refine h.congr ?_
  filter_upwards [(e.open_baseSet.preimage continuous_plane).mem_nhds hb] with y hy
  rw [inCoordinates_apply_eq₂ hy hy (Set.mem_univ _),
    trivializationAt_symm v hy, trivializationAt_symm w hy]
  simp only [Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq]
  rfl

/-- The orthonormal frame of an oriented plane that a frame of the plane gives. -/
def frame (p : OrthonormalFrameB n (BO.universalBundle n)) : OrthonormalFrameB n (bundle n) :=
  .mk (Quotient.mk _ p) p.basis

/-- The frame of the oriented plane depends continuously on the frame of the plane. -/
theorem continuous_frame : Continuous (frame (n := n)) := by
  refine OrthonormalFrameB.isInducing_toProd.continuous_iff.2 ?_
  refine Continuous.prodMk continuous_quotient_mk' (continuous_pi fun i => ?_)
  refine (inducing_pullbackTotalSpaceEmbedding (F := EuclideanSpace ℝ (Fin n))
    (E := BO.universalBundle n)
    (⟨plane, continuous_plane⟩ : C(OrientedPlanes n, BO n))).continuous_iff.2 ?_
  exact Continuous.prodMk continuous_quotient_mk' (OrthonormalFrameB.continuous_basis_apply i)

/-- The rotations are an open subgroup of the orthogonal group. -/
theorem isOpen_rotationGroup :
    IsOpen (Matrix.rotationGroup n : Set (Matrix.orthogonalGroup (Fin n) ℝ)) := by
  have h : (Matrix.rotationGroup n : Set (Matrix.orthogonalGroup (Fin n) ℝ)) =
      {g : Matrix.orthogonalGroup (Fin n) ℝ | 0 < (g : Matrix (Fin n) (Fin n) ℝ).det} := by
    ext g
    have hg : (g : Matrix (Fin n) (Fin n) ℝ).det * (g : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
      have h := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 g.2
      simpa [Matrix.star_eq_conjTranspose] using congrArg Matrix.det h
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact one_pos.trans_eq (show (g : Matrix (Fin n) (Fin n) ℝ).det = 1 from h).symm
    · rcases mul_self_eq_one_iff.1 hg with h' | h'
      · exact h'
      · exact absurd (h'.symm ▸ h : (0 : ℝ) < -1) (by norm_num)
  rw [h]
  exact isOpen_lt continuous_const (Continuous.matrix_det continuous_subtype_val)

/-- The frames up to rotations are a principal bundle. -/
theorem isPrincipalBundle : IsPrincipalBundle (Matrix.rotationGroup n)
    fun p : OrthonormalFrameB n (BO.universalBundle n) =>
      (Quotient.mk _ p : OrientedPlanes n) := by
  classical
  refine IsPrincipalBundle.of_equivariant_charts fun p => ?_
  obtain ⟨e, hp, he⟩ := (OrthonormalFrameB.isPrincipalBundle_proj (n := n)
    (E := BO.universalBundle n)).exists_leftChart p.proj
  let c (q : OrthonormalFrameB n (BO.universalBundle n)) : Matrix.orthogonalGroup (Fin n) ℝ :=
    (e q).2 * (e p).2⁻¹
  have hc : ContinuousOn c e.source :=
    (continuous_snd.comp_continuousOn e.toOpenPartialHomeomorph.continuousOn).mul continuousOn_const
  have hg (g : Matrix.rotationGroup n) (q) (hq : q ∈ e.source) : c (g • q) = g * c q := by
    show (e ((g : Matrix.orthogonalGroup (Fin n) ℝ) • q)).2 * _ = _
    rw [(he q hq g).2, mul_assoc]
  refine ⟨e.source ∩ c ⁻¹' Matrix.rotationGroup n,
    hc.isOpen_inter_preimage e.open_source isOpen_rotationGroup, ⟨e.mem_source.2 hp, ?_⟩,
    fun g q hq => ⟨(he q hq.1 g).1, ?_⟩,
    fun q => if hq : c q ∈ Matrix.rotationGroup n then ⟨c q, hq⟩ else 1, ?_, fun g q hq => ?_⟩
  · show c p ∈ Matrix.rotationGroup n
    rw [show c p = 1 from mul_inv_cancel _]
    exact one_mem _
  · show c (g • q) ∈ Matrix.rotationGroup n
    rw [hg g q hq.1]
    exact mul_mem g.2 hq.2
  · refine IsInducing.subtypeVal.continuousOn_iff.2
      ((hc.mono inter_subset_left).congr fun q hq => ?_)
    exact congrArg Subtype.val (dif_pos (show c q ∈ Matrix.rotationGroup n from hq.2))
  · have h : c (g • q) ∈ Matrix.rotationGroup n := by
      rw [hg g q hq.1]
      exact mul_mem g.2 hq.2
    exact (dif_pos h).trans ((Subtype.ext (hg g q hq.1)).trans
      (congrArg (g * ·) (dif_pos (show c q ∈ Matrix.rotationGroup n from hq.2)).symm))

/-- A frame of a plane gives one frame for each of its orientations. -/
theorem mk_eq {x y : OrientedPlanes n} (h : x = y) {Z : BO n} (hx : x.plane = Z) (hy : y.plane = Z)
    (b : OrthonormalBasis (Fin n) ℝ (BO.universalBundle n Z)) :
    (OrthonormalFrameB.mk x (hx ▸ b : OrthonormalBasis (Fin n) ℝ (BO.universalBundle n x.plane)) :
      OrthonormalFrameB n (bundle n)) =
        .mk y (hy ▸ b : OrthonormalBasis (Fin n) ℝ (BO.universalBundle n y.plane)) := by
  subst h
  rfl

/-- The bundle of the oriented planes classifies orientations. -/
theorem isOrientationBundle (hn : n ≠ 0) : HigherBord.IsOrientationBundle n (bundle n) := by
  refine ⟨fun h => absurd h hn, fun _ => ⟨OrthonormalFrameB n (BO.universalBundle n), inferInstance,
    inferInstance, _, frame, isPrincipalBundle, ⟨?_, ?_⟩, continuous_frame, fun _ => rfl, ?_⟩⟩
  · exact ⟨RealInfinity.OrthonormalFrames.homeomorphFrames (Classical.arbitrary _)⟩
  · intro k p
    have := (RealInfinity.OrthonormalFrames.homeomorphFrames (n := n)).symm.contractibleSpace
    rcases k with _ | k
    · exact (HomotopyGroup.pi0EquivZerothHomotopy
        (X := OrthonormalFrameB n (BO.universalBundle n)) (x := p)).subsingleton
    · exact HomotopyGroup.subsingleton_of_contractibleSpace p
  · exact fun g p => mk_eq (Quotient.sound ⟨g, rfl⟩) rfl rfl
      ((g : Matrix.orthogonalGroup (Fin n) ℝ) • p).basis

end OrientedPlanes

/-- Over an orientation bundle there is an orthonormal frame of some fibre. -/
theorem exists_orthonormalBasis {X : Type} [TopologicalSpace X] (E : X → Type)
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
    (hE : HigherBord.IsOrientationBundle 2 E) :
    ∃ p : X, Nonempty (OrthonormalBasis (Fin 2) ℝ (E p)) := by
  obtain ⟨_, _, _, _, φ, hφ⟩ := hE.2 two_ne_zero
  obtain ⟨q⟩ := hφ.2.1.1
  exact ⟨(φ q).1, ⟨(φ q).2⟩⟩

/-- The base of an orientation bundle is path connected. -/
theorem pathConnectedSpace_of_isOrientationBundle {X : Type} [TopologicalSpace X] {E : X → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
    (hE : HigherBord.IsOrientationBundle 2 E) : PathConnectedSpace X := by
  obtain ⟨Q, _, _, pr, φ, hpr, ⟨⟨q⟩, hπ⟩, -⟩ := hE.2 two_ne_zero
  have : Subsingleton (ZerothHomotopy Q) :=
    (HomotopyGroup.pi0EquivZerothHomotopy (x := q)).symm.subsingleton_congr.2 (hπ 0 q)
  have : PathConnectedSpace Q := pathConnectedSpace_iff_zerothHomotopy.2 ⟨⟨.mk q⟩, this⟩
  refine Function.Surjective.pathConnectedSpace (f := pr) (fun x => ?_)
    (continuous_iff_continuousAt.2 fun p => ?_)
  · obtain ⟨e, hx, -⟩ := hpr x
    exact ⟨_, e.proj_symm_apply' hx (x := (1 : Matrix.rotationGroup 2))⟩
  · obtain ⟨e, hp, -⟩ := hpr (pr p)
    exact e.continuousAt_proj (e.mem_source.2 hp)

end StandardForms.AnySize
