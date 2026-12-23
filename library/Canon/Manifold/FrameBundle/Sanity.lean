/-
Tests for the oriented frame bundle.
-/
import Canon.Manifold.FrameBundle
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.FrameOrthonormalization
import Canon.Lemmas.Manifold.FrameBundleLift
import Canon.Lemmas.Manifold.FrameBundleTransport
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.FundamentalGroup.FibreLoop
import Canon.Manifold.Models.SphereFramesThree

/-!
# Tests for the oriented frame bundle

* the standard frame at a point of a model space, in particular of Euclidean space, is a
  positively oriented frame, so the projection of the frame bundle is onto;
* the vectors of a frame are linearly independent, and negating one of them never gives a frame;
* a tuple is never a frame for an orientation and for the opposite orientation;
* the vectors of a frame are tangent at its base point, and a frame is determined by its base
  point and its vectors;
* in positive dimension every point carries a frame: the projection is onto;
* the fibre: two frames at the same point differ by exactly one matrix, this matrix has positive
  determinant, and every matrix of positive determinant carries a frame to a frame at the same
  point; the fibre is path connected;
* the projection is a locally trivial bundle with the matrices of positive determinant as its fibre
  and structure group;
* paths of the manifold lift to paths of frames with a given first frame, and the projection is
  onto on fundamental groups; its kernel there consists of the classes of the loops of frames
  over one point; over a connected manifold any two frames are joined by a path of frames;
* over the closed unit ball of `ℝⁿ` the bundle is the product of the ball and the space of
  `n`-tuples of vectors of `ℝⁿ` of positive determinant, compatibly with the projection;
* over the unit sphere `Sⁿ` the bundle is the space of tuples `(x, u_1, …, u_n)` of vectors of
  `ℝⁿ⁺¹` of positive determinant with `x` of norm one and orthogonal to every `u_i`; for the
  three-sphere its fundamental group has two elements;
* in Euclidean space `ℝ³` the standard frame is positively oriented, it is the only frame at
  its base point with the vectors `e₀, e₁, e₂`, and the frame `(-e₀, e₁, e₂)` is not positively
  oriented;
* the bundle of oriented orthonormal frames given back: for a continuous Riemannian metric on
  the tangent bundle, the Gram–Schmidt process deforms the oriented frame bundle, within each
  fibre, onto the positively oriented frames that are orthonormal for the metric, and these stay
  fixed.
-/

namespace Manifold

namespace OrientedFrameBundle

open scoped Manifold
open Module

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M}

/-- The vectors of a frame form a basis of the tangent space at its base point, with the
orientation that `o` gives there. -/
theorem exists_basis_vec (p : OrientedFrameBundle o) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I p.1.1),
      b.orientation = o.toFun p.1.1 ∧ ∀ i, b i = vec p i := by
  obtain ⟨b, hb, hv⟩ := p.2
  refine ⟨b, hb, fun i => ?_⟩
  change b i = (p.1.2 i).2
  rw [hv i]

/-- The vectors of a frame are linearly independent. -/
theorem linearIndependent_vec (p : OrientedFrameBundle o) : LinearIndependent ℝ (vec p) := by
  obtain ⟨b, -, hv⟩ := exists_basis_vec p
  have h : vec p = b := funext fun i => (hv i).symm
  rw [h]
  exact b.linearIndependent

/-- No vector of a frame is zero, in positive dimension. -/
theorem vec_ne_zero (p : OrientedFrameBundle o) (i : Fin (finrank ℝ E)) : vec p i ≠ 0 :=
  (linearIndependent_vec p).ne_zero i

/-- Two different vectors of a frame are different. -/
theorem vec_injective (p : OrientedFrameBundle o) : Function.Injective (vec p) :=
  (linearIndependent_vec p).injective

/-- Negating one vector of a frame never gives a frame: there is no frame at the same point
whose vectors are those of `p` except for the `i`-th, which is the negative of that of `p`. -/
theorem not_frame_neg_single (p : OrientedFrameBundle o) (i : Fin (finrank ℝ E)) :
    ¬ ∃ q : OrientedFrameBundle o, ∀ k, q.1.2 k =
      (⟨p.1.1, if k = i then -vec p k else vec p k⟩ : TangentBundle I M) := by
  rintro ⟨q, hq⟩
  obtain ⟨b, hb, hv⟩ := exists_basis_vec p
  obtain ⟨⟨⟨y, w⟩, c, hc, hw⟩, rfl⟩ : ∃ q' : OrientedFrameBundle o, q' = q := ⟨q, rfl⟩
  have hy : y = p.1.1 := by
    have h0 := hq i
    rw [hw i] at h0
    exact congrArg Bundle.TotalSpace.proj h0
  subst hy
  have hcb : c = b.unitsSMul (Function.update 1 i (-1)) := by
    apply Basis.eq_of_apply_eq
    intro k
    have h0 := hq k
    rw [hw k] at h0
    have h1 : c k = if k = i then -vec p k else vec p k := Bundle.TotalSpace.mk_inj.1 h0
    rw [h1, Basis.unitsSMul_apply]
    by_cases hk : k = i
    · subst hk
      rw [if_pos rfl, Function.update_self, Units.smul_def, Units.val_neg, Units.val_one, neg_smul,
        one_smul, hv]
    · rw [if_neg hk, Function.update_of_ne hk, Pi.one_apply, one_smul, hv]
  rw [hcb, Basis.orientation_neg_single, hb] at hc
  exact Module.Ray.ne_neg_self _ hc.symm

/-- A tuple of tangent vectors is never a frame both for an orientation and for the opposite
orientation. -/
theorem val_ne_val_neg (p : OrientedFrameBundle o) (q : OrientedFrameBundle (-o)) :
    p.1 ≠ q.1 := by
  obtain ⟨⟨x, v⟩, b, hb, hv⟩ := p
  obtain ⟨⟨y, w⟩, c, hc, hw⟩ := q
  intro h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  have hbc : b = c := by
    apply Basis.eq_of_apply_eq
    intro k
    have h0 := hv k
    rw [hw k] at h0
    exact (Bundle.TotalSpace.mk_inj.1 h0).symm
  rw [hbc] at hb
  have h1 : (-o).toFun x = -o.toFun x := rfl
  rw [h1, hb] at hc
  exact Module.Ray.ne_neg_self _ hc

/-- The vectors of a frame are tangent vectors at its base point. -/
theorem proj_val_snd (p : OrientedFrameBundle o) (i : Fin (finrank ℝ E)) :
    (p.1.2 i).proj = proj p := by
  obtain ⟨b, -, hv⟩ := p.2
  rw [hv i]
  rfl

/-- A frame is determined by its base point and its vectors: two frames at the same point whose
vectors are the same elements of the model vector space are equal. -/
theorem eq_of_proj_eq_of_vec_eq (p q : OrientedFrameBundle o) (h : proj p = proj q)
    (hv : ∀ i, (vec p i : E) = vec q i) : p = q := by
  obtain ⟨⟨x, v⟩, b, hb, hbv⟩ := p
  obtain ⟨⟨y, w⟩, c, hc, hcw⟩ := q
  obtain rfl : x = y := h
  refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
  have key : ∀ (s t : TangentBundle I M) (a a' : TangentSpace I x),
      s = ⟨x, a⟩ → t = ⟨x, a'⟩ → (s.2 : E) = t.2 → s = t := by
    rintro s t a a' rfl rfl h
    exact congrArg (Bundle.TotalSpace.mk x) h
  exact key _ _ _ _ (hbv i) (hcw i) (hv i)

/-- In positive dimension every point of the manifold carries a positively oriented frame: the
projection of the oriented frame bundle is onto. -/
theorem proj_surjective (o : Orientation I M) (hE : 0 < finrank ℝ E) :
    Function.Surjective (proj : OrientedFrameBundle o → M) :=
  fun x => exists_proj_eq o hE x

/-- The fibre. Two frames `p`, `q` at the same point differ by exactly one matrix `A`: the
vectors of `q` are `q_i = ∑ j, A j i • p_j`, read in the model vector space. -/
theorem existsUnique_matrix_of_proj_eq (p q : OrientedFrameBundle o) (h : proj p = proj q) :
    ∃! A : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ,
      ∀ i, (vec q i : E) = ∑ j, A j i • (vec p j : E) := by
  obtain ⟨b, c, -, hb, hc⟩ := exists_bases_of_proj_eq p q h
  refine ⟨b.toMatrix c, fun i => ?_, fun A hA => ?_⟩
  · rw [← hc i]
    simp only [← hb]
    exact (b.sum_toMatrix_smul_self c i).symm
  · ext j i
    have h1 : c i = ∑ j, A j i • b j := by
      have h2 := hA i
      rw [← hc i] at h2
      simp only [← hb] at h2
      exact h2
    rw [Basis.toMatrix_apply, h1, map_sum, Finset.sum_apply']
    simp [Finsupp.single_apply]

/-- The fibre. The matrix by which two frames at the same point differ has positive
determinant. -/
theorem det_pos_of_vec_eq (p q : OrientedFrameBundle o) (h : proj p = proj q)
    (A : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ)
    (hA : ∀ i, (vec q i : E) = ∑ j, A j i • (vec p j : E)) : 0 < A.det := by
  obtain ⟨b, c, hbc, hb, hc⟩ := exists_bases_of_proj_eq p q h
  have hAc : A = b.toMatrix c := by
    ext j i
    have h1 : c i = ∑ j, A j i • b j := by
      have h2 := hA i
      rw [← hc i] at h2
      simp only [← hb] at h2
      exact h2
    rw [Basis.toMatrix_apply, h1, map_sum, Finset.sum_apply']
    simp [Finsupp.single_apply]
  rw [hAc, ← Basis.det_apply]
  exact (Basis.orientation_eq_iff_det_pos b c).1 hbc

/-- The fibre. Every matrix `A` of positive determinant carries a frame `p` to a frame at the
same point, with vectors `∑ j, A j i • p_j`: with the two tests above, the frames at a point
correspond to the matrices of positive determinant, once one frame is chosen. -/
theorem exists_frame_of_det_pos (p : OrientedFrameBundle o)
    (A : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ) (hA : 0 < A.det) :
    ∃ q : OrientedFrameBundle o, proj q = proj p ∧
      ∀ i, (vec q i : E) = ∑ j, A j i • (vec p j : E) := by
  obtain ⟨b, hb, hv⟩ := exists_basis_vec p
  refine ⟨⟨(p.1.1, fun i => ⟨p.1.1, ∑ j, A j i • b j⟩), isOrientedFrame_sum_smul b hb hA⟩, rfl,
    fun i => ?_⟩
  change ∑ j, A j i • b j = _
  simp only [hv]

/-- The square matrices of positive determinant, with as many rows as `E` has dimensions. -/
abbrev PositiveMatrix (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type :=
  {A : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ // 0 < A.det}

/-- **The bundle.**  The projection is locally trivial with the matrices of positive determinant as
its fibre, and these are its structure group: over an open neighbourhood of the base point of any
frame `p₀` the frames are the pairs of a point and a matrix, where the matrix `A` by which two
frames at one point differ acts from the right. -/
theorem exists_trivialization (p₀ : OrientedFrameBundle o) :
    ∃ e : Bundle.Trivialization (PositiveMatrix E) (proj : OrientedFrameBundle o → M),
      proj p₀ ∈ e.baseSet ∧ ∀ p q A, proj p ∈ e.baseSet → proj q = proj p →
        (∀ i, (vec q i : E) = ∑ j, A j i • (vec p j : E)) → (e q).2.1 = (e p).2.1 * A := by
  classical
  obtain ⟨b₀, hb₀, -⟩ := p₀.2
  let b : Basis (Fin (finrank ℝ E)) ℝ E := b₀
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (o.locally_const p₀.1.1)
  choose A hA hAo using hV
  let t := trivializationAt E (TangentSpace I : M → Type _) p₀.1.1
  have ht : ∀ y (hy : y ∈ V) (v : TangentSpace I y), (t ⟨y, v⟩).2 = A y hy v :=
    fun y hy v => (hA y hy v).symm
  let U : Set M := V ∩ t.baseSet
  have hU : IsOpen U := hVo.inter t.open_baseSet
  -- the coordinates of a frame
  let w : OrientedFrameBundle o → Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
    fun q => b.toMatrix fun i => (t (q.1.2 i)).2
  have hw : ∀ q, proj q ∈ U → 0 < (w q).det := by
    intro q hq
    obtain ⟨c, hc, hv⟩ := q.2
    have h1 : (fun i => (t (q.1.2 i)).2) = c.map (A _ hq.1) := funext fun i => by
      rw [hv i]
      exact ht _ hq.1 _
    have h2 : (c.map (A _ hq.1)).orientation = b₀.orientation := by
      rw [Basis.orientation_map, hc, hb₀]
      exact hAo _ hq.1
    change 0 < (b₀.toMatrix _).det
    rw [h1, ← Basis.det_apply]
    exact (Basis.orientation_eq_iff_det_pos _ _).1 h2.symm
  -- the frame with given coordinates
  let s : M → Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ →
      Fin (finrank ℝ E) → TangentBundle I M :=
    fun y B i => t.toOpenPartialHomeomorph.symm (y, ∑ j, B j i • b j)
  have hs : ∀ y ∈ U, ∀ B, 0 < B.det → IsOrientedFrame o (y, s y B) := by
    intro y hy B hB
    obtain ⟨c, hc, hcu⟩ := isOrientedFrame_sum_smul b₀ hb₀ hB
    refine ⟨c.map (A y hy.1).symm, ?_, fun i => ?_⟩
    · rw [Basis.orientation_map, hc, ← hAo y hy.1, ← Orientation.map_symm, Equiv.symm_apply_apply]
    · have e1 : t ⟨y, (A y hy.1).symm (c i)⟩ = (y, ∑ j, B j i • b j) :=
        Prod.ext (t.coe_fst' hy.2) ((ht y hy.1 _).trans
          ((LinearEquiv.apply_symm_apply _ _).trans (Bundle.TotalSpace.mk_inj.1 (hcu i)).symm))
      exact (congrArg t.toOpenPartialHomeomorph.symm e1).symm.trans
        (t.toOpenPartialHomeomorph.left_inv (t.mem_source.2 hy.2))
  have hws : ∀ q : OrientedFrameBundle o, proj q ∈ U → s (proj q) (w q) = q.1.2 := by
    intro q hq
    obtain ⟨c, hc, hv⟩ := q.2
    funext i
    have h1 : (q.1.2 i).proj = proj q := by rw [hv i]; rfl
    have h2 : ∑ j, w q j i • b j = (t (q.1.2 i)).2 := b.sum_toMatrix_smul_self _ i
    change t.toOpenPartialHomeomorph.symm (proj q, ∑ j, w q j i • b j) = _
    rw [h2, ← h1]
    exact t.symm_apply_mk_proj (t.mem_source.2 (h1 ▸ hq.2))
  have hsw : ∀ y (hy : y ∈ U) B (hB : 0 < B.det), w ⟨_, hs y hy B hB⟩ = B := by
    intro y hy B hB
    ext j i
    change b.repr (t (t.toOpenPartialHomeomorph.symm (y, ∑ j, B j i • b j))).2 j = _
    rw [t.apply_symm_apply' hy.2]
    simp [Finsupp.single_apply]
  let e : Bundle.Trivialization (PositiveMatrix E) (proj : OrientedFrameBundle o → M) :=
    { toFun := fun q => (proj q, if h : 0 < (w q).det then ⟨w q, h⟩ else ⟨1, by simp⟩)
      invFun := fun z => if h : IsOrientedFrame o (z.1, s z.1 z.2.1) then ⟨_, h⟩ else p₀
      source := proj ⁻¹' U
      target := U ×ˢ Set.univ
      map_source' := fun q hq => ⟨hq, trivial⟩
      map_target' := fun z hz => by
        rw [dif_pos (hs _ hz.1 _ z.2.2)]
        exact hz.1
      left_inv' := fun q hq => by
        simp only [dif_pos (hw q hq)]
        rw [dif_pos (hs _ hq _ (hw q hq))]
        exact Subtype.ext (Prod.ext rfl (hws q hq))
      right_inv' := fun z hz => by
        rw [dif_pos (hs _ hz.1 _ z.2.2)]
        refine Prod.ext rfl (Subtype.ext ?_)
        simp only [hsw _ hz.1 _ z.2.2, dif_pos z.2.2]
      open_source := hU.preimage proj.continuous
      open_target := hU.prod isOpen_univ
      continuousOn_toFun := by
        refine proj.continuous.continuousOn.prodMk (continuousOn_iff_continuous_domRestrict.2 ?_)
        have hc : Continuous fun q : proj ⁻¹' U => w q.1 := by
          refine continuous_matrix fun j i => ?_
          refine (b.coord j).continuous_of_finiteDimensional.comp (continuous_snd.comp
            (t.continuousOn.comp_continuous ((continuous_apply i).comp (continuous_snd.comp
              (continuous_subtype_val.comp continuous_subtype_val))) fun q => ?_))
          obtain ⟨c, -, hv⟩ := q.1.2
          rw [t.mem_source, hv i]
          exact q.2.2
        exact (hc.subtype_mk fun q => hw q.1 q.2).congr fun q => (dif_pos (hw q.1 q.2)).symm
      continuousOn_invFun := by
        refine continuousOn_iff_continuous_domRestrict.2 ?_
        have hc : Continuous fun z : (U ×ˢ Set.univ : Set (M × PositiveMatrix E)) =>
            (z.1.1, s z.1.1 z.1.2.1) := by
          refine (continuous_fst.comp continuous_subtype_val).prodMk (continuous_pi fun i => ?_)
          refine t.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous ?_ fun z =>
            t.mem_target.2 z.2.1.2
          have h1 : Continuous fun z : (U ×ˢ Set.univ : Set (M × PositiveMatrix E)) => z.1.2.1 :=
            continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
          exact (continuous_fst.comp continuous_subtype_val).prodMk
            (continuous_finsetSum _ fun j _ => (h1.matrix_elem j i).smul continuous_const)
        exact (hc.subtype_mk fun z => hs _ z.2.1 _ z.1.2.2).congr fun z =>
          (dif_pos (hs _ z.2.1 _ z.1.2.2)).symm
      baseSet := U
      open_baseSet := hU
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl }
  have he : ∀ q, proj q ∈ U → (e q).2.1 = w q := fun q hq =>
    congrArg Subtype.val (dif_pos (hw q hq))
  refine ⟨e, ⟨hxV, FiberBundle.mem_baseSet_trivializationAt' _⟩, fun p q B hp hq h => ?_⟩
  rw [he p hp, he q (hq ▸ hp)]
  have key : ∀ r : OrientedFrameBundle o, proj r = proj p → ∀ i,
      (t (r.1.2 i)).2 = A _ hp.1 (vec r i : E) := by
    intro r hr i
    have h1 : ∀ y (_ : y = proj p) (v : E), (t ⟨y, v⟩).2 = A _ hp.1 v := by
      rintro _ rfl v
      exact ht _ hp.1 v
    rw [← totalSpaceMk_vec r i]
    exact h1 _ hr _
  ext k i
  have h2 : (t (q.1.2 i)).2 = ∑ j, B j i • (t (p.1.2 j)).2 := by
    rw [key q hq i, h i]
    simp only [key p rfl]
    exact (map_sum (A _ hp.1) _ _).trans (Finset.sum_congr rfl fun j _ => map_smul (A _ hp.1) _ _)
  change b.repr (t (q.1.2 i)).2 k = ∑ j, b.repr (t (p.1.2 j)).2 k * B j i
  rw [h2]
  simp [mul_comm]

/-- The fibre is path connected: two frames at the same point are joined by a path of frames
at that point.  The matrices of positive determinant form a path connected set. -/
theorem exists_path_of_proj_eq (p q : OrientedFrameBundle o) (h : proj p = proj q) :
    ∃ γ : Path p q, ∀ t, proj (γ t) = proj p :=
  exists_path_forall_proj_eq p q h

/-- Paths lift to the frame bundle: for a path `γ` of the manifold and a frame `p` at its origin
there is a path of frames that starts at `p` and lies over `γ`.  Near a point the tangent spaces
are identified by a chart, the orientation is constant there, and a frame is moved along a short
path with constant coordinates. -/
theorem exists_lift_of_proj_eq (γ : C(unitInterval, M)) (p : OrientedFrameBundle o)
    (hp : proj p = γ 0) :
    ∃ ℓ : C(unitInterval, OrientedFrameBundle o), ℓ 0 = p ∧ ∀ s, proj (ℓ s) = γ s :=
  exists_lift o γ p hp

/-- The projection of the frame bundle is onto on fundamental groups: every loop of the manifold
at the base point of the frame `p₀` is homotopic to the projection of a loop of frames at `p₀`.
The loop lifts to a path of frames, and a path in the fibre closes it. -/
theorem surjective_map_proj (p₀ : OrientedFrameBundle o) :
    Function.Surjective (FundamentalGroup.map (proj : C(OrientedFrameBundle o, M)) p₀) :=
  surjective_fundamentalGroup_map_proj p₀

/-- The kernel of the projection on fundamental groups: a class of loops of frames at `p₀` whose
projection is the trivial class of the manifold is the class of a loop of frames over the base
point of `p₀`.  Near a point a frame is moved to the neighbouring points with constant
coordinates, so homotopies of the manifold lift to the frame bundle. -/
theorem exists_loop_of_map_proj_eq_one (p₀ : OrientedFrameBundle o)
    (g : FundamentalGroup (OrientedFrameBundle o) p₀)
    (hg : FundamentalGroup.map (proj : C(OrientedFrameBundle o, M)) p₀ g = 1) :
    ∃ ℓ : Path p₀ p₀, (∀ t, proj (ℓ t) = proj p₀) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) = g :=
  FundamentalGroup.exists_path_fiber_of_map_eq_one proj (exists_isOpen_transport o) p₀ g hg

/-- Over a connected manifold the oriented frame bundle is path connected: any two frames are
joined by a path of frames.  A path between the base points lifts, and the fibre is path
connected. -/
theorem nonempty_path_of_connectedSpace [ConnectedSpace M] (p q : OrientedFrameBundle o) :
    Nonempty (Path p q) :=
  joined p q

/-- Over a model vector space of infinite dimension there is no frame: the oriented frame bundle
is empty. -/
theorem isEmpty_of_not_finiteDimensional (h : ¬ FiniteDimensional ℝ E) :
    IsEmpty (OrientedFrameBundle o) := by
  refine ⟨fun p => ?_⟩
  obtain ⟨b, -, -⟩ := p.2
  exact h (Module.Finite.of_basis b)

end General

section Orthonormal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The bundle of oriented orthonormal frames given back.  For a continuous Riemannian metric
`g` on the tangent bundle of `M`, the positively oriented frames that are orthonormal for `g`
are a deformation retract of the oriented frame bundle, fibre by fibre: there is a continuous
map `D` from the product of the oriented frame bundle with the unit interval to the oriented
frame bundle with `D (p, 0) = p`, every `D (p, t)` a frame at the base point of `p`, every
`D (p, 1)` orthonormal for `g`, and `D (p, t) = p` for all `t` when `p` is orthonormal. -/
theorem exists_deformation_orthonormal (o : Orientation I M)
    (g : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _)) :
    ∃ D : C(OrientedFrameBundle o × unitInterval, OrientedFrameBundle o),
      (∀ p, D (p, 0) = p) ∧ (∀ p t, proj (D (p, t)) = proj p) ∧
      (∀ p i j, g.inner (proj (D (p, 1))) (vec (D (p, 1)) i) (vec (D (p, 1)) j) =
        if i = j then 1 else 0) ∧
      ∀ p, (∀ i j, g.inner (proj p) (vec p i) (vec p j) = if i = j then 1 else 0) →
        ∀ t, D (p, t) = p :=
  exists_orthonormal_deformation o g

end Orthonormal

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- The frame of the model space `H` at the point `x` formed by a basis `b` of the model vector
space, for the constant orientation given by `b`. -/
noncomputable def modelFrame (b : Basis (Fin (finrank ℝ E)) ℝ E) (x : H) :
    OrientedFrameBundle (Orientation.ofModel I b.orientation) :=
  ⟨(x, fun i => ⟨x, b i⟩), b, rfl, fun _ => rfl⟩

/-- The standard frame of the model space at `x` lies over `x`. -/
theorem proj_modelFrame (b : Basis (Fin (finrank ℝ E)) ℝ E) (x : H) :
    proj (modelFrame I b x) = x := rfl

/-- The vectors of the standard frame of the model space are the vectors of the basis. -/
theorem vec_modelFrame (b : Basis (Fin (finrank ℝ E)) ℝ E) (x : H) (i : Fin (finrank ℝ E)) :
    vec (modelFrame I b x) i = b i := rfl

/-- Every point of an oriented model space carries a positively oriented frame: the projection
of the oriented frame bundle is onto. -/
theorem proj_surjective_ofModel (b : Basis (Fin (finrank ℝ E)) ℝ E) :
    Function.Surjective
      (proj : OrientedFrameBundle (Orientation.ofModel I b.orientation) → H) :=
  fun x => ⟨modelFrame I b x, rfl⟩

end Model

/-- At every point `x` of Euclidean space `ℝ³` with its standard orientation there is a
positively oriented frame whose vectors are the standard basis vectors `e₀, e₁, e₂`. -/
theorem exists_frame_euclidean (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ p : OrientedFrameBundle (Orientation.euclidean 3), proj p = x ∧
      ∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) (k : Fin 3), (k : ℕ) = i →
        vec p i = EuclideanSpace.basisFun (Fin 3) ℝ k := by
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex e
  refine ⟨⟨(x, fun i => ⟨x, b i⟩), b, Basis.orientation_reindex _ _, fun _ => rfl⟩, rfl, ?_⟩
  intro i k hk
  have hki : e.symm i = k := by
    apply Fin.ext
    rw [hk]
    rfl
  change b i = EuclideanSpace.basisFun (Fin 3) ℝ k
  rw [Basis.reindex_apply, hki]
  rfl

/-- At every point `x` of Euclidean space `ℝ³` with its standard orientation there is exactly one
positively oriented frame whose vectors are the standard basis vectors `e₀, e₁, e₂`. -/
theorem existsUnique_frame_euclidean (x : EuclideanSpace ℝ (Fin 3)) :
    ∃! p : OrientedFrameBundle (Orientation.euclidean 3), proj p = x ∧
      ∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) (k : Fin 3), (k : ℕ) = i →
        vec p i = EuclideanSpace.basisFun (Fin 3) ℝ k := by
  obtain ⟨p, hp, hv⟩ := exists_frame_euclidean x
  refine ⟨p, ⟨hp, hv⟩, fun q hq => eq_of_proj_eq_of_vec_eq q p (hq.1.trans hp.symm) fun i => ?_⟩
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  exact (hq.2 i ⟨i, lt_of_lt_of_eq i.2 hfin⟩ rfl).trans (hv i ⟨i, lt_of_lt_of_eq i.2 hfin⟩ rfl).symm

/-- In Euclidean space `ℝ³` with its standard orientation, no positively oriented frame has the
vectors `-e₀, e₁, e₂`. -/
theorem not_frame_neg_euclidean :
    ¬ ∃ p : OrientedFrameBundle (Orientation.euclidean 3),
      ∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) (k : Fin 3), (k : ℕ) = i →
        vec p i = if k = 0 then -EuclideanSpace.basisFun (Fin 3) ℝ k
          else EuclideanSpace.basisFun (Fin 3) ℝ k := by
  rintro ⟨p, hp⟩
  obtain ⟨p₀, h₀, hv₀⟩ := exists_frame_euclidean (proj p)
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  let i₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨0, by rw [hfin]; norm_num⟩
  refine not_frame_neg_single p₀ i₀ ⟨p, fun i => ?_⟩
  obtain ⟨b, -, hb⟩ := p.2
  have hvi : vec p i = b i := by
    change (p.1.2 i).2 = b i
    rw [hb i]
  have hpt : p.1.1 = p₀.1.1 := h₀.symm
  let k : Fin 3 := ⟨i, lt_of_lt_of_eq i.2 hfin⟩
  have hk : (k : ℕ) = i := rfl
  have h1 := hp i k hk
  have h2 := hv₀ i k hk
  rw [hvi] at h1
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 3), u = b i := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin 3), w = vec p₀ i := ⟨_, rfl⟩
  have e1 : u = if k = 0 then -EuclideanSpace.basisFun (Fin 3) ℝ k
      else EuclideanSpace.basisFun (Fin 3) ℝ k := hu.trans h1
  have e2 : w = EuclideanSpace.basisFun (Fin 3) ℝ k := hw.trans h2
  have hkk : k = 0 ↔ i = i₀ :=
    ⟨fun h => Fin.ext (by rw [← hk, h]; rfl), fun h => Fin.ext (by rw [hk, h]; rfl)⟩
  have key : u = if i = i₀ then -w else w := by
    rw [e1, e2]
    by_cases hi : i = i₀
    · rw [if_pos hi, if_pos (hkk.2 hi)]
    · rw [if_neg hi, if_neg (mt hkk.1 hi)]
  rw [hb i]
  refine Bundle.TotalSpace.ext hpt (heq_of_eq ?_)
  rw [← hu, ← hw]
  exact key

section Sphere

/-- Example: a trivial bundle.  Over the closed unit ball of `ℝⁿ`, with its standard
orientation, the oriented frame bundle is the product of the ball and the space of `n`-tuples of
vectors of `ℝⁿ` of positive determinant: a homeomorphism sends a frame to its base point and to
the images of its vectors under the differential of the inclusion of the ball into `ℝⁿ`. -/
theorem exists_homeomorph_closedBall (n : ℕ) [NeZero n] :
    ∃ e : OrientedFrameBundle (ClosedBall.orientation n) ≃ₜ ClosedBall n ×
        {w : Fin n → EuclideanSpace ℝ (Fin n) |
          0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det w},
      ∀ p : OrientedFrameBundle (ClosedBall.orientation n), (e p).1 = proj p ∧
        ∀ i : Fin n, ((e p).2 : Fin n → EuclideanSpace ℝ (Fin n)) i =
          mvfderiv (𝓡∂ n) (ClosedBall.val : ClosedBall n → EuclideanSpace ℝ (Fin n)) (proj p)
            (vec p (finCongr finrank_euclideanSpace_fin.symm i)) :=
  ⟨ClosedBall.frameHomeomorph n, fun _ => ⟨rfl, fun _ => rfl⟩⟩

/-- Example: the sphere.  Over the unit sphere `Sⁿ` of `ℝⁿ⁺¹`, with its standard orientation,
the oriented frame bundle is the space of the tuples `(x, u_1, …, u_n)` of vectors of `ℝⁿ⁺¹` of
positive determinant with `x` of norm one and orthogonal to every `u_i`: a homeomorphism sends
a frame at `x` to `x` followed by the images of its vectors under the differential of the
inclusion of the sphere into `ℝⁿ⁺¹`. -/
theorem exists_homeomorph_sphere (n : ℕ) :
    ∃ e : OrientedFrameBundle (sphereOrientation n) ≃ₜ
        {w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) |
          0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det w ∧ ‖w 0‖ = 1 ∧
            ∀ i : Fin n, inner ℝ (w 0) (w i.succ) = 0},
      ∀ p : OrientedFrameBundle (sphereOrientation n),
        (e p : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) 0 =
          ((proj p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
            EuclideanSpace ℝ (Fin (n + 1))) ∧
        ∀ i : Fin n, (e p : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) i.succ =
          mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) (proj p)
            (vec p (finCongr finrank_euclideanSpace_fin.symm i)) :=
  ⟨ClosedBall.sphereFrameHomeomorph n, fun _ => ⟨rfl, fun _ => rfl⟩⟩

/-- Value. The fundamental group of the oriented frame bundle of the three-sphere has two
elements, at every base frame: the bundle is homotopy equivalent to the product of real
projective three-space and the three-sphere. -/
theorem natCard_fundamentalGroup_sphere_three
    (p₀ : OrientedFrameBundle (sphereOrientation 3)) :
    Nat.card (FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) p₀) = 2 :=
  ClosedBall.natCard_fundamentalGroup_frameBundle_sphere_three p₀

end Sphere

end OrientedFrameBundle

end Manifold
