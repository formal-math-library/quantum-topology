/-
Tests for spin structures on an oriented Riemannian manifold.
-/
import Canon.Manifold.Orientation.SpinStructure
import Canon.Manifold.Models.PuncturedPlaneSpin
import Canon.Manifold.FrameBundle.Sanity
import Canon.Topology.FiberBundle.RightPrincipal.Sanity

/-!
# Tests for spin structures as lifts of the oriented orthonormal frame bundle

* The bundle `P_SO(M)`: its frames consist of orthogonal vectors of length one, and two frames at
  one point differ by a special orthogonal matrix.
* Every pair `(P, φ)`: the projection is a principal bundle, it is invariant and the spin group
  acts freely; the map `φ` is onto `P_SO(M)`, it takes `p` and `p · (-1)` to the same frame, so
  it is not injective, and in dimension at least two it is not constant on the fibres of `P`.
* Examples: the flat pair of a Euclidean vector space, with its values, so Euclidean space `ℝᵐ`
  has a spin structure in every dimension; the same bundle with its map shifted by an element of
  the spin group is a different pair and the same spin structure.
* Being the same spin structure is reflexive, symmetric and transitive; two pairs have the same
  class exactly when they are the same spin structure, and every spin structure is the class of
  a pair.
* The punctured plane has two different spin structures: the flat one and the one whose frames
  turn once around the origin.  Their principal bundles are the same bundle.
* Outside the source's dimensions: a nonempty manifold of infinite dimension has no spin
  structure, and the point with the negative sign has none, while the point `ℝ⁰` has one.
-/

namespace Manifold

namespace Orientation

namespace SpinStructureSanity

open scoped Manifold ContDiff
open Module MulOpposite InnerProductSpace Bundle

universe u v w

section Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {o : Orientation I M}

/-- The vectors of a frame of `P_SO(M)` have length one. -/
theorem norm_vec (p : OrientedOrthonormalFrameBundle o) (i : Fin (finrank ℝ E)) :
    ‖p.1.vec i‖ = 1 :=
  p.2.1 i

/-- Two different vectors of a frame of `P_SO(M)` are orthogonal. -/
theorem inner_vec_of_ne (p : OrientedOrthonormalFrameBundle o) {i j : Fin (finrank ℝ E)}
    (h : i ≠ j) : inner ℝ (p.1.vec i) (p.1.vec j) = 0 :=
  p.2.2 h

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- The `j`-th tangent vector of a frame is its `j`-th vector placed at its base point. -/
theorem mk_vec (p : OrientedFrameBundle o) (j : Fin (finrank ℝ E)) :
    (⟨p.1.1, p.vec j⟩ : TangentBundle I M) = p.1.2 j := by
  obtain ⟨b, -, hv⟩ := p.2
  have h := hv j
  change (⟨p.1.1, (p.1.2 j).2⟩ : TangentBundle I M) = p.1.2 j
  generalize p.1.2 j = t at h ⊢
  subst h
  rfl

/-- Two frames of `P_SO(M)` with the same base point and the same tangent vectors are equal. -/
theorem frame_ext {p q : OrientedOrthonormalFrameBundle o} (h1 : p.1.1.1 = q.1.1.1)
    (h2 : ∀ j, p.1.1.2 j = q.1.1.2 j) : p = q :=
  Subtype.ext (Subtype.ext (Prod.ext h1 (funext h2)))

omit [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- Tangent vectors at the same point with the same coordinates in the model vector space are
equal. -/
theorem mk_eq_mk_of_eq {x y : M} (hxy : x = y) (a : TangentSpace I x) (c : TangentSpace I y)
    (hac : (a : E) = c) : (⟨x, a⟩ : TangentBundle I M) = ⟨y, c⟩ := by
  subst hxy
  exact congrArg _ hac

/-- The fibres of `P_SO(M)` are torsors for the special orthogonal group: two positively oriented
orthonormal frames `p`, `q` at the same point differ by a special orthogonal matrix `A`, the
vectors of `q` being `q_i = ∑ j, A j i • p_j`, read in the model vector space. -/
theorem exists_specialOrthogonal_of_proj_eq (p q : OrientedOrthonormalFrameBundle o)
    (h : p.1.1.1 = q.1.1.1) :
    ∃ A ∈ Matrix.specialOrthogonalGroup (Fin (finrank ℝ E)) ℝ,
      ∀ i, (q.1.vec i : E) = ∑ j, A j i • (p.1.vec j : E) := by
  obtain ⟨A, hA, -⟩ := OrientedFrameBundle.existsUnique_matrix_of_proj_eq p.1 q.1 h
  have hdet := OrientedFrameBundle.det_pos_of_vec_eq p.1 q.1 h A hA
  refine ⟨A, ?_, hA⟩
  obtain ⟨⟨⟨x, v⟩, hp⟩, hpo⟩ := p
  obtain ⟨⟨⟨y, w⟩, hq⟩, hqo⟩ := q
  obtain rfl : x = y := h
  have hA' : ∀ i, OrientedFrameBundle.vec ⟨(x, w), hq⟩ i =
      ∑ j, A j i • OrientedFrameBundle.vec ⟨(x, v), hp⟩ j := hA
  have horth : A.transpose * A = 1 := by
    ext i k
    have h1 := (orthonormal_iff_ite.1 hqo) i k
    rw [hA' i, hA' k, hpo.inner_sum] at h1
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [Matrix.transpose_apply] using h1
  have hO : A ∈ Matrix.orthogonalGroup (Fin (finrank ℝ E)) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin (finrank ℝ E)) ℝ).2 horth
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨hO, ?_⟩
  have h2 : A.det * A.det = 1 := by
    have h3 := congrArg Matrix.det horth
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h3
  rcases mul_self_eq_one_iff.1 h2 with h3 | h3
  · exact h3
  · rw [h3] at hdet
    norm_num at hdet

end Frames

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {o : Orientation I M}
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (ξ : SpinStructure.Pair.{u} o)

/-- The projection of a pair, the base point of `φ`, is a principal bundle for the spin
group. -/
theorem isRightPrincipalBundle_proj :
    IsRightPrincipalBundle (spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))) ξ.proj :=
  ξ.isRightPrincipalBundle

/-- The projection of a pair is invariant under the spin group: the frames `φ (p · g)` and
`φ p` have the same base point. -/
theorem proj_smul (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))) (p : ξ.TotalSpace) :
    ξ.proj (op g • p) = ξ.proj p :=
  IsRightPrincipalBundleSanity.map_smul (isRightPrincipalBundle_proj ξ) g p

/-- The projection of a pair is onto the manifold. -/
theorem proj_surjective : Function.Surjective ξ.proj :=
  IsRightPrincipalBundleSanity.surjective (isRightPrincipalBundle_proj ξ)

/-- The spin group acts freely on the total space of a pair. -/
theorem eq_one_of_smul_eq {g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))} {p : ξ.TotalSpace}
    (h : op g • p = p) : g = 1 :=
  IsRightPrincipalBundleSanity.eq_one_of_smul_eq (isRightPrincipalBundle_proj ξ) h

/-- The kernel of the double covering acts within the fibres of `φ`: if the rotation of `g` is
the identity then `φ (p · g) = φ p`. -/
theorem toFrame_smul_of_spinAd_eq_id (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E))))
    (hg : spinAd g = LinearMap.id) (p : ξ.TotalSpace) : ξ.toFrame (op g • p) = ξ.toFrame p := by
  refine frame_ext (proj_smul ξ g p) fun j => ?_
  rw [ξ.toFrame_smul g p j, hg, ← mk_vec]
  congr 1
  simp [ite_smul]

/-- The map `φ` of a pair is two to one at least: `φ (p · (-1)) = φ p`. -/
theorem toFrame_smul_negOne (p : ξ.TotalSpace) :
    ξ.toFrame (op (spinNegOne (EuclideanSpace ℝ (Fin (finrank ℝ E)))) • p) = ξ.toFrame p :=
  toFrame_smul_of_spinAd_eq_id ξ _ spinAd_spinNegOne p

/-- The point `p · (-1)` is not `p`. -/
theorem smul_negOne_ne (p : ξ.TotalSpace) :
    op (spinNegOne (EuclideanSpace ℝ (Fin (finrank ℝ E)))) • p ≠ p := fun h =>
  spinNegOne_ne_one _ (eq_one_of_smul_eq ξ h)

/-- On a nonempty manifold the map `φ` of a pair is not injective: it is a double covering of
the frame bundle, not a homeomorphism. -/
theorem not_injective_toFrame [Nonempty M] : ¬ Function.Injective ξ.toFrame := by
  obtain ⟨p, -⟩ := proj_surjective ξ (Classical.arbitrary M)
  exact fun h => smul_negOne_ne ξ p (h (toFrame_smul_negOne ξ p))

/-- In dimension at least two the map `φ` is not constant on the fibres of `P`: for indices
`i ≠ j`, the element `eᵢ eⱼ` of the spin group moves every frame `φ p`, turning it by a half
turn in the plane of its `i`-th and `j`-th vectors. -/
theorem exists_forall_toFrame_smul_ne {i j : Fin (finrank ℝ E)} (hij : i ≠ j) :
    ∃ g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E))), ∀ p : ξ.TotalSpace,
      ξ.toFrame (op g • p) ≠ ξ.toFrame p := by
  obtain ⟨g, hg⟩ := exists_spinAd_eq_neg (EuclideanSpace.single i (1 : ℝ))
    (EuclideanSpace.single j (1 : ℝ)) (by simp) (by simp)
    (by simp [EuclideanSpace.inner_single_left, hij.symm])
  refine ⟨g, fun p h => ?_⟩
  have h1 := ξ.toFrame_smul g p i
  rw [h, ← mk_vec, hg] at h1
  have h2 : (ξ.toFrame p).1.vec i =
      ∑ k, (-EuclideanSpace.single i (1 : ℝ)) k • (ξ.toFrame p).1.vec k :=
    Bundle.TotalSpace.mk_inj.1 h1
  have h3 : (ξ.toFrame p).1.vec i = -(ξ.toFrame p).1.vec i := by
    conv_lhs => rw [h2]
    simp [ite_smul]
  have h4 : (ξ.toFrame p).1.vec i = 0 := by
    have h5 : (2 : ℝ) • (ξ.toFrame p).1.vec i = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h3]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
  have h6 := norm_vec (ξ.toFrame p) i
  rw [h4, norm_zero] at h6
  exact zero_ne_one h6

/-- The map `φ` of a pair is onto the bundle of positively oriented orthonormal frames: the
spin group acts transitively on the fibres of `P`, its rotations are all the special orthogonal
matrices, and these act transitively on the frames at a point. -/
theorem toFrame_surjective : Function.Surjective ξ.toFrame := by
  intro q
  obtain ⟨p₀, hp₀⟩ := proj_surjective ξ q.1.1.1
  have hbase : (ξ.toFrame p₀).1.1.1 = q.1.1.1 := hp₀
  obtain ⟨A, hA, hAv⟩ := exists_specialOrthogonal_of_proj_eq (ξ.toFrame p₀) q hbase
  obtain ⟨g, hg⟩ := exists_spinAd_eq_matrix A hA
  refine ⟨op g • p₀, frame_ext ((proj_smul ξ g p₀).trans hbase) fun j => ?_⟩
  rw [ξ.toFrame_smul g p₀ j, ← mk_vec q.1 j]
  refine mk_eq_mk_of_eq hbase _ _ ?_
  simp only [hg]
  exact (hAv j).symm

end General

section Flat

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (b : OrthonormalBasis (Fin (finrank ℝ F)) ℝ F) {s : _root_.Orientation ℝ F (Fin (finrank ℝ F))}
  (hb : b.toBasis.orientation = s)

/-- The **flat pair** of a finite-dimensional inner product space `F`, a manifold over itself
with the constant orientation `s` of an orthonormal basis `b`: the product
`F × Spin(n)`, on which the spin group acts by right multiplication on the second factor, with
the map sending `(x, h)` to the frame at `x` formed by the basis `b` turned by the rotation of
`h`. -/
noncomputable def flat : SpinStructure.Pair.{u} (Orientation.ofModel 𝓘(ℝ, F) s) where
  TotalSpace := F × spin (EuclideanSpace ℝ (Fin (finrank ℝ F)))
  mulAction := prodRightAction F _
  toFrame := ⟨fun p => ⟨flatSpinFrame b hb p, orthonormal_vec_flatSpinFrame b hb p⟩,
    (continuous_flatSpinFrame b hb).subtype_mk _⟩
  isRightPrincipalBundle := isRightPrincipalBundle_fst F _
  toFrame_smul g p j := flatSpinFrame_mul b hb p.1 p.2 g j

/-- The flat pair lies over the identity: `(x, h)` goes to `x`. -/
theorem flat_proj (p : F × spin (EuclideanSpace ℝ (Fin (finrank ℝ F)))) :
    (flat b hb).proj p = p.1 :=
  rfl

/-- In the flat pair the point `(x, 1)` goes to the frame at `x` formed by the basis `b`
itself. -/
theorem flat_toFrame_one (x : F) (j : Fin (finrank ℝ F)) :
    ((flat b hb).toFrame (x, 1)).1.vec j = b j :=
  spinVec_one b j

/-- In the flat pair the point `(x, h)` goes to the frame at `x` whose `j`-th vector is
`∑ i, (ρ h) i j • b i`, the basis `b` turned by the rotation `ρ h : v ↦ h v h⁻¹`. -/
theorem flat_toFrame_vec (p : F × spin (EuclideanSpace ℝ (Fin (finrank ℝ F))))
    (j : Fin (finrank ℝ F)) :
    ((flat b hb).toFrame p).1.vec j = ∑ i, spinAd p.2 (EuclideanSpace.single j 1) i • b i :=
  rfl

/-- The flat pair with its map to the frames shifted by a fixed element `g₀` of the spin
group: `(x, h)` goes to the frame at `x` formed by the basis `b` turned by `g₀ * h`. -/
noncomputable def flatShift (g₀ : spin (EuclideanSpace ℝ (Fin (finrank ℝ F)))) :
    SpinStructure.Pair.{u} (Orientation.ofModel 𝓘(ℝ, F) s) where
  TotalSpace := F × spin (EuclideanSpace ℝ (Fin (finrank ℝ F)))
  mulAction := prodRightAction F _
  toFrame := ⟨fun p => ⟨flatSpinFrame b hb (p.1, g₀ * p.2), orthonormal_vec_flatSpinFrame b hb _⟩,
    ((continuous_flatSpinFrame b hb).comp
      (continuous_fst.prodMk (continuous_const.mul continuous_snd))).subtype_mk _⟩
  isRightPrincipalBundle := isRightPrincipalBundle_fst F _
  toFrame_smul g p j := by
    have h := flatSpinFrame_mul b hb p.1 (g₀ * p.2) g j
    rw [mul_assoc] at h
    exact h

/-- Two different pairs that are the same spin structure: the flat pair with its map shifted
by `g₀` is the same spin structure as the flat one, by the isomorphism
`(x, h) ↦ (x, g₀ * h)` of principal bundles. -/
theorem flatShift_equivalent (g₀ : spin (EuclideanSpace ℝ (Fin (finrank ℝ F)))) :
    (flatShift b hb g₀).Equivalent (flat b hb) :=
  ⟨(Homeomorph.refl F).prodCongr (Homeomorph.mulLeft g₀), fun _ => rfl,
    fun g p => Prod.ext rfl (mul_assoc g₀ p.2 g).symm, fun _ => rfl⟩

/-- The shifted pair is a different pair when the rotation of `g₀` moves a vector of the basis:
its map to the frames is not that of the flat pair. -/
theorem flatShift_toFrame_ne (g₀ : spin (EuclideanSpace ℝ (Fin (finrank ℝ F))))
    (j : Fin (finrank ℝ F))
    (hg : spinAd g₀ (EuclideanSpace.single j 1) ≠ EuclideanSpace.single j 1) (x : F) :
    ((flatShift b hb g₀).toFrame (x, 1)).1.vec j ≠ ((flat b hb).toFrame (x, 1)).1.vec j := by
  intro h
  have h1 : spinVec b (g₀ * 1) j = spinVec b 1 j := h
  rw [mul_one, spinVec_eq, spinVec_eq, spinAd_one, LinearMap.id_apply] at h1
  exact hg (b.repr.symm.injective h1)

end Flat

section Euclidean

/-- An example of the source's kind: the pair giving the spin structure of Euclidean space
`ℝᵐ` with its standard orientation and metric, the flat one of the standard basis. -/
noncomputable def euclideanSpin (m : ℕ) : SpinStructure.Pair.{0} (Orientation.euclidean m) :=
  flat (euclideanBasis m) (euclideanBasis_orientation m)

/-- Euclidean space `ℝᵐ` with its standard orientation and metric has a spin structure, in every
dimension `m`. -/
theorem nonempty_spinStructure_euclidean (m : ℕ) :
    Nonempty (SpinStructure.{0} (Orientation.euclidean m)) :=
  ⟨SpinStructure.mk (euclideanSpin m)⟩

/-- On the point `ℝ⁰` the spin group `{1, -1}` acts freely on the total space of a pair. -/
theorem point_eq_one_of_smul_eq (ξ : SpinStructure.Pair.{0} (Orientation.euclidean 0))
    (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0))))))
    (p : ξ.TotalSpace) (h : op g • p = p) : g = 1 :=
  eq_one_of_smul_eq ξ h

/-- On the plane `ℝ²` the map `φ` of a pair is not constant on the fibres of `P`: some element
of the spin group moves every frame `φ p`. -/
theorem euclidean_exists_forall_toFrame_smul_ne
    (ξ : SpinStructure.Pair.{0} (Orientation.euclidean 2)) :
    ∃ g : spin (EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))),
      ∀ p : ξ.TotalSpace, ξ.toFrame (op g • p) ≠ ξ.toFrame p := by
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  exact exists_forall_toFrame_smul_ne ξ
    (i := ⟨0, by rw [h2]; exact Nat.zero_lt_two⟩) (j := ⟨1, by rw [h2]; exact Nat.one_lt_two⟩)
    (fun h => absurd (congrArg Fin.val h) Nat.zero_ne_one)

end Euclidean

section Equivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {o : Orientation I M}
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Being the same spin structure is reflexive. -/
theorem equivalent_refl (ξ : SpinStructure.Pair.{u} o) : ξ.Equivalent ξ :=
  ⟨Homeomorph.refl _, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- Being the same spin structure is symmetric. -/
theorem equivalent_symm {ξ : SpinStructure.Pair.{u} o} {ξ' : SpinStructure.Pair.{v} o}
    (h : ξ.Equivalent ξ') : ξ'.Equivalent ξ := by
  obtain ⟨ψ, h1, h2, h3⟩ := h
  refine ⟨ψ.symm, fun p => ?_, fun g p => ?_, fun p => ?_⟩
  · rw [← h1 (ψ.symm p), ψ.apply_symm_apply]
  · apply ψ.injective
    rw [h2, ψ.apply_symm_apply, ψ.apply_symm_apply]
  · rw [← h3 (ψ.symm p), ψ.apply_symm_apply]

/-- Being the same spin structure is transitive. -/
theorem equivalent_trans {ξ : SpinStructure.Pair.{u} o} {ξ' : SpinStructure.Pair.{v} o}
    {ξ'' : SpinStructure.Pair.{w} o} (h : ξ.Equivalent ξ') (h' : ξ'.Equivalent ξ'') :
    ξ.Equivalent ξ'' := by
  obtain ⟨ψ, h1, h2, h3⟩ := h
  obtain ⟨ψ', h1', h2', h3'⟩ := h'
  refine ⟨ψ.trans ψ', fun p => (h1' _).trans (h1 p), fun g p => ?_,
    fun p => (h3' _).trans (h3 p)⟩
  change ψ' (ψ (op g • p)) = op g • ψ' (ψ p)
  rw [h2, h2']

/-- On the point `ℝ⁰` every pair is the same spin structure as itself. -/
theorem point_equivalent_refl (ξ : SpinStructure.Pair.{0} (Orientation.euclidean 0)) :
    ξ.Equivalent ξ :=
  equivalent_refl ξ

end Equivalence

section PuncturedPlane

attribute [local instance] opensRiemannianBundle isContMDiffRiemannianBundle_opens

/-- The **flat pair of the punctured plane** `ℂ ∖ {0}` with the flat metric: the product of the
punctured plane and `Spin(2)`, with the map sending `(x, h)` to the frame at `x` formed by the
basis `(1, i)` turned by the rotation of `h`. -/
noncomputable def puncturedFlat : SpinStructure.Pair.{0} puncturedOrientation where
  TotalSpace := puncturedPlane × spin (EuclideanSpace ℝ (Fin (finrank ℝ ℂ)))
  mulAction := prodRightAction puncturedPlane _
  toFrame := ⟨fun p => ⟨puncturedFlatFrame p, orthonormal_vec_puncturedFlatFrame p⟩,
    continuous_puncturedFlatFrame.subtype_mk _⟩
  isRightPrincipalBundle := isRightPrincipalBundle_fst puncturedPlane _
  toFrame_smul g p j := puncturedFlatFrame_mul p.1 p.2 g j

/-- The **twisted pair of the punctured plane**: the same principal bundle, with the map sending
`(x, h)` to the frame at `x` formed by the basis `(1, i)` turned by the rotation of `h` and then
multiplied by `x / ‖x‖`, so that the frames turn once as `x` goes around the origin. -/
noncomputable def puncturedTwisted : SpinStructure.Pair.{0} puncturedOrientation where
  TotalSpace := puncturedPlane × spin (EuclideanSpace ℝ (Fin (finrank ℝ ℂ)))
  mulAction := prodRightAction puncturedPlane _
  toFrame := ⟨fun p => ⟨puncturedTwistedFrame p, orthonormal_vec_puncturedTwistedFrame p⟩,
    continuous_puncturedTwistedFrame.subtype_mk _⟩
  isRightPrincipalBundle := isRightPrincipalBundle_fst puncturedPlane _
  toFrame_smul g p j := puncturedTwistedFrame_mul p.1 p.2 g j

/-- The flat and the twisted pair of the punctured plane have the same principal bundle: the
identity is a homeomorphism of the total spaces over the punctured plane that commutes with the
action of the spin group. -/
theorem exists_homeomorph_puncturedFlat_puncturedTwisted :
    ∃ ψ : puncturedFlat.TotalSpace ≃ₜ puncturedTwisted.TotalSpace,
      (∀ p, puncturedTwisted.proj (ψ p) = puncturedFlat.proj p) ∧
        ∀ (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ ℂ)))) (p : puncturedFlat.TotalSpace),
          ψ (op g • p) = op g • ψ p :=
  ⟨Homeomorph.refl _, fun _ => rfl, fun _ _ => rfl⟩

/-- Two pairs that are not the same spin structure: on the punctured plane the flat and the
twisted pair are not the same, although their principal bundles are the same.  An
isomorphism carrying one map to the frames to the other would give a continuous function to
the spin group whose rotations, along the unit circle, turn the plane once. -/
theorem not_equivalent_puncturedFlat_puncturedTwisted :
    ¬ puncturedFlat.Equivalent puncturedTwisted := by
  rintro ⟨ψ, h1, -, h3⟩
  refine not_exists_continuous_puncturedTwistedFrame_eq
    ⟨fun x => (ψ (x, 1)).2, continuous_snd.comp
      (ψ.continuous.comp (continuous_id.prodMk continuous_const)), fun x => ?_⟩
  have hx : (ψ (x, 1)).1 = x := h1 (x, 1)
  have h4 : puncturedTwistedFrame (ψ (x, 1)) = puncturedFlatFrame (x, 1) :=
    congrArg Subtype.val (h3 (x, 1))
  rw [← h4]
  exact congrArg puncturedTwistedFrame (Prod.ext hx.symm rfl)

end PuncturedPlane

section Classes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {o : Orientation I M}
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Two pairs give the same spin structure exactly when some isomorphism of principal bundles
carries the map to the frames of one to that of the other. -/
theorem mk_eq_mk_iff {ξ ξ' : SpinStructure.Pair.{u} o} :
    SpinStructure.mk ξ = SpinStructure.mk ξ' ↔ ξ.Equivalent ξ' :=
  ⟨fun h => (Equivalence.eqvGen_iff ⟨equivalent_refl, equivalent_symm, equivalent_trans⟩).1
    (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

/-- Every spin structure is the spin structure of a pair. -/
theorem exists_mk_eq (c : SpinStructure.{u} o) :
    ∃ ξ : SpinStructure.Pair.{u} o, SpinStructure.mk ξ = c :=
  Quot.exists_rep c

/-- A nonempty manifold of infinite dimension has no spin structure: it has no frames. -/
theorem isEmpty_of_not_finiteDimensional [Nonempty M] (h : ¬ FiniteDimensional ℝ E) :
    IsEmpty (SpinStructure.{u} o) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨ξ, -⟩ := exists_mk_eq c
  obtain ⟨p, -⟩ := proj_surjective ξ (Classical.arbitrary M)
  exact (OrientedFrameBundle.isEmpty_of_not_finiteDimensional h).false (ξ.toFrame p).1

/-- In dimension `0` a nonempty manifold with a pair for the orientation `o` has no spin
structure for the opposite orientation: the only frame at a point is the empty one, and it is
positively oriented for one of the two orientations only. -/
theorem isEmpty_neg_of_finrank_eq_zero [Nonempty M] (h0 : finrank ℝ E = 0)
    (ξ : SpinStructure.Pair.{u} o) : IsEmpty (SpinStructure.{v} (-o)) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨ξ', -⟩ := exists_mk_eq c
  obtain ⟨p, hp⟩ := proj_surjective ξ (Classical.arbitrary M)
  obtain ⟨p', hp'⟩ := proj_surjective ξ' (Classical.arbitrary M)
  have : IsEmpty (Fin (finrank ℝ E)) := by rw [h0]; infer_instance
  exact OrientedFrameBundle.val_ne_val_neg (ξ.toFrame p).1 (ξ'.toFrame p').1
    (Prod.ext (hp.trans hp'.symm) (Subsingleton.elim _ _))

/-- The shifted flat pair and the flat pair give the same spin structure. -/
theorem mk_flatShift {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis (Fin (finrank ℝ F)) ℝ F)
    {s : _root_.Orientation ℝ F (Fin (finrank ℝ F))} (hb : b.toBasis.orientation = s)
    (g₀ : spin (EuclideanSpace ℝ (Fin (finrank ℝ F)))) :
    SpinStructure.mk (flatShift b hb g₀) = SpinStructure.mk (flat b hb) :=
  mk_eq_mk_iff.2 (flatShift_equivalent b hb g₀)

/-- The point `ℝ⁰` with the negative sign has no spin structure, while the point with the
positive sign has one. -/
theorem isEmpty_spinStructure_neg_euclidean_zero :
    IsEmpty (SpinStructure.{0} (-Orientation.euclidean 0)) :=
  isEmpty_neg_of_finrank_eq_zero finrank_euclideanSpace_fin (euclideanSpin 0)

attribute [local instance] opensRiemannianBundle isContMDiffRiemannianBundle_opens

/-- The punctured plane has two different spin structures: the flat and the twisted one. -/
theorem mk_puncturedFlat_ne_mk_puncturedTwisted :
    SpinStructure.mk puncturedFlat ≠ SpinStructure.mk puncturedTwisted := fun h =>
  not_equivalent_puncturedFlat_puncturedTwisted (mk_eq_mk_iff.1 h)

/-- The punctured plane has more than one spin structure. -/
theorem nontrivial_spinStructure_punctured : Nontrivial (SpinStructure.{0} puncturedOrientation) :=
  ⟨⟨_, _, mk_puncturedFlat_ne_mk_puncturedTwisted⟩⟩

end Classes

end SpinStructureSanity

end Orientation

end Manifold
