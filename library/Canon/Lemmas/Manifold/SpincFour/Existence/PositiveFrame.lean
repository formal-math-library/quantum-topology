/-
Positive orthonormal local frames and their Clifford multiplication.
-/
import Canon.Lemmas.Manifold.SpincFour.Existence.Quaternion
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Riemannian.OrthonormalLocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Positive orthonormal frames

Near every point of an oriented Riemannian four-manifold there is a smooth positive orthonormal
frame; its coordinates give a Clifford multiplication by quaternions, and the Clifford
multiplications of two such frames differ by a positive rotation.

## Main definitions and results

* `Manifold.SpincStructureFour.Existence.IsPositiveFrame`: the frames.
* `Manifold.SpincStructureFour.Existence.exists_isPositiveFrame`: they exist near every point.
* `Manifold.SpincStructureFour.Existence.frameClifford`: the multiplication of a frame.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Matrix Topology

noncomputable section

namespace Manifold.SpincStructureFour.Existence

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 4)) fun x : M => TangentSpace I x)
  (o : Orientation I M)

/-- A basis of a tangent space is positive for the orientation. -/
def IsPositiveBasis {x : M} (b : Basis (Fin 4) ℝ (TangentSpace I x)) : Prop :=
  (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x

/-- Vector fields form a smooth positive orthonormal frame on `U`. -/
structure IsPositiveFrame (U : Set M) (e : Fin 4 → (x : M) → TangentSpace I x) : Prop where
  /-- The fields are smooth. -/
  smooth : ∀ k, ContMDiffOn I I.tangent ∞ (fun x => (⟨x, e k x⟩ : TangentBundle I M)) U
  /-- They are orthonormal. -/
  ortho : ∀ x ∈ U, ∀ k l, g.inner x (e k x) (e l x) = if k = l then 1 else 0
  /-- They are positive. -/
  positive : ∀ x ∈ U, ∃ b : Basis (Fin 4) ℝ (TangentSpace I x),
    (∀ k, b k = e k x) ∧ IsPositiveBasis o b

variable {g o}

/-- A positive frame stays one on a smaller set. -/
theorem IsPositiveFrame.mono {U V : Set M} {e : Fin 4 → (x : M) → TangentSpace I x}
    (h : IsPositiveFrame g o U e) (hV : V ⊆ U) : IsPositiveFrame g o V e :=
  ⟨fun k => (h.smooth k).mono hV, fun x hx => h.ortho x (hV hx), fun x hx => h.positive x (hV hx)⟩

/-- Vectors which are orthonormal for the metric are linearly independent. -/
theorem linearIndependent_of_ortho {x : M} {v : Fin 4 → TangentSpace I x}
    (hv : ∀ k l, g.inner x (v k) (v l) = if k = l then 1 else 0) : LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have h := congrArg (fun w => g.inner x (v l) w) hc
  simpa [hv] using h

/-- The basis of an orthonormal family. -/
def orthoBasis {x : M} {v : Fin 4 → TangentSpace I x}
    (hv : ∀ k l, g.inner x (v k) (v l) = if k = l then 1 else 0) :
    Basis (Fin 4) ℝ (TangentSpace I x) :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_of_ortho hv)
    ((Fintype.card_fin 4).trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)

/-- The vectors of the basis of an orthonormal family. -/
theorem orthoBasis_apply {x : M} {v : Fin 4 → TangentSpace I x}
    (hv : ∀ k l, g.inner x (v k) (v l) = if k = l then 1 else 0) (k : Fin 4) :
    orthoBasis hv k = v k :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) k

/-- The coordinates of a tangent vector in an orthonormal basis. -/
theorem repr_eq_inner {x : M} {b : Basis (Fin 4) ℝ (TangentSpace I x)}
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) (v : TangentSpace I x)
    (k : Fin 4) : b.repr v k = g.inner x (b k) v := by
  conv_rhs => rw [← b.sum_repr v]
  rw [map_sum]
  simp [map_smul, hb]

/-- Reindexing four indices does not identify different orientations. -/
theorem isPositiveBasis_iff {x : M} {b c : Basis (Fin 4) ℝ (TangentSpace I x)}
    (hc : IsPositiveBasis o c) : IsPositiveBasis o b ↔ b.orientation = c.orientation := by
  unfold IsPositiveBasis at hc ⊢
  rw [← hc, Basis.orientation_reindex, Basis.orientation_reindex]
  exact (_root_.Orientation.reindex ℝ _
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)).injective.eq_iff

/-- The coordinate matrix of a positive orthonormal basis in another has determinant one. -/
theorem det_toMatrix_eq_one {x : M} {b c : Basis (Fin 4) ℝ (TangentSpace I x)}
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) (hbp : IsPositiveBasis o b)
    (hc : ∀ k l, g.inner x (c k) (c l) = if k = l then 1 else 0) (hcp : IsPositiveBasis o c) :
    (Matrix.of fun i k => g.inner x (b i) (c k)).det = 1 := by
  let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have horth : ∀ (d : Basis (Fin 4) ℝ (TangentSpace I x)),
      (∀ k l, g.inner x (d k) (d l) = if k = l then 1 else 0) → Orthonormal ℝ d := fun d hd =>
    orthonormal_iff_ite.2 hd
  have heq : (Matrix.of fun i k => g.inner x (b i) (c k)) = b.toMatrix c := by
    ext i k
    rw [Basis.toMatrix_apply, Matrix.of_apply, repr_eq_inner hb]
  have hor : b.orientation = c.orientation := (isPositiveBasis_iff hcp).1 hbp
  have h := OrthonormalBasis.det_to_matrix_orthonormalBasis_of_same_orientation
    (b.toOrthonormalBasis (horth b hb)) (c.toOrthonormalBasis (horth c hc))
    (by rw [Basis.toBasis_toOrthonormalBasis, Basis.toBasis_toOrthonormalBasis]; exact hor)
  rw [heq, ← Basis.det_apply]
  simpa using h

/-- A change of sign of the first vector turns a basis into one of the opposite orientation. -/
theorem isPositiveBasis_or {x : M} (b c : Basis (Fin 4) ℝ (TangentSpace I x))
    (h0 : c 0 = -b 0) (hk : ∀ k, k ≠ 0 → c k = b k) :
    IsPositiveBasis o b ∨ IsPositiveBasis o c := by
  unfold IsPositiveBasis
  rcases Basis.orientation_eq_or_eq_neg
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm))
      (o.toFun x) with h | h
  · exact Or.inl h.symm
  · refine Or.inr ?_
    rw [h]
    rcases Basis.orientation_eq_or_eq_neg
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm))
      (c.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)).orientation
      with h' | h'
    · exfalso
      rw [eq_comm, Basis.orientation_reindex, Basis.orientation_reindex,
        (_root_.Orientation.reindex ℝ _ _).injective.eq_iff, Basis.orientation_eq_iff_det_pos] at h'
      have hc : (⇑c : Fin 4 → TangentSpace I x) = Function.update b 0 (-b 0) := by
        funext k
        by_cases hk0 : k = 0
        · subst hk0; simpa using h0
        · simpa [hk0] using hk k hk0
      rw [show b.det c = -(1 : ℝ) by
        rw [hc, AlternatingMap.map_update_neg, Function.update_eq_self, Basis.det_self]] at h'
      norm_num at h'
    · exact h'

/-- The coordinates in the chart at `x₀` of a smooth field are continuous. -/
theorem continuousAt_coordinates {U : Set M} {s : (x : M) → TangentSpace I x} (hU : IsOpen U)
    (hs : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle I M)) U)
    {x₀ : M} (hx₀ : x₀ ∈ U) :
    ContinuousAt (fun x => (tangentCoordChange I x x₀ x (s x) : EuclideanSpace ℝ (Fin 4))) x₀ :=
  ((Bundle.contMDiffAt_section (IB := I) (F := EuclideanSpace ℝ (Fin 4))
    (E := TangentSpace I (M := M)) (n := ∞) (s := fun x => s x) x₀).1
      (hs.contMDiffAt (hU.mem_nhds hx₀))).continuousAt

/-- A frame which is orthonormal on an open set and positive at one point is positive nearby. -/
theorem eventually_positive {U : Set M} (hU : IsOpen U)
    {e : Fin 4 → (x : M) → TangentSpace I x}
    (he : ∀ k, ContMDiffOn I I.tangent ∞ (fun x => (⟨x, e k x⟩ : TangentBundle I M)) U)
    {x₀ : M} (hx₀ : x₀ ∈ U) {b₀ : Basis (Fin 4) ℝ (TangentSpace I x₀)}
    (hb₀ : ∀ k, b₀ k = e k x₀) (hp : IsPositiveBasis o b₀) :
    ∀ᶠ x in 𝓝 x₀, ∀ b : Basis (Fin 4) ℝ (TangentSpace I x),
      (∀ k, b k = e k x) → IsPositiveBasis o b := by
  let e₀ : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := b₀
  let f : M → Fin 4 → EuclideanSpace ℝ (Fin 4) := fun x k => tangentCoordChange I x x₀ x (e k x)
  have hf : ContinuousAt (fun x => e₀.det (f x)) x₀ :=
    (Manifold.continuous_basis_det e₀).continuousAt.comp
      (continuousAt_pi.2 fun k => continuousAt_coordinates hU (he k) hx₀)
  have h1 : 0 < e₀.det (f x₀) := by
    have hf0 : f x₀ = e₀ := funext fun k =>
      (tangentCoordChange_self (I := I) (mem_extChartAt_source x₀)).trans (hb₀ k).symm
    rw [hf0, Basis.det_self]
    exact one_pos
  filter_upwards [o.locally_const x₀, hf.eventually (lt_mem_nhds h1)] with x hx hdet b hb
  obtain ⟨A, hA, hmap⟩ := hx
  unfold IsPositiveBasis at hp ⊢
  refine (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) A).injective ?_
  rw [hmap, ← hp, ← Basis.orientation_map, eq_comm, Basis.orientation_eq_iff_det_pos,
    Basis.det_reindex]
  convert hdet using 1
  refine congrArg _ (funext fun k => ?_)
  simp only [Function.comp_apply, Basis.map_apply, Basis.reindex_apply, finCongr_symm,
    finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
  rw [hb, hA]

/-- **Positive orthonormal frames exist near every point.** -/
theorem exists_isPositiveFrame
    (g : ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 4)) fun x : M => TangentSpace I x)
    (o : Orientation I M) (x₀ : M) :
    ∃ U e, IsOpen U ∧ x₀ ∈ U ∧ IsPositiveFrame g o U e := by
  let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  set T := trivializationAt (EuclideanSpace ℝ (Fin 4)) (fun y : M => TangentSpace I y) x₀ with hT
  obtain ⟨hf, horth⟩ := (T.isLocalFrameOn_localFrame_baseSet I ∞
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).gramSchmidtNormed
  set f := fun i x => InnerProductSpace.gramSchmidtNormed ℝ
    (fun j => T.localFrame (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j x) i with hfdef
  have hx₀ : x₀ ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have ho : ∀ x ∈ T.baseSet, ∀ k l, g.inner x (f k x) (f l x) = if k = l then 1 else 0 :=
    fun x hx => orthonormal_iff_ite.1 (horth x hx)
  let h : Fin 4 → (x : M) → TangentSpace I x := fun k x => if k = 0 then -f k x else f k x
  have hh : ∀ k, ContMDiffOn I I.tangent ∞ (fun x => (⟨x, h k x⟩ : TangentBundle I M))
      T.baseSet := fun k => by
    by_cases hk : k = 0
    · simpa [h, hk] using (hf.contMDiffOn 0).neg_section
    · simpa [h, hk] using hf.contMDiffOn k
  have hoh : ∀ x ∈ T.baseSet, ∀ k l, g.inner x (h k x) (h l x) = if k = l then 1 else 0 := by
    intro x hx k l
    by_cases hk : k = 0 <;> by_cases hl : l = 0 <;>
      simp [h, hk, hl, ho x hx, eq_comm]
  -- one of the two frames is positive at the point
  obtain ⟨e, he, hoe, b₀, hb₀, hp⟩ : ∃ e : Fin 4 → (x : M) → TangentSpace I x,
      (∀ k, ContMDiffOn I I.tangent ∞ (fun x => (⟨x, e k x⟩ : TangentBundle I M)) T.baseSet) ∧
      (∀ x ∈ T.baseSet, ∀ k l, g.inner x (e k x) (e l x) = if k = l then 1 else 0) ∧
      ∃ b₀, (∀ k, b₀ k = e k x₀) ∧ IsPositiveBasis o b₀ := by
    rcases isPositiveBasis_or (o := o) (orthoBasis (ho x₀ hx₀)) (orthoBasis (hoh x₀ hx₀))
      (by simp [orthoBasis_apply, h]) (fun k hk => by simp [orthoBasis_apply, h, hk]) with hp | hp
    · exact ⟨f, hf.contMDiffOn, ho, _, orthoBasis_apply _, hp⟩
    · exact ⟨h, hh, hoh, _, orthoBasis_apply _, hp⟩
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1
    (eventually_positive T.open_baseSet he hx₀ hb₀ hp)
  exact ⟨T.baseSet ∩ V, e, T.open_baseSet.inter hVo, ⟨hx₀, hxV⟩,
    ⟨fun k => (he k).mono inter_subset_left, fun x hx => hoe x hx.1, fun x hx =>
      ⟨orthoBasis (hoe x hx.1), orthoBasis_apply _, hV x hx.2 _ (orthoBasis_apply _)⟩⟩⟩

/-- The coordinates of tangent vectors in a frame, linearly. -/
def frameCoord
    (g : ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 4)) fun x : M => TangentSpace I x)
    (e : Fin 4 → (x : M) → TangentSpace I x) (x : M) :
    TangentSpace I x →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap ∘ₗ
    LinearMap.pi fun k => (g.inner x (e k x)).toLinearMap

/-- The coordinates in a frame. -/
theorem frameCoord_apply (e : Fin 4 → (x : M) → TangentSpace I x) (x : M)
    (v : TangentSpace I x) (k : Fin 4) : frameCoord g e x v k = g.inner x (e k x) v :=
  rfl

/-- The Clifford multiplication of a frame. -/
def frameClifford
    (g : ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 4)) fun x : M => TangentSpace I x)
    (e : Fin 4 → (x : M) → TangentSpace I x) (x : M) :
    TangentSpace I x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  flatMatrix ∘ₗ frameCoord g e x

namespace IsPositiveFrame

variable {U : Set M} {e : Fin 4 → (x : M) → TangentSpace I x}
  (he : IsPositiveFrame g o U e)
include he

/-- The coordinates are isometric. -/
theorem inner_frameCoord {x : M} (hx : x ∈ U) (v w : TangentSpace I x) :
    inner ℝ (frameCoord g e x v) (frameCoord g e x w) = g.inner x v w := by
  obtain ⟨b, hb, -⟩ := he.positive x hx
  have ho : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0 := fun k l => by
    rw [hb, hb]; exact he.ortho x hx k l
  rw [PiLp.inner_apply]
  conv_rhs => rw [← b.sum_repr v]
  rw [map_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, _root_.smul_apply, smul_eq_mul, repr_eq_inner ho, hb,
    frameCoord_apply, frameCoord_apply]
  simp [mul_comm]

/-- A frame has standard coordinates in itself. -/
theorem frameCoord_self {x : M} (hx : x ∈ U) (l : Fin 4) :
    frameCoord g e x (e l x) = EuclideanSpace.single l 1 := by
  ext k
  rw [frameCoord_apply, he.ortho x hx]
  simp

/-- The multiplication is isometric. -/
theorem conjTranspose_mul {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    (frameClifford g e x v)ᴴ * frameClifford g e x v = (g.inner x v v : ℂ) • 1 := by
  rw [← he.inner_frameCoord hx]
  exact conjTranspose_flatMatrix_mul _

/-- Its determinant is the squared norm. -/
theorem det_frameClifford {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    (frameClifford g e x v).det = (g.inner x v v : ℂ) := by
  rw [← he.inner_frameCoord hx]
  exact det_flatMatrix _

/-- A positive orthonormal basis has positive orthonormal coordinates. -/
theorem isCliffordFrameFour {x : M} (hx : x ∈ U)
    {b : Basis (Fin 4) ℝ (TangentSpace I x)}
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) (hp : IsPositiveBasis o b) :
    Matrix.IsCliffordFrameFour fun l => frameClifford g e x (b l) := by
  refine isCliffordFrameFour_flatMatrix (R := fun l => frameCoord g e x (b l))
    (fun k l => by rw [he.inner_frameCoord hx, hb]) ?_
  obtain ⟨c, hc, hcp⟩ := he.positive x hx
  have ho : ∀ k l, g.inner x (c k) (c l) = if k = l then 1 else 0 := fun k l => by
    rw [hc, hc]; exact he.ortho x hx k l
  rw [← det_toMatrix_eq_one ho hcp hb hp]
  congr 1
  ext i k
  simp [frameCoord_apply, hc]

/-- The multiplication is positive. -/
theorem clifford_orientation {x : M} (hx : x ∈ U)
    {b : Basis (Fin 4) ℝ (TangentSpace I x)}
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) (hp : IsPositiveBasis o b) :
    (frameClifford g e x (b 0))ᴴ * frameClifford g e x (b 1) * (frameClifford g e x (b 2))ᴴ *
      frameClifford g e x (b 3) = -1 :=
  (he.isCliffordFrameFour hx hb hp).volume

/-- The multiplication is smooth on the tangent bundle. -/
theorem contMDiffOn_frameClifford (a b : Fin 2) :
    ContMDiffOn I.tangent 𝓘(ℝ, ℂ) ∞
      (fun p : TangentBundle I M => frameClifford g e p.proj p.2 a b)
      (TotalSpace.proj ⁻¹' U) := by
  let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have hc : ∀ k, ContMDiffOn I.tangent 𝓘(ℝ, ℝ) ∞
      (fun p : TangentBundle I M => frameCoord g e p.proj p.2 k) (TotalSpace.proj ⁻¹' U) :=
    fun k => ((he.smooth k).comp (Bundle.contMDiff_proj _).contMDiffOn fun p hp => hp).inner_bundle
      contMDiffOn_id
  have hl : ContDiff ℝ ∞ fun w : Fin 4 → ℝ => flatMatrix (WithLp.toLp 2 w) a b :=
    (LinearMap.toContinuousLinearMap (((Matrix.entryLinearMap ℝ ℂ a b).comp flatMatrix).comp
      (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap)).contDiff
  exact hl.contMDiff.comp_contMDiffOn (contMDiffOn_pi_space.2 hc)

end IsPositiveFrame

end Manifold.SpincStructureFour.Existence
