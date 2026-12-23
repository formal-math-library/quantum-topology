import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.FrameFields
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Fields of frames from local diffeomorphisms

A local diffeomorphism from space whose differential at a point only depends on the value there
pushes the coordinate frame, or its mirror image in the last coordinate, to a positive field of
frames on its image.

## Main results

* `Canon.exists_field_of_localDiffeomorph`
* `Canon.PositiveFrames.combine_apply_tangentMap`
-/

noncomputable section

open Module Set Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon

open SpinBall (PosMatrix rowVector)
open Skein.FrameParity (E3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

/-- The diagonal matrix that keeps the first two coordinates and multiplies the last by `η`. -/
def lastSignMatrix (η : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 1, η]

lemma rowVector_lastSignMatrix_zero (η : ℝ) :
    rowVector (lastSignMatrix η) 0 = EuclideanSpace.single 0 1 := by
  ext j
  fin_cases j <;> simp [lastSignMatrix]

lemma rowVector_lastSignMatrix_one (η : ℝ) :
    rowVector (lastSignMatrix η) 1 = EuclideanSpace.single 1 1 := by
  ext j
  fin_cases j <;> simp [lastSignMatrix]

/-- A preconnected family of differentials pushes one of the coordinate frame and its mirror image
to positive frames throughout. -/
theorem exists_sign_isPositiveTangentFrame {g : E3 → M} {D : Set E3} (hD : IsPreconnected D)
    (hg : ∀ x ∈ D, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x) :
    ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ ∀ x ∈ D, IsPositiveTangentFrame o
      fun k => tangentMap (𝓡 3) (𝓡 3) g ⟨x, rowVector (lastSignMatrix η) k⟩ := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, Or.inl rfl, fun x hx => hx.elim⟩
  have hb : ∀ x ∈ D, Bijective (differential (𝓡 3) (𝓡 3) g x) := fun x hx =>
    bijective_differential (hg x hx) (by simp)
  have key : ∀ η : ℝ, ∀ o₀ : ManifoldOrientation (𝓡 3) E3,
      PreservesOrientationAt o₀ o g x₀ →
      (∀ x, IsPositiveFrame (o₀.orient x)
        fun i => rowVector (lastSignMatrix η) (Fin.cast finrank_euclideanSpace_fin i)) →
      ∀ x ∈ D, IsPositiveTangentFrame o
        fun k => tangentMap (𝓡 3) (𝓡 3) g ⟨x, rowVector (lastSignMatrix η) k⟩ := by
    intro η o₀ h₀ hη x hx
    have h := PreservesOrientationAt.of_isPreconnected hD
      (fun y hy => (hg y hy).contMDiffAt.of_le (by simp)) hb hx₀ h₀ hx
    exact ⟨g x, finrank_euclideanSpace_fin, fun i => rfl, (h.2 _).1 (hη x)⟩
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
  have hdet : ∀ a : ℝ, b.det (fun i => rowVector (lastSignMatrix a)
      (Fin.cast finrank_euclideanSpace_fin i)) = a := fun a => by
    rw [Basis.det_reindex, Basis.det_apply, ← Matrix.det_transpose]
    have : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
        ((fun i => rowVector (lastSignMatrix a) (Fin.cast finrank_euclideanSpace_fin i)) ∘
          finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).transpose =
        lastSignMatrix a := by
      ext i j
      simp [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
    rw [this]
    simp [lastSignMatrix, Matrix.det_diagonal, Fin.prod_univ_three]
  rcases preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := o) (hb x₀ hx₀)
    with h | h
  · refine ⟨1, Or.inl rfl, key 1 _ h fun x => ?_⟩
    refine (Basis.isPositiveFrame_orientation b).2 ?_
    rw [hdet]
    exact one_pos
  · refine ⟨-1, Or.inr rfl, key (-1) (-standardOrientation 3) ?_ fun x => ?_⟩
    · rw [preservesOrientationAt_neg_left_iff]
      exact h
    · show IsPositiveFrame (-b.orientation) _
      refine (isPositiveFrame_neg_rayOfNeZero (Basis.det_ne_zero _)).2 ?_
      rw [hdet]
      norm_num

/-- Tangent maps of a smooth map are continuous over an open set. -/
theorem continuous_tangentMap_comp {g : E3 → M} {D : Set E3} (hD : IsOpen D)
    (hg : ∀ x ∈ D, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g x) {X : Type*} [TopologicalSpace X] {p v : X → E3}
    (hp : Continuous p) (hv : Continuous v) (hpD : ∀ x, p x ∈ D) :
    Continuous fun x => tangentMap (𝓡 3) (𝓡 3) g ⟨p x, v x⟩ := by
  have ht : ContinuousOn (tangentMapWithin (𝓡 3) (𝓡 3) g D) (TotalSpace.proj ⁻¹' D) :=
    (show ContMDiffOn (𝓡 3) (𝓡 3) ∞ g D from fun x hx => (hg x hx).contMDiffWithinAt)
      |>.continuousOn_tangentMapWithin (by simp) hD.uniqueMDiffOn
  have hs : Continuous fun x => (⟨p x, v x⟩ : TangentBundle (𝓡 3) E3) :=
    (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp (hp.prodMk hv)
  refine (ht.comp_continuous hs fun x => hpD x).congr fun x => ?_
  show (⟨g (p x), mfderivWithin (𝓡 3) (𝓡 3) g D (p x) (v x)⟩ : TangentBundle (𝓡 3) M) = _
  rw [mfderivWithin_of_isOpen hD (hpD x)]
  rfl

/-- A local diffeomorphism from space whose differential depends on the value only pushes the
coordinate frame, with a sign on the last vector, to a field of frames on its image. -/
theorem exists_field_of_localDiffeomorph {g : E3 → M} {D : Set E3} (hD : IsOpen D)
    (hDc : IsPreconnected D) (hg : ∀ x ∈ D, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x)
    (hfac : ∀ x ∈ D, ∀ y ∈ D, g x = g y →
      differential (𝓡 3) (𝓡 3) g x = differential (𝓡 3) (𝓡 3) g y) :
    ∃ (η : ℝ) (e : C(↥(g '' D), PositiveFrames o 3)), (η = 1 ∨ η = -1) ∧
      (∀ y, PositiveFrames.foot o 3 (e y) = y.1) ∧
      ∀ (x : E3) (hx : x ∈ D) (k : Fin 3), (e ⟨g x, mem_image_of_mem g hx⟩).1 k =
        tangentMap (𝓡 3) (𝓡 3) g ⟨x, rowVector (lastSignMatrix η) k⟩ := by
  obtain ⟨η, hη, hpos⟩ := exists_sign_isPositiveTangentFrame (o := o) hDc hg
  choose p hpD hpe using fun y : ↥(g '' D) => y.2
  let f : ↥(g '' D) → PositiveFrames o 3 := fun y => ⟨_, hpos (p y) (hpD y)⟩
  have hf : ∀ (x : E3) (hx : x ∈ D) (k : Fin 3), (f ⟨g x, mem_image_of_mem g hx⟩).1 k =
      tangentMap (𝓡 3) (𝓡 3) g ⟨x, rowVector (lastSignMatrix η) k⟩ := fun x hx k => by
    set y : ↥(g '' D) := ⟨g x, mem_image_of_mem g hx⟩
    show (⟨g (p y), differential (𝓡 3) (𝓡 3) g (p y) (rowVector (lastSignMatrix η) k)⟩ :
      TangentBundle (𝓡 3) M) = ⟨g x, differential (𝓡 3) (𝓡 3) g x _⟩
    rw [hfac _ (hpD y) x hx (hpe y), hpe y]
  refine ⟨η, ⟨f, ?_⟩, hη, fun y => hpe y, hf⟩
  let q : D → ↥(g '' D) := fun x => ⟨g x, mem_image_of_mem g x.2⟩
  have hq : Continuous q :=
    (continuous_iff_continuousAt (f := fun x : D => g x.1).2 fun x =>
      (hg x x.2).contMDiffAt.continuousAt.comp continuous_subtype_val.continuousAt).subtype_mk _
  have hqo : IsOpenMap q := fun s hs => by
    refine isOpen_induced_iff.2 ⟨g '' (Subtype.val '' s), ?_, ?_⟩
    · refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨Φ, hxΦ, hΦ⟩ := hg x x.2
      refine Filter.mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (((hD.isOpenMap_subtype_val) _ hs).inter Φ.open_source) inter_subset_right).mem_nhds
        ⟨x, ⟨⟨x, hx, rfl⟩, hxΦ⟩, (hΦ hxΦ).symm⟩) ?_
      rintro _ ⟨y, ⟨hy, hyΦ⟩, rfl⟩
      exact ⟨y, hy, hΦ hyΦ⟩
    · ext y
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
        exact ⟨x, hx, Subtype.ext e⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩
  have hqs : Surjective q := fun y => ⟨⟨p y, hpD y⟩, Subtype.ext (hpe y)⟩
  refine (hqo.isQuotientMap hq hqs).continuous_iff.2 ?_
  refine (Continuous.subtype_mk (continuous_pi fun k => ?_) fun x : D => hpos x.1 x.2).congr
    fun x => Subtype.ext (funext fun k => (hf x.1 x.2 k).symm)
  exact continuous_tangentMap_comp hD (fun x hx => (hg x hx).contMDiffAt) continuous_subtype_val
    continuous_const fun x => x.2

/-- A matrix times pushed vectors pushes the products of the matrices. -/
theorem PositiveFrames.combine_apply_tangentMap {g : E3 → M} {x : E3}
    (e : PositiveFrames o 3) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (he : ∀ k, e.1 k = tangentMap (𝓡 3) (𝓡 3) g ⟨x, rowVector Q k⟩) (A : PosMatrix) (k : Fin 3) :
    (PositiveFrames.combine A e).1 k =
      tangentMap (𝓡 3) (𝓡 3) g ⟨x, rowVector (A.1 * Q) k⟩ := by
  show (⟨(e.1 k).proj, ∑ j, A.1 k j • vectorComponents (e.1 j)⟩ : TangentBundle (𝓡 3) M) =
    ⟨g x, differential (𝓡 3) (𝓡 3) g x (rowVector (A.1 * Q) k)⟩
  rw [he k]
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  show _ = differential (𝓡 3) (𝓡 3) g x (rowVector (A.1 * Q) k)
  have hrow : rowVector (A.1 * Q) k = ∑ j, A.1 k j • rowVector Q j := by
    ext i
    simp [Matrix.mul_apply]
  let L : E3 →L[ℝ] E3 := differential (𝓡 3) (𝓡 3) g x
  show (∑ j, A.1 k j • vectorComponents (e.1 j) : E3) = L (rowVector (A.1 * Q) k)
  have hL : L (∑ j, A.1 k j • rowVector Q j) = ∑ j, A.1 k j • L (rowVector Q j) := by simp
  rw [hrow, hL]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [he j]
  rfl

end Canon

end
