import Canon.Geometry.Manifold.Instances.Grassmannian.StableTopology.LocalTrivialityRealInfinity
import Mathlib.Topology.UnitInterval

/-!
# Vectors along a homotopy of planes

The orthogonal projection of `ℝ^∞` to a plane is continuous in the vector and the plane, and planes
that are close to each other project to each other injectively.  So a vector of a plane is carried
along a homotopy of planes over a compact space by finitely many projections, and it stays different
from zero.

## Main results

* `BO.continuous_orthProj`: the projection is continuous in the plane.
* `BO.exists_lift_vector`: vectors along a homotopy of planes.
-/

open Topology unitInterval
open scoped RealInfinity

noncomputable section

namespace BO

variable {n : ℕ}

attribute [local instance] finiteDimensional

/-- Every plane has a frame, and frames close to it span the planes close to it. -/
theorem isOpenQuotientMap_span :
    IsOpenQuotientMap (StiefelManifold.span (K := ℝ) (V := RealInfinity) (n := n)) :=
  ⟨span_surjective, continuous_coinduced_rng, Grassmannian.isOpenMap_span⟩

/-- The scalar products of the vectors of two frames. -/
def gram (v u : StiefelManifold ℝ RealInfinity n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j i => RealInfinity.form (v.1 i) (u.1 j)

/-- The matrix gives the scalar products with the vectors of the second frame. -/
theorem gram_mulVec (v u : StiefelManifold ℝ RealInfinity n) (c : Fin n → ℝ) :
    (gram v u).mulVec c = fun j => RealInfinity.form (∑ i, c i • v.1 i) (u.1 j) := by
  ext j
  simp [gram, Matrix.mulVec, dotProduct, mul_comm]

/-- The matrix is continuous in the frames. -/
theorem continuous_gram :
    Continuous fun p : StiefelManifold ℝ RealInfinity n × StiefelManifold ℝ RealInfinity n =>
      gram p.1 p.2 :=
  continuous_matrix fun j i => RealInfinity.continuous_form.comp
    (f := fun p : StiefelManifold ℝ RealInfinity n × StiefelManifold ℝ RealInfinity n =>
      (p.1.1 i, p.2.1 j))
    (((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).prodMk
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)))

/-- The matrix is invertible when the first plane projects to the second one injectively. -/
theorem det_gram_ne_zero_iff (v u : StiefelManifold ℝ RealInfinity n) :
    (gram v u).det ≠ 0 ↔ ∀ x ∈ (StiefelManifold.span v).1,
      (RealInfinity.orthProj (StiefelManifold.span u).1 x : RealInfinity) = 0 → x = 0 := by
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun h x hx hux => ?_, fun h ⟨c, hc, hv⟩ => hc ?_⟩
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx
    have hc : c = 0 := by
      by_contra hc
      refine h ⟨c, hc, (gram_mulVec v u c).trans (funext fun j => ?_)⟩
      rw [← RealInfinity.form_orthProj (StiefelManifold.span u).1 _
        (Submodule.subset_span ⟨j, rfl⟩), hux, map_zero, LinearMap.zero_apply, Pi.zero_apply]
    simp [hc]
  · refine funext ((Fintype.linearIndependent_iff.1 v.2) c (h _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) ?_))
    refine RealInfinity.orthProj_eq_of_forall _ _ (Submodule.zero_mem _) fun w hw => ?_
    rw [map_zero, LinearMap.zero_apply]
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      exact (congrFun ((gram_mulVec v u c).symm.trans hv) j).symm
    | zero => rw [map_zero]
    | add a b _ _ ha hb => rw [map_add, ← ha, ← hb, add_zero]
    | smul r a _ ha => rw [map_smul, ← ha, smul_zero]

/-- Planes that are close to each other project to each other injectively. -/
theorem isOpen_setOf_projects : IsOpen {p : BO n × BO n | ∀ x ∈ p.1.1,
    (RealInfinity.orthProj p.2.1 x : RealInfinity) = 0 → x = 0} := by
  refine (isOpenQuotientMap_span.prodMap isOpenQuotientMap_span).isQuotientMap.isOpen_preimage.1 ?_
  have h : IsOpen {p : StiefelManifold ℝ RealInfinity n × StiefelManifold ℝ RealInfinity n |
      (gram p.1 p.2).det ≠ 0} := isOpen_ne.preimage continuous_gram.matrix_det
  convert h using 1
  ext p
  exact (det_gram_ne_zero_iff p.1 p.2).symm

/-- The orthogonal projection to the plane of a frame. -/
theorem orthProj_span (v : StiefelManifold ℝ RealInfinity n) (x : RealInfinity) :
    (RealInfinity.orthProj (StiefelManifold.span v).1 x : RealInfinity) =
      ∑ i, (gram v v)⁻¹.mulVec (fun j => RealInfinity.form x (v.1 j)) i • v.1 i := by
  have hv : (gram v v).det ≠ 0 := (det_gram_ne_zero_iff v v).2 fun x hx h => by
    rwa [RealInfinity.orthProj_of_mem _ hx] at h
  refine RealInfinity.orthProj_eq_of_forall _ _ (Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) fun w hw => ?_
  have h := gram_mulVec v v ((gram v v)⁻¹.mulVec fun j => RealInfinity.form x (v.1 j))
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hv),
    Matrix.one_mulVec] at h
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨j, rfl⟩ := hw
    exact (congrFun h j).symm
  | zero => rw [map_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul r a _ ha => rw [map_smul, map_smul, ha]

/-- The orthogonal projection is continuous in the vector and the plane. -/
theorem continuous_orthProj :
    Continuous fun p : BO n × RealInfinity => (RealInfinity.orthProj p.1.1 p.2 : RealInfinity) := by
  refine (isOpenQuotientMap_span.prodMap IsOpenQuotientMap.id).isQuotientMap.continuous_iff.2 ?_
  refine Continuous.congr ?_ fun p => (orthProj_span p.1 p.2).symm
  have hv (i : Fin n) :
      Continuous fun p : StiefelManifold ℝ RealInfinity n × RealInfinity => p.1.1 i :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have hM : Continuous fun p : StiefelManifold ℝ RealInfinity n × RealInfinity =>
      (gram p.1 p.1)⁻¹ := continuous_iff_continuousAt.2 fun p => by
    refine ContinuousAt.comp (g := fun M : Matrix (Fin n) (Fin n) ℝ => M⁻¹)
      (continuousAt_matrix_inv _ ?_)
      (continuous_gram.comp (continuous_fst.prodMk continuous_fst)).continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((det_gram_ne_zero_iff p.1 p.1).2 fun x hx h => by
      rwa [RealInfinity.orthProj_of_mem _ hx] at h)
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp (hM.matrix_mulVec
    (continuous_pi fun j => RealInfinity.continuous_form.comp
      (continuous_snd.prodMk (hv j))))).smul (hv i)

variable (n) in
/-- The orthogonal projections to the planes. -/
def proj : C(BO n × RealInfinity, RealInfinity) :=
  ⟨fun p => RealInfinity.orthProj p.1.1 p.2, continuous_orthProj⟩

/-- The projection lies in the plane. -/
theorem proj_mem (p : BO n × RealInfinity) : proj n p ∈ p.1.1 :=
  (RealInfinity.orthProj p.1.1 p.2).2

/-- The projection fixes the vectors of the plane. -/
theorem proj_of_mem {W : BO n} {x : RealInfinity} (hx : x ∈ W.1) : proj n (W, x) = x :=
  RealInfinity.orthProj_of_mem _ hx

/-- **Vectors along a homotopy of planes.**  Over a compact space a continuous choice of vectors in
the planes at the start of a homotopy extends to the homotopy, and the vectors that are not zero at
the start are nowhere zero. -/
theorem exists_lift_vector {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (L : C(Y × I, BO n)) (v : C(Y, RealInfinity)) (hv : ∀ y, v y ∈ (L (y, 0)).1) :
    ∃ w : C(Y × I, RealInfinity), (∀ y, w (y, 0) = v y) ∧ (∀ p, w p ∈ (L p).1) ∧
      ∀ y t, v y ≠ 0 → w (y, t) ≠ 0 := by
  -- planes at close times project to each other injectively
  let K : Set (Y × I × I) :=
    {p | ∀ x ∈ (L (p.1, p.2.1)).1, proj n (L (p.1, p.2.2), x) = 0 → x = 0}ᶜ
  have hK : IsCompact K := IsClosed.isCompact <| isClosed_compl_iff.2 <|
    isOpen_setOf_projects.preimage (f := fun p : Y × I × I => (L (p.1, p.2.1), L (p.1, p.2.2)))
      (by fun_prop)
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_forall_le' (f := fun p => dist p.2.1 p.2.2) (a := 0)
    (by fun_prop) fun p hp => dist_pos.2 fun h => hp fun x hx hx' => by
      rwa [← h, proj_of_mem hx] at hx'
  obtain ⟨N, hNδ⟩ := exists_nat_one_div_lt hδ
  -- the time is advanced by one step after the other
  let s (k : ℕ) : I := Set.projIcc 0 1 zero_le_one (k / (N + 1) : ℝ)
  have key (k : ℕ) : ∃ w : C(Y × I, RealInfinity), (∀ y, w (y, 0) = v y) ∧
      (∀ y t, w (y, t) ∈ (L (y, t ⊓ s k)).1) ∧ ∀ y t, v y ≠ 0 → w (y, t) ≠ 0 := by
    induction k with
    | zero =>
      refine ⟨v.comp ⟨Prod.fst, continuous_fst⟩, fun _ => rfl, fun y t => ?_, fun _ _ => id⟩
      have : t ⊓ s 0 = 0 := by simp [s]
      rw [this]
      exact hv y
    | succ k ih =>
      obtain ⟨w, hw₀, hw, hwv⟩ := ih
      refine ⟨⟨fun p => proj n (L (p.1, p.2 ⊓ s (k + 1)), w p), by fun_prop⟩, fun y => ?_,
        fun y t => proj_mem (L (y, t ⊓ s (k + 1)), w (y, t)), fun y t hy h => ?_⟩
      · have h₀ : (0 : I) ⊓ s (k + 1) = 0 := by simp
        change proj n (L (y, 0 ⊓ s (k + 1)), w (y, 0)) = v y
        rw [hw₀, h₀, proj_of_mem (hv y)]
      · have hp : (y, t ⊓ s k, t ⊓ s (k + 1)) ∉ K := fun hp => by
          refine absurd (hKδ _ hp) (not_le.2 (lt_of_le_of_lt ?_ hNδ))
          refine (abs_min_sub_min_le_max (t : ℝ) (s k) t (s (k + 1))).trans ?_
          rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
          refine (Set.abs_projIcc_sub_projIcc zero_le_one).trans ?_
          rw [← sub_div, Nat.cast_succ, sub_add_cancel_left, neg_div, abs_neg,
            abs_of_pos (by positivity)]
        exact hwv y t hy (not_not.1 hp _ (hw y t) h)
  obtain ⟨w, hw₀, hw, hwv⟩ := key (N + 1)
  refine ⟨w, hw₀, fun p => ?_, hwv⟩
  have h₁ : s (N + 1) = 1 := by
    simp [s, div_self (N.cast_add_one_ne_zero (R := ℝ))]
  have h := hw p.1 p.2
  rwa [h₁, min_eq_left unitInterval.le_one'] at h

end BO

end
