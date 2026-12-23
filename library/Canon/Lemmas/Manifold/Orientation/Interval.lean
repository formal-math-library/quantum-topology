/-
Orientations of the segment and of the point: maps from the half line to a segment, the product
of an oriented manifold with a point, manifolds of dimension zero.
-/
import Canon.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold.HalfLineIcc
import Canon.Lemmas.LinearAlgebra.Orientation.Congr
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Prod
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Prod
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Orientations of the segment and of the point

## Maps from the half line to a segment

A map `f` from the half line `EuclideanHalfSpace 1 = [0, ∞)` to a segment `Set.Icc x y` is given
by a real function `φ` of the coordinate: `f p = φ t` for the point `p` with coordinate `t`.
Its differential in Mathlib's charts of the segment is computed in
`Canon.Lemmas.Manifold.HalfLineIcc`.  This file deduces the behaviour on orientations: for the
standard orientations of the half line and of the segment (`Manifold.Orientation.icc`), the map
preserves orientation at the points where `φ' > 0` and reverses it at the points where `φ' < 0`.
Boundary points of the half line and both charts of the segment are covered.

## The product with a point, and manifolds of dimension zero

The point `ℝ⁰ = EuclideanSpace ℝ (Fin 0)` is a manifold of dimension zero; its standard
orientation `Manifold.Orientation.euclidean 0` is the positive sign.  The projection
`M × ℝ⁰ → M` is a diffeomorphism for the product model, and it carries the product orientation
to the orientation of `M`: the product with the positive point does not change an orientation,
the product with the negative point reverses it.

A manifold modelled on `ℝ⁰` is a discrete set of points, finite when compact, and its
orientations are signs: an orientation-preserving map of such manifolds carries the orientation
at a point to the orientation at its image.

## Main results

* `Manifold.Orientation.preservesAt_icc_of_hasDerivAt_pos`: if `φ' t > 0` then `f` preserves
  orientation at `p`.
* `Manifold.Orientation.preservesAt_neg_icc_of_hasDerivAt_neg`: if `φ' t < 0` then `f` reverses
  orientation at `p`.
* `Orientation.congr_prodUnique_prod`: the product with a point, for vector spaces.
* `Manifold.isLocalDiffeomorph_fst_prod_euclidean_zero`: the projection `M × ℝ⁰ → M` is a local
  diffeomorphism.
* `Manifold.Orientation.preserves_fst_prod_euclidean_zero`,
  `Manifold.Orientation.reverses_fst_prod_neg_euclidean_zero`: the projection preserves
  orientation for the positive point and reverses it for the negative point.
* `Manifold.finite_of_chartedSpace_euclidean_zero`: a compact manifold of dimension zero is
  finite.
* `Manifold.Orientation.toFun_eq_of_preservesAt_euclidean_zero`: in dimension zero,
  orientation-preserving maps match the orientations of the tangent spaces.
-/

open scoped Manifold Topology ContDiff
open Module Set

noncomputable section

/-! ### Maps from the half line to a segment -/

namespace Manifold

variable {x y : ℝ} [h : Fact (x < y)]

/-- At a point of a segment other than its right end point, the standard orientation of the
segment is the orientation of the basis vector of the line. -/
theorem Orientation.icc_toFun_of_lt {z : Icc x y} (hz : (z : ℝ) < y) :
    (Orientation.icc x y).toFun z = Orientation.line :=
  if_pos hz

/-- At the right end point of a segment, where the preferred chart reverses the parameter, the
standard orientation of the segment is the opposite of the orientation of the basis vector of
the line. -/
theorem Orientation.icc_toFun_of_le {z : Icc x y} (hz : y ≤ (z : ℝ)) :
    (Orientation.icc x y).toFun z = -Orientation.line :=
  if_neg (not_lt.2 hz)

/-- Multiplication by a positive number preserves the orientation of the line. -/
theorem Orientation.map_smul_line_of_pos {s : ℝ} (hs : 0 < s) :
    _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))))
      (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) s hs.ne') Orientation.line =
        Orientation.line := by
  rw [_root_.Orientation.map_eq_iff_det_pos _ _ (by simp)]
  have : ((LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) s hs.ne' :
      EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) :
      EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) = s • LinearMap.id := by
    ext v
    simp
  rw [this, LinearMap.det_smul]
  simpa using hs

/-- Multiplication by a negative number reverses the orientation of the line. -/
theorem Orientation.map_smul_line_of_neg {s : ℝ} (hs : s < 0) :
    _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))))
      (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) s hs.ne) Orientation.line =
        -Orientation.line := by
  rw [_root_.Orientation.map_eq_neg_iff_det_neg _ _ (by simp)]
  have : ((LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) s hs.ne :
      EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) :
      EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) = s • LinearMap.id := by
    ext v
    simp
  rw [this, LinearMap.det_smul]
  simpa using hs

/-- A map `f` from the half line to a segment, given by a real function `φ` of the coordinate,
preserves the standard orientations at every point where the derivative of `φ` is positive. -/
theorem Orientation.preservesAt_icc_of_hasDerivAt_pos {f : EuclideanHalfSpace 1 → Icc x y}
    {φ : ℝ → ℝ} (hf : ∀ p, (f p : ℝ) = φ (halfLineCoord p)) {p : EuclideanHalfSpace 1} {d : ℝ}
    (hφ : HasDerivAt φ d (halfLineCoord p)) (hd : 0 < d) :
    (Orientation.ofModel (𝓡∂ 1) Orientation.line).PreservesAt (Orientation.icc x y) f p := by
  by_cases hp : (f p : ℝ) < y
  · refine ⟨LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) d hd.ne', fun v => ?_, ?_⟩
    · rw [(hasMFDerivAt_halfLine_icc_of_lt hf hφ hp).mfderiv]
      rfl
    · exact (_root_.Orientation.reindex_finCongr_rfl _ _).trans
        ((Orientation.map_smul_line_of_pos hd).trans (Orientation.icc_toFun_of_lt hp).symm)
  · have hp' : y ≤ (f p : ℝ) := not_lt.1 hp
    have hd' : -d < 0 := by linarith
    refine ⟨LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) (-d) hd'.ne, fun v => ?_, ?_⟩
    · rw [(hasMFDerivAt_halfLine_icc_of_le hf hφ hp').mfderiv]
      rfl
    · exact (_root_.Orientation.reindex_finCongr_rfl _ _).trans
        ((Orientation.map_smul_line_of_neg hd').trans (Orientation.icc_toFun_of_le hp').symm)

/-- A map `f` from the half line to a segment, given by a real function `φ` of the coordinate,
reverses the standard orientations at every point where the derivative of `φ` is negative: it
preserves orientation at that point when the segment carries the opposite of its standard
orientation. -/
theorem Orientation.preservesAt_neg_icc_of_hasDerivAt_neg {f : EuclideanHalfSpace 1 → Icc x y}
    {φ : ℝ → ℝ} (hf : ∀ p, (f p : ℝ) = φ (halfLineCoord p)) {p : EuclideanHalfSpace 1} {d : ℝ}
    (hφ : HasDerivAt φ d (halfLineCoord p)) (hd : d < 0) :
    (Orientation.ofModel (𝓡∂ 1) Orientation.line).PreservesAt (-Orientation.icc x y) f p := by
  by_cases hp : (f p : ℝ) < y
  · refine ⟨LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) d hd.ne, fun v => ?_, ?_⟩
    · rw [(hasMFDerivAt_halfLine_icc_of_lt hf hφ hp).mfderiv]
      rfl
    · refine (_root_.Orientation.reindex_finCongr_rfl _ _).trans
        ((Orientation.map_smul_line_of_neg hd).trans ?_)
      show -Orientation.line = -(Orientation.icc x y).toFun (f p)
      rw [Orientation.icc_toFun_of_lt hp]
      rfl
  · have hp' : y ≤ (f p : ℝ) := not_lt.1 hp
    have hd' : 0 < -d := by linarith
    refine ⟨LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) (-d) hd'.ne', fun v => ?_, ?_⟩
    · rw [(hasMFDerivAt_halfLine_icc_of_le hf hφ hp').mfderiv]
      rfl
    · refine (_root_.Orientation.reindex_finCongr_rfl _ _).trans
        ((Orientation.map_smul_line_of_pos hd').trans ?_)
      show Orientation.line = -(Orientation.icc x y).toFun (f p)
      rw [Orientation.icc_toFun_of_le hp']
      exact (neg_neg Orientation.line).symm

end Manifold

/-! ### The product with a point -/

namespace Orientation

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {E F : Type*} [AddCommGroup E] [Module R E] [FiniteDimensional R E]
  [AddCommGroup F] [Module R F] [FiniteDimensional R F]

/-- Forgetting a zero-dimensional second factor carries the product of the orientation of a basis
of `E` with the orientation of the empty basis of the zero space to the orientation of that
basis of `E`. -/
theorem congr_prodUnique_prod_basis [Unique F] (b : Basis (Fin (finrank R E)) R E)
    (c : Basis (Fin (finrank R F)) R F) :
    Orientation.congr (LinearEquiv.prodUnique : (E × F) ≃ₗ[R] E)
      (Orientation.prod b.orientation c.orientation) = b.orientation := by
  have hF : finrank R F = 0 := finrank_zero_of_subsingleton
  rw [prod_basis_orientation, congr_basis_orientation]
  congr 1
  apply Basis.eq_of_apply_eq
  intro i
  simp only [Basis.reindex_apply, Basis.map_apply]
  rcases hj : (finSumFinrankEquiv R E F).symm
      ((finCongr (LinearEquiv.prodUnique : (E × F) ≃ₗ[R] E).finrank_eq).symm i) with j | k
  · have hj' : (finSumFinrankEquiv R E F) (Sum.inl j) =
        (finCongr (LinearEquiv.prodUnique : (E × F) ≃ₗ[R] E).finrank_eq).symm i := by
      rw [← hj, Equiv.apply_symm_apply]
    have hji : j = i := by
      apply Fin.ext
      have := congrArg Fin.val hj'
      simpa [finSumFinrankEquiv] using this
    subst hji
    simp
  · exact absurd k.2 ((hF.trans_le (Nat.zero_le _)).not_gt)

/-- Forgetting a zero-dimensional second factor, oriented by its empty basis, carries the product
orientation of `E × F` to the given orientation of `E`. -/
theorem congr_prodUnique_prod [Unique F] (oE : Orientation R E (Fin (finrank R E)))
    (c : Basis (Fin (finrank R F)) R F) :
    Orientation.congr (LinearEquiv.prodUnique : (E × F) ≃ₗ[R] E)
      (Orientation.prod oE c.orientation) = oE := by
  rcases oE.eq_or_eq_neg (finBasis R E).orientation (by simp) with h | h
  · rw [h]
    exact congr_prodUnique_prod_basis _ c
  · rw [h, prod_neg_left, congr_neg, congr_prodUnique_prod_basis]

end Orientation

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The projection of `M × ℝ⁰` onto `M` is a local diffeomorphism (in fact a diffeomorphism),
from the product model to the model of `M`. -/
theorem isLocalDiffeomorph_fst_prod_euclidean_zero (n : WithTop ℕ∞) :
    IsLocalDiffeomorph (I.prod (𝓡 0)) I n (Prod.fst : M × EuclideanSpace ℝ (Fin 0) → M) :=
  Diffeomorph.isLocalDiffeomorph
    ({ toFun := Prod.fst
       invFun := fun a => (a, (0 : EuclideanSpace ℝ (Fin 0)))
       left_inv := fun _ => Prod.ext rfl (Subsingleton.elim _ _)
       right_inv := fun _ => rfl
       contMDiff_toFun := contMDiff_fst
       contMDiff_invFun := contMDiff_id.prodMk contMDiff_const } :
      (M × EuclideanSpace ℝ (Fin 0)) ≃ₘ^n⟮I.prod (𝓡 0), I⟯ M)

variable {I M} [FiniteDimensional ℝ E] [IsManifold I 1 M]

/-- The projection of `M × ℝ⁰` onto `M` preserves orientation at every point, when the point
`ℝ⁰` carries its standard (positive) orientation. -/
theorem Orientation.preservesAt_fst_prod_euclidean_zero (o : Orientation I M)
    (p : M × EuclideanSpace ℝ (Fin 0)) :
    (o.prod (Orientation.euclidean 0)).PreservesAt o Prod.fst p := by
  refine ⟨(LinearEquiv.prodUnique : (E × EuclideanSpace ℝ (Fin 0)) ≃ₗ[ℝ] E), fun v => ?_, ?_⟩
  · rw [mfderiv_fst]
    rfl
  · have key := _root_.Orientation.congr_prodUnique_prod (R := ℝ) (E := E)
      (F := EuclideanSpace ℝ (Fin 0))
      (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from o.toFun p.1)
      ((EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)).symm))
    rw [Basis.orientation_reindex] at key
    exact key

/-- The projection of `M × ℝ⁰` onto `M` preserves orientation, when the point `ℝ⁰` carries its
standard (positive) orientation. -/
theorem Orientation.preserves_fst_prod_euclidean_zero (o : Orientation I M) :
    (o.prod (Orientation.euclidean 0)).Preserves o
      (Prod.fst : M × EuclideanSpace ℝ (Fin 0) → M) :=
  fun p => o.preservesAt_fst_prod_euclidean_zero p

/-- The projection of `M × ℝ⁰` onto `M` reverses orientation, when the point `ℝ⁰` carries the
opposite of its standard orientation. -/
theorem Orientation.reverses_fst_prod_neg_euclidean_zero (o : Orientation I M) :
    (o.prod (-Orientation.euclidean 0)).Reverses o
      (Prod.fst : M × EuclideanSpace ℝ (Fin 0) → M) := by
  intro p
  have h := (-o).preservesAt_fst_prod_euclidean_zero p
  rw [Orientation.neg_prod, ← Orientation.prod_neg] at h
  exact h

end Manifold

/-- A linear automorphism of a zero space does not move its orientations. -/
theorem Orientation.map_eq_self_of_subsingleton {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Subsingleton V] {ι : Type*} (A : V ≃ₗ[ℝ] V) (o : Orientation ℝ V ι) :
    Orientation.map ι A o = o := by
  have h : A = LinearEquiv.refl ℝ V := LinearEquiv.ext fun v => Subsingleton.elim _ _
  rw [h, Orientation.map_refl]
  rfl

open Classical in
/-- For two orientations `a`, `e` of a finite-dimensional space, the sign which is `1` when the
orientation equals `e` and `-1` otherwise changes when `a` is replaced by `-a`. -/
theorem Orientation.ite_neg_eq_neg_ite {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (a e : Orientation ℝ V (Fin (Module.finrank ℝ V))) :
    (if -a = e then (1 : ℤ) else -1) = -(if a = e then 1 else -1) := by
  rcases Orientation.eq_or_eq_neg a e (Fintype.card_fin _) with h | h
  · have h' : ¬ -a = e := by
      rw [h]
      exact fun h' => Module.Ray.ne_neg_self e h'.symm
    rw [if_neg h', if_pos h]
  · have h' : ¬ a = e := by
      rw [h]
      exact fun h' => Module.Ray.ne_neg_self e h'.symm
    have h'' : -a = e := by
      rw [h]
      exact neg_neg e
    rw [if_pos h'', if_neg h']
    norm_num

namespace Manifold

section ZeroDim

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) Y]

/-- A manifold modelled on the one-point space `ℝ⁰` is discrete. -/
theorem discreteTopology_of_chartedSpace_euclidean_zero (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) X] : DiscreteTopology X := by
  refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
  have h : (chartAt (EuclideanSpace ℝ (Fin 0)) x).source = {x} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_chart_source _ x, fun y hy => ?_⟩
    exact (chartAt (EuclideanSpace ℝ (Fin 0)) x).injOn hy (mem_chart_source _ x)
      (Subsingleton.elim _ _)
  rw [← h]
  exact (chartAt (EuclideanSpace ℝ (Fin 0)) x).open_source

/-- A compact manifold modelled on the one-point space `ℝ⁰` is finite. -/
theorem finite_of_chartedSpace_euclidean_zero (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) X] [CompactSpace X] : Finite X :=
  have := discreteTopology_of_chartedSpace_euclidean_zero X
  finite_of_compact_of_discrete

/-- In dimension zero, a map which preserves orientation at a point carries the orientation of
the (zero) tangent space at the point to the orientation at its image. -/
theorem Orientation.toFun_eq_of_preservesAt_euclidean_zero [IsManifold (𝓡 0) 1 X]
    [IsManifold (𝓡 0) 1 Y] {o : Orientation (𝓡 0) X} {o' : Orientation (𝓡 0) Y} {f : X → Y}
    {x : X} (h : o.PreservesAt o' f x) :
    (o'.toFun (f x) : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 0))))) = o.toFun x := by
  obtain ⟨A, -, hA⟩ := h
  refine hA.symm.trans ((_root_.Orientation.reindex_finCongr_rfl _ _).trans ?_)
  exact _root_.Orientation.map_eq_self_of_subsingleton (V := EuclideanSpace ℝ (Fin 0)) A
    (o.toFun x)

end ZeroDim

end Manifold
