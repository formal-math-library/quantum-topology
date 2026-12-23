/-
Lemmas on transversality and oriented intersection numbers.
-/
import Canon.Manifold.Intersection
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Lemmas.Manifold.OrientationPreserves
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Lemmas on transversality and oriented intersection numbers

Basic properties of `Manifold.Transverse`, `Manifold.intersectionSign` and
`Manifold.intersectionNumber`: the value of the sign in each case of its definition, the effect
of reversing one of the three orientations and of exchanging the two maps, the intersection
number as a finite sum, the finiteness of the set of pairs of points with one image for
transverse maps of class `C¹` from compact manifolds of complementary dimensions, and the
computation of signs for maps between vector spaces through a determinant.
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold

section General

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  {oA : Orientation IA A} {oB : Orientation IB B} {oN : Orientation IN N}
  {f : A → N} {g : B → N} {a : A} {b : B}

omit [FiniteDimensional ℝ EA] [IsManifold IA 1 A] [FiniteDimensional ℝ EB] [IsManifold IB 1 B]
  [IsManifold IN 1 N] in
/-- The sum of the differentials sends `(u, v)` to `df_a(u) + dg_b(v)`. -/
theorem sumDeriv_apply (f : A → N) (g : B → N) (a : A) (b : B) (u : EA) (v : EB) :
    sumDeriv IA IB IN f g a b (u, v) =
      (show EN from mfderiv IA IN f a u) + (show EN from mfderiv IB IN g b v) :=
  rfl

/-- A pair of points with different images has sign `0`. -/
theorem intersectionSign_of_ne (h : f a ≠ g b) : intersectionSign oA oB oN f g a b = 0 := by
  unfold intersectionSign
  rw [dif_neg (fun h' => h h'.1)]

/-- A pair of points at which the sum of the differentials is not bijective has sign `0`. -/
theorem intersectionSign_of_not_bijective
    (h : ¬ Function.Bijective (sumDeriv IA IB IN f g a b)) :
    intersectionSign oA oB oN f g a b = 0 := by
  unfold intersectionSign
  rw [dif_neg (fun h' => h h'.2)]

/-- The sign of a pair of points is `1`, `-1` or `0`. -/
theorem intersectionSign_mem (oA : Orientation IA A) (oB : Orientation IB B)
    (oN : Orientation IN N) (f : A → N) (g : B → N) (a : A) (b : B) :
    intersectionSign oA oB oN f g a b = 1 ∨ intersectionSign oA oB oN f g a b = -1 ∨
      intersectionSign oA oB oN f g a b = 0 := by
  unfold intersectionSign
  split_ifs <;> simp

/-- A pair of points has a nonzero sign exactly when the two points have the same image and the
sum of the differentials is bijective. -/
theorem intersectionSign_ne_zero_iff :
    intersectionSign oA oB oN f g a b ≠ 0 ↔
      f a = g b ∧ Function.Bijective (sumDeriv IA IB IN f g a b) := by
  unfold intersectionSign
  split_ifs with h h' <;> simp [h]

/-- For orientations of a finite-dimensional space indexed by its dimension, the opposite of `x`
is `y` exactly when `x` is not `y`. -/
theorem orientation_neg_eq_iff_ne {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} (hn : n = finrank ℝ V)
    (x y : _root_.Orientation ℝ V (Fin n)) : -x = y ↔ x ≠ y := by
  rw [_root_.Orientation.ne_iff_eq_neg x y (by simp [hn])]
  constructor
  · intro h; rw [← h, _root_.Orientation.neg_neg_eq]
  · intro h; rw [h, _root_.Orientation.neg_neg_eq]

/-- Comparing the opposite of an orientation with another one gives the opposite sign. -/
theorem ite_orientation_neg_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (x y : _root_.Orientation ℝ V (Fin (finrank ℝ V)))
    [Decidable (x = y)] [Decidable (-x = y)] :
    (if -x = y then (1 : ℤ) else -1) = -(if x = y then (1 : ℤ) else -1) := by
  have key := orientation_neg_eq_iff_ne (V := V) rfl x y
  by_cases h : x = y
  · rw [if_pos h, if_neg (key.not.2 (not_not.2 h))]
  · rw [if_neg h, if_pos (key.2 h), neg_neg]

/-- Comparing an orientation with the opposite of another one gives the opposite sign. -/
theorem ite_orientation_neg_right {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (x y : _root_.Orientation ℝ V (Fin (finrank ℝ V)))
    [Decidable (x = y)] [Decidable (x = -y)] :
    (if x = -y then (1 : ℤ) else -1) = -(if x = y then (1 : ℤ) else -1) := by
  have key := orientation_neg_eq_iff_ne (V := V) rfl x y
  have h' : x = -y ↔ -x = y := (_root_.Orientation.neg_eq_iff).symm
  by_cases h : x = y
  · rw [if_pos h, if_neg (fun h2 => (key.1 (h'.1 h2)) h)]
  · rw [if_neg h, if_pos (h'.2 (key.2 h)), neg_neg]

open scoped Classical in
/-- Reversing the orientation of the first manifold changes the sign of every pair. -/
theorem intersectionSign_neg_left [FiniteDimensional ℝ EN] :
    intersectionSign (-oA) oB oN f g a b = -intersectionSign oA oB oN f g a b := by
  unfold intersectionSign
  by_cases h : f a = g b ∧ Function.Bijective (sumDeriv IA IB IN f g a b)
  · rw [dif_pos h, dif_pos h]
    have hneg : (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from (-oA).toFun a) =
        -(show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a) := rfl
    rw [hneg, _root_.Orientation.prod_neg_left, _root_.Orientation.map_neg,
      _root_.Orientation.reindex_neg]
    exact ite_orientation_neg_left _ _
  · rw [dif_neg h, dif_neg h, neg_zero]

open scoped Classical in
/-- Reversing the orientation of the second manifold changes the sign of every pair. -/
theorem intersectionSign_neg_right [FiniteDimensional ℝ EN] :
    intersectionSign oA (-oB) oN f g a b = -intersectionSign oA oB oN f g a b := by
  unfold intersectionSign
  by_cases h : f a = g b ∧ Function.Bijective (sumDeriv IA IB IN f g a b)
  · rw [dif_pos h, dif_pos h]
    have hneg : (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from (-oB).toFun b) =
        -(show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b) := rfl
    rw [hneg, _root_.Orientation.prod_neg_right, _root_.Orientation.map_neg,
      _root_.Orientation.reindex_neg]
    exact ite_orientation_neg_left _ _
  · rw [dif_neg h, dif_neg h, neg_zero]

open scoped Classical in
/-- Reversing the orientation of the target manifold changes the sign of every pair. -/
theorem intersectionSign_neg_target [FiniteDimensional ℝ EN] :
    intersectionSign oA oB (-oN) f g a b = -intersectionSign oA oB oN f g a b := by
  unfold intersectionSign
  by_cases h : f a = g b ∧ Function.Bijective (sumDeriv IA IB IN f g a b)
  · rw [dif_pos h, dif_pos h]
    have hneg : (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from (-oN).toFun (f a)) =
        -(show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (f a)) := rfl
    rw [hneg]
    exact ite_orientation_neg_right _ _
  · rw [dif_neg h, dif_neg h, neg_zero]

/-- Reversing the orientation of the first manifold changes the sign of the intersection
number. -/
theorem intersectionNumber_neg_left [FiniteDimensional ℝ EN] (oA : Orientation IA A)
    (oB : Orientation IB B) (oN : Orientation IN N) (f : A → N) (g : B → N) :
    intersectionNumber (-oA) oB oN f g = -intersectionNumber oA oB oN f g := by
  unfold intersectionNumber
  rw [← finsum_neg_distrib]
  exact finsum_congr fun p => intersectionSign_neg_left

/-- Reversing the orientation of the second manifold changes the sign of the intersection
number. -/
theorem intersectionNumber_neg_right [FiniteDimensional ℝ EN] (oA : Orientation IA A)
    (oB : Orientation IB B) (oN : Orientation IN N) (f : A → N) (g : B → N) :
    intersectionNumber oA (-oB) oN f g = -intersectionNumber oA oB oN f g := by
  unfold intersectionNumber
  rw [← finsum_neg_distrib]
  exact finsum_congr fun p => intersectionSign_neg_right

/-- Reversing the orientation of the target manifold changes the sign of the intersection
number. -/
theorem intersectionNumber_neg_target [FiniteDimensional ℝ EN] (oA : Orientation IA A)
    (oB : Orientation IB B) (oN : Orientation IN N) (f : A → N) (g : B → N) :
    intersectionNumber oA oB (-oN) f g = -intersectionNumber oA oB oN f g := by
  unfold intersectionNumber
  rw [← finsum_neg_distrib]
  exact finsum_congr fun p => intersectionSign_neg_target

/-- If every pair with a nonzero sign lies in a finite set `s`, the intersection number is the
sum of the signs over `s`. -/
theorem intersectionNumber_eq_sum (oA : Orientation IA A) (oB : Orientation IB B)
    (oN : Orientation IN N) (f : A → N) (g : B → N) (s : Finset (A × B))
    (hs : ∀ p ∉ s, intersectionSign oA oB oN f g p.1 p.2 = 0) :
    intersectionNumber oA oB oN f g = ∑ p ∈ s, intersectionSign oA oB oN f g p.1 p.2 := by
  unfold intersectionNumber
  apply finsum_eq_sum_of_support_subset
  intro p hp
  by_contra hps
  exact hp (hs p hps)

/-- If the images of the two maps are disjoint, the intersection number is zero. -/
theorem intersectionNumber_eq_zero_of_forall_ne (oA : Orientation IA A) (oB : Orientation IB B)
    (oN : Orientation IN N) {f : A → N} {g : B → N} (h : ∀ a b, f a ≠ g b) :
    intersectionNumber oA oB oN f g = 0 := by
  unfold intersectionNumber
  exact finsum_eq_zero_of_forall_eq_zero fun p => intersectionSign_of_ne (h p.1 p.2)

/-- If the two maps meet in exactly one pair of points, the intersection number is the sign of
that pair. -/
theorem intersectionNumber_eq_single (oA : Orientation IA A) (oB : Orientation IB B)
    (oN : Orientation IN N) {f : A → N} {g : B → N} (a : A) (b : B)
    (h : ∀ a' b', f a' = g b' → a' = a ∧ b' = b) :
    intersectionNumber oA oB oN f g = intersectionSign oA oB oN f g a b := by
  unfold intersectionNumber
  rw [finsum_eq_single _ (a, b)]
  intro p hp
  apply intersectionSign_of_ne
  intro hfg
  obtain ⟨h1, h2⟩ := h p.1 p.2 hfg
  exact hp (Prod.ext h1 h2)

omit [FiniteDimensional ℝ EA] [IsManifold IA 1 A] [FiniteDimensional ℝ EB] [IsManifold IB 1 B]
  [IsManifold IN 1 N] in
/-- Exchanging the two maps precomposes the sum of the differentials with the exchange of the
two factors. -/
theorem sumDeriv_swap (f : A → N) (g : B → N) (a : A) (b : B) :
    sumDeriv IB IA IN g f b a =
      (sumDeriv IA IB IN f g a b).comp
        ((LinearEquiv.prodComm ℝ EB EA : (EB × EA) ≃ₗ[ℝ] EA × EB) : (EB × EA) →ₗ[ℝ] EA × EB) := by
  apply LinearMap.ext
  rintro ⟨v, u⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.prodComm_apply,
    Prod.swap_prod_mk]
  rw [sumDeriv_apply, sumDeriv_apply, add_comm]

open scoped Classical in
/-- Exchanging the two maps multiplies the sign of a pair by `(-1) ^ (dim A * dim B)`. -/
theorem intersectionSign_swap [FiniteDimensional ℝ EN] (oA : Orientation IA A)
    (oB : Orientation IB B) (oN : Orientation IN N) (f : A → N) (g : B → N) (a : A) (b : B) :
    intersectionSign oB oA oN g f b a =
      (-1) ^ (finrank ℝ EA * finrank ℝ EB) * intersectionSign oA oB oN f g a b := by
  by_cases h : f a = g b ∧ Function.Bijective (sumDeriv IA IB IN f g a b)
  · have hb' : Function.Bijective (sumDeriv IB IA IN g f b a) := by
      rw [sumDeriv_swap]
      exact h.2.comp (LinearEquiv.prodComm ℝ EB EA).bijective
    have h' : g b = f a ∧ Function.Bijective (sumDeriv IB IA IN g f b a) := ⟨h.1.symm, hb'⟩
    have he : LinearEquiv.ofBijective _ hb' =
        (LinearEquiv.prodComm ℝ EB EA).trans (LinearEquiv.ofBijective _ h.2) := by
      apply LinearEquiv.toLinearMap_injective
      exact sumDeriv_swap f g a b
    have hN : (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (g b)) =
        (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (f a)) := by
      rw [h.1]
    unfold intersectionSign
    rw [dif_pos h, dif_pos h']
    change (if _root_.Orientation.congr (LinearEquiv.ofBijective _ hb')
        (_root_.Orientation.prod
          (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b)
          (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a)) =
        (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (g b))
          then (1 : ℤ) else -1) =
      (-1) ^ (finrank ℝ EA * finrank ℝ EB) *
        (if _root_.Orientation.congr (LinearEquiv.ofBijective _ h.2)
          (_root_.Orientation.prod
            (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a)
            (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b)) =
          (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (f a))
            then (1 : ℤ) else -1)
    rw [he, _root_.Orientation.congr_trans_apply, hN]
    rcases Nat.even_or_odd (finrank ℝ EA * finrank ℝ EB) with hpar | hpar
    · rw [_root_.Orientation.congr_prodComm_prod_of_even (by rwa [Nat.mul_comm]),
        hpar.neg_one_pow, one_mul]
    · rw [_root_.Orientation.congr_prodComm_prod_of_odd (by rwa [Nat.mul_comm]),
        _root_.Orientation.congr_neg, hpar.neg_one_pow, neg_one_mul]
      exact ite_orientation_neg_left _ _
  · have h' : ¬ (g b = f a ∧ Function.Bijective (sumDeriv IB IA IN g f b a)) := by
      rintro ⟨h1, h2⟩
      refine h ⟨h1.symm, ?_⟩
      rw [sumDeriv_swap g f b a]
      exact h2.comp (LinearEquiv.prodComm ℝ EA EB).bijective
    unfold intersectionSign
    rw [dif_neg h, dif_neg h', mul_zero]

/-- Exchanging the two maps multiplies the intersection number by `(-1) ^ (dim A * dim B)`. -/
theorem intersectionNumber_swap [FiniteDimensional ℝ EN] (oA : Orientation IA A)
    (oB : Orientation IB B) (oN : Orientation IN N) (f : A → N) (g : B → N) :
    intersectionNumber oB oA oN g f =
      (-1) ^ (finrank ℝ EA * finrank ℝ EB) * intersectionNumber oA oB oN f g := by
  unfold intersectionNumber
  rw [← finsum_comp_equiv (Equiv.prodComm A B)]
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rcases Nat.even_or_odd (finrank ℝ EA * finrank ℝ EB) with hpar | hpar
  · rw [hpar.neg_one_pow, one_mul]
    exact finsum_congr fun p => by rw [intersectionSign_swap, hpar.neg_one_pow, one_mul]
  · rw [hpar.neg_one_pow, neg_one_mul, ← finsum_neg_distrib]
    exact finsum_congr fun p => by rw [intersectionSign_swap, hpar.neg_one_pow, neg_one_mul]

end General

section Finite

open scoped Topology
open Set

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  {f : A → N} {g : B → N}

omit [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EN] [IsManifold IA 1 A] [IsManifold IN 1 N] in
/-- A map of class `C¹` on a manifold without boundary, written in the charts at a point, is
strictly differentiable there, with the differential of the map as derivative. -/
theorem hasStrictFDerivAt_writtenInExtChartAt [IA.Boundaryless] (hf : ContMDiff IA IN 1 f)
    (a : A) :
    HasStrictFDerivAt (writtenInExtChartAt IA IN a f)
      (show EA →L[ℝ] EN from mfderiv IA IN f a) (extChartAt IA a a) := by
  have h1 := (contMDiffAt_iff.1 (hf a)).2
  rw [IA.range_eq_univ, contDiffWithinAt_univ] at h1
  have h2 : HasStrictFDerivAt (writtenInExtChartAt IA IN a f)
      (fderiv ℝ (writtenInExtChartAt IA IN a f) (extChartAt IA a a)) (extChartAt IA a a) :=
    h1.hasStrictFDerivAt (by simp)
  have h3 : HasFDerivWithinAt (writtenInExtChartAt IA IN a f)
      (show EA →L[ℝ] EN from mfderiv IA IN f a) (range IA) (extChartAt IA a a) :=
    ((hf a).mdifferentiableAt (by simp)).hasMFDerivAt.2
  rw [IA.range_eq_univ, hasFDerivWithinAt_univ] at h3
  rw [h3.fderiv] at h2
  exact h2

omit [IsManifold IA 1 A] [IsManifold IB 1 B] [IsManifold IN 1 N] in
/-- Two transverse maps of class `C¹` from manifolds without boundary of complementary
dimensions meet in isolated pairs: a pair of points with the same image has a neighbourhood
that contains no other such pair. -/
theorem Transverse.exists_mem_nhds_forall_eq [IA.Boundaryless] [IB.Boundaryless]
    (hf : ContMDiff IA IN 1 f) (hg : ContMDiff IB IN 1 g) (h : Transverse IA IB IN f g)
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN) {a : A} {b : B} (hab : f a = g b) :
    ∃ W ∈ 𝓝 (a, b), ∀ p ∈ W, f p.1 = g p.2 → p = (a, b) := by
  -- the difference of the two maps in charts
  set F : EA × EB → EN := fun p =>
    writtenInExtChartAt IA IN a f p.1 - writtenInExtChartAt IB IN b g p.2 with hF
  set D : EA × EB →L[ℝ] EN :=
    (show EA →L[ℝ] EN from mfderiv IA IN f a).comp (ContinuousLinearMap.fst ℝ EA EB) -
      (show EB →L[ℝ] EN from mfderiv IB IN g b).comp (ContinuousLinearMap.snd ℝ EA EB) with hD
  have hFD : HasStrictFDerivAt F D (extChartAt IA a a, extChartAt IB b b) :=
    ((hasStrictFDerivAt_writtenInExtChartAt hf a).comp (extChartAt IA a a, extChartAt IB b b)
        hasStrictFDerivAt_fst).sub
      ((hasStrictFDerivAt_writtenInExtChartAt hg b).comp (extChartAt IA a a, extChartAt IB b b)
        hasStrictFDerivAt_snd)
  -- its derivative is bijective
  have hsurj : Function.Surjective D := by
    intro w
    obtain ⟨⟨u, v⟩, huv⟩ := h a b hab w
    refine ⟨(u, -v), ?_⟩
    rw [sumDeriv_apply] at huv
    show (show EA →L[ℝ] EN from mfderiv IA IN f a) u -
      (show EB →L[ℝ] EN from mfderiv IB IN g b) (-v) = w
    rw [map_neg, sub_neg_eq_add]
    exact huv
  have hfin : finrank ℝ (EA × EB) = finrank ℝ EN := by rw [finrank_prod, hdim]
  have hinj : Function.Injective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) hfin).2 hsurj
  let D' : (EA × EB) ≃L[ℝ] EN :=
    (LinearEquiv.ofBijective D.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hFD' : HasStrictFDerivAt F (D' : EA × EB →L[ℝ] EN)
      (extChartAt IA a a, extChartAt IB b b) := by
    have : (D' : EA × EB →L[ℝ] EN) = D := ContinuousLinearMap.ext fun p => rfl
    rw [this]
    exact hFD
  have : CompleteSpace (EA × EB) := FiniteDimensional.complete ℝ (EA × EB)
  set e := hFD'.toOpenPartialHomeomorph F with he
  have hmem : (extChartAt IA a a, extChartAt IB b b) ∈ e.source :=
    hFD'.mem_toOpenPartialHomeomorph_source
  -- the neighbourhood
  have hcont : ContinuousAt (fun p : A × B => (extChartAt IA a p.1, extChartAt IB b p.2))
      (a, b) :=
    (ContinuousAt.comp (g := extChartAt IA a) (f := Prod.fst) (x := (a, b))
      (continuousAt_extChartAt a) continuousAt_fst).prodMk
      (ContinuousAt.comp (g := extChartAt IB b) (f := Prod.snd) (x := (a, b))
        (continuousAt_extChartAt b) continuousAt_snd)
  refine ⟨((extChartAt IA a).source ×ˢ (extChartAt IB b).source) ∩
    (fun p : A × B => (extChartAt IA a p.1, extChartAt IB b p.2)) ⁻¹' e.source,
    Filter.inter_mem (prod_mem_nhds (extChartAt_source_mem_nhds a) (extChartAt_source_mem_nhds b))
      (hcont.preimage_mem_nhds (e.open_source.mem_nhds hmem)), ?_⟩
  rintro ⟨a', b'⟩ ⟨⟨ha', hb'⟩, hp⟩ hp'
  have hp'' : f a' = g b' := hp'
  have h0 : F (extChartAt IA a a, extChartAt IB b b) = 0 := by
    simp only [hF, writtenInExtChartAt, Function.comp_apply,
      (extChartAt IA a).left_inv (mem_extChartAt_source a),
      (extChartAt IB b).left_inv (mem_extChartAt_source b)]
    rw [hab, sub_self]
  have h1 : F (extChartAt IA a a', extChartAt IB b b') = 0 := by
    simp only [hF, writtenInExtChartAt, Function.comp_apply, (extChartAt IA a).left_inv ha',
      (extChartAt IB b).left_inv hb']
    rw [hab, hp'', sub_self]
  have heq := e.injOn hp hmem (by
    show F _ = F _
    rw [h0, h1])
  rw [Prod.mk.injEq] at heq
  exact Prod.ext ((extChartAt IA a).injOn ha' (mem_extChartAt_source a) heq.1)
    ((extChartAt IB b).injOn hb' (mem_extChartAt_source b) heq.2)

omit [IsManifold IA 1 A] [IsManifold IB 1 B] [IsManifold IN 1 N] in
/-- Two transverse maps of class `C¹` from compact manifolds without boundary of complementary
dimensions into a Hausdorff manifold meet in finitely many pairs of points. -/
theorem Transverse.finite_setOf_eq [IA.Boundaryless] [IB.Boundaryless] [CompactSpace A]
    [CompactSpace B] [T2Space N] (hf : ContMDiff IA IN 1 f) (hg : ContMDiff IB IN 1 g)
    (h : Transverse IA IB IN f g) (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN) :
    {p : A × B | f p.1 = g p.2}.Finite := by
  have hclosed : IsClosed {p : A × B | f p.1 = g p.2} :=
    isClosed_eq (hf.continuous.comp continuous_fst) (hg.continuous.comp continuous_snd)
  choose! W hW hWeq using fun (p : A × B) (hp : f p.1 = g p.2) =>
    h.exists_mem_nhds_forall_eq hf hg hdim hp
  obtain ⟨t, htC, ht⟩ := hclosed.isCompact.elim_nhds_subcover W fun p hp => hW p hp
  refine t.finite_toSet.subset fun q hq => ?_
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (ht hq)
  rw [hWeq p (htC p hp) q hqp hq]
  exact hp

/-- For transverse maps between manifolds of complementary dimensions every pair of points
with the same image has sign `1` or `-1`. -/
theorem Transverse.intersectionSign_eq_one_or (oA : Orientation IA A) (oB : Orientation IB B)
    (oN : Orientation IN N) (h : Transverse IA IB IN f g)
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN) {a : A} {b : B} (hab : f a = g b) :
    intersectionSign oA oB oN f g a b = 1 ∨ intersectionSign oA oB oN f g a b = -1 := by
  have hfin : finrank ℝ (EA × EB) = finrank ℝ EN := by rw [finrank_prod, hdim]
  have hbij : Function.Bijective (sumDeriv IA IB IN f g a b) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 (h a b hab), h a b hab⟩
  have hne : intersectionSign oA oB oN f g a b ≠ 0 := intersectionSign_ne_zero_iff.2 ⟨hab, hbij⟩
  rcases intersectionSign_mem oA oB oN f g a b with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exact absurd h1 hne

end Finite

section Model

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]

omit [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EB] in
/-- For maps between vector spaces that are differentiable at the two points, the sum of the
differentials is built from the Fréchet derivatives. -/
theorem sumDeriv_model {f : EA → EN} {g : EB → EN} {a : EA} {b : EB}
    {f' : EA →L[ℝ] EN} {g' : EB →L[ℝ] EN} (hf : HasFDerivAt f f' a) (hg : HasFDerivAt g g' b) :
    sumDeriv 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EN) f g a b =
      LinearMap.coprod (f' : EA →ₗ[ℝ] EN) (g' : EB →ₗ[ℝ] EN) := by
  unfold sumDeriv
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, hf.fderiv, hg.fderiv]

open scoped Classical in
/-- Signs in a product of two vector spaces.  Let `f : EA → EA × EB` and `g : EB → EA × EB` be
maps with `f a = g b`, where `EA`, `EB` carry constant orientations and `EA × EB` the product
orientation.  Then the sign of the pair `(a, b)` is the sign of the determinant of the sum of
the two differentials, an endomorphism of `EA × EB`. -/
theorem intersectionSign_model_prod (o₁ : _root_.Orientation ℝ EA (Fin (finrank ℝ EA)))
    (o₂ : _root_.Orientation ℝ EB (Fin (finrank ℝ EB))) (f : EA → EA × EB) (g : EB → EA × EB)
    (a : EA) (b : EB) (h : f a = g b) :
    intersectionSign (Orientation.ofModel 𝓘(ℝ, EA) o₁) (Orientation.ofModel 𝓘(ℝ, EB) o₂)
        (Orientation.ofModel 𝓘(ℝ, EA × EB) (_root_.Orientation.prod o₁ o₂)) f g a b =
      SignType.sign (LinearMap.det (sumDeriv 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EA × EB) f g a b)) := by
  unfold intersectionSign
  by_cases hb : Function.Bijective (sumDeriv 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EA × EB) f g a b)
  · rw [dif_pos ⟨h, hb⟩]
    have hdet : LinearMap.det (sumDeriv 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EA × EB) f g a b) =
        LinearMap.det ((LinearEquiv.ofBijective _ hb : (EA × EB) ≃ₗ[ℝ] (EA × EB)) :
          (EA × EB) →ₗ[ℝ] (EA × EB)) := rfl
    have hiff := _root_.Orientation.map_eq_iff_det_pos (_root_.Orientation.prod o₁ o₂)
      (LinearEquiv.ofBijective _ hb : (EA × EB) ≃ₗ[ℝ] (EA × EB)) (by simp)
    have hne : LinearMap.det (sumDeriv 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EA × EB) f g a b) ≠ 0 := by
      rw [hdet]
      exact (LinearEquiv.isUnit_det' _).ne_zero
    rw [Orientation.reindex_finCongr_self]
    change (if _root_.Orientation.map (Fin (finrank ℝ (EA × EB)))
        (LinearEquiv.ofBijective _ hb) (_root_.Orientation.prod o₁ o₂) =
          _root_.Orientation.prod o₁ o₂ then (1 : ℤ) else -1) = _
    by_cases hpos : 0 < LinearMap.det (sumDeriv 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EA × EB) f g a b)
    · rw [if_pos (hiff.2 (hdet ▸ hpos)), sign_pos hpos]; rfl
    · have hneg : LinearMap.det (sumDeriv 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EA × EB) f g a b) < 0 :=
        lt_of_le_of_ne (not_lt.1 hpos) hne
      rw [if_neg (fun h' => hpos (hdet ▸ hiff.1 h')), sign_neg hneg]; rfl
  · rw [dif_neg (fun h' => hb h'.2)]
    have hz : LinearMap.det (sumDeriv 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EA × EB) f g a b) = 0 := by
      by_contra hne
      apply hb
      have hu : IsUnit (sumDeriv 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EA × EB) f g a b) :=
        (LinearMap.isUnit_iff_isUnit_det _).2 (Ne.isUnit hne)
      exact (Module.End.isUnit_iff _).1 hu
    rw [hz, sign_zero]; rfl

omit [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EB] in
/-- Two continuous linear maps, viewed as maps between vector spaces, are transverse exactly
when their ranges span the target space. -/
theorem transverse_linear_iff (f : EA →L[ℝ] EN) (g : EB →L[ℝ] EN) :
    Transverse 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EN) f g ↔
      LinearMap.range (f : EA →ₗ[ℝ] EN) ⊔ LinearMap.range (g : EB →ₗ[ℝ] EN) = ⊤ := by
  have hs : ∀ a b, sumDeriv 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EN) f g a b =
      LinearMap.coprod (f : EA →ₗ[ℝ] EN) (g : EB →ₗ[ℝ] EN) :=
    fun a b => sumDeriv_model f.hasFDerivAt g.hasFDerivAt
  rw [← LinearMap.range_coprod, LinearMap.range_eq_top]
  constructor
  · intro h
    have h0 := h 0 0 (by simp)
    rwa [hs] at h0
  · intro h a b _
    rw [hs]
    exact h

/-- The intersection number of two continuous linear maps into a product of two vector spaces,
with constant orientations and the product orientation on the target, is the sign of the
determinant of the sum of the two maps, an endomorphism of the product. -/
theorem intersectionNumber_linear_prod (o₁ : _root_.Orientation ℝ EA (Fin (finrank ℝ EA)))
    (o₂ : _root_.Orientation ℝ EB (Fin (finrank ℝ EB))) (f : EA →L[ℝ] EA × EB)
    (g : EB →L[ℝ] EA × EB) :
    intersectionNumber (Orientation.ofModel 𝓘(ℝ, EA) o₁) (Orientation.ofModel 𝓘(ℝ, EB) o₂)
        (Orientation.ofModel 𝓘(ℝ, EA × EB) (_root_.Orientation.prod o₁ o₂)) f g =
      SignType.sign (LinearMap.det
        (LinearMap.coprod (f : EA →ₗ[ℝ] EA × EB) (g : EB →ₗ[ℝ] EA × EB))) := by
  have hs : ∀ a b, sumDeriv 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EA × EB) f g a b =
      LinearMap.coprod (f : EA →ₗ[ℝ] EA × EB) (g : EB →ₗ[ℝ] EA × EB) :=
    fun a b => sumDeriv_model f.hasFDerivAt g.hasFDerivAt
  by_cases hb : Function.Bijective
      (LinearMap.coprod (f : EA →ₗ[ℝ] EA × EB) (g : EB →ₗ[ℝ] EA × EB))
  · rw [intersectionNumber_eq_single _ _ _ 0 0, intersectionSign_model_prod _ _ _ _ _ _ (by simp),
      hs]
    intro a' b' hab
    have h0 : LinearMap.coprod (f : EA →ₗ[ℝ] EA × EB) (g : EB →ₗ[ℝ] EA × EB) (a', -b') = 0 := by
      simp [LinearMap.coprod_apply, hab]
    have h1 := hb.1 (h0.trans (map_zero _).symm)
    rw [Prod.mk_eq_zero, neg_eq_zero] at h1
    exact h1
  · have hz : LinearMap.det
        (LinearMap.coprod (f : EA →ₗ[ℝ] EA × EB) (g : EB →ₗ[ℝ] EA × EB)) = 0 := by
      by_contra hne
      apply hb
      have hu : IsUnit (LinearMap.coprod (f : EA →ₗ[ℝ] EA × EB) (g : EB →ₗ[ℝ] EA × EB)) :=
        (LinearMap.isUnit_iff_isUnit_det _).2 (Ne.isUnit hne)
      exact (Module.End.isUnit_iff _).1 hu
    rw [hz, sign_zero]
    unfold intersectionNumber
    refine (finsum_eq_zero_of_forall_eq_zero fun p => ?_).trans rfl
    apply intersectionSign_of_not_bijective
    rw [hs]
    exact hb

end Model

end Manifold
