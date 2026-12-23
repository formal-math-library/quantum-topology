/-
The forms of data on a closed piece: off the wall, in one chamber, with one count.
-/
import Canon.Lemmas.Manifold.FrameHodge.Betti
import Canon.Lemmas.SeibergWitten.Chambers.PairingCriterion
import Canon.Lemmas.SeibergWitten.DegreeConj
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.ClosedCounts
import Canon.Lemmas.SeibergWitten.TorsionSide.StretchedCount
import Canon.Lemmas.SingularHomology.Betti

/-!
# The counts of the data of a closed piece

On a closed piece the periods of a datum and its forms pair to more than `4π` times the degree of
any field, so every form is off the wall, and for first Betti number one it lies in the positive
chamber of the classes on which the periods are positive.  So two data
whose periods point the same way have the same count at homologous fields.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.bettiNumber_one_eq`
* `SeibergWitten.TorsionSide.TorusManifold.PreData.form_mem_restrictedPerturbations`
* `SeibergWitten.TorsionSide.TorusManifold.Data.form_mem_positiveChamber`
* `SeibergWitten.TorsionSide.TorusManifold.Data.exists_count_eq_of_periods`
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Module AlgebraicTopology

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder Manifold.FrameHodge

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H}

/-- The first Betti number is the rank of homology modulo torsion. -/
theorem bettiNumber_one_eq (b : Basis (Fin n) ℤ P.H) : bettiNumber 1 P.carrier = n := by
  let f : SingularHomology.integralH1 P.carrier →ₗ[ℤ] P.H :=
    { toFun := P.classMap
      map_add' := map_add P.classMap
      map_smul' := fun m x =>
        (congrArg P.classMap (int_smul_eq_zsmul _ m x)).trans (map_zsmul P.classMap m x) }
  have hker : LinearMap.ker f ≤ Submodule.torsion ℤ _ := fun x hx => by
    obtain ⟨m, hm, hmx⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.1
      ((QuotientAddGroup.eq_zero_iff x).1 (LinearMap.mem_ker.1 hx))
    exact ⟨⟨m, mem_nonZeroDivisors_of_ne_zero hm⟩, (int_smul_eq_zsmul _ m x).trans hmx⟩
  have e := f.quotKerEquivOfSurjective P.surjective_classMap
  rw [bettiNumber_eq_rank, ← rank_quotient_eq_of_le_torsion hker,
    @LinearEquiv.rank_eq ℤ _ _ _ _ (Submodule.Quotient.module f.ker) _ _ e, ← b.mk_eq_rank'',
    Cardinal.mk_fin]

namespace PreData

variable (d : P.PreData b)

/-- The forms are closed two-forms of every class. -/
theorem form_mem_closedTwoForms [CompactSpace P.carrier] (u : P.Field) (k : ℕ) :
    d.form u ∈ closedTwoForms d.isFrame k := by
  have hc := d.contMDiff_form_frame u
  refine ⟨fun i j => memFrameL2Sobolev_of_contMDiff d.isFrame k (hc i j),
    fun w hw hws => ⟨?_, d.integral_form u w hw hws⟩⟩
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  exact integrable_finsetSum _ fun i _ => ((contMDiff_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame i) hw).continuous.mul
      (hc (i + 1) (i + 2)).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **Some coordinate map separates the form from the degree.** -/
theorem exists_degree_ne (hP : P.numEnds = 0) {u : P.Field}
    (hu : IsEndField d.isFrame d.endField u) :
    ∃ j, 4 * Real.pi * IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) u ≠ Manifold.integral (𝓡 3) P.orientation
      (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (angularForm (𝓡 3) (d.circleMap j))
        (d.form u)) := by
  by_contra h
  push Not at h
  refine (d.chamber hP u hu).ne ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← h j]
  ring

/-- **The forms are off the wall.** -/
theorem form_mem_restrictedPerturbations [CompactSpace P.carrier] (hP : P.numEnds = 0)
    {u : P.Field} (hu : IsEndField d.isFrame d.endField u) (k : ℕ) :
    d.form u ∈ restrictedPerturbations d.isFrame u k := by
  obtain ⟨j, hj⟩ := d.exists_degree_ne hP hu
  exact Chambers.mem_restrictedPerturbations_of_integral_ne P.orientation d.orientation_eq
    hu.contMDiff hu.ne_zero (d.contMDiff_circleMap j) (d.isWindingHom_circleMap j).2.1
    (d.form_mem_closedTwoForms u k) hj

end PreData

namespace Data

variable (d : P.Data b)

/-- Without ends every smooth field without zeros is a field of the structures. -/
theorem isEndField_of_numEnds_eq_zero (hP : P.numEnds = 0) {u : P.Field}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) P.carrier))
    (hu0 : ∀ x, u x ≠ 0) : IsEndField d.isFrame d.endField u :=
  have := P.compactSpace_of_numEnds_eq_zero hP
  ⟨hu, hu0, univ, isCompact_univ, fun x hx => absurd (mem_univ x) hx⟩

/-- **For first Betti number one the forms are in the positive chamber** of the classes on which
the periods are positive. -/
theorem form_mem_positiveChamber [CompactSpace P.carrier] [ConnectedSpace P.carrier]
    (hP : P.numEnds = 0) {b : Basis (Fin 1) ℤ P.H} (d : P.Data b) {u : P.Field}
    (hu : IsEndField d.isFrame d.endField u) {t : SingularHomology.integralH1 P.carrier}
    (ht : 0 < (b.coord 0 (P.classMap t) : ℝ) * d.periods 0) (k : ℕ) :
    d.form u ∈ IsChamberInvariant.positiveChamber P.orientation d.isFrame u k t := by
  have hb : bettiNumber 1 P.carrier = 1 := by simpa using bettiNumber_one_eq b
  have hne : (b.coord 0 (P.classMap t) : ℝ) ≠ 0 := left_ne_zero_of_mul ht.ne'
  have htor : ¬ IsOfFinAddOrder t := fun h => hne (by
    rw [show P.classMap t = 0 from (QuotientAddGroup.eq_zero_iff t).2 h, map_zero, Int.cast_zero])
  have hmem := d.form_mem_closedTwoForms u k
  have hc := d.chamber hP u hu
  simp only [Fin.sum_univ_one] at hc
  set β : SingularHomology.integralH1 P.carrier →+ ℤ :=
    (b.coord 0).toAddMonoidHom.comp P.classMap with hβ
  have hw : IsWindingHom (d.circleMap 0) β := d.isWindingHom_circleMap 0
  rcases mul_pos_iff.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine (Chambers.mem_positiveChamber_iff_integral d.isFrame hb htor P.orientation
      d.orientation_eq hu.contMDiff hu.ne_zero (d.contMDiff_circleMap 0) hw
      (show 0 < β t by exact_mod_cast h1)).2 ⟨hmem, ?_⟩
    rw [mul_comm (4 * Real.pi), mul_assoc] at hc
    exact (mul_comm _ _).trans_lt (lt_of_mul_lt_mul_left hc h2.le)
  · have hconj : (fun x => CircleLattice.turn 0 / d.circleMap 0 x) =
        fun x => starRingEnd ℂ (d.circleMap 0 x) := funext fun x => by
      have h1 : CircleLattice.turn 0 = 1 := by simp [CircleLattice.turn]
      rw [h1, one_div, Complex.inv_def, Complex.normSq_eq_norm_sq, hw.2.1]
      simp
    have hwc := isWindingHom_div
      (isWindingHom_turn (X := P.carrier) (f := fun _ => 0) continuous_const) hw
    rw [zero_sub, hconj] at hwc
    have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => starRingEnd ℂ (d.circleMap 0 x) :=
      Complex.conjCLE.contDiff.comp_contMDiff (d.contMDiff_circleMap 0)
    refine (Chambers.mem_positiveChamber_iff_integral d.isFrame hb htor P.orientation
      d.orientation_eq hu.contMDiff hu.ne_zero hF hwc
      (show 0 < (-β) t by
        rw [AddMonoidHom.neg_apply, neg_pos]
        exact_mod_cast h1)).2 ⟨hmem, ?_⟩
    show 4 * Real.pi * IsTuraevClass.degree P.orientation d.isFrame _ u < _
    rw [degree_conj P.orientation d.isFrame (d.contMDiff_circleMap 0) u,
      integral_wedgeOne_angularForm_eq P.orientation d.isFrame d.orientation_eq hF hmem]
    have hQ := integral_wedgeOne_angularForm_eq P.orientation d.isFrame d.orientation_eq
      (d.contMDiff_circleMap 0) hmem
    rw [angularForm_conj (d.contMDiff_circleMap 0)]
    simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, neg_mul, one_smul, neg_smul,
      Finset.sum_neg_distrib, integral_neg, ← hQ]
    nlinarith

/-- **The count of a datum against that of a suitable form.**  A form which is suitable for a
homologous field in a positive frame and, for first Betti number one, lies in the chamber of the
classes on which the periods are positive has the count of the datum. -/
theorem exists_count_eq_of_suitable [CompactSpace P.carrier] [ConnectedSpace P.carrier]
    (hP : P.numEnds = 0) {u u' : P.Field} (hu : IsEndField d.isFrame d.endField u)
    {e' : Fin 3 → P.Field}
    {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
    (ho' : ∀ x, ((he'.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = P.orientation.toFun x)
    (huu' : SmoothEulerStructure.Homologous (𝓡 3) u u') {η' : P.TwoForm} {k : ℕ}
    (hs : IsSuitable d.isFrame u k (d.form u)) (hs' : IsSuitable he' u' k η')
    (hch : n = 1 → ∀ t : SingularHomology.integralH1 P.carrier,
      0 < ∑ j, (b.coord j (P.classMap t) : ℝ) * d.periods j →
        η' ∈ IsChamberInvariant.positiveChamber P.orientation he' u' k t) :
    ∃ N : ℤ, (∀ m : ℤ, IsMonopoleCount d.isFrame u (d.form u) m ↔ m = N) ∧
      ∀ m : ℤ, IsMonopoleCount he' u' η' m ↔ m = N := by
  rcases lt_or_ge n 2 with hn | hn
  · have h0 : n ≠ 0 := by
      rintro rfl
      simpa using d.chamber hP u hu
    obtain rfl : n = 1 := by omega
    have hp : d.periods 0 ≠ 0 := fun h => by
      have := d.chamber hP u hu
      simp [h] at this
    obtain ⟨t, ht⟩ : ∃ t, 0 < (b.coord 0 (P.classMap t) : ℝ) * d.periods 0 := by
      rcases hp.lt_or_gt with h | h
      · obtain ⟨t, ht⟩ := P.surjective_classMap (-b 0)
        refine ⟨t, ?_⟩
        simp only [ht, map_neg, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]
        push_cast
        linarith
      · obtain ⟨t, ht⟩ := P.surjective_classMap (b 0)
        refine ⟨t, ?_⟩
        simp only [ht, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]
        push_cast
        linarith
    refine exists_count_eq_of_chamber (by simpa using bettiNumber_one_eq b) (fun h => ?_)
      d.orientation_eq ho' huu' hs (form_mem_positiveChamber hP d hu ht k) hs'
      (hch rfl t (by simpa using ht))
    rw [show P.classMap t = 0 from (QuotientAddGroup.eq_zero_iff t).2 h, map_zero,
      Int.cast_zero, zero_mul] at ht
    exact lt_irrefl _ ht
  · exact exists_count_eq_of_two_le_bettiNumber finrank_euclideanSpace_fin
      (by rw [bettiNumber_one_eq b]; exact_mod_cast hn) he'
      (fun x => det_frameMatrix_pos_of_orientation_eq d.isFrame he' _ x
        ((d.orientation_eq x).trans (ho' x).symm))
      hu.contMDiff hu.ne_zero hs'.2.2.2.1 hs'.2.2.2.2 huu' hs hs'

/-- **Two data have the same count at homologous fields** when, for first Betti number one, their
periods have the same sign. -/
theorem exists_count_eq_of_periods [CompactSpace P.carrier] [ConnectedSpace P.carrier]
    (hP : P.numEnds = 0) {d d' : P.Data b}
    (hsign : n = 1 → ∀ j, 0 < d.periods j * d'.periods j) {u u' : P.Field}
    (hu : IsEndField d.isFrame d.endField u) (hu' : IsEndField d'.isFrame d'.endField u')
    (huu' : SmoothEulerStructure.Homologous (𝓡 3) u u') {k : ℕ}
    (hs : IsSuitable d.isFrame u k (d.form u))
    (hs' : IsSuitable d'.isFrame u' k (d'.form u')) :
    ∃ N : ℤ, (∀ m : ℤ, IsMonopoleCount d.isFrame u (d.form u) m ↔ m = N) ∧
      ∀ m : ℤ, IsMonopoleCount d'.isFrame u' (d'.form u') m ↔ m = N := by
  refine d.exists_count_eq_of_suitable hP hu d'.orientation_eq huu' hs hs' fun hn t ht => ?_
  subst hn
  simp only [Fin.sum_univ_one] at ht
  refine form_mem_positiveChamber hP d' hu' (pos_of_mul_pos_left ?_ (sq_nonneg (d.periods 0))) k
  convert mul_pos ht (hsign rfl 0) using 1
  ring

end Data

end SeibergWitten.TorsionSide.TorusManifold

end
