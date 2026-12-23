import Canon.Other.Proofs.FiniteType.SurfaceStringLink
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Transport
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Profile
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse

/-!
# The halves of a cylinder

Contracting the heights towards an end of `Σ × [0, 1]` is a local diffeomorphism of the interior
that preserves every orientation: it is the square of such a contraction, and both fix the points
at that end. So squeezing into the lower or the upper half is a push of the interior.

## Main results

* `Canon.SurfaceStringLink.isOpenPush_lowerHalf`, `Canon.SurfaceStringLink.isOpenPush_upperHalf`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.SurfaceStringLink

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The heights contracted towards `c` by the factor `r`. -/
def scaleHeight (c r : ℝ) (q : S × unitInterval) : S × unitInterval :=
  cylinderPoint q.1 (c + r * ((q.2 : ℝ) - c))

variable {c r r' : ℝ}

/-- A contracted height is a height. -/
lemma scale_mem (hc : c = 0 ∨ c = 1) (hr : r ∈ Ioc (0 : ℝ) 1) (t : unitInterval) :
    c + r * ((t : ℝ) - c) ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := t.2
  rcases hc with rfl | rfl <;> constructor <;> nlinarith [hr.1, hr.2]

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- Two contractions make one. -/
lemma scaleHeight_scaleHeight (hc : c = 0 ∨ c = 1) (hr : r ∈ Ioc (0 : ℝ) 1)
    (q : S × unitInterval) :
    scaleHeight c r' (scaleHeight c r q) = scaleHeight c (r' * r) q := by
  rw [scaleHeight, scaleHeight, cylinderPoint_height _ (scale_mem hc hr q.2), scaleHeight,
    cylinderPoint_fst]
  ring_nf

omit [TopologicalSpace S] [ChartedSpace H S] in
lemma lowerHalf_eq_scaleHeight :
    (lowerHalf : S × unitInterval → S × unitInterval) = scaleHeight 0 (1 / 2) := by
  funext q
  simp only [lowerHalf, scaleHeight, cylinderPoint]
  ring_nf

omit [TopologicalSpace S] [ChartedSpace H S] in
lemma upperHalf_eq_scaleHeight :
    (upperHalf : S × unitInterval → S × unitInterval) = scaleHeight 1 (1 / 2) := by
  funext q
  simp only [upperHalf, scaleHeight, cylinderPoint]
  ring_nf

/-- A smooth change of height inside the cylinder is smooth. -/
lemma contMDiffOn_changeHeight {h : ℝ → ℝ} {A : Set (S × unitInterval)}
    (hh : ContDiff ℝ ∞ h) (hA : ∀ q ∈ A, h q.2 ∈ Icc (0 : ℝ) 1) :
    ContMDiffOn (surfaceCylinderModel I) (surfaceCylinderModel I) ∞
      (fun q : S × unitInterval => cylinderPoint q.1 (h q.2)) A := by
  rw [ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_right,
    ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_left]
  refine contMDiff_fst.contMDiffOn.prodMk ?_
  exact (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp
    (hh.contMDiff.comp ((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1)).comp
      contMDiff_snd)).contMDiffOn hA

/-- Contracting is smooth. -/
lemma contMDiff_scaleHeight (hc : c = 0 ∨ c = 1) (hr : r ∈ Ioc (0 : ℝ) 1) :
    ContMDiff (surfaceCylinderModel I) (surfaceCylinderModel I) ∞
      (scaleHeight c r : S × unitInterval → S × unitInterval) := by
  rw [← contMDiffOn_univ]
  exact contMDiffOn_changeHeight (h := fun t => c + r * (t - c)) (by fun_prop)
    fun q _ => scale_mem hc hr q.2

variable [IsManifold I ∞ S]

omit [IsManifold I ∞ S] in
/-- Away from the far end contracting has bijective differential. -/
lemma bijective_mfderiv_scaleHeight (hc : c = 0 ∨ c = 1) (hr : r ∈ Ioc (0 : ℝ) 1)
    {q : S × unitInterval} (hq : |(q.2 : ℝ) - c| < 1) :
    Function.Bijective (mfderiv (surfaceCylinderModel I) (surfaceCylinderModel I)
      (scaleHeight c r : S × unitInterval → S × unitInterval) q) := by
  set A : Set (S × unitInterval) := {w | |(w.2 : ℝ) - c| < r}
  have hA : IsOpen A :=
    isOpen_lt ((continuous_subtype_val.comp continuous_snd).sub continuous_const).abs
      continuous_const
  have hmem : ∀ w ∈ A, c + ((w.2 : ℝ) - c) / r ∈ Icc (0 : ℝ) 1 := fun w hw => by
    obtain ⟨h0, h1⟩ := w.2.2
    obtain ⟨a, b⟩ := abs_lt.1 (show |(w.2 : ℝ) - c| < r from hw)
    rcases hc with rfl | rfl
    · simp only [zero_add, sub_zero] at *
      exact ⟨div_nonneg h0 hr.1.le, by rw [div_le_one hr.1]; linarith⟩
    · have : -1 ≤ ((w.2 : ℝ) - 1) / r := by rw [le_div_iff₀ hr.1]; linarith
      have : ((w.2 : ℝ) - 1) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr.1.le
      exact ⟨by linarith, by linarith⟩
  have hfq : scaleHeight c r q ∈ A := by
    show |((scaleHeight c r q).2 : ℝ) - c| < r
    rw [scaleHeight, cylinderPoint_height _ (scale_mem hc hr q.2), add_sub_cancel_left, abs_mul,
      abs_of_pos hr.1]
    exact mul_lt_of_lt_one_right hr.1 hq
  set g : S × unitInterval → S × unitInterval := fun w =>
    cylinderPoint w.1 (c + ((w.2 : ℝ) - c) / r)
  have hg : MDifferentiableAt (surfaceCylinderModel I) (surfaceCylinderModel I) g
      (scaleHeight c r q) :=
    ((contMDiffOn_changeHeight (I := I) (h := fun t => c + (t - c) / r) (by fun_prop)
      hmem).contMDiffAt (hA.mem_nhds hfq)).mdifferentiableAt (by simp)
  have hgf : ∀ w, g (scaleHeight c r w) = w := fun w => by
    simp only [g, scaleHeight, cylinderPoint_fst, cylinderPoint_height _ (scale_mem hc hr w.2),
      add_sub_cancel_left, mul_div_cancel_left₀ _ hr.1.ne', add_sub_cancel]
    exact cylinderPoint_coe w
  have hcomp := mfderiv_comp q hg ((contMDiff_scaleHeight (I := I) hc hr q).mdifferentiableAt
    (by simp))
  rw [show g ∘ scaleHeight c r = id from funext hgf, mfderiv_id] at hcomp
  set D := mfderiv (surfaceCylinderModel I) (surfaceCylinderModel I)
    (scaleHeight c r : S × unitInterval → S × unitInterval) q
  have hinj : Function.Injective D := fun v w e => by
    have := congrArg (mfderiv (surfaceCylinderModel I) (surfaceCylinderModel I) g
      (scaleHeight c r q)) e
    have hv := DFunLike.congr_fun hcomp v
    have hw := DFunLike.congr_fun hcomp w
    exact (hv.trans this).trans hw.symm
  have : FiniteDimensional ℝ (TangentSpace (surfaceCylinderModel I) q) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  exact ⟨hinj, LinearMap.surjective_of_injective (f := D.toLinearMap) hinj⟩

/-- Contracting towards an end preserves every orientation away from the other end. -/
theorem preservesOrientationAt_scaleHeight
    (o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval))
    (hc : c = 0 ∨ c = 1) (hr : r ∈ Ioc (0 : ℝ) 1) {q : S × unitInterval}
    (hq : |(q.2 : ℝ) - c| < 1) : PreservesOrientationAt o o (scaleHeight c r) q := by
  have hs : √r ∈ Ioc (0 : ℝ) 1 := ⟨Real.sqrt_pos.2 hr.1, Real.sqrt_le_one.2 hr.2⟩
  have hcI : c ∈ Icc (0 : ℝ) 1 := by rcases hc with rfl | rfl <;> simp
  have hfix : scaleHeight c (√r) (cylinderPoint q.1 c) = cylinderPoint q.1 c := by
    rw [scaleHeight, cylinderPoint_height _ hcI, cylinderPoint_fst, sub_self, mul_zero, add_zero]
  have hc1 : |((cylinderPoint q.1 c).2 : ℝ) - c| < 1 := by
    rw [cylinderPoint_height _ hcI, sub_self, abs_zero]; exact one_pos
  have hd : MDifferentiableAt (surfaceCylinderModel I) (surfaceCylinderModel I)
      (scaleHeight c (√r) : S × unitInterval → S × unitInterval) (cylinderPoint q.1 c) :=
    (contMDiff_scaleHeight hc hs _).mdifferentiableAt (by simp)
  -- at the fixed point either sign squares to plus
  have hbase : PreservesOrientationAt o o (scaleHeight c r) (cylinderPoint q.1 c) := by
    rw [show (scaleHeight c r : S × unitInterval → S × unitInterval) =
        scaleHeight c (√r) ∘ scaleHeight c (√r) from funext fun w => by
      rw [Function.comp_apply, scaleHeight_scaleHeight hc hs, Real.mul_self_sqrt hr.1.le]]
    rcases preservesOrientationAt_or_neg (o := o) (o' := o)
      (bijective_mfderiv_scaleHeight hc hs hc1) with h | h
    · exact PreservesOrientationAt.comp (hfix.symm ▸ h) h (hfix.symm ▸ hd) hd
    · refine PreservesOrientationAt.comp (o' := -o) (hfix.symm ▸ ?_) h (hfix.symm ▸ hd) hd
      rw [preservesOrientationAt_neg_left_iff]
      exact h
  -- and the vertical segment through the point carries the sign along
  set seg := (fun t => cylinderPoint q.1 t) '' (Icc (0 : ℝ) 1 ∩ Ioo (c - 1) (c + 1))
  have hseg : IsPreconnected seg :=
    ((convex_Icc 0 1).inter (convex_Ioo _ _)).isPreconnected.image _
      (continuous_const.prodMk continuous_projIcc).continuousOn
  have hnear : ∀ w ∈ seg, |(w.2 : ℝ) - c| < 1 := by
    rintro _ ⟨t, ⟨ht, h1, h2⟩, rfl⟩
    rw [cylinderPoint_height _ ht]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  refine PreservesOrientationAt.of_isPreconnected hseg
    (fun w _ => (contMDiff_scaleHeight hc hr w).of_le (by simp))
    (fun w hw => bijective_mfderiv_scaleHeight hc hr (hnear w hw))
    ⟨c, ⟨hcI, by linarith, by linarith⟩, rfl⟩ hbase ⟨q.2, ⟨q.2.2, ?_, ?_⟩, cylinderPoint_coe q⟩
  all_goals linarith [(abs_lt.1 hq).1, (abs_lt.1 hq).2]

omit [IsManifold I ∞ S] in
/-- Over an interior point of the surface the interior consists of the heights between the ends. -/
lemma height_mem_Ioo {q : S × unitInterval}
    (hq : (surfaceCylinderModel I).IsInteriorPoint q) : (q.2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have h := isBoundaryPoint_iff (isInteriorPoint_fst hq)
  have hn := ((surfaceCylinderModel I).isInteriorPoint_iff_not_isBoundaryPoint q).1 hq
  rw [h, not_or] at hn
  exact ⟨lt_of_le_of_ne q.2.2.1 (Ne.symm hn.1), lt_of_le_of_ne q.2.2.2 hn.2⟩

/-- Contracting towards an end is a push of the interior. -/
theorem isOpenPush_scaleHeight
    (o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval))
    (hc : c = 0 ∨ c = 1) (hr : r ∈ Ioc (0 : ℝ) 1) :
    IsOpenPush o o ((surfaceCylinderModel I).interior (S × unitInterval)) (scaleHeight c r) := by
  have hU : IsOpen ((surfaceCylinderModel I).interior (S × unitInterval)) :=
    (surfaceCylinderModel I).isOpen_interior (n := ∞) (by simp)
  have hne : ∀ q : S × unitInterval, (surfaceCylinderModel I).IsInteriorPoint q →
      |(q.2 : ℝ) - c| < 1 := fun q hq => by
    have := height_mem_Ioo hq
    rcases hc with rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith [this.1, this.2]
  refine ⟨hU, fun p _ q _ e => ?_, fun p hp => ?_, fun p hp =>
    preservesOrientationAt_scaleHeight o hc hr (hne p hp)⟩
  · simp only [scaleHeight] at e
    have h1 : p.1 = q.1 := (congrArg Prod.fst e :)
    have h2 := congrArg (fun w => ((w.2 : unitInterval) : ℝ)) e
    simp only [cylinderPoint_height _ (scale_mem hc hr _)] at h2
    refine Prod.ext h1 (Subtype.ext ?_)
    have := mul_left_cancel₀ hr.1.ne' (add_left_cancel h2)
    linarith
  · have hb := bijective_mfderiv_scaleHeight (I := I) hc hr (hne p hp)
    exact isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image hp
      (((contMDiff_scaleHeight (I := I) hc hr p).mdifferentiableAt
        (by simp)).isInteriorPoint_of_surjective_mfderiv hb.2 hp)
      (hU.mem_nhds hp) (contMDiff_scaleHeight hc hr).contMDiffOn hb

/-- Squeezing into the lower half is a push of the interior. -/
theorem isOpenPush_lowerHalf
    (o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval)) :
    IsOpenPush o o ((surfaceCylinderModel I).interior (S × unitInterval)) lowerHalf :=
  lowerHalf_eq_scaleHeight (S := S) ▸ isOpenPush_scaleHeight o (.inl rfl) ⟨by norm_num, by norm_num⟩

/-- Squeezing into the upper half is a push of the interior. -/
theorem isOpenPush_upperHalf
    (o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval)) :
    IsOpenPush o o ((surfaceCylinderModel I).interior (S × unitInterval)) upperHalf :=
  upperHalf_eq_scaleHeight (S := S) ▸ isOpenPush_scaleHeight o (.inr rfl) ⟨by norm_num, by norm_num⟩

end Canon.SurfaceStringLink
