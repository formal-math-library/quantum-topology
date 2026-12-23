/-
Zero and the large perturbations among the two chambers.
-/
import Canon.Lemmas.Manifold.HodgeStarFrame
import Canon.Lemmas.SeibergWitten.Chambers.Wall
import Canon.Lemmas.SeibergWitten.HalfChernIndependence
import Canon.Lemmas.SeibergWitten.SmallPerturbationWall
import Canon.SeibergWitten.TuraevClass

/-!
# Zero and the large perturbations among the two chambers

When the half Chern class of a spin-c structure is dual to a negative multiple of `t`, the zero
perturbation lies in the positive chamber of `t`, which is the chamber of small perturbations.
The perturbations `r ⋆dφ`, `r` large, lie in the positive chamber when the class of `φ` is
positive on `t`.

## Main results

* `SeibergWitten.Chambers.smallPerturbations_eq_positiveChamber`: zero in the chamber of `t`.
* `SeibergWitten.Chambers.eventually_mapPerturbation_mem_positiveChamber`: large perturbations.
-/

universe u

open Set MeasureTheory Filter AlgebraicTopology CategoryTheory Manifold Manifold.FrameHodge Module
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten

open IsHalfChernClass (halfChernForm)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x} {k : ℕ}

omit [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] in
/-- A form dual to `r` times a class is dual to `-r` times its negative. -/
theorem isPeriodDual_neg_neg_iff (o : Manifold.Orientation I M) {m : ℕ}
    (β : (x : M) → TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (r : ℝ)
    (t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) :
    IsPeriodDual I o β (-r) (-t) ↔ IsPeriodDual I o β r t := by
  simp only [IsPeriodDual, map_neg, Int.cast_neg, neg_mul_neg]

omit [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] in
/-- The half Chern form of a field with a Turaev class modulo torsion a multiple of `t` is dual
to that multiple, in every positive frame and for every homologous field. -/
theorem isPeriodDual_halfChernForm_of_isTuraevClass [LocallyConnectedSpace M]
    (o : Manifold.Orientation I M) {e₀ : Fin 3 → (x : M) → TangentSpace I x}
    (he₀ : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e₀ univ)
    {u₀ : (x : M) → TangentSpace I x}
    {g t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} (hg : IsTuraevClass o he₀ u₀ g)
    {d : ℤ} (hgt : IsOfFinAddOrder (g - d • t))
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    (huu : SmoothEulerStructure.Homologous I u₀ u) :
    IsPeriodDual I o (halfChernForm he u) d t := by
  obtain ⟨hc, hb, ho₀, hu₀, hu₀0, hval⟩ := hg
  have h1 : IsPeriodDual I o (halfChernForm he₀ u₀) 1 g :=
    ⟨hc, hb, finrank_euclideanSpace_fin.symm, fun F α hF _ hα => by
      rw [one_mul]
      exact hval F α hF hα⟩
  obtain ⟨-, -, h3, h2⟩ :=
    isPeriodDual_halfChernForm_of_homologous o he₀ ho₀ he ho hu₀ hu₀0 hu hu0 huu h1
  refine ⟨hc, hb, h3, fun F α hF hF1 hα => ?_⟩
  rw [h2 F α hF hF1 hα, one_mul]
  obtain ⟨n, hn, hng⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hgt
  have h0 : α g = d * α t := by
    have h4 := congrArg α hng
    simp only [map_nsmul, map_sub, map_zsmul, map_zero, smul_eq_mul] at h4
    have h5 := (smul_eq_zero.1 h4).resolve_left hn.ne'
    linarith
  rw [h0]
  push_cast
  rfl

namespace Chambers

variable {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
  (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0) (L : ChamberLine he t)
  (o : Manifold.Orientation I M)
  (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)

include hu hu0 L ho

/-- The pairing of the area form with the harmonic form. -/
theorem integral_area_mul_form {r : ℝ} (hd : IsPeriodDual I o (halfChernForm he u) r t) :
    ∫ x, ∑ i, areaComponent e (direction he u) (i + 1) (i + 2) x * L.form x i ∂frameVolume e =
      4 * Real.pi * (r * L.cls t) := by
  set A := frameTwoForm he (fun x i => areaComponent e (direction he u) (i + 1) (i + 2) x)
  have hA : A ∈ closedTwoForms he 0 := frameTwoForm_areaComponent_mem_closedTwoForms he hu hu0 0
  have hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) := contMDiff_direction he u hu hu0
  have hd' : IsPeriodDual I o A (4 * Real.pi * r) t := by
    refine ⟨hd.1, hd.2.1, hd.2.2.1, fun F α hF hF1 hα => ?_⟩
    have h := hd.2.2.2 F α hF hF1 hα
    rw [integral_wedgeOne_angularForm_halfChernForm o he ho hF he u hu hu0] at h
    rw [integral_wedgeOne_eq_integral_frameVolume I o he ho _ _ ?_]
    · simp only [A, frameTwoForm_apply_succ]
      rw [mul_assoc, ← h, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    · have := isLocallyFiniteMeasure_frameVolume he
      simp only [A, frameTwoForm_apply_succ]
      exact (continuous_finsetSum _ fun i _ => (contMDiff_angularForm_frame he hF i).continuous.mul
        (contMDiff_areaComponent he hn _ _).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  have h := integral_form_mul_of_isPeriodDual L o ho hA hd'
  simpa [A, frameTwoForm_apply_succ, mul_assoc] using h

/-- **The chamber of small perturbations is the positive chamber of `t`** when the half Chern
class is a negative multiple of `t`. -/
theorem smallPerturbations_eq_positiveChamber {r : ℝ} (hr : r < 0)
    (hd : IsPeriodDual I o (halfChernForm he u) r t) (k : ℕ) :
    smallPerturbations he u k = IsChamberInvariant.positiveChamber o he u k t := by
  set A := frameTwoForm he (fun x i => areaComponent e (direction he u) (i + 1) (i + 2) x)
  have hA : A ∈ closedTwoForms he k := frameTwoForm_areaComponent_mem_closedTwoForms he hu hu0 k
  set Q : ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) → ℝ := fun η =>
    ∫ x, ∑ i, η x ![e (i + 1) x, e (i + 2) x] * L.form x i ∂frameVolume e
  set a := ∫ x, ∑ i, areaComponent e (direction he u) (i + 1) (i + 2) x * L.form x i
    ∂frameVolume e
  have ha : a < 0 := by
    have hα : (0 : ℝ) < L.cls t := by exact_mod_cast L.cls_pos
    rw [show a = _ from integral_area_mul_form hu hu0 L o ho hd]
    nlinarith [mul_neg_of_neg_of_pos hr hα, Real.pi_pos]
  have hw : ∀ η ∈ closedTwoForms he k, wallCoord he u η L.form = a - Q η := fun η hη =>
    wallCoord_eq_sub hu hu0 hη L.harmonic
  have hQA : Q A = a := by simp [Q, a, A, frameTwoForm_apply_succ]
  ext η
  rw [mem_smallPerturbations_iff_of_wall_eq_affine Q ha.ne (by simp [Q]) (fun b hb => by
      rw [mem_restrictedPerturbations_iff hu hu0 L hb, hw b hb, sub_ne_zero, ne_comm]) hA
      (fun b hb s => by
        have i1 := integrable_sum_mul_harmonic (memLp_apply_frame hb) L.harmonic
        have i2 := (integrable_sum_mul_harmonic (memLp_apply_frame hA) L.harmonic).const_mul s
        have hfun : (fun x => ∑ i, (b + s • A) x ![e (i + 1) x, e (i + 2) x] * L.form x i) =
            fun x => ∑ i, b x ![e (i + 1) x, e (i + 2) x] * L.form x i +
              s * ∑ i, A x ![e (i + 1) x, e (i + 2) x] * L.form x i := by
          funext x
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
            ContinuousAlternatingMap.smul_apply, smul_eq_mul]
          ring
        show ∫ x, _ ∂_ = _
        rw [hfun, integral_add i1 i2, integral_const_mul]
        exact congrArg (Q b + s * ·) hQA),
    mem_positiveChamber_iff hu hu0 L o ho]
  refine and_congr_right fun hη => ?_
  rw [hw η hη, div_lt_one_of_neg ha]
  constructor <;> intro h <;> linarith

/-- **Large perturbations lie in the positive chamber.** -/
theorem eventually_mapPerturbation_mem_positiveChamber
    (g : Bundle.ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace I x))
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) {F : M → ℂ}
    {β : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ}
    (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) (hβ : IsWindingHom F β) (hβt : 0 < β t)
    (hcl : ∀ r : ℝ, IsLimitInvariant.mapPerturbation g o r F ∈ closedTwoForms he k) :
    ∀ᶠ r : ℝ in atTop,
      IsLimitInvariant.mapPerturbation g o r F ∈ IsChamberInvariant.positiveChamber o he u k t := by
  obtain ⟨f, hf, hfe⟩ := L.angular F β hF hβ
  set c : ℝ := (β t : ℝ) / L.cls t
  have hc : 0 < c := div_pos (by exact_mod_cast hβt) (by exact_mod_cast L.cls_pos)
  set N := ∫ x, ∑ i, L.form x i * L.form x i ∂frameVolume e
  have hN : 0 < N := integral_sum_sq_pos L
  set a := ∫ x, ∑ i, areaComponent e (direction he u) (i + 1) (i + 2) x * L.form x i
    ∂frameVolume e
  have hval : ∀ r : ℝ, wallCoord he u (IsLimitInvariant.mapPerturbation g o r F) L.form =
      a - r * (c * N) := fun r => by
    rw [wallCoord_eq_sub hu hu0 (hcl r) L.harmonic]
    congr 1
    obtain ⟨i2, h2⟩ := (frameTwoForm_mem_closedTwoForms L.harmonic k).2 f hf
      (HasCompactSupport.of_compactSpace _)
    simp only [frameTwoForm_apply_succ] at i2 h2
    have := isLocallyFiniteMeasure_frameVolume he
    have hs := (contMDiff_and_signature_eq_zero L.harmonic).1
    have i1 := (integrable_sum_mul_harmonic (hs.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) L.harmonic).const_mul c
    have hfun : (fun x => ∑ i,
        IsLimitInvariant.mapPerturbation g o r F x ![e (i + 1) x, e (i + 2) x] * L.form x i) =
        fun x => r * (c * ∑ i, L.form x i * L.form x i +
          ∑ i, frameDeriv e i f x * L.form x i) := by
      funext x
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      show r * hodgeStar g o 2 (angularForm I F) x ![e (i + 1) x, e (i + 2) x] * _ = _
      rw [hodgeStar_one_form_apply_frame g o finrank_euclideanSpace_fin he hg ho,
        show (![e i x] : Fin 1 → TangentSpace I x) = fun _ => e i x from List.ofFn_inj.mp rfl,
        hfe x i]
      ring
    rw [hfun, integral_const_mul, integral_add i1 i2, h2, add_zero, integral_const_mul]
  filter_upwards [eventually_gt_atTop (a / (c * N))] with r hr
  refine (mem_positiveChamber_iff hu hu0 L o ho).2 ⟨hcl r, ?_⟩
  rw [hval r]
  rw [div_lt_iff₀ (mul_pos hc hN)] at hr
  linarith

end Chambers

end SeibergWitten
