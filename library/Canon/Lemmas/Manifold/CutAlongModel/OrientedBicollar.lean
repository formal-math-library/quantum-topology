/-
The bicollar of an oriented hypersurface.
-/
import Canon.Lemmas.Manifold.CutAlongModel.PositiveField
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# The bicollar of an oriented hypersurface

A compact oriented hypersurface in the interior of an oriented manifold has a bicollar, on whose
middle the line, followed by the hypersurface, gives the orientation of the manifold.

## Main results

* `Manifold.exists_lineSqueeze`: a thickening of the hypersurface is squeezed to a bicollar.
* `Manifold.exists_orientedBicollar`: the bicollar.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y] [CompactSpace Y]

/-- **A thickening of a hypersurface is squeezed to a bicollar.** -/
theorem exists_lineSqueeze {β : ℝ × Y → X} (hβ : ContMDiff (𝓘(ℝ, ℝ).prod J) I ∞ β)
    (hinj : Injective fun y => β (0, y))
    (hbij : ∀ y, Bijective (mfderiv (𝓘(ℝ, ℝ).prod J) I β ((0 : ℝ), y))) :
    ∃ κ : ℝ → ℝ, κ 0 = 0 ∧ HasDerivAt κ 1 0 ∧
      IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ (fun q : Y × ℝ => β (κ q.2, q.1)) ∧
      Injective fun q : Y × ℝ => β (κ q.2, q.1) := by
  have hl : ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ β ((0 : ℝ), y) := fun y =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (.of_forall fun p => hβ p) (hbij y)
  -- a neighbourhood of the hypersurface on which the map is an injective local diffeomorphism
  obtain ⟨O, hO, hSO, hOi⟩ := InjOn.exists_isOpen_superset (f := β)
    (s := ({(0 : ℝ)} : Set ℝ) ×ˢ (univ : Set Y)) (fun p hp q hq e => by
      obtain ⟨s, y⟩ := p
      obtain ⟨t, z⟩ := q
      obtain rfl : s = 0 := hp.1
      obtain rfl : t = 0 := hq.1
      exact Prod.ext rfl (hinj e)) (isCompact_singleton.prod isCompact_univ)
    (fun p _ => hβ.continuous.continuousAt) fun p hp => by
      obtain ⟨s, y⟩ := p
      obtain rfl : s = 0 := hp.1
      obtain ⟨D, hD, hDe⟩ := hl y
      exact ⟨D.source, D.open_source.mem_nhds hD, fun a ha b hb e =>
        D.toPartialEquiv.injOn ha hb ((hDe ha).symm.trans (e.trans (hDe hb)))⟩
  obtain ⟨ε, hε, h⟩ : ∃ ε > (0 : ℝ), ∀ t, |t| < ε → ∀ y, (t, y) ∈ O ∧
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ β (t, y) := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ (univ : Set Y), (t, y) ∈ O ∧
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ β (t, y) := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
      obtain ⟨D, hD, hDe⟩ := hl y
      filter_upwards [hO.mem_nhds (hSO (mk_mem_prod (mem_singleton 0) (mem_univ y))),
        D.open_source.mem_nhds hD] with p hp hpD using ⟨hp, D, hpD, hDe⟩
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨ε, hε, fun t ht y => h2 (by simpa using ht) y (mem_univ y)⟩
  -- the line is squeezed into a small interval
  set c := ε / 2 with hc
  have hc0 : c ≠ 0 := (half_pos hε).ne'
  let κ : ℝ → ℝ := fun t => c * Real.arctan (t / c)
  have hκ : ∀ t, HasDerivAt κ (1 / (1 + (t / c) ^ 2)) t := fun t => by
    refine (((Real.hasDerivAt_arctan (t / c)).comp t
      ((hasDerivAt_id t).div_const c)).const_mul c).congr_deriv ?_
    field_simp
  have hκε : ∀ t, |κ t| < ε := fun t => by
    have h1 : |Real.arctan (t / c)| < 2 := abs_lt.2
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan (t / c), Real.pi_le_four],
        by linarith [Real.arctan_lt_pi_div_two (t / c), Real.pi_le_four]⟩
    rw [abs_mul, abs_of_pos (half_pos hε)]
    linarith [mul_lt_mul_of_pos_left h1 (half_pos hε)]
  have hκi : Injective κ := fun s t hst =>
    (div_left_inj' hc0).1 (Real.arctan_injective (mul_left_cancel₀ hc0 hst))
  refine ⟨κ, by simp [κ], by simpa using hκ 0, fun q => ?_, fun q q' he => ?_⟩
  · have hκs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ κ :=
      (contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_id.div_const c))).contMDiff
    have hg : ContMDiff (J.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod J) ∞ fun q : Y × ℝ => (κ q.2, q.1) :=
      (hκs.comp contMDiff_snd).prodMk contMDiff_fst
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun p => (hβ.comp hg) p) ?_
    have hd := ((hκ q.2).hasFDerivAt.hasMFDerivAt.comp q (hasMFDerivAt_snd q)).prodMk
      (hasMFDerivAt_fst (I := J) (I' := 𝓘(ℝ, ℝ)) q)
    have hl := (h _ (hκε q.2) q.1).2
    have h1 := (hl.mdifferentiableAt (by simp)).hasMFDerivAt.comp q hd
    have h2 : 1 / (1 + (q.2 / c) ^ 2) ≠ 0 := (one_div_pos.2 (by positivity)).ne'
    rw [show mfderiv (J.prod 𝓘(ℝ, ℝ)) I (fun q : Y × ℝ => β (κ q.2, q.1)) q = _ from h1.mfderiv]
    refine (hl.mfderivToContinuousLinearEquiv (by simp)).bijective.comp ⟨fun u v huv => ?_,
      fun ((a, v) : ℝ × F) => ⟨(v, a / (1 / (1 + (q.2 / c) ^ 2))),
        Prod.ext (by exact div_mul_cancel₀ a h2) rfl⟩⟩
    exact Prod.ext (Prod.mk.inj huv).2 (mul_right_cancel₀ h2 (Prod.mk.inj huv).1)
  · have h1 := hOi (h _ (hκε q.2) q.1).1 (h _ (hκε q'.2) q'.1).1 he
    exact Prod.ext (Prod.mk.inj h1).2 (hκi (Prod.mk.inj h1).1)

/-- **The bicollar of an oriented hypersurface.**  On its middle the line, followed by the
hypersurface, gives the orientation of the manifold. -/
theorem exists_orientedBicollar [SigmaCompactSpace X] (oX : Orientation I X) (oY : Orientation J Y)
    {e : Y → X} (he : ContMDiff J I ∞ e) (hinj : Injective e)
    (hed : ∀ y, Injective (mfderiv J I e y)) (hd : finrank ℝ F + 1 = finrank ℝ E)
    (hint : ∀ y, I.IsInteriorPoint (e y)) :
    ∃ B : Y × ℝ → X, IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ B ∧ Injective B ∧
      (∀ y, B (y, 0) = e y) ∧
      ∀ y, (lineOrientation.prod oY).PreservesAt oX (fun p : ℝ × Y => B (p.2, p.1))
        ((0 : ℝ), y) := by
  obtain ⟨V, hV, hVo⟩ := exists_positiveField oX oY he hinj hed hd hint
  obtain ⟨β, hβ, hβ0, hβd⟩ := exists_push hV he hint
  have hβo : ∀ y, CarriesOrientation (E := ℝ × F) (E' := E)
      ((lineOrientation.prod oY).toFun ((0 : ℝ), y)) (oX.toFun (e y))
      (mfderiv (𝓘(ℝ, ℝ).prod J) I β ((0 : ℝ), y)) := fun y => by
    rw [hβd]
    exact hVo y
  obtain ⟨κ, hκ0, hκ, hl, hi⟩ := exists_lineSqueeze hβ
    (fun y z hyz => hinj ((hβ0 y).symm.trans (hyz.trans (hβ0 z)))) fun y => by
      obtain ⟨A, hA, -⟩ := hβo y
      exact (funext hA : ⇑A = _) ▸ A.bijective
  have hB : ∀ y, β (κ 0, y) = e y := fun y => by rw [hκ0, hβ0]
  refine ⟨_, hl, hi, hB, fun y => ?_⟩
  -- the squeeze does not change the differential there
  have h1 : HasMFDerivAt (𝓘(ℝ, ℝ).prod J) I β (κ 0, y)
      (mfderiv (𝓘(ℝ, ℝ).prod J) I β ((0 : ℝ), y)) := by
    rw [hκ0]
    exact (hβ.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := h1.comp ((0 : ℝ), y) ((hκ.hasFDerivAt.hasMFDerivAt.comp ((0 : ℝ), y)
    (hasMFDerivAt_fst ((0 : ℝ), y))).prodMk (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := J) _))
  have h3 : CarriesOrientation (E := ℝ × F) (E' := E)
      ((lineOrientation.prod oY).toFun ((0 : ℝ), y)) (oX.toFun (β (κ 0, y)))
      (mfderiv (𝓘(ℝ, ℝ).prod J) I (fun p : ℝ × Y => β (κ p.1, p.2)) ((0 : ℝ), y)) := by
    have h : ∀ z, z = e y → (oX.toFun z : _root_.Orientation ℝ E _) = oX.toFun (e y) := by
      rintro _ rfl
      rfl
    rw [h _ (hB y)]
    refine (congrArg (CarriesOrientation _ _) ?_).mp (hβo y)
    refine Eq.trans (ContinuousLinearMap.ext fun ((a, v) : ℝ × F) => ?_) h2.mfderiv.symm
    exact congrArg (mfderiv (𝓘(ℝ, ℝ).prod J) I β ((0 : ℝ), y))
      (show (a, v) = (a * 1, v) by rw [mul_one])
  exact h3

end Manifold

end
