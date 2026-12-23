/-
Links on a marked surface with the same curves and the same comparisons are homotopic.
-/
import Canon.Lemmas.Links3.Proofs.Skein.LinkHomotopy.ChangeOfParameter
import Canon.Lemmas.Links3.Proofs.Skein.LinkHomotopy.FamilyHeights

/-!
# Links with the same curves

Two links whose curves are the same, up to their numbers and directions, and whose heights compare
alike have the same points and the same crossing data.

## Main results

* `Published3.Links.MarkedLink.isHomotopic_of_curve_eq`: such links are homotopic.
* `Published3.Links.MarkedLink.isHomotopic_family`: the first and the last link of a family are
  homotopic.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.MarkedLink

open Canon.MarkedSurface
open _root_.Skein.MulticurveLink (revParam)

variable {S : Canon.MarkedSurface}

/-- The identity is a change of parameter. -/
theorem isParamChange_id (a : Bool) : IsParamChange a id where
  contDiffOn := contDiffOn_id
  deriv_pos t ht := by
    rw [derivWithin_id t _ (uniqueDiffOn_paramDomain _ t ht)]
    exact one_pos
  ends _ := ⟨rfl, rfl⟩
  shift _ _ := rfl

/-- The directions of a strand do not depend on the direction of the curve. -/
theorem isStrandDirection_of_curve_eq {D D' : CurveDiagram S} {i : Fin D.numCurves}
    {i' : Fin D'.numCurves} {r : Bool} (hA : D'.isArc i' = D.isArc i)
    (hc : ∀ t ∈ paramDomain (D.isArc i), D'.curve i' (revParam r t) = D.curve i t) {t : ℝ}
    (ht : t ∈ paramDomain (D.isArc i)) {u : EuclideanSpace ℝ (Fin 2)} :
    D'.IsStrandDirection i' (revParam r t) u ↔ D.IsStrandDirection i t u := by
  have hv : curveVelocityWithin S (D.isArc i) (D.curve i) t =
      sign r • curveVelocityWithin S (D'.isArc i') (D'.curve i') (revParam r t) := by
    have h1 := velocity_reparam (hA ▸ D'.isTransverse.contMDiffOn i') r (isParamChange_id _) ht
    rw [derivWithin_id t _ (uniqueDiffOn_paramDomain _ t ht), mul_one] at h1
    rw [hA]
    refine Eq.trans ?_ h1
    exact DFunLike.congr_fun (mfderivWithin_congr_of_mem
      (f := fun t => D'.curve i' (revParam r (id t))) (f₁ := D.curve i) (fun x hx => (hc x hx).symm)
      ht) (1 : ℝ)
  have hs : sign r * sign r = 1 := by cases r <;> simp [sign]
  have h0 : sign r ≠ 0 := by cases r <;> simp [sign]
  simp only [CurveDiagram.IsStrandDirection, hA, hv]
  constructor
  · rintro ⟨x, hx, hx', rfl⟩
    refine ⟨x * sign r, mul_ne_zero hx h0, fun hi => ?_, by rw [smul_smul, mul_assoc, hs, mul_one]⟩
    have h1 := hx' hi
    cases r <;> constructor <;> rintro rfl <;> simp [revParam, sign] at h1 ⊢ <;> linarith
  · rintro ⟨x, hx, hx', rfl⟩
    refine ⟨x * sign r, mul_ne_zero hx h0, fun hi => ?_, by rw [smul_smul]⟩
    have h1 := hx' hi
    cases r <;> simp [revParam, sign] at h1 ⊢
    · exact h1
    · exact ⟨fun h => h1.2 (by linarith), fun h => h1.1 h⟩

/-- **Links with the same curves and the same comparisons are homotopic**, where the curves may be
numbered differently and run backwards. -/
theorem isHomotopic_of_curve_eq {K K' : Link S} (e : Fin K.numCurves ≃ Fin K'.numCurves)
    (r : Fin K.numCurves → Bool) (hA : ∀ i, K'.isArc (e i) = K.isArc i)
    (hc : ∀ i, ∀ t ∈ paramDomain (K.isArc i), K'.curve (e i) (revParam (r i) t) = K.curve i t)
    (hh : ∀ i j, ∀ t ∈ paramDomain (K.isArc i), ∀ u ∈ paramDomain (K.isArc j),
      K.curve i t = K.curve j u → (K'.height (e j) (revParam (r j) u) ≤
        K'.height (e i) (revParam (r i) t) ↔ K.height j u ≤ K.height i t)) :
    K.IsHomotopic K' := by
  have hrev : ∀ (r : Bool) (t : ℝ), revParam r (revParam r t) = t := fun r t => by
    cases r <;> simp [revParam]
  -- every strand of the second link is one of the first
  have hsurj : ∀ i', ∀ t' ∈ paramDomain (K'.isArc i'), ∃ i, ∃ t ∈ paramDomain (K.isArc i),
      e i = i' ∧ revParam (r i) t = t' := fun i' t' ht' => by
    obtain ⟨i, rfl⟩ := e.surjective i'
    exact ⟨i, revParam (r i) t', revParam_mem _ (hA i ▸ ht'), rfl, hrev _ _⟩
  have hd : ∀ i, ∀ t ∈ paramDomain (K.isArc i), ∀ u,
      K'.IsStrandDirection (e i) (revParam (r i) t) u ↔ K.IsStrandDirection i t u :=
    fun i t ht u => isStrandDirection_of_curve_eq (hA i) (hc i) ht
  refine .of_eq (ext fun x => ?_) (funext fun x => funext fun u => funext fun w => propext ?_)
  · rw [CurveDiagram.mem_image, CurveDiagram.mem_image]
    constructor
    · rintro ⟨i, t, ht, rfl⟩
      exact ⟨e i, revParam (r i) t, hA i ▸ revParam_mem _ ht, hc i t ht⟩
    · rintro ⟨i', t', ht', rfl⟩
      obtain ⟨i, t, ht, rfl, rfl⟩ := hsurj i' t' ht'
      exact ⟨i, t, ht, (hc i t ht).symm⟩
  · constructor
    · rintro ⟨i, s, hs, j, t, ht, hi, hj, hlt, hu, hw⟩
      refine ⟨e i, revParam (r i) s, hA i ▸ revParam_mem _ hs, e j, revParam (r j) t,
        hA j ▸ revParam_mem _ ht, (hc i s hs).trans hi, (hc j t ht).trans hj, ?_,
        (hd i s hs u).2 hu, (hd j t ht w).2 hw⟩
      rw [← not_le] at hlt ⊢
      rwa [hh j i t ht s hs (hj.trans hi.symm)]
    · rintro ⟨i', s', hs', j', t', ht', hi, hj, hlt, hu, hw⟩
      obtain ⟨i, s, hs, rfl, rfl⟩ := hsurj i' s' hs'
      obtain ⟨j, t, ht, rfl, rfl⟩ := hsurj j' t' ht'
      rw [hc i s hs] at hi
      rw [hc j t ht] at hj
      refine ⟨i, s, hs, j, t, ht, hi, hj, ?_, (hd i s hs u).1 hu, (hd j t ht w).1 hw⟩
      rw [← not_le] at hlt ⊢
      rwa [← hh j i t ht s hs (hj.trans hi.symm)]

/-- The first and the last link of a family are homotopic. -/
theorem isHomotopic_family (F : LinkFamily S) : (F.link 0).IsHomotopic (F.link 1) :=
  .rel _ _ ⟨F.link, fun _ => Equiv.refl _, fun _ _ => rfl, F.contMDiffOn_prod,
    F.continuousOn_height, fun s a ha b hb h => by
      have ha' : F.isArc a.1 = true := (Finset.mem_filter.1 ha).2
      have hb' : F.isArc b.1 = true := (Finset.mem_filter.1 hb).2
      exact F.height_end_lt_iff s 0 a.1 b.1 a.2 b.2 ha' hb'
        ((F.curve_endParam ha' a.2 s 0).trans (Eq.trans h (F.curve_endParam hb' b.2 0 s))),
    fun _ => eqOn_refl _ _, fun _ => eqOn_refl _ _, rfl, rfl⟩

end Published3.Links.MarkedLink
