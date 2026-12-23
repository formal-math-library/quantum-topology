/-
Analytic continuation of the values of rational exponentials.
-/
import Canon.Lemmas.Analysis.PoleBound
import Canon.Lemmas.QuantumGroup.GTL.Regular
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RationalValue

/-!
# Analytic continuation of rational exponentials

A function that is analytic off a finite set and equals, near infinity, the image of `ratExpVal e`
under an injective linear map equals it at every other point, and none of these points is a pole.
The exceptional set of a step may thus be any finite set off which an image of it extends
analytically.

## Main results

* `QuantumGroup.GTL.IsRationalExp.notMem_poles_and_eq`
* `QuantumGroup.GTL.IsRationalExp.map_ratExpVal`
-/

noncomputable section

open Filter Topology Finset

namespace QuantumGroup.GTL

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R] {e : ℕ → R}

/-- Off the poles the value is analytic. -/
theorem IsRationalExp.analyticAt_of_notMem_poles (h : IsRationalExp e) {z : ℂ}
    (hz : z ∉ RationalSeries.poles fun n => QuantumAffine.expCoeff e (n + 1)) :
    AnalyticAt ℂ (ratExpVal e) z := by
  obtain ⟨P, K, hP, hpoles⟩ := exists_isAdapted h
  exact analyticAt_const.fun_add (analyticAt_value hP fun hzP => hz (hpoles ▸ mem_coe.2 hzP))

/-- **Algebra maps commute with the value** off the poles. -/
theorem IsRationalExp.map_ratExpVal {S : Type*} [NormedCommRing S] [NormedAlgebra ℂ S]
    (h : IsRationalExp e) (φ : R →ₐ[ℂ] S) {z : ℂ}
    (hz : z ∉ RationalSeries.poles fun n => QuantumAffine.expCoeff e (n + 1)) :
    φ (ratExpVal e z) = ratExpVal (fun m => φ (e m)) z := by
  obtain ⟨P, K, hP, hpoles⟩ := exists_isAdapted h
  have hzP : z ∉ P := fun hzP => hz (hpoles ▸ mem_coe.2 hzP)
  have hP' := hP.map φ.toLinearMap
  simp only [AlgHom.toLinearMap_apply, QuantumAffine.map_expCoeff] at hP'
  rw [ratExpVal, ratExpVal, map_add, map_one, hP.value_eq hzP, hP'.value_eq hzP]
  refine congrArg _ ((map_evalSeq φ.toLinearMap _ _).trans ?_)
  simp only [AlgHom.toLinearMap_apply, QuantumAffine.map_expCoeff]

/-- **A function analytic off `G` that continues the value from infinity equals it off `G`**,
where the value has no poles. -/
theorem IsRationalExp.notMem_poles_and_eq (h : IsRationalExp e) {S : Type*} [NormedAddCommGroup S]
    [NormedSpace ℂ S] (L : R →L[ℂ] S) (hL : Function.Injective L) (d : ℂ) {f : ℂ → S}
    {G : Finset ℂ} (hf : ∀ z ∉ G, AnalyticAt ℂ f z)
    (hev : ∃ r : ℝ, ∀ z : ℂ, r < ‖z‖ → L (ratExpVal e (z - d)) = f z) {z : ℂ} (hz : z ∉ G) :
    z - d ∉ (RationalSeries.poles fun n => QuantumAffine.expCoeff e (n + 1)) ∧
      L (ratExpVal e (z - d)) = f z := by
  classical
  obtain ⟨P, K, hP, hpoles⟩ := exists_isAdapted h
  obtain ⟨r, hr⟩ := hev
  set B : ℂ → R := fun w => ratExpVal e (w - d) with hB
  set c : ℕ → R := fun n => QuantumAffine.expCoeff e (n + 1)
  set E : Finset ℂ := P.image (· + d) ∪ G
  have hE : ∀ {w}, w ∉ E → w - d ∉ P ∧ w ∉ G := fun {w} hw =>
    ⟨fun hm => hw (mem_union_left _ (mem_image.2 ⟨_, hm, sub_add_cancel w d⟩)),
      fun hm => hw (mem_union_right _ hm)⟩
  have hU : IsPreconnected ((E : Set ℂ)ᶜ) :=
    (E.finite_toSet.countable.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have heq : ∀ {w}, w ∉ E → L (B w) = f w := by
    intro w hw
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, max r (∑ p ∈ E, ‖p‖) < ‖z₀‖ :=
      NormedField.exists_lt_norm ℂ _
    simp only [max_lt_iff] at hz₀
    have han : AnalyticOnNhd ℂ (fun v => L (B v)) ((E : Set ℂ)ᶜ) := fun v hv =>
      (L.analyticAt _).comp <| ((h.analyticAt_of_notMem_poles fun hm =>
        (hE hv).1 (mem_coe.1 (hpoles.symm ▸ hm))).comp_of_eq (f := fun v : ℂ => v - d)
          (by fun_prop) rfl)
    refine han.eqOn_of_preconnected_of_eventuallyEq (g := f) (fun v hv => hf v (hE hv).2) hU
      (z₀ := z₀) ?_ ?_ hw
    · exact fun hm => absurd
        (single_le_sum (fun q _ => norm_nonneg q) (mem_coe.1 hm)) (not_le.2 hz₀.2)
    · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz₀.1] with v hv
      exact hr v hv
  by_cases hzP : z - d ∈ P
  swap
  · have hzE : z ∉ E := by
      simp only [E, mem_union, mem_image, not_or, not_exists, not_and]
      exact ⟨fun p hp e' => hzP (by rwa [← e', add_sub_cancel_right]), hz⟩
    exact ⟨fun hm => hzP (mem_coe.1 (hpoles.symm ▸ hm)), heq hzE⟩
  exfalso
  refine hP.notMem_poles (fun l => ?_) (hpoles ▸ mem_coe.2 hzP)
  rcases le_or_gt K l with hl | hl
  · exact part_eq_zero fun _ => hl
  refine hL (Eq.trans ?_ (map_zero L).symm)
  refine principalPart_eq_zero (N := 0) (M := K) (a := fun l => L (part c P K (z - d) l)) (p := z)
    ⟨fun w => f w - L (1 + ∑ q ∈ P.erase (z - d), ∑ l ∈ range K,
      ((w - d - q) ^ (l + 1))⁻¹ • part c P K q l), ?_, ?_⟩ l l.zero_le hl
  · refine (hf z hz).fun_sub ((L.analyticAt _).comp (analyticAt_const.fun_add
      (Finset.analyticAt_fun_sum _ fun q hq => Finset.analyticAt_fun_sum _ fun l _ => ?_)))
    exact (((analyticAt_id.sub analyticAt_const).sub analyticAt_const).pow _ |>.inv (pow_ne_zero _
      (sub_ne_zero.2 (ne_of_mem_erase hq).symm))).smul analyticAt_const
  · filter_upwards [nhdsNE_le_cofinite z E.finite_toSet.compl_mem_cofinite] with w hw
    have h1 : B w = 1 + evalSeq c (resolvent P K (w - d)) := by
      rw [hB, ← hP.value_eq (hE hw).1]
      rfl
    rw [← heq hw, h1, evalSeq_resolvent, ← add_sum_erase P _ hzP]
    simp only [pow_zero, inv_one, one_smul, sub_sub_sub_cancel_right, map_add, map_sum, map_smul]
    abel

end QuantumGroup.GTL

end
