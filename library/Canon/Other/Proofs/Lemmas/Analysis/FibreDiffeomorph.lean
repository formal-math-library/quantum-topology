import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Diffeomorphisms that move along the fibres of a product

A smooth bijection of a finite-dimensional space with injective differentials is a diffeomorphism.
A displacement of the second factor of a product with slope at most one half in that factor gives
one, and composing copies of it moves a given interval of heights by any amount.

## Main results

* `Canon.exists_diffeomorph_fibre`: displacements of the second factor of small slope;
* `Canon.exists_diffeomorph_shift`: translations of the heights inside an interval, by amounts
  that depend on the point, fixed outside a larger interval.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff NNReal Topology

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A smooth bijection of a finite-dimensional space with injective differentials is a
diffeomorphism. -/
theorem exists_diffeomorph_of_bijective {f : E → E} (hf : ContDiff ℝ ∞ f) (hbij : Bijective f)
    (hd : ∀ x, Injective (fderiv ℝ f x)) : ∃ Φ : E ≃ₘ[ℝ] E, ⇑Φ = f := by
  have hd' : ∀ x, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x) := fun x => by
    rw [mfderiv_eq_fderiv]
    exact ⟨hd x, LinearMap.surjective_of_injective (f := (fderiv ℝ f x).toLinearMap) (hd x)⟩
  exact ⟨(isLocalDiffeomorph_of_bijective_mfderiv hf.contMDiff hd').diffeomorphOfBijective hbij,
    rfl⟩

/-- A displacement of the second factor with slope at most one half in that factor is a
diffeomorphism of the product. -/
theorem exists_diffeomorph_fibre {v : E × F → F} (hv : ContDiff ℝ ∞ v)
    (hsmall : ∀ p w, ‖fderiv ℝ v p (0, w)‖ ≤ 1 / 2 * ‖w‖) :
    ∃ Φ : (E × F) ≃ₘ[ℝ] (E × F), ∀ p, Φ p = (p.1, p.2 + v p) := by
  have hvd : ∀ x y, HasFDerivAt (fun y => v (x, y))
      ((fderiv ℝ v (x, y)).comp (.inr ℝ E F)) y := fun x y =>
    (hv.differentiable (by simp) (x, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)
  have hlip : ∀ x y y', ‖v (x, y) - v (x, y')‖ ≤ 1 / 2 * ‖y - y'‖ := fun x y y' =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := fun y => v (x, y))
      (fun z _ => (hvd x z).differentiableAt) (fun z _ => by
        rw [(hvd x z).fderiv]
        exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => hsmall (x, z) w)
      (mem_univ y') (mem_univ y)
  have anti : ∀ x y y', ‖y - y'‖ ≤ 2 * ‖(y + v (x, y)) - (y' + v (x, y'))‖ := fun x y y' => by
    have h := norm_sub_le ((y + v (x, y)) - (y' + v (x, y'))) (v (x, y) - v (x, y'))
    rw [show (y + v (x, y)) - (y' + v (x, y')) - (v (x, y) - v (x, y')) = y - y' by abel] at h
    linarith [hlip x y y']
  set f : E × F → E × F := fun p => (p.1, p.2 + v p) with hfdef
  have hf : ContDiff ℝ ∞ f := contDiff_fst.prodMk (contDiff_snd.add hv)
  have hinj : Injective f := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj h
    refine Prod.ext rfl (sub_eq_zero.1 (norm_le_zero_iff.1 ?_))
    have := anti x y y'
    rwa [h2, sub_self, norm_zero, mul_zero] at this
  have hsurj : Surjective f := by
    rintro ⟨x, c⟩
    have hc : ContractingWith (1 / 2) fun y => c - v (x, y) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y y' => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev y y']
      simpa using hlip x y' y
    exact ⟨(x, hc.fixedPoint _), Prod.ext rfl
      (sub_eq_iff_eq_add.1 hc.fixedPoint_isFixedPt).symm⟩
  have hd : ∀ p, Injective (fderiv ℝ f p) := fun p => by
    have d : HasFDerivAt f ((ContinuousLinearMap.fst ℝ E F).prod
        (ContinuousLinearMap.snd ℝ E F + fderiv ℝ v p)) p :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add (hv.differentiable (by simp) p).hasFDerivAt)
    rw [d.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    obtain ⟨h1, h2⟩ : w.1 = 0 ∧ w.2 + fderiv ℝ v p w = 0 := Prod.mk.inj hw
    have hw' : w = (0, w.2) := Prod.ext h1 rfl
    have h4 := eq_neg_of_add_eq_zero_left h2
    have h3 := congrArg norm h4
    rw [norm_neg, hw'] at h3
    have h5 := hsmall p w.2
    exact Prod.ext h1 (norm_le_zero_iff.1 (by simp only at h3; linarith))
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_bijective hf ⟨hinj, hsurj⟩ hd
  exact ⟨Φ, fun p => congrFun hΦ p⟩

/-- For a bounded smooth amount `s` and an interval `[a, b]` inside `(l, u)` there is a
diffeomorphism of `E × ℝ` that adds `s x` to the heights whose start and end lie in `[a, b]`,
fixes the heights outside `(l, u)` and the fibres where `s` vanishes, and is increasing on each
fibre. -/
theorem exists_diffeomorph_shift {s : E → ℝ} (hs : ContDiff ℝ ∞ s) {S : ℝ} (hS : ∀ x, |s x| ≤ S)
    {l a b u : ℝ} (hla : l < a) (hbu : b < u) :
    ∃ Φ : (E × ℝ) ≃ₘ[ℝ] (E × ℝ), (∀ p, (Φ p).1 = p.1) ∧
      (∀ x, StrictMono fun z => (Φ (x, z)).2) ∧
      (∀ x z, z ∈ Icc a b → z + s x ∈ Icc a b → Φ (x, z) = (x, z + s x)) ∧
      ∀ x z, s x = 0 ∨ z ∉ Ioo l u → Φ (x, z) = (x, z) := by
  set β : ℝ → ℝ := fun z =>
    Real.smoothTransition ((z - l) / (a - l)) * Real.smoothTransition ((u - z) / (u - b)) with hβdef
  have hβ : ContDiff ℝ ∞ β :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hβ1 : ∀ z ∈ Icc a b, β z = 1 := fun z hz => by
    rw [hβdef]
    simp only
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith [hz.1])),
      Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith [hz.2])),
      one_mul]
  have hβ0 : ∀ z, z ∉ Ioo l u → β z = 0 := fun z hz => by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hz
    rcases hz with h | h
    · exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))) _
    · exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  have hsupp : HasCompactSupport β := HasCompactSupport.intro (isCompact_Icc (a := l) (b := u))
    fun z hz => hβ0 z fun h => hz (Ioo_subset_Icc_self h)
  obtain ⟨C, hC⟩ := (hβ.continuous_deriv (by simp)).bounded_above_of_compact_support hsupp.deriv
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (|S| * |C|))
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  set v : E × ℝ → ℝ := fun p => s p.1 / N * β p.2 with hvdef
  have hv : ContDiff ℝ ∞ v := ((hs.comp contDiff_fst).div_const _).mul (hβ.comp contDiff_snd)
  have hder : ∀ p w, fderiv ℝ v p (0, w) = s p.1 / N * (deriv β p.2 * w) := fun p w => by
    obtain ⟨x, z⟩ := p
    have d1 : HasFDerivAt (fun y => v (x, y))
        ((fderiv ℝ v (x, z)).comp (.inr ℝ E ℝ)) z :=
      (hv.differentiable (by simp) (x, z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right x z)
    have d2 : HasDerivAt (fun y => v (x, y)) (s x / N * deriv β z) z :=
      ((hβ.differentiable (by simp) z).hasDerivAt).const_mul (s x / N)
    have h := DFunLike.congr_fun (d1.unique d2.hasFDerivAt) w
    simpa [mul_comm, mul_assoc, mul_left_comm] using h
  have hsmall : ∀ p w, ‖fderiv ℝ v p (0, w)‖ ≤ 1 / 2 * ‖w‖ := fun p w => by
    rw [hder, norm_mul, norm_mul, Real.norm_eq_abs, abs_div, Nat.abs_cast]
    have h1 : |s p.1| / N * ‖deriv β p.2‖ ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hN0]
      have := mul_le_mul ((hS p.1).trans (le_abs_self S)) ((hC p.2).trans (le_abs_self C))
        (norm_nonneg _) (abs_nonneg _)
      linarith
    calc _ = |s p.1| / N * ‖deriv β p.2‖ * ‖w‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
  obtain ⟨T, hT⟩ := exists_diffeomorph_fibre hv hsmall
  have hfix : ∀ x z, s x = 0 ∨ z ∉ Ioo l u → T (x, z) = (x, z) := fun x z h => by
    rw [hT]
    rcases h with h | h
    · simp [hvdef, h]
    · simp [hvdef, hβ0 z h]
  have hmono : ∀ x, StrictMono fun z => (T (x, z)).2 := fun x z z' hzz' => by
    simp only [hT]
    by_contra hle
    rw [not_lt] at hle
    have hd' : ∀ y, HasDerivAt (fun y => v (x, y)) (fderiv ℝ v (x, y) (0, 1)) y := fun y =>
      (hv.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
    have hm : StrictMono fun y => y + v (x, y) :=
      strictMono_of_hasDerivAt_pos (fun y => (hasDerivAt_id y).add (hd' y)) fun y => by
        have := hsmall (x, y) 1
        rw [norm_one, mul_one, Real.norm_eq_abs, abs_le] at this
        linarith
    exact absurd (hm hzz') (not_lt.2 hle)
  let P : ℕ → (E × ℝ) ≃ₘ[ℝ] (E × ℝ) := fun k => k.rec (Diffeomorph.refl _ _ _) fun _ Q => Q.trans T
  have hP : ∀ k, (∀ p, (P k p).1 = p.1) ∧ (∀ x, StrictMono fun z => (P k (x, z)).2) ∧
      (∀ x z, z ∈ Icc a b → z + k * (s x / N) ∈ Icc a b →
        P k (x, z) = (x, z + k * (s x / N))) ∧
      ∀ x z, s x = 0 ∨ z ∉ Ioo l u → P k (x, z) = (x, z) := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => rfl, fun _ => strictMono_id, fun x z _ _ => by simp [P],
        fun x z _ => rfl⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      have he : ∀ p, P (k + 1) p = T (P k p) := fun p => rfl
      refine ⟨fun p => ?_, fun x z z' hzz' => ?_, fun x z hz hz' => ?_, fun x z h => ?_⟩
      · rw [he, hT, h1]
      · show (T (P k (x, z))).2 < (T (P k (x, z'))).2
        rw [show P k (x, z) = (x, (P k (x, z)).2) from Prod.ext (h1 _) rfl,
          show P k (x, z') = (x, (P k (x, z')).2) from Prod.ext (h1 _) rfl]
        exact hmono x (h2 x hzz')
      · push_cast at hz' ⊢
        have hk : z + k * (s x / N) ∈ Icc a b := by
          obtain ⟨hz1, hz2⟩ := hz
          obtain ⟨hz3, hz4⟩ := hz'
          have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
          rcases le_total 0 (s x / N) with h | h
          · have := mul_nonneg hk0 h
            exact ⟨by linarith, by linarith⟩
          · have := mul_nonpos_of_nonneg_of_nonpos hk0 h
            exact ⟨by linarith, by linarith⟩
        rw [he, h3 x z hz hk, hT]
        refine Prod.ext rfl ?_
        show z + k * (s x / N) + s x / N * β (z + k * (s x / N)) = _
        rw [hβ1 _ hk]; ring
      · rw [he, h4 x z h, hfix x z h]
  obtain ⟨h1, h2, h3, h4⟩ := hP N
  refine ⟨P N, h1, h2, fun x z hz hz' => ?_, h4⟩
  have e : (N : ℝ) * (s x / N) = s x := by field_simp
  simpa [e] using h3 x z hz (by rwa [e])

end Canon

end
