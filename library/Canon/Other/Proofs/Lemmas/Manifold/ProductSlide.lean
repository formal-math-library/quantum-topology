import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph
import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Slides along a product

An increasing change of the line that fixes everything outside an interval, carried along an open
embedding of a compact manifold times the line, extends by the identity to an orientation
preserving diffeomorphism of the ambient manifold.

## Main results

* `Canon.exists_diffeomorph_slide`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  [TopologicalSpace HY] {K : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold K ∞ Y] [CompactSpace Y]

/-- An increasing function of the line that fixes all points outside an interval is bijective. -/
theorem bijective_of_deriv_pos_of_eq_self {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (hh' : ∀ x, 0 < deriv h x) {l r : ℝ} (hfix : ∀ x ∉ Ioo l r, h x = x) : Bijective h := by
  refine ⟨(strictMono_of_deriv_pos hh').injective, fun y => ?_⟩
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc
    (show min y l ≤ max y r from (min_le_left y l).trans
      (le_max_left y r)) hh.continuous.continuousOn
    (show y ∈ Icc (h (min y l)) (h (max y r)) by
      rw [hfix _ (fun hm => (min_le_right y l).not_gt hm.1),
        hfix _ (fun hm => (le_max_right y r).not_gt hm.2)]
      exact ⟨min_le_left _ _, le_max_left _ _⟩)
  exact ⟨x, hx⟩

/-- An increasing change of the line that fixes everything outside `(l, r)` slides along a product
embedded in a manifold. -/
theorem exists_diffeomorph_slide [Nonempty Y] {ψ : Y × ℝ → F} (hψo : Topology.IsOpenEmbedding ψ)
    (hψs : ContMDiff (K.prod 𝓘(ℝ)) I ∞ ψ)
    (hψd : ∀ p, Bijective (mfderiv (K.prod 𝓘(ℝ)) I ψ p)) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hh' : ∀ x, 0 < deriv h x) {l r : ℝ} (hfix : ∀ x ∉ Ioo l r, h x = x)
    (o : ManifoldOrientation I F) :
    ∃ Φ : F ≃ₘ^∞⟮I, I⟯ F, (∀ p, Φ (ψ p) = ψ (p.1, h p.2)) ∧
      (∀ x ∉ ψ '' (univ ×ˢ Icc l r), Φ x = x) ∧ IsOrientationPreserving o o Φ := by
  set σ := Real.smoothTransition
  let k : ℝ → ℝ → ℝ := fun s t => (1 - σ s) * t + σ s * h t
  have hk : ∀ s, ContDiff ℝ ∞ (k s) := fun s =>
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul hh)
  have hk' : ∀ s t, 0 < deriv (k s) t := fun s t => by
    have hd : HasDerivAt (k s) ((1 - σ s) * 1 + σ s * deriv h t) t :=
      ((hasDerivAt_id' t).const_mul _).add ((hh.differentiable (by simp) t).hasDerivAt.const_mul _)
    rw [hd.deriv]
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    rcases h0.eq_or_lt with e | e
    · rw [show σ s = 0 from e.symm]; simp
    · exact add_pos_of_nonneg_of_pos (by simpa using h1) (mul_pos e (hh' t))
  have hkfix : ∀ s, ∀ t ∉ Ioo l r, k s t = t := fun s t ht => by
    simp only [k, hfix t ht]
    ring
  let g : ℝ → Y × ℝ → Y × ℝ := fun s p => (p.1, k s p.2)
  have hks : ContDiff ℝ ∞ fun q : ℝ × ℝ => k q.1 q.2 :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul contDiff_snd).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (hh.comp contDiff_snd))
  have hg : ContMDiff (𝓘(ℝ).prod (K.prod 𝓘(ℝ))) (K.prod 𝓘(ℝ)) ∞
      fun p : ℝ × (Y × ℝ) => g p.1 p.2 :=
    (contMDiff_fst.comp contMDiff_snd).prodMk (hks.contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd)))
  have hbij : ∀ s, Bijective (g s) := fun s =>
    Function.bijective_id.prodMap
      (bijective_of_deriv_pos_of_eq_self ((hk s).differentiable (by simp)) (hk' s) (hkfix s))
  have hd : ∀ s p, Bijective (mfderiv (K.prod 𝓘(ℝ)) (K.prod 𝓘(ℝ)) (g s) p) := fun s p => by
    have e := mfderiv_prodMap (I := K) (I' := 𝓘(ℝ)) (J := K) (J' := 𝓘(ℝ)) (f := (id : Y → Y))
      (g := k s) (p := p) mdifferentiableAt_id
      ((hk s).differentiable (by simp) p.2).mdifferentiableAt
    rw [show g s = Prod.map id (k s) from rfl, e, mfderiv_id]
    refine Function.bijective_id.prodMap ?_
    rw [mfderiv_eq_fderiv]
    have hne : deriv (k s) p.2 ≠ 0 := (hk' s p.2).ne'
    have hL : ∀ a : ℝ, fderiv ℝ (k s) p.2 a = deriv (k s) p.2 * a := fun a => by
      rw [show a = a • (1 : ℝ) by simp, map_smul, fderiv_apply_one_eq_deriv]
      simp [mul_comm]
    have hbl : Bijective (fderiv ℝ (k s) p.2 : ℝ → ℝ) := by
      rw [show (fderiv ℝ (k s) p.2 : ℝ → ℝ) = fun a => deriv (k s) p.2 * a from funext hL]
      exact (Equiv.mulLeft₀ _ hne).bijective
    exact hbl
  obtain ⟨Φ, hΦs, hΦψ, hΦid, hΦC⟩ := exists_diffeomorph_extend hψo hψs hψd hg hbij hd
    (isCompact_univ.prod (isCompact_Icc (a := l) (b := r))) fun s p hp =>
      Prod.ext rfl (hkfix s p.2 fun hm => hp ⟨mem_univ _, Ioo_subset_Icc_self hm⟩)
  have h1 : σ 1 = 1 := Real.smoothTransition.one
  refine ⟨Φ 1, fun p => (hΦψ 1 p).trans (by simp [g, k, h1]), fun x hx => hΦC 1 x hx,
    fun x => ?_⟩
  refine preservesOrientation_family (I := I) (J := I) (x := x)
    (f := fun q : ℝ × F => Φ q.1 q.2) (fun t => (hΦs (t, x)).of_le (by simp))
    (fun t => ((Φ t).mfderivToContinuousLinearEquiv (by simp) x).bijective) _ o ?_
  have e0 : ⇑(Φ 0) = id := funext fun z => hΦid 0 (funext fun p => by
    simp [g, k, σ, Real.smoothTransition.zero]) z
  simp only [e0]
  exact isOrientationPreserving_id o x

end Canon

end
