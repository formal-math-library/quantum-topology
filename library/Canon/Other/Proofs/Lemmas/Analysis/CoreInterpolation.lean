import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Separation.Hausdorff

/-!
# Interpolating between the identity and a map that fixes the core of a strip

A map of the plane that commutes with the unit translation, fixes the first axis and has positive
Jacobian there is joined to the identity by linear interpolation, and on a thin enough strip all
stages are injective immersions.

## Main results

* `Canon.exists_thinStrip_interpolation`: the width of such a strip.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Canon

/-- The maps `(1 - s) • id + s • L` are injective immersions of a thin strip, for all `s` in the
unit interval, when `L` commutes with the unit translation, fixes the axis and has positive
Jacobian on it. -/
theorem exists_thinStrip_interpolation {L : ℝ × ℝ → ℝ × ℝ} (hL : ContDiff ℝ ∞ L)
    (hper : ∀ q, L (q + (1, 0)) = L q + (1, 0)) (hcore : ∀ t, L (t, 0) = (t, 0))
    (hpos : ∀ t, 0 < (fderiv ℝ L (t, 0) (0, 1)).2) :
    ∃ δ > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      InjOn (fun q => (1 - s) • q + s • L q) {q | |q.2| < δ} ∧
      ∀ q : ℝ × ℝ, |q.2| < δ →
        Bijective (fderiv ℝ (fun q => (1 - s) • q + s • L q) q) := by
  let F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun z => (z.1, (1 - z.1) • z.2 + z.1 • L z.2)
  have hF : ContDiff ℝ ∞ F :=
    contDiff_fst.prodMk (((contDiff_const.sub contDiff_fst).smul contDiff_snd).add
      (contDiff_fst.smul (hL.comp contDiff_snd)))
  let J : ℝ × ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ) := fun z =>
    (1 - z.1) • ContinuousLinearMap.id ℝ (ℝ × ℝ) + z.1 • fderiv ℝ L z.2
  have hJ : ∀ s q, HasFDerivAt (fun q => (1 - s) • q + s • L q) (J (s, q)) q := fun s q =>
    ((hasFDerivAt_id q).const_smul (1 - s)).add
      ((hL.differentiable (by simp) q).hasFDerivAt.const_smul s)
  have hJc : Continuous J :=
    ((continuous_const.sub continuous_fst).smul continuous_const).add
      (continuous_fst.smul ((hL.continuous_fderiv (by simp)).comp continuous_snd))
  have h10 : ∀ t, fderiv ℝ L (t, 0) (1, 0) = (1, 0) := fun t => by
    have h₁ := (hL.differentiable (by simp) (t, 0)).hasFDerivAt
    have h₂ : HasDerivAt (fun u : ℝ => (u, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) t :=
      HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t (0 : ℝ))
    have h₃ := HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (u, (0 : ℝ))) t h₁ h₂
    refine h₃.unique ?_
    rw [show L ∘ (fun u : ℝ => (u, (0 : ℝ))) = fun u : ℝ => (u, (0 : ℝ)) from funext hcore]
    exact h₂
  have hJinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, Injective (J (s, (t, 0))) := fun s hs t => by
    refine (injective_iff_map_eq_zero (J (s, (t, 0)))).2 fun v hv => ?_
    have hv' : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [hv'] at hv
    simp only [J, _root_.add_apply, _root_.smul_apply, map_add,
      map_smul, ContinuousLinearMap.id_apply, h10] at hv
    have hv₂ := congrArg Prod.snd hv
    simp at hv₂
    have h2 : v.2 = 0 := by
      have hne : (1 - s) + s * (fderiv ℝ L (t, 0) (0, 1)).2 ≠ 0 := by
        rcases eq_or_lt_of_le hs.1 with h | h
        · simp [← h]
        · exact (add_pos_of_nonneg_of_pos (by linarith [hs.2]) (mul_pos h (hpos t))).ne'
      refine (mul_eq_zero.1 (?_ : ((1 - s) + s * (fderiv ℝ L (t, 0) (0, 1)).2) * v.2 = 0))
        |>.resolve_left hne
      linear_combination hv₂
    have hv₁ := congrArg Prod.fst hv
    simp [h2] at hv₁
    exact Prod.ext hv₁ h2
  set K := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 2 ×ˢ ({0} : Set ℝ)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
  have hcoreF : ∀ z ∈ K, F z = z := by
    rintro ⟨s, t, y⟩ ⟨-, -, rfl : y = 0⟩
    simp only [F, hcore]
    rw [← add_smul, sub_add_cancel, one_smul]
  obtain ⟨W, hWo, hKW, hWinj⟩ : ∃ W, IsOpen W ∧ K ⊆ W ∧ InjOn F W := by
    refine Set.InjOn.exists_isOpen_superset (fun a ha b hb h => ?_) hK
      (fun z _ => hF.continuous.continuousAt) fun z hz => ?_
    · rwa [hcoreF a ha, hcoreF b hb] at h
    obtain ⟨hs, -, hy⟩ := hz
    have hz0 : z = (z.1, (z.2.1, 0)) := by rw [← show z.2.2 = 0 from hy]
    have hinj : Injective (fderiv ℝ F z) := by
      refine (injective_iff_map_eq_zero (fderiv ℝ F z)).2 fun v hv => ?_
      have hF' := (hF.differentiable (by simp) z).hasFDerivAt
      have h₁ : v.1 = 0 := by
        have := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp z hF'
        have := this.unique hasFDerivAt_fst
        simpa [hv] using (DFunLike.congr_fun this v).symm
      have h₂ := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp z.2
        (hF'.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2))
      have h₂' := DFunLike.congr_fun (h₂.unique (hJ z.1 z.2)) v.2
      rw [show v = (0, v.2) from Prod.ext h₁ rfl] at hv ⊢
      simp [hv] at h₂'
      refine Prod.ext rfl ((injective_iff_map_eq_zero (J (z.1, z.2))).1 ?_ v.2 h₂'.symm)
      rw [hz0]
      exact hJinj z.1 hs z.2.1
    let e : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
      (LinearEquiv.ofInjectiveEndo (fderiv ℝ F z).toLinearMap hinj).toContinuousLinearEquiv
    have he : HasStrictFDerivAt F (e : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) z :=
      (hF.contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    obtain ⟨U, hU, hUinv⟩ := he.eventually_left_inverse.exists_mem
    exact ⟨U, hU, fun a ha b hb h => by rw [← hUinv a ha, ← hUinv b hb, h]⟩
  set O := W ∩ {z | |(F z).2.1 - z.2.1| < 1 / 2} ∩ {z | Injective (J z)}
  have hO : IsOpen O :=
    (hWo.inter (isOpen_lt (((continuous_fst.comp continuous_snd).comp hF.continuous).sub
      (continuous_fst.comp continuous_snd)).abs continuous_const)).inter
      (ContinuousLinearMap.isOpen_injective.preimage hJc)
  have hKO : K ⊆ O := fun z hz => ⟨⟨hKW hz, by simp [hcoreF z hz]⟩, by
    obtain ⟨hs, -, hy⟩ := hz
    have hz0 : z = (z.1, (z.2.1, 0)) := by rw [← show z.2.2 = 0 from hy]
    show Injective (J z)
    rw [hz0]
    exact hJinj z.1 hs z.2.1⟩
  obtain ⟨u, v, -, hv, hu0, hv0, huv⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_Icc (a := (-1 : ℝ)) (b := 2) |>.prod
      (isCompact_singleton (x := (0 : ℝ)))) hO hKO
  obtain ⟨u', v', -, hv', hu', hv'0, huv'⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (-1 : ℝ)) (b := 2)) (isCompact_singleton (x := (0 : ℝ))) hv hv0
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hv' 0 (hv'0 rfl)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q : ℝ × ℝ, q.1 ∈ Icc (-1 : ℝ) 2 → |q.2| < δ → (s, q) ∈ O :=
    fun s hs q h₁ h₂ => huv ⟨hu0 hs, huv' (a := q) ⟨hu' h₁,
      hball (by simpa [Real.dist_eq] using h₂)⟩⟩
  refine ⟨δ, hδ, fun s hs => ?_⟩
  let M : ℝ × ℝ → ℝ × ℝ := fun q => (1 - s) • q + s • L q
  have hLint : ∀ (k : ℤ) q, L (q + ((k : ℝ), 0)) = L q + ((k : ℝ), 0) := fun k q => by
    have hp : Periodic (fun q => L q - q) ((1 : ℝ), (0 : ℝ)) := fun q => by
      show L (q + (1, 0)) - (q + (1, 0)) = L q - q
      rw [hper, add_sub_add_right_eq_sub]
    have := hp.zsmul k q
    simp only [Prod.smul_mk, zsmul_eq_mul, mul_one, mul_zero] at this
    rw [sub_eq_iff_eq_add] at this
    rw [this]
    abel
  have hMint : ∀ (k : ℤ) q, M (q + ((k : ℝ), 0)) = M q + ((k : ℝ), 0) := fun k q => by
    simp only [M, hLint]
    module
  have hfloor : ∀ q : ℝ × ℝ, |q.2| < δ →
      (s, q + (((-⌊q.1⌋ : ℤ) : ℝ), 0)) ∈ O ∧ 0 ≤ q.1 + ((-⌊q.1⌋ : ℤ) : ℝ) ∧
        q.1 + ((-⌊q.1⌋ : ℤ) : ℝ) < 1 := fun q hq => by
    have h₁ := Int.fract_nonneg q.1
    have h₂ := Int.fract_lt_one q.1
    rw [Int.fract] at h₁ h₂
    refine ⟨hmem s hs _ ?_ (by simpa using hq), ?_, ?_⟩ <;>
      simp only [Prod.fst_add, Int.cast_neg, mem_Icc] <;> (try constructor) <;> linarith
  refine ⟨fun a ha b hb h => ?_, fun q hq => ?_⟩
  · set k : ℝ := ((-⌊a.1⌋ : ℤ) : ℝ)
    have hM : M (a + (k, 0)) = M (b + (k, 0)) := by rw [hMint, hMint]; exact congrArg (· + _) h
    obtain ⟨haO, ha0, ha1⟩ := hfloor a ha
    set m : ℝ := ((-⌊b.1⌋ : ℤ) : ℝ)
    obtain ⟨hbO', hb0, hb1⟩ := hfloor b hb
    have hbdiff : |(M (b + (m, 0))).1 - (b + (m, 0)).1| < 1 / 2 := hbO'.1.2
    rw [hMint] at hbdiff
    have hadiff : |(M (a + (k, 0))).1 - (a + (k, 0)).1| < 1 / 2 := haO.1.2
    rw [hM, hMint] at hadiff
    simp only [Prod.fst_add, abs_lt] at hbdiff hadiff
    have hbO : (s, b + (k, 0)) ∈ O := hmem s hs _
      ⟨by simp; linarith [hbdiff.1, hadiff.2], by simp; linarith [hbdiff.2, hadiff.1]⟩
      (by simpa using hb)
    have := hWinj haO.1.1 hbO.1.1 (show (s, M (a + (k, 0))) = (s, M (b + (k, 0))) by rw [hM])
    exact add_right_cancel (congrArg Prod.snd this)
  · obtain ⟨hqO, -, -⟩ := hfloor q hq
    show Bijective (fderiv ℝ M q)
    have hd : fderiv ℝ M q = J (s, q + (((-⌊q.1⌋ : ℤ) : ℝ), 0)) := by
      rw [← (hJ s _).fderiv, ← fderiv_comp_add_right]
      show fderiv ℝ M q = fderiv ℝ (fun x => M (x + (((-⌊q.1⌋ : ℤ) : ℝ), 0))) q
      rw [funext (hMint (-⌊q.1⌋)), fderiv_add_const]
    rw [hd]
    have hi := hqO.2
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

end Canon
