/-
The framing number of a single framed circle under isotopy of surface tangles.
-/
import Canon.Homfly.SurfaceSkein
import Canon.Lemmas.Homfly.LinkedPairs
import Canon.Models.LinkingNumber.Framing

/-!
# The framing of a circle under isotopy

A closed component of a framed tangle in a thickened surface is a framed closed curve of period
`2π`. Two framed closed curves with the same framed points have the same framing number, so the
framing number of a tangle that is a single circle depends only on its isotopy class.

## Main results

* `Homfly.framing_eq_of_framedPoints`: the framing number depends only on the framed points.
* `Homfly.framing_eq_of_isotopic`: isotopic single circles have the same framing number.
-/

noncomputable section

namespace Homfly

open Set Function Linking.Framing
open scoped ContDiff

/-- Framed closed curves with equal curve and field have equal framing numbers. -/
theorem framing_congr {A B : FramedCurve} (hf : A.f = B.f) (hν : A.ν = B.ν) :
    A.framing = B.framing := by
  cases A; cases B; cases hf; cases hν; rfl

/-- If every framed point of `C` is a framed point of `C'`, then the two curves have the same
framing number. -/
theorem framing_eq_of_framedPoints (C C' : FramedCurve)
    (h : ∀ t, ∃ t' a e b : ℝ, 0 < a ∧ 0 < e ∧ C.f t = C'.f t' ∧
      deriv C.f t = a • deriv C'.f t' ∧ C.ν t = e • C'.ν t' + b • deriv C'.f t') :
    C.framing = C'.framing := by
  have eC := periodic_arg C.f_periodic
  have eD := periodic_arg C'.f_periodic
  have hinj : ∀ K : FramedCurve, Injective fun z : Circle => K.f (Complex.arg (z : ℂ)) :=
    fun K z w e => by
      obtain ⟨m, hm⟩ := K.f_inj _ _ e
      rw [← Circle.exp_arg z, ← Circle.exp_arg w, Circle.exp_eq_exp]
      exact ⟨m, hm⟩
  obtain ⟨θ, hθ, hθp, hθe⟩ := CurveReparam.exists_reparam
    (C := fun z => C.f (Complex.arg (z : ℂ))) (D := fun z => C'.f (Complex.arg (z : ℂ)))
    (by simpa only [eC] using C.f_contDiff) (by simpa only [eD] using C'.f_contDiff)
    (by simpa only [eD] using C'.deriv_ne_zero) (hinj C) (hinj C') (fun t => by
      obtain ⟨t', a, e, b, ha, -, h1, h2, -⟩ := h t
      refine ⟨t', ?_⟩
      simp only [eC, eD]
      refine Prod.ext h1 ?_
      show ‖deriv C.f t‖⁻¹ • deriv C.f t = ‖deriv C'.f t'‖⁻¹ • deriv C'.f t'
      rw [h2, norm_smul, Real.norm_of_nonneg ha.le, smul_smul]
      congr 1
      field_simp)
  simp only [eC, eD] at hθe
  have hd : ∀ t, deriv C.f t = deriv θ t • deriv C'.f (θ t) := fun t => by
    rw [funext hθe]
    exact (((C'.f_contDiff.differentiable (by simp)) _).hasDerivAt.scomp t
      ((hθ.differentiable (by simp)) t).hasDerivAt).deriv
  have key : ∀ t, ∃ a e b : ℝ, 0 < a ∧ 0 < e ∧ deriv θ t = a ∧
      C.ν t = e • C'.ν (θ t) + b • deriv C'.f (θ t) := by
    intro t
    obtain ⟨t', a, e, b, ha, he, h1, h2, h3⟩ := h t
    obtain ⟨m, hm⟩ := C'.f_inj t' (θ t) (h1.symm.trans (hθe t))
    have hdp : deriv C'.f t' = deriv C'.f (θ t) := by
      have := deriv_comp_add_const (f := C'.f) ((m : ℝ) * (2 * Real.pi)) (θ t)
      rw [funext fun x => C'.f_periodic.int_mul m x, ← hm] at this
      exact this.symm
    have hνp : C'.ν t' = C'.ν (θ t) := by rw [hm]; exact C'.ν_periodic.int_mul m (θ t)
    refine ⟨a, e, b, ha, he, ?_, by rw [h3, hdp, hνp]⟩
    exact smul_left_injective ℝ (C'.deriv_ne_zero (θ t)) ((hd t).symm.trans (h2.trans (by rw [hdp])))
  let s : ℝ → ℝ := Real.smoothTransition
  have hs : ∀ τ, 0 ≤ s τ ∧ s τ ≤ 1 := fun τ =>
    ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
  have hsc : ContDiff ℝ ∞ fun p : ℝ × ℝ => s p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hθν : Periodic (fun t => C'.ν (θ t)) (2 * Real.pi) := fun t => by
    simp only [hθp, C'.ν_periodic (θ t)]
  have hνp1 : ∀ τ, Periodic (fun t => (1 - s τ) • C.ν t + s τ • C'.ν (θ t)) (2 * Real.pi) :=
    fun τ t => by simp only [C.ν_periodic t, hθν t]
  let G : ℝ → FramedCurve := fun τ =>
    { f := C.f
      ν := fun t => (1 - s τ) • C.ν t + s τ • C'.ν (θ t)
      f_contDiff := C.f_contDiff
      ν_contDiff := (C.ν_contDiff.const_smul _).add ((C'.ν_contDiff.comp hθ).const_smul _)
      f_periodic := C.f_periodic
      ν_periodic := hνp1 τ
      f_inj := C.f_inj
      deriv_ne_zero := C.deriv_ne_zero
      ν_ne := fun t c hc => by
        obtain ⟨a, e, b, ha, he, hθa, hν⟩ := key t
        rw [hd, hθa, hν] at hc
        have hk : 0 < (1 - s τ) * e + s τ := by
          rcases (hs τ).1.lt_or_eq with h0 | h0
          · nlinarith [mul_nonneg (sub_nonneg.2 (hs τ).2) he.le]
          · rw [← h0]; simpa using he
        refine C'.ν_ne (θ t) (((1 - s τ) * e + s τ)⁻¹ * (c * a - (1 - s τ) * b)) ?_
        calc C'.ν (θ t) = ((1 - s τ) * e + s τ)⁻¹ • (((1 - s τ) • (e • C'.ν (θ t) +
              b • deriv C'.f (θ t)) + s τ • C'.ν (θ t)) -
              ((1 - s τ) * b) • deriv C'.f (θ t)) := by
              rw [eq_inv_smul_iff₀ hk.ne']; module
          _ = _ := by rw [hc]; module }
  have hg := FramedCurve.framing_eq_of_family G (C.f_contDiff.comp contDiff_snd)
    (((contDiff_const.sub hsc).smul (C.ν_contDiff.comp contDiff_snd)).add
      (hsc.smul ((C'.ν_contDiff.comp hθ).comp contDiff_snd)))
  let ψ : ℝ → ℝ → ℝ := fun τ t => (1 - s τ) * θ t + s τ * t
  have hψd : ∀ τ t, HasDerivAt (ψ τ) ((1 - s τ) * deriv θ t + s τ) t := fun τ t => by
    have h1 := (((hθ.differentiable (by simp)) t).hasDerivAt.const_mul (1 - s τ)).add
      ((hasDerivAt_id' t).const_mul (s τ))
    rw [mul_one] at h1
    exact h1
  have hψpos : ∀ τ t, 0 < (1 - s τ) * deriv θ t + s τ := fun τ t => by
    obtain ⟨a, e, b, ha, -, hθa, -⟩ := key t
    rw [hθa]
    rcases (hs τ).1.lt_or_eq with h0 | h0
    · nlinarith [mul_nonneg (sub_nonneg.2 (hs τ).2) ha.le]
    · rw [← h0]; simpa using ha
  have hψp : ∀ τ t, ψ τ (t + 2 * Real.pi) = ψ τ t + 2 * Real.pi := fun τ t => by
    simp only [ψ, hθp]; ring
  have hψi : ∀ τ (m : ℤ) t, ψ τ (t + m * (2 * Real.pi)) = ψ τ t + m * (2 * Real.pi) := by
    intro τ m t
    have hp : Periodic (fun x => ψ τ x - x) (2 * Real.pi) := fun x => by
      simp only [hψp]; ring
    have := hp.int_mul m t
    linarith
  have hψc : ∀ τ, ContDiff ℝ ∞ (ψ τ) := fun τ =>
    (contDiff_const.mul hθ).add (contDiff_const.mul contDiff_id)
  have hψf : ∀ τ t, HasDerivAt (fun t => C'.f (ψ τ t))
      (((1 - s τ) * deriv θ t + s τ) • deriv C'.f (ψ τ t)) t := fun τ t =>
    ((C'.f_contDiff.differentiable (by simp)) _).hasDerivAt.scomp t (hψd τ t)
  let H : ℝ → FramedCurve := fun τ =>
    { f := fun t => C'.f (ψ τ t)
      ν := fun t => C'.ν (ψ τ t)
      f_contDiff := C'.f_contDiff.comp (hψc τ)
      ν_contDiff := C'.ν_contDiff.comp (hψc τ)
      f_periodic := fun t => by simp only [hψp, C'.f_periodic (ψ τ t)]
      ν_periodic := fun t => by simp only [hψp, C'.ν_periodic (ψ τ t)]
      f_inj := fun x y hxy => by
        obtain ⟨m, hm⟩ := C'.f_inj _ _ hxy
        exact ⟨m, (strictMono_of_hasDerivAt_pos (hψd τ) (hψpos τ)).injective
          (hm.trans (hψi τ m y).symm)⟩
      deriv_ne_zero := fun t => by
        rw [(hψf τ t).deriv]
        exact smul_ne_zero (hψpos τ t).ne' (C'.deriv_ne_zero _)
      ν_ne := fun t c => by
        rw [(hψf τ t).deriv, smul_smul]
        exact C'.ν_ne _ _ }
  have hψ2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ψ p.1 p.2 :=
    ((contDiff_const.sub hsc).mul (hθ.comp contDiff_snd)).add (hsc.mul contDiff_snd)
  have hh := FramedCurve.framing_eq_of_family H (C'.f_contDiff.comp hψ2) (C'.ν_contDiff.comp hψ2)
  calc C.framing = (G 0).framing := framing_congr rfl (funext fun t => by simp [G, s])
    _ = (G 1).framing := hg
    _ = (H 0).framing := framing_congr (funext fun t => by simp [G, H, ψ, s, hθe t])
        (funext fun t => by simp [G, H, ψ, s])
    _ = (H 1).framing := hh
    _ = C'.framing := framing_congr (funext fun t => by simp [H, ψ, s])
        (funext fun t => by simp [H, ψ, s])

variable {F Qin Qout : Set ℂ} {L : FramedCurves}

/-- The velocity of a closed curve of period `1` rescaled to the period `2π`. -/
theorem hasDerivAt_rescale {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) (t : ℝ) :
    HasDerivAt (fun t => γ (t / (2 * Real.pi)))
      ((2 * Real.pi)⁻¹ • deriv γ (t / (2 * Real.pi))) t :=
  ((hγ.differentiable (by simp)) _).hasDerivAt.scomp t
    (by simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const (2 * Real.pi))

/-- The closed curve `j` of a surface tangle as a framed closed curve of period `2π`. -/
def circleCurve (hL : IsSurfaceTangle F Qin Qout L) (j : Fin L.2.1) : FramedCurve where
  f t := (L.2.2.2 j).1 (t / (2 * Real.pi))
  ν t := (L.2.2.2 j).2 (t / (2 * Real.pi))
  f_contDiff := (hL.2.1 j).1.comp (contDiff_id.div_const _)
  ν_contDiff := (hL.2.1 j).2.1.comp (contDiff_id.div_const _)
  f_periodic t := by simp only [add_div, div_self Real.two_pi_pos.ne', (hL.2.1 j).2.2.1 _]
  ν_periodic t := by simp only [add_div, div_self Real.two_pi_pos.ne', (hL.2.1 j).2.2.2.1 _]
  f_inj a b h := by
    have e : ∀ u, (L.2.2.2 j).1 (Int.fract u) = (L.2.2.2 j).1 u := fun u => by
      rw [Int.fract]
      simpa using ((hL.2.1 j).2.2.1).sub_int_mul_eq (x := u) ⌊u⌋
    obtain ⟨-, hst⟩ := hL.2.2.2.1 j j _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ((e _).trans (h.trans (e _).symm))
    obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 hst
    refine ⟨m, ?_⟩
    field_simp at hm
    linarith
  deriv_ne_zero t := by
    rw [(hasDerivAt_rescale (hL.2.1 j).1 t).deriv]
    exact smul_ne_zero (inv_ne_zero Real.two_pi_pos.ne') ((hL.2.1 j).2.2.2.2 _).1
  ν_ne t c := by
    rw [(hasDerivAt_rescale (hL.2.1 j).1 t).deriv, smul_smul]
    exact ((hL.2.1 j).2.2.2.2 _).2 _

/-- A surface tangle without marked points has no arcs. -/
theorem isEmpty_arcs (hL : IsSurfaceTangle F ∅ ∅ L) : IsEmpty (Fin L.1) :=
  ⟨fun i => by
    simpa using hL.2.2.2.2.2.2.2.1.subset (mem_range_self (f := fun i => (L.2.2.1 i).1 0) i)⟩

/-- If the framed points of a circle of `L` are framed points of the single circle `k` of a
tangle without marked points, then the two circles have the same framing number. -/
theorem framing_eq_of_subset {K : FramedCurves} (hL : IsSurfaceTangle F Qin Qout L)
    (hK : IsSurfaceTangle F ∅ ∅ K) [Subsingleton (Fin K.2.1)] (j : Fin L.2.1) (k : Fin K.2.1)
    (h : L.points ⊆ K.points) : (circleCurve hL j).framing = (circleCurve hK k).framing := by
  refine framing_eq_of_framedPoints _ _ fun t => ?_
  have hmem := h (Or.inr (mem_iUnion.2
    ⟨j, t / (2 * Real.pi), mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩))
  rcases hmem with hmem | hmem
  · exact ((isEmpty_arcs hK).false (mem_iUnion.1 hmem).choose).elim
  obtain ⟨k', u, -, a, e, b, ha, he, hq⟩ := mem_iUnion.1 hmem
  rw [Subsingleton.elim k' k] at hq
  simp only [Prod.mk.injEq, one_smul, zero_smul, add_zero] at hq
  obtain ⟨h1, h2, h3⟩ := hq
  have hu : u * (2 * Real.pi) / (2 * Real.pi) = u := mul_div_cancel_right₀ u Real.two_pi_pos.ne'
  refine ⟨u * (2 * Real.pi), a, e, b * (2 * Real.pi), ha, he, ?_, ?_, ?_⟩
  · simpa [circleCurve, hu] using h1
  · show deriv (fun t => (L.2.2.2 j).1 (t / (2 * Real.pi))) t =
      a • deriv (fun t => (K.2.2.2 k).1 (t / (2 * Real.pi))) (u * (2 * Real.pi))
    rw [(hasDerivAt_rescale (hL.2.1 j).1 t).deriv, (hasDerivAt_rescale (hK.2.1 k).1 _).deriv, hu,
      h2, smul_comm]
  · show (L.2.2.2 j).2 (t / (2 * Real.pi)) = e • (K.2.2.2 k).2 (u * (2 * Real.pi) / (2 * Real.pi)) +
      (b * (2 * Real.pi)) • deriv (fun t => (K.2.2.2 k).1 (t / (2 * Real.pi))) (u * (2 * Real.pi))
    rw [(hasDerivAt_rescale (hK.2.1 k).1 _).deriv, hu, h3, smul_smul,
      mul_inv_cancel_right₀ Real.two_pi_pos.ne']

/-- Isotopic tangles that are single circles have the same framing number. -/
theorem framing_eq_of_isotopic {L L' : {L // IsSurfaceTangle F ∅ ∅ L}}
    [Subsingleton (Fin L.1.2.1)] [Subsingleton (Fin L'.1.2.1)] (k : Fin L.1.2.1)
    (k' : Fin L'.1.2.1) (h : FramedCurves.Isotopic _ L L') :
    (circleCurve L.2 k).framing = (circleCurve L'.2 k').framing := by
  obtain ⟨m, n, a, af, c, cf, -, hc, hadm, h0, h1⟩ := h
  have hu : ∀ τ : ℝ, Real.smoothTransition τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
  have hne : Nonempty (Fin n) := by
    have hmem := h0.symm.subset (Or.inr (mem_iUnion.2
      ⟨k, 0, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩))
    rcases hmem with hmem | hmem
    · exact ((isEmpty_arcs (hadm 0 (by simp))).false (mem_iUnion.1 hmem).choose).elim
    · exact ⟨(mem_iUnion.1 hmem).choose⟩
  obtain ⟨j⟩ := hne
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2 / (2 * Real.pi)) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk (contDiff_snd.div_const _)
  have hfam := FramedCurve.framing_eq_of_family (fun τ => circleCurve (hadm _ (hu τ)) j)
    ((hc j).1.comp hs) ((hc j).2.comp hs)
  rw [← framing_eq_of_subset (hadm 0 (by simp)) L.2 j k h0.subset,
    ← framing_eq_of_subset (hadm 1 (by simp)) L'.2 j k' h1.subset]
  refine Eq.trans (framing_congr (funext fun t => ?_) (funext fun t => ?_))
    (hfam.trans (framing_congr (funext fun t => ?_) (funext fun t => ?_))) <;> simp [circleCurve]

end Homfly

end
