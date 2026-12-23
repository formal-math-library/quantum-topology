/-
Closing bands outside a wall cylinder of space.
-/
import Canon.Lemmas.Analysis.ClosingFlat
import Canon.Lemmas.Analysis.ClosingCylinder
import Canon.Lemmas.Analysis.MorseLemma
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Closing bands outside a wall cylinder

Finitely many pairs of germs of bands in the Euclidean space cross the wall cylinder
`x ^ 2 + y ^ 2 = ρ₁ ^ 2` outwards, at points with pairwise distinct horizontal parts.  Then the
two germs of each pair are the two ends of a band outside the wall
(`Skein.RelFibred.exists_closing_bands`): the bands are smooth, they agree with the germs near
the ports, they are immersed along their centre lines, and the centre lines are embedded,
pairwise disjoint, and outside the wall except for their end points.

This closes the strands of a system of bands over a chart disc: in a fibre chart the strands
leave the wall cylinder through the ports, and the closing bands turn them into closed bands
without changing them inside the wall.

The proof passes to cylindrical coordinates (`Canon.Lemmas.Analysis.ClosingCylinder`), in which
the wall is a plane, and closes the germs there (`ClosingBand.exists_closing`).
-/

open Set Function Filter
open scoped ContDiff Topology Real InnerProductSpace

noncomputable section

namespace Skein.RelFibred

open ClosingBand

/-- **Closing bands outside a wall cylinder.**  For every `k` let `h k false` and `h k true`
be germs of bands at `(0, 0)`, smooth on a square about `(0, 0)`, whose centre lines
`s ↦ h k β (s, 0)` cross the cylinder of radius `ρ₁` about the vertical axis at `s = 0`, outwards,
at points with pairwise distinct horizontal parts, and which are immersed there.  Then there are
smooth bands `C k` that agree with `h k false` near `(0, 0)` and with `h k true`, run backwards,
near `(1, 0)`, are immersed along their centre lines `s ↦ C k (s, 0)`, `s ∈ [0, 1]`, and whose
centre lines are embedded, pairwise disjoint, and outside the cylinder for `0 < s < 1`. -/
theorem exists_closing_bands {K : ℕ} {ρ₁ ε : ℝ} (hρ₁ : 0 < ρ₁) (hε : 0 < ε)
    (h : Fin K → Bool → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (hsm : ∀ k β, ContDiffOn ℝ ∞ (h k β) (Ioo (-ε) ε ×ˢ Ioo (-ε) ε))
    (hwall : ∀ k β, ‖(!₂[h k β (0, 0) 0, h k β (0, 0) 1] : EuclideanSpace ℝ (Fin 2))‖ = ρ₁)
    (hout : ∀ k β, 0 < ⟪(!₂[h k β (0, 0) 0, h k β (0, 0) 1] : EuclideanSpace ℝ (Fin 2)),
      !₂[fderiv ℝ (h k β) (0, 0) (1, 0) 0, fderiv ℝ (h k β) (0, 0) (1, 0) 1]⟫_ℝ)
    (himm : ∀ k β, Injective (fderiv ℝ (h k β) (0, 0)))
    (hne : ∀ k β k' β', (!₂[h k β (0, 0) 0, h k β (0, 0) 1] : EuclideanSpace ℝ (Fin 2)) =
      !₂[h k' β' (0, 0) 0, h k' β' (0, 0) 1] → k = k' ∧ β = β') :
    ∃ (C : Fin K → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (η : ℝ), 0 < η ∧ η ≤ ε ∧
      (∀ k, ContDiff ℝ ∞ (C k)) ∧
      (∀ k s t, |s| < η → |t| < η → C k (s, t) = h k false (s, t)) ∧
      (∀ k s t, |s - 1| < η → |t| < η → C k (s, t) = h k true (1 - s, t)) ∧
      (∀ k, ∀ s ∈ Icc (0 : ℝ) 1, Injective (fderiv ℝ (C k) (s, 0))) ∧
      (∀ k k', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, C k (s, 0) = C k' (s', 0) →
        k = k' ∧ s = s') ∧
      ∀ k, ∀ s ∈ Ioo (0 : ℝ) 1,
        ρ₁ < ‖(!₂[C k (s, 0) 0, C k (s, 0) 1] : EuclideanSpace ℝ (Fin 2))‖ := by
  -- the angles of the ports
  have hpol : ∀ k β, ∃ θ ∈ Ioc (-π) π, h k β (0, 0) 0 = ρ₁ * Real.cos θ ∧
      h k β (0, 0) 1 = ρ₁ * Real.sin θ := by
    intro k β
    have hz : ‖(⟨h k β (0, 0) 0, h k β (0, 0) 1⟩ : ℂ)‖ = ρ₁ := by
      rw [← hwall k β, EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_eq_sqrt_sq_add_sq]
      simp
    refine ⟨Complex.arg ⟨h k β (0, 0) 0, h k β (0, 0) 1⟩, Complex.arg_mem_Ioc _, ?_, ?_⟩
    · have h1 := Complex.norm_mul_cos_arg (⟨h k β (0, 0) 0, h k β (0, 0) 1⟩ : ℂ)
      rw [hz] at h1
      exact h1.symm
    · have h1 := Complex.norm_mul_sin_arg (⟨h k β (0, 0) 0, h k β (0, 0) 1⟩ : ℂ)
      rw [hz] at h1
      exact h1.symm
  choose θ hθmem hθ0 hθ1 using hpol
  -- an interval of length `2 * π` containing them
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ k β, -π + δ < θ k β := by
    rcases isEmpty_or_nonempty (Fin K × Bool) with hι | hι
    · exact ⟨1, one_pos, fun k β => (hι.false (k, β)).elim⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun p : Fin K × Bool => θ p.1 p.2
      have h0 := (hθmem i₀.1 i₀.2).1
      refine ⟨(θ i₀.1 i₀.2 + π) / 2, by linarith, fun k β => ?_⟩
      have h1 := hi₀ (k, β)
      simp only at h1
      linarith
  -- the germs in cylindrical coordinates
  have key : ∀ k β, ∃ H : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ H ∧ (H (0, 0)).1 = ρ₁ ∧
      0 < (fderiv ℝ H (0, 0) (1, 0)).1 ∧ Injective (fderiv ℝ H (0, 0)) ∧
      (H (0, 0)).2.1 = θ k β ∧ ∀ᶠ q in 𝓝 ((0, 0) : ℝ × ℝ), cyl (H q) = h k β q := by
    intro k β
    have hcs := Real.cos_sq_add_sin_sq (θ k β)
    have hu0 : 0 < h k β (0, 0) 0 * Real.cos (θ k β) + h k β (0, 0) 1 * Real.sin (θ k β) := by
      rw [hθ0, hθ1]
      have e : ρ₁ * Real.cos (θ k β) * Real.cos (θ k β) +
          ρ₁ * Real.sin (θ k β) * Real.sin (θ k β) = ρ₁ := by linear_combination ρ₁ * hcs
      rw [e]
      exact hρ₁
    have hopen : IsOpen (Ioo (-ε) ε ×ˢ Ioo (-ε) ε : Set (ℝ × ℝ)) := isOpen_Ioo.prod isOpen_Ioo
    have h00 : ((0, 0) : ℝ × ℝ) ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε :=
      ⟨⟨by simpa using hε, hε⟩, ⟨by simpa using hε, hε⟩⟩
    have hat : ContDiffAt ℝ ∞ (h k β) (0, 0) := (hsm k β).contDiffAt (hopen.mem_nhds h00)
    have hd : DifferentiableAt ℝ (h k β) (0, 0) := hat.differentiableAt (by simp)
    have hc : ∀ i : Fin 3, Continuous fun Q : EuclideanSpace ℝ (Fin 3) => Q i := fun i =>
      (contDiff_euclidean.1 (contDiff_id (n := ∞) (𝕜 := ℝ)) i).continuous
    have ev1 : ∀ᶠ q in 𝓝 ((0, 0) : ℝ × ℝ), ContDiffAt ℝ ∞ (h k β) q := by
      filter_upwards [hopen.mem_nhds h00] with q hq
      exact (hsm k β).contDiffAt (hopen.mem_nhds hq)
    have ev2 : ∀ᶠ q in 𝓝 ((0, 0) : ℝ × ℝ),
        0 < h k β q 0 * Real.cos (θ k β) + h k β q 1 * Real.sin (θ k β) := by
      have hcu : ContinuousAt (fun q => h k β q 0 * Real.cos (θ k β) +
          h k β q 1 * Real.sin (θ k β)) (0, 0) :=
        (((hc 0).continuousAt.comp hat.continuousAt).mul continuousAt_const).add
          (((hc 1).continuousAt.comp hat.continuousAt).mul continuousAt_const)
      exact hcu.eventually (lt_mem_nhds hu0)
    have hG : ∀ᶠ q in 𝓝 ((0, 0) : ℝ × ℝ),
        ContDiffAt ℝ ∞ (fun q => cylInv (θ k β) (h k β q)) q := by
      filter_upwards [ev1, ev2] with q h1 h2
      exact (contDiffAt_cylInv h2).comp q h1
    obtain ⟨H1, hH1, e1⟩ := MorseLemma.exists_contDiff_eventuallyEq
      (g := fun q => (cylInv (θ k β) (h k β q)).1) (hG.mono fun q hq => hq.fst)
    obtain ⟨H2, hH2, e2⟩ := MorseLemma.exists_contDiff_eventuallyEq
      (g := fun q => (cylInv (θ k β) (h k β q)).2.1) (hG.mono fun q hq => hq.snd.fst)
    obtain ⟨H3, hH3, e3⟩ := MorseLemma.exists_contDiff_eventuallyEq
      (g := fun q => (cylInv (θ k β) (h k β q)).2.2) (hG.mono fun q hq => hq.snd.snd)
    have hH : ContDiff ℝ ∞ fun q => (H1 q, H2 q, H3 q) := hH1.prodMk (hH2.prodMk hH3)
    have e : (fun q => (H1 q, H2 q, H3 q)) =ᶠ[𝓝 ((0, 0) : ℝ × ℝ)]
        fun q => cylInv (θ k β) (h k β q) := by
      filter_upwards [e1, e2, e3] with q h1 h2 h3
      exact Prod.ext h1 (Prod.ext h2 h3)
    have hcyl : ∀ᶠ q in 𝓝 ((0, 0) : ℝ × ℝ), cyl (H1 q, H2 q, H3 q) = h k β q := by
      filter_upwards [e, ev2] with q hq h2
      rw [hq]
      exact cyl_cylInv h2
    have hsq : h k β (0, 0) 0 ^ 2 + h k β (0, 0) 1 ^ 2 = ρ₁ ^ 2 := by
      rw [hθ0, hθ1]
      linear_combination ρ₁ ^ 2 * hcs
    have hrad : √(h k β (0, 0) 0 ^ 2 + h k β (0, 0) 1 ^ 2) = ρ₁ := by
      rw [hsq, Real.sqrt_sq hρ₁.le]
    refine ⟨fun q => (H1 q, H2 q, H3 q), hH, ?_, ?_, ?_, ?_, hcyl⟩
    · have h0 := congrArg Prod.fst e.self_of_nhds
      exact h0.trans hrad
    · -- the derivative of the radius along the centre line
      have hin : HasDerivAt (fun s : ℝ => ((s, 0) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      have hγ : HasDerivAt (fun s : ℝ => h k β (s, 0)) (fderiv ℝ (h k β) (0, 0) (1, 0)) 0 :=
        HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((s, 0) : ℝ × ℝ)) 0 hd.hasFDerivAt hin
      have hγ0 : HasDerivAt (fun s : ℝ => h k β (s, 0) 0)
          (fderiv ℝ (h k β) (0, 0) (1, 0) 0) 0 :=
        (EuclideanSpace.proj (0 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ
      have hγ1 : HasDerivAt (fun s : ℝ => h k β (s, 0) 1)
          (fderiv ℝ (h k β) (0, 0) (1, 0) 1) 0 :=
        (EuclideanSpace.proj (1 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ
      have hN := ((hγ0.pow 2).add (hγ1.pow 2)).sqrt (by
        change h k β (0, 0) 0 ^ 2 + h k β (0, 0) 1 ^ 2 ≠ 0
        rw [hsq]
        positivity)
      have hH1' := hasDerivAt_fst_comp (hasDerivAt_core hH 0)
      have heq : (fun s : ℝ => H1 (s, 0)) =ᶠ[𝓝 0]
          fun s => √(h k β (s, 0) 0 ^ 2 + h k β (s, 0) 1 ^ 2) :=
        (by fun_prop : Continuous fun s : ℝ => ((s, 0) : ℝ × ℝ)).continuousAt.eventually e1
      have huniq := hH1'.unique (hN.congr_of_eventuallyEq heq)
      have ho := hout k β
      rw [PiLp.inner_apply, Fin.sum_univ_two] at ho
      simp only [Fin.isValue, Matrix.cons_val_zero, RCLike.inner_apply, conj_trivial,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at ho
      rw [show (fderiv ℝ (fun q => (H1 q, H2 q, H3 q)) (0, 0) (1, 0)).1 = _ from huniq]
      refine div_pos ?_ ?_
      · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
        linarith
      · change 0 < 2 * √(h k β (0, 0) 0 ^ 2 + h k β (0, 0) 1 ^ 2)
        rw [hrad]
        positivity
    · refine injective_fderiv_of_comp (P := cyl) (contDiff_cyl.differentiable (by simp) _)
        (hH.differentiable (by simp) _) ?_
      have e' : cyl ∘ (fun q => (H1 q, H2 q, H3 q)) =ᶠ[𝓝 ((0, 0) : ℝ × ℝ)] h k β := hcyl
      rw [e'.fderiv_eq]
      exact himm k β
    · have h0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e.self_of_nhds
      simp only [cylInv] at h0
      change H2 (0, 0) = θ k β
      rw [h0, hθ0, hθ1]
      have e0 : ρ₁ * Real.sin (θ k β) * Real.cos (θ k β) -
          ρ₁ * Real.cos (θ k β) * Real.sin (θ k β) = 0 := by ring
      rw [e0, zero_div, Real.arctan_zero, add_zero]
  choose H hH hHwall hHout hHimm hHθ hHcyl using key
  obtain ⟨Cf, η₀, hη₀, hCf, hCf0, hCf1, hCfimm, hCfemb, hCfx, hCfy⟩ :=
    exists_closing (x₀ := ρ₁) (lo := -π + δ) (hi := π + δ) H hH hHwall hHout hHimm
      (fun k β k' β' he => by
        rw [hHθ, hHθ] at he
        exact hne k β k' β' (by rw [hθ0, hθ1, hθ0, hθ1, he]))
      (fun k β => by
        rw [hHθ]
        exact ⟨hδ' k β, by linarith [(hθmem k β).2]⟩)
  -- a common neighbourhood of the ports in which the germs are in cylindrical coordinates
  have hev : ∀ᶠ q in 𝓝 ((0, 0) : ℝ × ℝ), ∀ k β, cyl (H k β q) = h k β q :=
    eventually_all.2 fun k => eventually_all.2 fun β => hHcyl k β
  obtain ⟨ε', hε', hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hball' : ∀ s t : ℝ, |s| < ε' → |t| < ε' → ∀ k β, cyl (H k β (s, t)) = h k β (s, t) := by
    intro s t hs ht
    refine hball ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact max_lt hs ht
  -- the radius along the centre lines
  have hrad : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ρ₁ ≤ (Cf k (s, 0)).1 := by
    intro k s hs
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0, hCf0 k 0 0 hη₀.le, hHwall]
    · rcases hs.2.eq_or_lt with h1 | h1
      · rw [h1, hCf1 k 1 0 (by linarith), sub_self, hHwall]
      · exact (hCfx k s ⟨h0, h1⟩).le
  refine ⟨fun k q => cyl (Cf k q), min η₀ (min ε ε'), lt_min hη₀ (lt_min hε hε'),
    (min_le_right _ _).trans (min_le_left _ _), fun k => contDiff_cyl.comp (hCf k),
    fun k s t hs ht => ?_, fun k s t hs ht => ?_, fun k s hs => ?_,
    fun k k' s hs s' hs' he => ?_, fun k s hs => ?_⟩
  · have hs' : |s| < ε' := hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have ht' : |t| < ε' := ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    change cyl (Cf k (s, t)) = h k false (s, t)
    rw [hCf0 k s t ((le_abs_self s).trans (hs.le.trans (min_le_left _ _)))]
    exact hball' s t hs' ht' k false
  · have hs' : |1 - s| < ε' := by
      rw [abs_sub_comm]
      exact hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have ht' : |t| < ε' := ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    change cyl (Cf k (s, t)) = h k true (1 - s, t)
    rw [hCf1 k s t (by linarith [(abs_lt.1 hs).1, min_le_left η₀ (min ε ε')])]
    exact hball' (1 - s) t hs' ht' k true
  · have hx : 0 < (Cf k (s, 0)).1 := hρ₁.trans_le (hrad k s hs)
    change Injective (fderiv ℝ (cyl ∘ Cf k) (s, 0))
    rw [fderiv_comp _ (contDiff_cyl.differentiable (by simp) _)
      ((hCf k).differentiable (by simp) _)]
    exact (injective_fderiv_cyl hx).comp (hCfimm k s hs)
  · have hx : 0 < (Cf k (s, 0)).1 := hρ₁.trans_le (hrad k s hs)
    have hx' : 0 < (Cf k' (s', 0)).1 := hρ₁.trans_le (hrad k' s' hs')
    have hy := hCfy k s hs
    have hy' := hCfy k' s' hs'
    have hyy : |(Cf k (s, 0)).2.1 - (Cf k' (s', 0)).2.1| < 2 * π := by
      rw [abs_lt]
      constructor <;> linarith [hy.1, hy.2, hy'.1, hy'.2]
    exact hCfemb k k' s hs s' hs' (cyl_inj hx hx' hyy he)
  · change ρ₁ < ‖(!₂[cyl (Cf k (s, 0)) 0, cyl (Cf k (s, 0)) 1] : EuclideanSpace ℝ (Fin 2))‖
    rw [norm_cyl, abs_of_pos (hρ₁.trans (hCfx k s hs))]
    exact hCfx k s hs

end Skein.RelFibred
