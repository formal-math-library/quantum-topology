/-
Two parametrisations of one embedded arc differ by a smooth increasing change of parameter.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Changes of parameter of an embedded arc

Let two embeddings of `[-1, 1]` in a manifold have the same image and the same
starting point.  They differ by a change of parameter which is the restriction of a smooth
function on the line, with positive derivative on `[-1, 1]` and fixed ends.

## Main results

* `Manifold.exists_reparam_of_image_eq`: the change of parameter.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] in
/-- A function smooth on a compact interval agrees there with one smooth on the line. -/
private theorem exists_contDiff_eqOn_Icc {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ EqOn g f (Icc a b) := by
  obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
    (P := ℝ) (V := ℝ) convex_univ (by rw [interior_univ]; exact univ_nonempty) isClosed_univ hab
    (f := fun q => f q.2) (hf.comp contDiff_snd.contDiffOn fun q hq => hq.2)
  rw [univ_prod_univ, contDiffOn_univ] at hg
  exact ⟨fun t => g (0, t), hg.comp (contDiff_const.prodMk contDiff_id),
    fun t ht => hgf 0 trivial t ht⟩

/-- Along an immersed arc some smooth function on the manifold has non-vanishing derivative at a
given parameter. -/
private theorem exists_fun_derivWithin_ne_zero {γ : ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc (-1) 1))
    (hd : ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc (-1) 1) t ≠ 0)
    {r₀ : ℝ} (hr : r₀ ∈ Icc (-1 : ℝ) 1) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ derivWithin (f ∘ γ) (Icc (-1) 1) r₀ ≠ 0 := by
  have hu : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) r₀ := uniqueDiffOn_Icc (by norm_num) r₀ hr
  set x₀ := γ r₀ with hx₀
  set e := extChartAt I x₀ with he
  have heD : MDifferentiableAt I 𝓘(ℝ, E) e x₀ :=
    mdifferentiableAt_extChartAt (mem_chart_source H x₀)
  have hw : mfderiv I 𝓘(ℝ, E) e x₀ (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc (-1) 1) r₀ (1 : ℝ)) ≠ 0 := by
    intro h
    refine hd r₀ hr (ContinuousLinearMap.ext_ring ?_)
    exact (isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source x₀)).injective
      (h.trans (map_zero _).symm)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : E →L[ℝ] ℝ,
      ℓ (mfderiv I 𝓘(ℝ, E) e x₀ (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc (-1) 1) r₀ (1 : ℝ))) ≠ 0 :=
    SeparatingDual.exists_ne_zero (R := ℝ) (V := E) hw
  let φ : SmoothBumpFunction I x₀ := Classical.arbitrary _
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => φ x • ℓ (e x) :=
    φ.contMDiff_smul (ℓ.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt (n := ∞)))
  refine ⟨_, hf, ?_⟩
  have hev : (fun x => φ x • ℓ (e x)) =ᶠ[𝓝 x₀] fun x => ℓ (e x) := by
    filter_upwards [φ.eventuallyEq_one] with x hx
    rw [hx]
    exact one_smul ℝ _
  have hγ' : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Icc (-1) 1) r₀ :=
    (hγ r₀ hr).mdifferentiableWithinAt (by simp)
  have hcomp := mfderiv_comp_mfderivWithin r₀
    ((hf.mdifferentiableAt (by simp) : MDifferentiableAt I 𝓘(ℝ, ℝ) _ (γ r₀))) hγ'
    hu.uniqueMDiffWithinAt
  have hℓe : mfderiv I 𝓘(ℝ, ℝ) (fun x => ℓ (e x)) x₀ = ℓ.comp (mfderiv I 𝓘(ℝ, E) e x₀) := by
    have h := mfderiv_comp x₀ (g := (ℓ : E → ℝ)) ℓ.differentiableAt.mdifferentiableAt heD
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
    exact h
  rw [mfderivWithin_eq_fderivWithin, ← hx₀, hev.mfderiv_eq, hℓe] at hcomp
  rw [← fderivWithin_derivWithin]
  exact fun h => hℓ ((DFunLike.congr_fun hcomp (1 : ℝ)).symm.trans h)

/-- **Changes of parameter of an embedded arc.** Two embeddings of `[-1, 1]` with the same image
and the same starting point differ by a smooth change of parameter with positive derivative. -/
theorem exists_reparam_of_image_eq {γ γ' : ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc (-1) 1))
    (hd : ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc (-1) 1) t ≠ 0)
    (hi : InjOn γ (Icc (-1) 1)) (hγ' : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ' (Icc (-1) 1))
    (hd' : ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I γ' (Icc (-1) 1) t ≠ 0)
    (hi' : InjOn γ' (Icc (-1) 1)) (him : γ '' Icc (-1) 1 = γ' '' Icc (-1) 1)
    (hstart : γ (-1) = γ' (-1)) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t ∈ Icc (-1 : ℝ) 1, 0 < deriv ψ t) ∧ ψ (-1) = -1 ∧
      ψ 1 = 1 ∧ ∀ t ∈ Icc (-1 : ℝ) 1, γ t = γ' (ψ t) := by
  set J := Icc (-1 : ℝ) 1 with hJ
  have hlt : (-1 : ℝ) < 1 := by norm_num
  have hm : (-1 : ℝ) ∈ J := left_mem_Icc.2 hlt.le
  have hp : (1 : ℝ) ∈ J := right_mem_Icc.2 hlt.le
  -- the change of parameter, on the interval
  set ψ := invFunOn γ' J ∘ γ with hψ
  have hψmem : MapsTo ψ J J := fun t ht => invFunOn_mem (him.subset (mem_image_of_mem γ ht))
  have hψeq : ∀ t ∈ J, γ' (ψ t) = γ t :=
      fun t ht => invFunOn_eq (him.subset (mem_image_of_mem γ ht))
  have hψcont : ContinuousOn ψ J := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨J ∩ γ ⁻¹' (γ' '' (J ∩ C)), ?_, ?_⟩
    · exact hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
        (((isCompact_Icc.inter_right hC).image_of_continuousOn
          (hγ'.continuousOn.mono inter_subset_left)).isClosed)
    · ext t
      constructor
      · rintro ⟨htC, ht⟩
        exact ⟨⟨ht, ψ t, ⟨hψmem ht, htC⟩, hψeq t ht⟩, ht⟩
      · rintro ⟨⟨-, r, ⟨hrJ, hrC⟩, hrt⟩, ht⟩
        refine ⟨?_, ht⟩
        show ψ t ∈ C
        rwa [hi' (hψmem ht) hrJ ((hψeq t ht).trans hrt.symm)]
  have hψm : ψ (-1) = -1 := hi' (hψmem hm) hm ((hψeq _ hm).trans hstart)
  have hψinj : InjOn ψ J := fun t ht s hs h =>
    hi ht hs ((hψeq t ht).symm.trans ((congrArg γ' h).trans (hψeq s hs)))
  have hψmono : StrictMonoOn ψ J :=
    hψcont.strictMonoOn_of_injOn_Icc hlt.le (hψm.le.trans (hψmem hp).1) hψinj
  have hψp : ψ 1 = 1 := by
    obtain ⟨t, ht, htp⟩ : γ' 1 ∈ γ '' J := him.symm.subset (mem_image_of_mem γ' hp)
    have h : ψ t = 1 := hi' (hψmem ht) hp ((hψeq t ht).trans htp)
    exact le_antisymm (hψmem hp).2 (h.symm.le.trans (hψmono.monotoneOn ht hp ht.2))
  -- it is smooth, by the inverse function theorem on a smooth function of the manifold
  have hψsmooth : ContDiffOn ℝ ∞ ψ J := by
    intro t₀ ht₀
    obtain ⟨f, hf, hf'⟩ := exists_fun_derivWithin_ne_zero hγ' hd' (hψmem ht₀)
    obtain ⟨g, hg, hge⟩ := exists_contDiff_eqOn_Icc hlt (hf.comp_contMDiffOn hγ').contDiffOn
    have hg' : deriv g (ψ t₀) ≠ 0 := by
      rw [← (hg.differentiable (by simp) _).derivWithin (uniqueDiffOn_Icc hlt _ (hψmem ht₀))]
      rwa [derivWithin_congr hge (hge (hψmem ht₀))]
    have hgd := (hg.differentiable (by simp) (ψ t₀)).hasDerivAt.hasFDerivAt_equiv hg'
    have hinv := hg.contDiffAt.hasStrictFDerivAt' hgd (by simp)
    have hleft : ∀ᶠ t in 𝓝[J] t₀, hinv.localInverse _ _ _ (g (ψ t)) = ψ t :=
      ((hψcont t₀ ht₀).tendsto).eventually hinv.eventually_left_inverse
    refine ((hg.contDiffAt.to_localInverse hgd (by simp)).comp_contDiffWithinAt_of_eq t₀
      ((hf.comp_contMDiffOn hγ).contDiffOn t₀ ht₀) ?_).congr_of_eventuallyEq_of_mem ?_ ht₀
    · rw [hge (hψmem ht₀)]
      exact (congrArg f (hψeq t₀ ht₀)).symm
    · filter_upwards [hleft, self_mem_nhdsWithin] with t ht htJ
      rw [← ht, hge (hψmem htJ)]
      show _ = hg.contDiffAt.localInverse hgd (by simp) (f (γ t))
      rw [← hψeq t htJ]
      rfl
  -- its derivative does not vanish, as that of `γ` does not
  obtain ⟨Ψ, hΨ, hΨψ⟩ := exists_contDiff_eqOn_Icc hlt hψsmooth
  refine ⟨Ψ, hΨ, fun t ht => ?_, (hΨψ hm).trans hψm, (hΨψ hp).trans hψp,
    fun t ht => by rw [hΨψ ht, hψeq t ht]⟩
  have hu : UniqueDiffWithinAt ℝ J t := uniqueDiffOn_Icc hlt t ht
  rw [← (hΨ.differentiable (by simp) t).derivWithin hu, derivWithin_congr hΨψ (hΨψ ht)]
  refine lt_of_le_of_ne hψmono.monotoneOn.derivWithin_nonneg fun h0 => hd t ht ?_
  have hψd : DifferentiableWithinAt ℝ ψ J t := (hψsmooth t ht).differentiableWithinAt (by simp)
  have hcomp := mfderivWithin_comp t ((hγ' _ (hψmem ht)).mdifferentiableWithinAt (by simp))
    hψd.mdifferentiableWithinAt hψmem hu.uniqueMDiffWithinAt
  rw [mfderivWithin_congr (fun s hs => (hψeq s hs).symm) (hψeq t ht).symm]
  refine hcomp.trans (ContinuousLinearMap.ext_ring ?_)
  show mfderivWithin 𝓘(ℝ, ℝ) I γ' J (ψ t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ψ J t (1 : ℝ)) = 0
  rw [mfderivWithin_eq_fderivWithin]
  show mfderivWithin 𝓘(ℝ, ℝ) I γ' J (ψ t) (derivWithin ψ J t) = 0
  exact (congrArg _ h0.symm).trans (map_zero _)

end Manifold
