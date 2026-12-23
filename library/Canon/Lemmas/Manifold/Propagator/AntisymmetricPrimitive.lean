/-
Antisymmetric primitives on the square of a manifold.
-/
import Canon.Lemmas.Manifold.Propagator.ProductExact

/-!
# Antisymmetric primitives

A primitive of an antisymmetric closed three-form on `M × M` that vanishes on `M × {a}` and on
`{a} × M` can be made antisymmetric and with vanishing pull-backs to these two slices and to the
diagonal: antisymmetry kills the pull-back to the diagonal, and the pull-back to a slice, a
closed form, is removed by the difference of its pull-backs along the projections.

## Main results

* `Manifold.exists_antisymm_primitive`: the primitive.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}

/-- The exchange of the factors is smooth. -/
theorem contMDiff_swap : ContMDiff (I.prod I) (I.prod I) ∞ (Prod.swap : M × M → M × M) :=
  contMDiff_snd.prodMk contMDiff_fst

/-- Exchanging the factors twice changes nothing. -/
theorem pullback_swap_swap (θ : (p : M × M) → TangentSpace (I.prod I) p [⋀^Fin k]→L[ℝ] ℝ) :
    pullback (I.prod I) (I.prod I) Prod.swap (pullback (I.prod I) (I.prod I) Prod.swap θ) = θ := by
  rw [← pullback_comp (contMDiff_swap.mdifferentiable (by simp))
    (contMDiff_swap.mdifferentiable (by simp)), Prod.swap_swap_eq]
  exact pullback_id θ

/-- A pull-back of a form of positive degree along a constant map vanishes. -/
theorem pullback_const {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] (c : M)
    (θ : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    pullback I' I (fun _ : N => c) θ = 0 := by
  funext x
  ext v
  rw [pullback_apply, mfderiv_const]
  exact (θ c).toContinuousMultilinearMap.map_coord_zero (0 : Fin (k + 1)) rfl

variable [IsManifold I ∞ M]

/-- **Antisymmetrisation of a primitive**: an exact antisymmetric form on `M × M` whose pull-back
to `{a} × M` vanishes has an antisymmetric primitive with vanishing pull-backs to the two slices
at `a` and to the diagonal. -/
theorem exists_antisymm_primitive_of_primitive (a : M)
    {T : (p : M × M) → TangentSpace (I.prod I) p [⋀^Fin (k + 2)]→L[ℝ] ℝ}
    (hTs : pullback (I.prod I) (I.prod I) Prod.swap T = -T)
    (hTl : pullback I (I.prod I) (fun y : M => (a, y)) T = 0)
    {β₀ : (p : M × M) → TangentSpace (I.prod I) p [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hβ₀ : IsSmoothForm (I.prod I) β₀) (hβ₀d : extDeriv (I.prod I) β₀ = T) :
    ∃ β, IsSmoothForm (I.prod I) β ∧ extDeriv (I.prod I) β = T ∧
      pullback (I.prod I) (I.prod I) Prod.swap β = -β ∧
      pullback I (I.prod I) (fun y : M => (a, y)) β = 0 ∧
      pullback I (I.prod I) (fun x : M => (x, a)) β = 0 ∧
      pullback I (I.prod I) (fun x : M => (x, x)) β = 0 := by
  have hsw := (contMDiff_swap (I := I) (M := M))
  have hswd := hsw.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hld := (contMDiff_mk_left (I := I) a).mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hrl : (fun x : M => (x, a)) = Prod.swap ∘ fun y : M => (a, y) := rfl
  set β₁ := (1 / 2 : ℝ) • (β₀ - pullback (I.prod I) (I.prod I) Prod.swap β₀) with hβ₁def
  have hβ₁ : IsSmoothForm (I.prod I) β₁ := (hβ₀.sub (hβ₀.pullback hsw)).const_smul _
  have hβ₁d : extDeriv (I.prod I) β₁ = T := by
    rw [hβ₁def, extDeriv_smul, sub_eq_add_neg, ← neg_one_smul ℝ (pullback _ _ _ β₀),
      extDeriv_add hβ₀ ((hβ₀.pullback hsw).const_smul _), extDeriv_smul,
      extDeriv_pullback hβ₀ hsw, hβ₀d, hTs]
    module
  have hβ₁s : pullback (I.prod I) (I.prod I) Prod.swap β₁ = -β₁ := by
    rw [hβ₁def, pullback_smul, pullback_sub, pullback_swap_swap]
    module
  set γ := pullback I (I.prod I) (fun y : M => (a, y)) β₁ with hγdef
  have hγ : IsSmoothForm I γ := hβ₁.pullback (contMDiff_mk_left a)
  have hγd : extDeriv I γ = 0 := by
    rw [hγdef, extDeriv_pullback hβ₁ (contMDiff_mk_left a), hβ₁d, hTl]
  set ξ := pullback (I.prod I) I Prod.snd γ - pullback (I.prod I) I Prod.fst γ with hξdef
  have h1 : IsSmoothForm (I.prod I) (pullback (I.prod I) I (Prod.fst : M × M → M) γ) :=
    hγ.pullback contMDiff_fst
  have h2 : IsSmoothForm (I.prod I) (pullback (I.prod I) I (Prod.snd : M × M → M) γ) :=
    hγ.pullback contMDiff_snd
  have hξs : pullback (I.prod I) (I.prod I) Prod.swap ξ = -ξ := by
    rw [hξdef, pullback_sub, ← pullback_comp mdifferentiable_snd hswd,
      ← pullback_comp mdifferentiable_fst hswd, neg_sub]
    rfl
  have hξl : pullback I (I.prod I) (fun y : M => (a, y)) ξ = γ := by
    rw [hξdef, pullback_sub, ← pullback_comp mdifferentiable_snd hld,
      ← pullback_comp mdifferentiable_fst hld]
    show pullback I I id γ - pullback I I (fun _ : M => a) γ = γ
    rw [pullback_id, pullback_const, sub_zero]
  have hs : pullback (I.prod I) (I.prod I) Prod.swap (β₁ - ξ) = -(β₁ - ξ) := by
    rw [pullback_sub, hβ₁s, hξs]
    abel
  have hl : pullback I (I.prod I) (fun y : M => (a, y)) (β₁ - ξ) = 0 := by
    rw [pullback_sub, hξl, sub_self]
  refine ⟨β₁ - ξ, hβ₁.sub (h2.sub h1), ?_, hs, hl, ?_, ?_⟩
  · funext p
    rw [(hβ₁.isSmoothFormOn univ).extDeriv_sub ((h2.sub h1).isSmoothFormOn univ) (mem_univ p),
      hβ₁d,
      (h2.isSmoothFormOn univ).extDeriv_sub (h1.isSmoothFormOn univ) (mem_univ p),
      extDeriv_pullback hγ contMDiff_fst, extDeriv_pullback hγ contMDiff_snd, hγd, pullback_zero,
      pullback_zero, Pi.zero_apply, sub_self, sub_zero]
  · rw [hrl, pullback_comp hswd hld, hs, ← neg_one_smul ℝ (β₁ - ξ), pullback_smul, hl, smul_zero]
  · have hd := ((contMDiff_id.prodMk contMDiff_id :
      ContMDiff I (I.prod I) ∞ fun x : M => (x, x))).mdifferentiable (by simp)
    have h : pullback I (I.prod I) (fun x : M => (x, x)) (β₁ - ξ) =
        (-1 : ℝ) • pullback I (I.prod I) (fun x : M => (x, x)) (β₁ - ξ) := by
      rw [← pullback_smul, neg_one_smul, ← hs,
        ← pullback_comp (f := fun x : M => (x, x)) hswd hd]
      rfl
    have h' : (2 : ℝ) • pullback I (I.prod I) (fun x : M => (x, x)) (β₁ - ξ) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h]
      rw [neg_one_smul, neg_add_cancel]
    exact (smul_eq_zero.1 h').resolve_left two_ne_zero

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **An antisymmetric primitive** with vanishing pull-backs to the two slices at `a` and to the
diagonal. -/
theorem exists_antisymm_primitive (a : M)
    (hH1 : ∀ ν : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm I ν →
      extDeriv I ν = 0 → ∃ g, IsSmoothForm I g ∧ extDeriv I g = ν)
    {T : (p : M × M) → TangentSpace (I.prod I) p [⋀^Fin 3]→L[ℝ] ℝ}
    (hT : IsSmoothForm (I.prod I) T) (hTd : extDeriv (I.prod I) T = 0)
    (hTs : pullback (I.prod I) (I.prod I) Prod.swap T = -T)
    (hTl : pullback I (I.prod I) (fun y : M => (a, y)) T = 0) :
    ∃ β, IsSmoothForm (I.prod I) β ∧ extDeriv (I.prod I) β = T ∧
      pullback (I.prod I) (I.prod I) Prod.swap β = -β ∧
      pullback I (I.prod I) (fun y : M => (a, y)) β = 0 ∧
      pullback I (I.prod I) (fun x : M => (x, a)) β = 0 ∧
      pullback I (I.prod I) (fun x : M => (x, x)) β = 0 := by
  have hrl : (fun x : M => (x, a)) = Prod.swap ∘ fun y : M => (a, y) := rfl
  have hTr : pullback I (I.prod I) (fun x : M => (x, a)) T = 0 := by
    rw [hrl, pullback_comp (contMDiff_swap.mdifferentiable (by simp))
      ((contMDiff_mk_left a).mdifferentiable (by simp)), hTs, ← neg_one_smul ℝ T, pullback_smul,
      hTl, smul_zero]
  obtain ⟨β₀, hβ₀, hβ₀d⟩ := exists_extDeriv_eq_prod a hH1 hT hTd hTr hTl
  exact exists_antisymm_primitive_of_primitive a hTs hTl hβ₀ hβ₀d

end Manifold

end
