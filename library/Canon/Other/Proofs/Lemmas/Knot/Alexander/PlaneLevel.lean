import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.OfTangentField
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Schoenflies
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Regular levels in the plane

A compact regular zero set of a smooth function in the plane is the union of finitely many
disjoint images of the unit circle under diffeomorphisms of the plane.

## Main results

* `Canon.Alexander.exists_circles`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.Alexander

/-- The gradient of a linear form on the plane turned by a right angle. -/
def turned (l : ℂ →L[ℝ] ℝ) : ℂ := ⟨-l Complex.I, l 1⟩

/-- The turned gradient lies in the kernel. -/
lemma apply_turned (l : ℂ →L[ℝ] ℝ) : l (turned l) = 0 := by
  have e : turned l = (-l Complex.I) • (1 : ℂ) + (l 1) • Complex.I := by
    apply Complex.ext <;> simp [turned]
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- The turned gradient of a non-zero form is not zero. -/
lemma turned_ne_zero {l : ℂ →L[ℝ] ℝ} (hl : l ≠ 0) : turned l ≠ 0 := fun h => hl <| by
  obtain ⟨h1, h2⟩ : l Complex.I = 0 ∧ l 1 = 0 := by simpa [turned, Complex.ext_iff] using h
  ext v
  rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by simp, map_add, map_smul, map_smul, h1, h2]
  simp

/-- The turned gradient depends smoothly on the form. -/
lemma contDiff_turned : ContDiff ℝ ∞ turned :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.neg.prodMk
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff)

/-- A compact regular zero set in the plane consists of finitely many disjoint circles, each the
image of the unit circle under a diffeomorphism of the plane. -/
theorem exists_circles {h : ℂ → ℝ} {N K : Set ℂ} (hN : IsOpen N) (hK : IsCompact K) (hKN : K ⊆ N)
    (hh : ContDiffOn ℝ ∞ h N) (hmem : ∀ x ∈ N, x ∈ K ↔ h x = 0)
    (hreg : ∀ x ∈ K, fderiv ℝ h x ≠ 0) :
    ∃ (n : ℕ) (ψ : Fin n → ℂ ≃ₘ[ℝ] ℂ),
      Pairwise (Disjoint on fun i => ψ i '' sphere 0 1) ∧ ⋃ i, ψ i '' sphere 0 1 = K := by
  obtain ⟨χ, hχ, hχ1, hχs, hχN⟩ := exists_contDiff_bump hK hN hKN
  set V : ℂ → ℂ := fun x => χ x • turned (fderiv ℝ h x) with hVdef
  have hV : ContDiff ℝ ∞ V := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ tsupport χ
    · exact hχ.contDiffAt.smul (contDiff_turned.contDiffAt.comp x
        ((hh.contDiffAt (hN.mem_nhds (hχN hx))).fderiv_right (by simp)))
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hx) fun y hy => by
          simp [hVdef, image_eq_zero_of_notMem_tsupport hy])
  have hV1 : ∀ x ∈ K, V x = turned (fderiv ℝ h x) := fun x hx => by
    simp [hVdef, hχ1.self_of_nhdsSet x hx]
  have hne : ∀ x ∈ K, V x ≠ 0 := fun x hx => by
    rw [hV1 x hx]
    exact turned_ne_zero (hreg x hx)
  have hchart : ∀ x ∈ K, ∃ χ : OpenPartialHomeomorph ℂ (ℝ × ℝ),
      x ∈ χ.source ∧ IsTangentChart V K χ := fun x hx => by
    set q := turned (fderiv ℝ h x) with hq
    let ℓ : ℂ →L[ℝ] ℝ := q.re • Complex.reCLM + q.im • Complex.imCLM
    have hℓ : ℓ q ≠ 0 := by
      have : 0 < Complex.normSq q := Complex.normSq_pos.2 (turned_ne_zero (hreg x hx))
      simpa [ℓ, Complex.normSq_apply] using this.ne'
    have hf : ContDiffOn ℝ ∞ (fun y => (ℓ y, h y)) N := ℓ.contDiff.contDiffOn.prodMk hh
    have hd : fderiv ℝ (fun y => (ℓ y, h y)) x = ℓ.prod (fderiv ℝ h x) :=
      (ℓ.hasFDerivAt.prodMk
        ((hh.contDiffAt (hN.mem_nhds (hKN hx))).differentiableAt (by simp)).hasFDerivAt).fderiv
    have hinj : Injective (ℓ.prod (fderiv ℝ h x)) := (injective_iff_map_eq_zero _).2 fun v hv => by
      obtain ⟨h1, h2⟩ : ℓ v = 0 ∧ fderiv ℝ h x v = 0 := Prod.mk.inj hv
      by_contra hv0
      -- the kernel of the differential is the line of `q`
      obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, fderiv ℝ h x 1 = a ∧ fderiv ℝ h x Complex.I = b :=
        ⟨_, _, rfl, rfl⟩
      have hv' : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp
      rw [hv', map_add, map_smul, map_smul, hab.1, hab.2] at h2
      simp only [ℓ, hq, turned, hab.1, hab.2, add_apply, smul_apply, Complex.reCLM_apply,
        Complex.imCLM_apply, smul_eq_mul] at h1 h2
      have hab0 : a ^ 2 + b ^ 2 ≠ 0 := fun h0 => hreg x hx <| by
        have ha : a = 0 := by nlinarith [sq_nonneg b, sq_nonneg a]
        have hb : b = 0 := by nlinarith [sq_nonneg b, sq_nonneg a]
        ext w
        rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by simp, map_add, map_smul, map_smul,
          hab.1, hab.2, ha, hb]
        simp
      have e1 : (a ^ 2 + b ^ 2) * v.re = 0 := by linear_combination a * h2 - b * h1
      have e2 : (a ^ 2 + b ^ 2) * v.im = 0 := by linear_combination b * h2 + a * h1
      exact hv0 (Complex.ext ((mul_eq_zero.1 e1).resolve_left hab0)
        ((mul_eq_zero.1 e2).resolve_left hab0))
    have hbij : Bijective (fderiv ℝ (fun y => (ℓ y, h y)) x) := by
      rw [hd]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (ℓ.prod (fderiv ℝ h x)).toLinearMap) (by simp [Complex.finrank_real_complex])).1 hinj⟩
    obtain ⟨ψ, hxψ, hψN, hψf, hψs, hψi⟩ :=
      exists_smoothChart (hN.inter isOpen_univ) (hf.mono inter_subset_left) ⟨hKN hx, mem_univ _⟩
        hbij
    refine ⟨ψ, hxψ, hψs, hψi, fun y hy => ?_, fun y hy hyK => ?_⟩
    · rw [hψf hy]
      exact hmem y (hψN hy).1
    · have heq : (ψ : ℂ → ℝ × ℝ) =ᶠ[𝓝 y] fun z => (ℓ z, h z) :=
        eventually_of_mem (ψ.open_source.mem_nhds hy) hψf
      rw [heq.fderiv_eq,
        (ℓ.hasFDerivAt.prodMk ((hh.contDiffAt (hN.mem_nhds (hKN hyK))).differentiableAt
          (by simp)).hasFDerivAt).fderiv, hV1 y hyK]
      exact apply_turned _
  obtain ⟨n, c, hc, hper, hinj, hd, hU⟩ :=
    exists_orbits_of_tangentField hK hV (hχs.smul_right) hne hchart
  have hloop : ∀ i, PlaneCurves.IsLoop (c i) := fun i =>
    ⟨hc i, hper i, fun s t e => (hinj i i s t e).2, fun t h0 => by
      obtain ⟨r, hr, e⟩ := hd i t
      exact smul_ne_zero hr.ne' (hne _ (hU ▸ mem_iUnion.2 ⟨i, t, rfl⟩)) (e.symm.trans h0)⟩
  choose T _ hT using fun i => (hloop i).exists_motion_image_sphere
  let ψ : Fin n → ℂ ≃ₘ[ℝ] ℂ := fun i =>
    ⟨⟨(T i).toFun 1, (T i).invFun 1, (T i).left_inv 1, (T i).right_inv 1⟩,
      ((T i).contMDiff_toFun.comp (contMDiff_const.prodMk contMDiff_id)),
      ((T i).contMDiff_invFun.comp (contMDiff_const.prodMk contMDiff_id))⟩
  have he : ∀ i, ψ i '' sphere 0 1 = range (c i) := hT
  refine ⟨n, ψ, fun i j hij => ?_, by simp only [he, hU]⟩
  simp only [Function.onFun, he]
  exact disjoint_left.2 fun x ⟨s, hs⟩ ⟨t, ht⟩ => hij (hinj i j s t (hs.trans ht.symm)).1

end Canon.Alexander

end
