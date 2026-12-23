/-
The period formula for a kernel on a manifold with boundary.
-/
import Canon.Lemmas.Manifold.BoundaryKernel.Correction

/-!
# The period formula

Let `M` be compact oriented with boundary `j : N → M`, `A` a clopen part of `N`, and `η` a form of
degree `dim N` on `M × M`, smooth off the diagonal, with `dη = χ` there for a smooth closed `χ`,
vanishing when the second point is on the boundary off `A`, and such that for interior `x` the
integral over the boundary of `η (x, ·)` is `c + ∫_M χ (x, ·)`.  Then for closed forms `ψ` on `N`
vanishing on `A` and `Φ` on `M`, with `φ` the restriction of `Φ` to `A` extended by zero,

`(-1) ^ n ∫_{N × N} η ψ φ = ∫_{N × M} χ ψ Φ + c ∫_N ψ Φ`.

The proof replaces `η` near the diagonal by a smooth form; the correction is supported near the
diagonal, where `pr₂^* Φ` is cohomologous to `pr₁^* j^* Φ`.

* `Manifold.BoundaryKernel.integral_kernel_eq`: the formula.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.BoundaryKernel

open LocalCohomology WedgeAlgebra

/-- A pull-back at a point only depends on the value of the form at the image point. -/
theorem pullback_congr_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] {i : ℕ} {f : X → Y} {x : X}
    {α α' : (y : Y) → TangentSpace I' y [⋀^Fin i]→L[ℝ] ℝ} (h : α (f x) = α' (f x)) :
    pullback I I' f α x = pullback I I' f α' x := by
  ext u
  rw [pullback_apply, pullback_apply, h]

/-- A pull-back vanishes at a point where the form does at the image point. -/
theorem pullback_eq_zero_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] {i : ℕ} {f : X → Y} {x : X}
    {α : (y : Y) → TangentSpace I' y [⋀^Fin i]→L[ℝ] ℝ} (h : α (f x) = 0) :
    pullback I I' f α x = 0 :=
  (pullback_congr_apply (α' := 0) h).trans (congrFun (pullback_zero f) x)

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {j : N → M} {oM : Orientation (𝓡∂ (n + 1)) M} {oN : Orientation (𝓡 n) N} {p q : ℕ}
  {A : Set N}
  {η η' : (z : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin n]→L[ℝ] ℝ}
  {χ : (z : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin (n + 1)]→L[ℝ] ℝ}
  {ψ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ}
  {φ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}
  {Φ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ} {c : ℝ}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] [T2Space M] [CompactSpace M]
  [T2Space N] [CompactSpace N] in
/-- The boundary term in the formula only sees the kernel between the two parts of the
boundary. -/
theorem pullback_wedge_boundary (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j)
    (hη'A : ∀ x, ∀ y ∉ A, pullback ((𝓡∂ (n + 1)).prod (𝓡 n))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id j) η' (x, y) = 0)
    (hη'B : ∀ y₁ ∉ A, ∀ y₂ ∈ A, η' (j y₁, j y₂) = η (j y₁, j y₂))
    (hψA : ∀ y ∈ A, ψ y = 0) (hφA : ∀ y ∈ A, φ y = pullback (𝓡 n) (𝓡∂ (n + 1)) j Φ y)
    (hφ : ∀ y ∉ A, φ y = 0) :
    pullback ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡∂ (n + 1))) (Prod.map id j)
      (wedgeForms (wedgeForms
        (pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map j id) η')
        (pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡 n) Prod.fst ψ))
        (pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd Φ)) =
      wedgeForms (wedgeForms
        (pullback ((𝓡 n).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map j j) η)
        (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst ψ))
        (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd φ) := by
  have hg : ContMDiff ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡∂ (n + 1))) ∞
      (Prod.map id j : N × N → N × M) := contMDiff_id.prodMap hj
  have hf : ContMDiff ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞
      (Prod.map j id : N × M → M × M) := hj.prodMap contMDiff_id
  have hgd := hg.mdifferentiable (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  rw [pullback_wedgeForms, pullback_wedgeForms,
    ← pullback_comp (hf.mdifferentiable (by simp)) hgd, ← pullback_comp mdifferentiable_fst hgd,
    ← pullback_comp mdifferentiable_snd hgd,
    show (Prod.snd : N × M → M) ∘ Prod.map id j = j ∘ (Prod.snd : N × N → N) from rfl,
    pullback_comp (hj.mdifferentiable (by simp)) mdifferentiable_snd]
  funext z
  obtain ⟨y₁, y₂⟩ := z
  by_cases h₁ : y₁ ∈ A
  · rw [wedgeForms_eq_zero_left (wedgeForms_eq_zero_right
      (pullback_eq_zero_apply (hψA y₁ h₁))), wedgeForms_eq_zero_left (wedgeForms_eq_zero_right
      (pullback_eq_zero_apply (hψA y₁ h₁)))]
  by_cases h₂ : y₂ ∈ A
  · have e₁ : pullback ((𝓡 n).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (Prod.map j id ∘ Prod.map id j) η' (y₁, y₂) =
        pullback ((𝓡 n).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map j j) η (y₁, y₂) :=
      pullback_congr_apply (f := Prod.map j j) (x := (y₁, y₂)) (hη'B y₁ h₁ y₂ h₂)
    have e₂ : pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd (pullback (𝓡 n) (𝓡∂ (n + 1)) j Φ)
          (y₁, y₂) = pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd φ (y₁, y₂) :=
      pullback_congr_apply (f := Prod.snd) (x := (y₁, y₂)) (hφA y₂ h₂).symm
    show wedgeAt (E := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (wedgeAt (E := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) _ _) _ = _
    rw [e₁, e₂]
    rfl
  · refine Eq.trans (wedgeForms_eq_zero_left (wedgeForms_eq_zero_left ?_))
      (wedgeForms_eq_zero_right (pullback_eq_zero_apply (f := Prod.snd) (hφ y₂ h₂))).symm
    rw [show (Prod.map j id ∘ Prod.map id j : N × N → M × M) =
        (Prod.map id j : M × N → M × M) ∘ (Prod.map j id : N × N → M × N) from rfl,
      pullback_comp ((contMDiff_id.prodMap hj).mdifferentiable (by simp))
        ((hj.prodMap contMDiff_id).mdifferentiable (by simp))]
    exact pullback_eq_zero_apply (hη'A (j y₁) y₂ h₂)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] [T2Space M] [CompactSpace M]
  [T2Space N] [CompactSpace N] in
/-- A form supported near the diagonal and vanishing on the second boundary off `A`, times a form
vanishing on `A`, vanishes on the boundary. -/
theorem pullback_wedge_eq_zero (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j) {i : ℕ}
    {R : (z : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin i]→L[ℝ] ℝ}
    (hRA : ∀ x, ∀ y ∉ A, pullback ((𝓡∂ (n + 1)).prod (𝓡 n))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id j) R (x, y) = 0)
    (hRB : ∀ y₁ ∉ A, ∀ y₂ ∈ A, R (j y₁, j y₂) = 0) (hψA : ∀ y ∈ A, ψ y = 0) (z : N × N) :
    pullback ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡∂ (n + 1))) (Prod.map id j)
      (wedgeForms
        (pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map j id) R)
        (pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡 n) Prod.fst ψ)) z = 0 := by
  have hgd : MDifferentiable ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡∂ (n + 1)))
      (Prod.map id j : N × N → N × M) := (contMDiff_id.prodMap hj).mdifferentiable (by simp)
  have hf : ContMDiff ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞
      (Prod.map j id : N × M → M × M) := hj.prodMap contMDiff_id
  obtain ⟨y₁, y₂⟩ := z
  rw [pullback_wedgeForms, ← pullback_comp (hf.mdifferentiable (by simp)) hgd,
    ← pullback_comp mdifferentiable_fst hgd]
  by_cases h₁ : y₁ ∈ A
  · exact wedgeForms_eq_zero_right (pullback_eq_zero_apply (hψA y₁ h₁))
  refine wedgeForms_eq_zero_left ?_
  by_cases h₂ : y₂ ∈ A
  · exact pullback_eq_zero_apply (hRB y₁ h₁ y₂ h₂)
  · rw [show (Prod.map j id ∘ Prod.map id j : N × N → M × M) =
        (Prod.map id j : M × N → M × M) ∘ (Prod.map j id : N × N → M × N) from rfl,
      pullback_comp ((contMDiff_id.prodMap hj).mdifferentiable (by simp))
        ((hj.prodMap contMDiff_id).mdifferentiable (by simp))]
    exact pullback_eq_zero_apply (hRA (j y₁) y₂ h₂)

/-- The integral over `N × M` of the correction against `ψ` and `Φ`. -/
theorem integral_correction_wedge (hb : oN.IsBoundary j oM)
    (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j)
    {R : (z : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    (hR : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) R)
    (hRd : extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) R = 0)
    (hRA : ∀ x, ∀ y ∉ A, pullback ((𝓡∂ (n + 1)).prod (𝓡 n))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id j) R (x, y) = 0)
    (hRB : ∀ y₁ ∉ A, ∀ y₂ ∈ A, R (j y₁, j y₂) = 0)
    (hfib : ∀ y ∉ A, integral (𝓡∂ (n + 1)) oM
      (pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun x => (j y, x)) R) = c)
    {W : Set (N × M)}
    {D : (z : N × M) → TangentSpace ((𝓡 n).prod (𝓡∂ (n + 1))) z [⋀^Fin q]→L[ℝ] ℝ}
    (hD : D ∈ exactForms ((𝓡 n).prod (𝓡∂ (n + 1))) (N × M) q)
    (hWD : ∀ z ∈ W, pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd Φ z =
      pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡 n) Prod.fst (pullback (𝓡 n) (𝓡∂ (n + 1)) j Φ) z + D z)
    (hRW : ∀ z ∉ W, R (Prod.map j id z) = 0) (hpq : p + q = n)
    (hψ : IsSmoothForm (𝓡 n) ψ) (hψd : extDeriv (𝓡 n) ψ = 0) (hψA : ∀ y ∈ A, ψ y = 0)
    (hΦ : IsSmoothForm (𝓡∂ (n + 1)) Φ) :
    integral ((𝓡 n).prod (𝓡∂ (n + 1))) (oN.prod oM) (wedgeForms (wedgeForms
      (pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map j id) R)
      (pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡 n) Prod.fst ψ))
      (pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd Φ)) =
      c * integral (𝓡 n) oN (wedgeForms ψ (pullback (𝓡 n) (𝓡∂ (n + 1)) j Φ)) := by
  have hf : ContMDiff ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞
      (Prod.map j id : N × M → M × M) := hj.prodMap contMDiff_id
  set r := pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map j id) R
  set Ψ := pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡 n) (Prod.fst : N × M → N) ψ
  have hr : IsSmoothForm ((𝓡 n).prod (𝓡∂ (n + 1))) r := hR.pullback hf
  have hΨ : IsSmoothForm ((𝓡 n).prod (𝓡∂ (n + 1))) Ψ := hψ.pullback contMDiff_fst
  have hΨd : extDeriv ((𝓡 n).prod (𝓡∂ (n + 1))) Ψ = 0 := by
    rw [extDeriv_pullback hψ contMDiff_fst, hψd, pullback_zero]
  have hrd : extDeriv ((𝓡 n).prod (𝓡∂ (n + 1))) r = 0 := by
    rw [extDeriv_pullback hR hf, hRd, pullback_zero]
  have hZd : extDeriv ((𝓡 n).prod (𝓡∂ (n + 1))) (wedgeForms r Ψ) = 0 := by
    funext z
    ext v
    rw [extDeriv_wedgeForms_apply hr hΨ z v, wedgeForms_eq_zero_left (congrFun hrd z),
      wedgeForms_eq_zero_right (congrFun hΨd z)]
    show (0 : ℝ) + (-1) ^ (n + 1) * 0 = 0
    simp
  have hβ : IsSmoothForm (𝓡 n) (pullback (𝓡 n) (𝓡∂ (n + 1)) j Φ) := hΦ.pullback hj
  rw [integral_wedge_eq_of_exact hb hj (by omega) (isSmoothForm_wedgeForms hr hΨ) hZd
    (pullback_wedge_eq_zero hj hRA hRB hψA)
    (Ξ' := pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡 n) Prod.fst (pullback (𝓡 n) (𝓡∂ (n + 1)) j Φ))
    (hβ.pullback contMDiff_fst) hD fun z => ?_]
  · refine (LocalCohomology.integral_congr_finCongr _ (Nat.add_assoc (n + 1) p q) fun z v =>
      (WedgeAlgebra.wedgeAt_assoc
        (E := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1))) _ _ _ v).trans ?_).trans
      (integral_wedge_pullback_fst hpq hr (isSmoothForm_wedgeForms hψ hβ) fun y => ?_)
    · rw [pullback_wedgeForms]
      rfl
    · by_cases hy : y ∈ A
      · exact Or.inl (wedgeForms_eq_zero_left (hψA y hy))
      · refine Or.inr ?_
        have hmk : ContMDiff (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ (n + 1))) ∞ (fun x : M => (y, x)) :=
          contMDiff_const.prodMk contMDiff_id
        rw [← pullback_comp (hf.mdifferentiable (by simp)) (hmk.mdifferentiable (by simp))]
        exact hfib y hy
  · by_cases hz : z ∈ W
    · exact Or.inr (hWD z hz)
    · exact Or.inl (wedgeForms_eq_zero_left (pullback_eq_zero_apply (hRW z hz)))

/-- **The period formula.** -/
theorem integral_kernel_eq (hb : oN.IsBoundary j oM) (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j)
    (hA : IsClopen A)
    (hη : ∀ z : M × M, z.1 ≠ z.2 → ContDiffWithinAt ℝ ∞
      (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z η)
      (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))))
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z z))
    (hχ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) χ)
    (hχd : extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) χ = 0)
    (hdη : ∀ z : M × M, z.1 ≠ z.2 → extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η z = χ z)
    (hηA : ∀ x, ∀ y ∉ A, x ≠ j y → pullback ((𝓡∂ (n + 1)).prod (𝓡 n))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id j) η (x, y) = 0)
    (hχA : ∀ x, ∀ y ∉ A, pullback ((𝓡∂ (n + 1)).prod (𝓡 n))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id j) χ (x, y) = 0)
    (hnorm : ∀ x ∈ (𝓡∂ (n + 1)).interior M,
      integral (𝓡 n) oN
          (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun y => (x, j y)) η) =
        c + integral (𝓡∂ (n + 1)) oM
          (pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun y => (x, y)) χ))
    (hpq : p + q = n) (hψ : IsSmoothForm (𝓡 n) ψ) (hψd : extDeriv (𝓡 n) ψ = 0)
    (hψA : ∀ y ∈ A, ψ y = 0) (hΦ : IsSmoothForm (𝓡∂ (n + 1)) Φ)
    (hΦd : extDeriv (𝓡∂ (n + 1)) Φ = 0)
    (hφA : ∀ y ∈ A, φ y = pullback (𝓡 n) (𝓡∂ (n + 1)) j Φ y) (hφ : ∀ y ∉ A, φ y = 0) :
    (-1 : ℝ) ^ n * integral ((𝓡 n).prod (𝓡 n)) (oN.prod oN) (wedgeForms (wedgeForms
      (pullback ((𝓡 n).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map j j) η)
      (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst ψ))
      (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd φ)) =
    integral ((𝓡 n).prod (𝓡∂ (n + 1))) (oN.prod oM) (wedgeForms (wedgeForms
      (pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map j id) χ)
      (pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡 n) Prod.fst ψ))
      (pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd Φ)) +
      c * integral (𝓡 n) oN (wedgeForms ψ (pullback (𝓡 n) (𝓡∂ (n + 1)) j Φ)) := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1))) =
      n + (n + 1) := by simp
  obtain ⟨W, D, hW, hGW, hD, hWD⟩ := exists_exact_eq_sub_near_graph hb hj hΦ hΦd
  obtain ⟨O, B, hO, hΔO, hB, hjB, hBO, hWO⟩ :=
    exists_neighbourhood_diagonal hb hj.continuous hA hW hGW
  obtain ⟨η', hη', hη'O, hη'0⟩ := exists_isSmoothForm_eq_outside isClosed_diagonal hO hΔO
    (η := η) fun z hz => hη z hz
  have hη'A : ∀ x, ∀ y ∉ A, pullback ((𝓡∂ (n + 1)).prod (𝓡 n))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id j) η' (x, y) = 0 := fun x y hy =>
    pullback_eq_zero_of_multiple hη'0 (hηA x y hy)
  -- the correction
  set R : (z : M × M) →
      TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
    extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η' - χ
  have hR : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) R :=
    (smoothForms ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (M × M) (n + 1)).sub_mem hη'.extDeriv hχ
  have hRχ : R + χ = extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η' := sub_add_cancel _ _
  have hRd : extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) R = 0 := by
    have h := extDeriv_add hR hχ
    rw [hRχ, extDeriv_extDeriv hη', hχd, add_zero] at h
    exact h.symm
  have hRO : ∀ z ∉ O, R z = 0 := fun z hz => by
    show extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η' z - χ z = 0
    rw [(hη'O z hz).2, hdη z fun h => hz (hΔO h), sub_self]
  have hRA : ∀ x, ∀ y ∉ A, pullback ((𝓡∂ (n + 1)).prod (𝓡 n))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id j) R (x, y) = 0 := fun x y hy =>
    pullback_correction_eq_zero hη' hj hA.1 hη'A x hy (hχA x y hy)
  have hfib : ∀ y ∉ A, integral (𝓡∂ (n + 1)) oM
      (pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun x => (j y, x)) R) = c :=
    fun y hy => integral_pullback_correction hη' hj hb hχ hB
      (fun x hx z hz => (hη'O (x, j z) (hBO x hx z hz)).1) hη'A hηA hnorm (hjB y hy)
  -- Stokes on `N × M`
  set f : N × M → M × M := Prod.map j id
  have hf : ContMDiff ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ f :=
    hj.prodMap contMDiff_id
  set a := pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f η'
  set b := pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f χ
  set r := pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f R
  set Ψ := pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡 n) (Prod.fst : N × M → N) ψ
  set Φ₂ := pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) (Prod.snd : N × M → M) Φ
  have ha : IsSmoothForm ((𝓡 n).prod (𝓡∂ (n + 1))) a := hη'.pullback hf
  have hbs : IsSmoothForm ((𝓡 n).prod (𝓡∂ (n + 1))) b := hχ.pullback hf
  have hr : IsSmoothForm ((𝓡 n).prod (𝓡∂ (n + 1))) r := hR.pullback hf
  have hΨ : IsSmoothForm ((𝓡 n).prod (𝓡∂ (n + 1))) Ψ := hψ.pullback contMDiff_fst
  have hΦ₂ : IsSmoothForm ((𝓡 n).prod (𝓡∂ (n + 1))) Φ₂ := hΦ.pullback contMDiff_snd
  have hΨd : extDeriv ((𝓡 n).prod (𝓡∂ (n + 1))) Ψ = 0 := by
    rw [extDeriv_pullback hψ contMDiff_fst, hψd, pullback_zero]
  have hΦ₂d : extDeriv ((𝓡 n).prod (𝓡∂ (n + 1))) Φ₂ = 0 := by
    rw [extDeriv_pullback hΦ contMDiff_snd, hΦd, pullback_zero]
  have hdeg : n + p + q + 1 =
      finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [hdim]; omega
  have hdeg' : n + 1 + p + q =
      finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [hdim]; omega
  have hstokes := integral_extDeriv_prod_eq_right (oM := oN) (oN := oM) (oQ := oN) (J' := (𝓡 n))
    hj (a := n) (l := n) (fun k hk θ hθ => integral_extDeriv_eq_zero oN (by simpa using hk) hθ)
    (fun θ hθ => hb.integral_extDeriv_eq hj hθ) finrank_euclideanSpace_fin.symm
    finrank_euclideanSpace_fin.symm finrank_euclideanSpace_fin.symm hdeg
    (isSmoothForm_wedgeForms (isSmoothForm_wedgeForms ha hΨ) hΦ₂)
  rw [integral_extDeriv_wedge_wedge _ ha hΨ hΦ₂ hΨd hΦ₂d] at hstokes
  have hsplit : wedgeForms (wedgeForms (extDeriv ((𝓡 n).prod (𝓡∂ (n + 1))) a) Ψ) Φ₂ = fun z =>
      wedgeForms (wedgeForms r Ψ) Φ₂ z + wedgeForms (wedgeForms b Ψ) Φ₂ z := by
    have e : extDeriv ((𝓡 n).prod (𝓡∂ (n + 1))) a = r + b := by
      rw [← pullback_add, hRχ]
      exact extDeriv_pullback hη' hf
    funext z
    rw [e]
    show wedgeAt (E := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1)))
      (wedgeAt (E := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1))) (r z + b z) (Ψ z))
      (Φ₂ z) = _
    exact (congrArg (fun T =>
      wedgeAt (E := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1))) T (Φ₂ z))
        (WedgeAlgebra.wedgeAt_add_left _ _ _)).trans (WedgeAlgebra.wedgeAt_add_left _ _ _)
  rw [hsplit, integral_add_of_continuousInCharts ((𝓡 n).prod (𝓡∂ (n + 1))) _
    ((isSmoothForm_wedgeForms (isSmoothForm_wedgeForms hr hΨ) hΦ₂).continuousInCharts
      ((𝓡 n).prod (𝓡∂ (n + 1))))
    ((isSmoothForm_wedgeForms (isSmoothForm_wedgeForms hbs hΨ) hΦ₂).continuousInCharts
      ((𝓡 n).prod (𝓡∂ (n + 1))))
    hdeg', pullback_wedge_boundary hj hη'A
      (fun y₁ h₁ y₂ h₂ => (hη'O (j y₁, j y₂) (hBO _ (hjB y₁ h₁) y₂ h₂)).1) hψA hφA hφ,
    integral_correction_wedge hb hj hR hRd hRA
      (fun y₁ h₁ y₂ h₂ => hRO _ (hBO _ (hjB y₁ h₁) y₂ h₂)) hfib hD hWD
      (fun z hz => hRO _ (hWO z.1 z.2 hz)) hpq hψ hψd hψA hΦ, smul_eq_mul] at hstokes
  rw [← hstokes, add_comm]

end Manifold.BoundaryKernel
