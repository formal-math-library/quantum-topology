import Canon.Other.Proofs.Lemmas.Analysis.GlobalIntegralCurve
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Flow
import Canon.Other.Proofs.Lemmas.Manifold.CompactCutoff

/-!
# Pushing along segments

A smooth displacement which is constant along each of the segments it spans pushes the points of
a compact set to the other ends of their segments by an ambient isotopy supported near the
segments. For instance the graph of a function in a plane is pushed onto that of another one.

## Main results

* `Canon.AmbientIsotopy.exists_segmentPush`
* `Canon.AmbientIsotopy.exists_segmentPush_keeping`
-/

noncomputable section

open Set Filter
open scoped Manifold Topology ContDiff

namespace Canon.AmbientIsotopy

/-- The push along the segments `[x, x + D x]`, supported in a neighbourhood of those of `P`;
a coordinate in which `D` vanishes is kept. -/
theorem exists_segmentPush_keeping {D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hD : ContDiff ℝ ∞ D) (hconst : ∀ (x) (s : ℝ), D (x + s • D x) = D x)
    {P O : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsCompact P) (hO : IsOpen O)
    (hseg : ∀ x ∈ P, ∀ s ∈ Icc (0 : ℝ) 1, x + s • D x ∈ O) :
    ∃ ψ : AmbientIsotopy, (∀ x ∈ P, ψ.toFun 1 x = x + D x) ∧
      (∀ x, D x = 0 → ∀ t, ψ.toFun t x = x) ∧
      (∀ i, (∀ x, D x i = 0) → ∀ t x, ψ.toFun t x i = x i) ∧
      ∃ C, IsCompact C ∧ C ⊆ O ∧ ∀ x ∉ C, ∀ t, ψ.toFun t x = x := by
  set S := (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => q.1 + q.2 • D q.1) '' (P ×ˢ Icc (0 : ℝ) 1)
  have hS : IsCompact S := (hP.prod isCompact_Icc).image
    (continuous_fst.add (continuous_snd.smul (hD.continuous.comp continuous_fst)))
  obtain ⟨r, hr⟩ := hS.isBounded.subset_ball 0
  obtain ⟨χ, N, hχ, -, hSN, hN, hsupp, -⟩ := exists_cutoff_of_isCompact
    (E := EuclideanSpace ℝ (Fin 3)) hS (hO.inter Metric.isOpen_ball) (subset_inter (by
      rintro _ ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
      exact hseg x hx s hs) hr)
  have hcs : HasCompactSupport χ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) r)
    |>.of_isClosed_subset (isClosed_tsupport _)
      (hsupp.trans (inter_subset_right.trans Metric.ball_subset_closedBall))
  set W := fun x => χ x • D x
  have hW : ContDiff ℝ ∞ W := hχ.contDiff.smul hD
  have hWs : HasCompactSupport W := hcs.smul_right
  obtain ⟨ψ, hψ, -⟩ := exists_flowsAlong hW hWs
  have hkeep : ∀ i, (∀ x, D x i = 0) → ∀ t x, ψ.toFun t x i = x i := fun i hi t x => by
    have h : ∀ u, HasDerivAt (fun u => ψ.toFun u x i) 0 u := fun u => by
      simpa [W, hi, Function.comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt u (hψ x u)
    have := is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt) (fun u => (h u).deriv) t 0
    simpa [ψ.map_zero] using this
  refine ⟨ψ, fun x hx => ?_, fun x hx t => hψ.toFun_eq_self hW hWs (by simp [W, hx]) t, hkeep,
    tsupport χ, hcs, hsupp.trans inter_subset_left, fun x hx t => hψ.toFun_eq_self hW hWs
      (by simp [W, image_eq_zero_of_notMem_tsupport hx]) t⟩
  obtain ⟨K, hK⟩ := (hW.of_le (by simp) : ContDiff ℝ 1 W).lipschitzWith_of_hasCompactSupport
    hWs one_ne_zero
  have hline : ∀ s ∈ Icc (0 : ℝ) 1, W (x + s • D x) = D x := fun s hs => by
    simp [W, hconst, hN _ (hSN ⟨(x, s), ⟨hx, hs⟩, rfl⟩)]
  have h := ODE_solution_unique (v := fun _ => W) (K := K) (f := fun u => ψ.toFun u x)
    (g := fun u => x + u • D x) (a := 0) (b := 1) (fun _ => hK)
    (ψ.smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun u _ => (hψ x u).hasDerivWithinAt) (by fun_prop)
    (fun u hu => (((hasDerivAt_id u).smul_const (D x)).const_add x).hasDerivWithinAt.congr_deriv
      (by rw [hline u (Ico_subset_Icc_self hu), one_smul]))
    (by simp [ψ.map_zero])
  simpa using h (right_mem_Icc.2 zero_le_one)

/-- The push along the segments `[x, x + D x]`, supported in a neighbourhood of those of `P`. -/
theorem exists_segmentPush {D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hD : ContDiff ℝ ∞ D) (hconst : ∀ (x) (s : ℝ), D (x + s • D x) = D x)
    {P O : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsCompact P) (hO : IsOpen O)
    (hseg : ∀ x ∈ P, ∀ s ∈ Icc (0 : ℝ) 1, x + s • D x ∈ O) :
    ∃ ψ : AmbientIsotopy, (∀ x ∈ P, ψ.toFun 1 x = x + D x) ∧
      (∀ x, D x = 0 → ∀ t, ψ.toFun t x = x) ∧
      ∃ C, IsCompact C ∧ C ⊆ O ∧ ∀ x ∉ C, ∀ t, ψ.toFun t x = x :=
  let ⟨ψ, h₁, h₂, _, h₃⟩ := exists_segmentPush_keeping hD hconst hP hO hseg
  ⟨ψ, h₁, h₂, h₃⟩

end Canon.AmbientIsotopy
