import Canon.Other.Proofs.Lemmas.Manifold.CompactSupportFlow
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Flows of the segment between two fields

The flows of the fields on the segment from `X` to `Y` depend smoothly on the parameter: they are
the flow of one compactly supported field on the product with the line.

## Main results

* `exists_flow_segment`: the flows of `(1 - u) • X + u • Y`, smooth in `u`.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- A field on a manifold as a field on the product with the line, tangent to the slices. -/
theorem contMDiff_sliceField {X : M → EuclideanSpace ℝ (Fin n)}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) :
    ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n)).tangent ∞ fun q : ℝ × M =>
      (⟨q, ((0 : ℝ), X q.2)⟩ : TangentBundle (𝓘(ℝ).prod (𝓡 n)) (ℝ × M)) :=
  (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ)) (I' := 𝓡 n) (M := ℝ) (M' := M) (n := ∞)).comp
    (((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type _)).comp
      contMDiff_fst).prodMk (hX.comp contMDiff_snd))

variable [T2Space M] [CompactSpace M]

/-- The flows of the segment between two smooth fields are smooth in the parameter. -/
theorem exists_flow_segment {X Y : M → EuclideanSpace ℝ (Fin n)}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) :
    ∃ Φ : ℝ → ℝ → M → M, (∀ t x, ContMDiff 𝓘(ℝ) (𝓡 n) ∞ fun u => Φ u t x) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, IsFlowOf (Φ u) fun x => (1 - u) • X x + u • Y x := by
  let β : ContDiffBump (1 / 2 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβ : ∀ u ∈ Icc (0 : ℝ) 1, β u = 1 := fun u hu => β.one_of_mem_closedBall <| by
    rw [mem_closedBall, Real.dist_eq, abs_le]
    change -1 ≤ u - 1 / 2 ∧ u - 1 / 2 ≤ 1
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  let W : ℝ → M → EuclideanSpace ℝ (Fin n) := fun u x =>
    (β u * (1 - u)) • X x + (β u * u) • Y x
  have hW : ∀ u, ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      fun x => (⟨x, W u x⟩ : TangentBundle (𝓡 n) M) := fun u =>
    hX.const_smul_section.add_section hY.const_smul_section
  choose φ hφ using fun u => exists_isFlowOf (hW u)
  let a : ℝ × M → ℝ := fun q => β q.1 * (1 - q.1)
  let b : ℝ × M → ℝ := fun q => β q.1 * q.1
  let VX : (q : ℝ × M) → TangentSpace (𝓘(ℝ).prod (𝓡 n)) q := fun q => ((0 : ℝ), X q.2)
  let VY : (q : ℝ × M) → TangentSpace (𝓘(ℝ).prod (𝓡 n)) q := fun q => ((0 : ℝ), Y q.2)
  let V : (q : ℝ × M) → TangentSpace (𝓘(ℝ).prod (𝓡 n)) q := fun q =>
    a q • VX q + b q • VY q
  have ha : ContMDiff (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ a :=
    (β.contDiff.mul (contDiff_const.sub contDiff_id)).contMDiff.comp contMDiff_fst
  have hb : ContMDiff (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ b :=
    (β.contDiff.mul contDiff_id).contMDiff.comp contMDiff_fst
  have hV : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n)).tangent ∞
      fun q : ℝ × M => (⟨q, V q⟩ : TangentBundle (𝓘(ℝ).prod (𝓡 n)) (ℝ × M)) :=
    (ha.smul_section (contMDiff_sliceField hX)).add_section
      (hb.smul_section (contMDiff_sliceField hY))
  have hV0 : ∀ q ∉ tsupport β ×ˢ (univ : Set M), V q = 0 := fun q hq => by
    have : β q.1 = 0 := image_eq_zero_of_notMem_tsupport fun h => hq ⟨h, mem_univ _⟩
    simp [V, a, b, this]
  obtain ⟨Φ, h0, -, hΦ, -⟩ := exists_flow_of_eq_zero hV
    (β.hasCompactSupport.isCompact.prod isCompact_univ) hV0
  have hs := contMDiff_flow_of_eq_zero hV h0 hΦ
    (β.hasCompactSupport.isCompact.prod isCompact_univ) hV0
  have heq : ∀ u t x, Φ t (u, x) = (u, φ u t x) := fun u t x => by
    have hγ : IsMIntegralCurve (I := 𝓘(ℝ).prod (𝓡 n)) (fun s => ((u, φ u s x) : ℝ × M)) V :=
      fun s => by
      refine ((hasMFDerivAt_const u s).prodMk ((hφ u).isIntegralCurve x s)).congr_mfderiv ?_
      refine ContinuousLinearMap.ext fun r : ℝ => ?_
      change ((0 : ℝ), r • W u (φ u s x)) = r • (a (u, φ u s x) • ((0 : ℝ), X (φ u s x)) +
        b (u, φ u s x) • ((0 : ℝ), Y (φ u s x)))
      simp [W, a, b]
    exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      (hV.of_le (by simp)) (hΦ (u, x)) hγ (by rw [h0, (hφ u).map_zero])) t
  refine ⟨φ, fun t x => ?_, fun u hu => ?_⟩
  · refine (contMDiff_snd.comp (hs.comp ((contMDiff_const (c := t)).prodMk
      (contMDiff_id.prodMk (contMDiff_const (c := x)))))).congr fun u => ?_
    exact (congrArg Prod.snd (heq u t x)).symm
  · have := hφ u
    simp only [W, hβ u hu, one_mul] at this
    exact this

end Canon
