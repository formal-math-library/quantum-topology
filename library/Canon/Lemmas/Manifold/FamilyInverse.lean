/-
Inverses and differentials of smooth families of diffeomorphisms.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.TangentBundleLift
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Smooth families of diffeomorphisms

For a jointly smooth family `θ t`, `t ∈ ℝ`, of diffeomorphisms the inverses are jointly smooth at
interior points, the differentials act continuously on the tangent vectors, jointly with the time,
and tangent vectors are continuous in a parameter when their base points and their images under
the differentials are.

## Main results

* `Manifold.contMDiffAt_symm_family`.
* `Manifold.continuous_tangentMap_family`.
* `Manifold.continuousWithinAt_of_tangentMap_family`.
-/

open Set Function Filter Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A family read as a map of the product with the time has bijective differentials. -/
theorem bijective_mfderiv_prodMk_fst [FiniteDimensional ℝ E] {θ : ℝ → M ≃ₘ^∞⟮I, I⟯ M}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × M => θ q.1 q.2) (q : ℝ × M) :
    Bijective (mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I)
      (fun p : ℝ × M => (p.1, θ p.1 p.2)) q) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  refine bijective_mfderiv_of_injective (I := 𝓘(ℝ, ℝ).prod I) ?_
  rw [injective_mfderiv_iff_of_fst_eq ((contMDiff_fst.prodMk hθ).mdifferentiableAt (by simp))
    fun p => rfl]
  show Injective (mfderiv I I (θ q.1) q.2)
  exact (((θ q.1).isLocalDiffeomorph q.2).mfderivToContinuousLinearEquiv (by simp)).injective

/-- **The inverses of a smooth family are smooth** at interior points. -/
theorem contMDiffAt_symm_family [FiniteDimensional ℝ E] [T2Space M]
    {θ : ℝ → M ≃ₘ^∞⟮I, I⟯ M}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × M => θ q.1 q.2) {t : ℝ} {y : M}
    (hy : I.IsInteriorPoint ((θ t).symm y)) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => (θ q.1).symm q.2) (t, y) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨φ, hxφ, hφ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞)
    (I := 𝓘(ℝ, ℝ).prod I) (J := 𝓘(ℝ, ℝ).prod I) (f := fun p : ℝ × M => (p.1, θ p.1 p.2))
    (x := (t, (θ t).symm y)) (by simp)
    (by
      show (t, (θ t).symm y) ∈ (𝓘(ℝ, ℝ).prod I).interior (ℝ × M)
      rw [ModelWithCorners.interior_prod]
      exact ⟨BoundarylessManifold.isInteriorPoint, hy⟩)
    (Eventually.of_forall fun p => (contMDiff_fst.prodMk hθ) p)
    (bijective_mfderiv_prodMk_fst hθ _)
  have hval : φ (t, (θ t).symm y) = (t, y) := (hφ hxφ).symm.trans (by simp)
  have hmem : (t, y) ∈ φ.target := hval ▸ φ.map_source hxφ
  have hinv := φ.contMDiffOn_invFun.contMDiffAt (φ.open_target.mem_nhds hmem)
  refine ((contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := I) _).comp (t, y) hinv).congr_of_eventuallyEq ?_
  filter_upwards [φ.open_target.mem_nhds hmem] with q hq
  have h2 : (fun p : ℝ × M => (p.1, θ p.1 p.2)) (φ.symm q) = q :=
    (hφ (φ.map_target hq)).trans (φ.right_inv hq)
  have h1 : (φ.symm q).1 = q.1 := (congrArg Prod.fst h2 :)
  have h3 : θ (φ.symm q).1 (φ.symm q).2 = q.2 := (congrArg Prod.snd h2 :)
  show (θ q.1).symm q.2 = (φ.symm q).2
  rw [← h3, h1, Diffeomorph.symm_apply_apply]

/-- **The differentials of a smooth family act continuously**, jointly with the time. -/
theorem continuous_tangentMap_family {θ : ℝ → M → M}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × M => θ q.1 q.2) :
    Continuous fun p : ℝ × TangentBundle I M => tangentMap I I (θ p.1) p.2 := by
  refine ((hθ.continuous_tangentMap (by simp)).comp
    (((contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ)) (M := ℝ) (I' := I) (M' := M)
      (n := 0)).continuous).comp (f := fun p : ℝ × TangentBundle I M =>
        ((⟨p.1, 0⟩ : TangentBundle 𝓘(ℝ) ℝ), p.2)) ?_)).congr fun p => ?_
  · exact ((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ) (M := ℝ)) (IB := 𝓘(ℝ))
      (n := 0)).continuous.comp continuous_fst).prodMk continuous_snd
  · refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv (𝓘(ℝ).prod I) I (fun q : ℝ × M => θ q.1 q.2) (p.1, p.2.proj) (0, p.2.2) =
      mfderiv I I (θ p.1) p.2.proj p.2.2
    refine (mfderiv_prod_eq_add_apply (hθ.mdifferentiableAt (by simp))).trans ?_
    refine (congrArg (· + _) (map_zero _)).trans ((zero_add _).trans ?_)
    rfl

/-- **Tangent vectors pulled back by a family.**  If the times, the base points and the images
under the differentials are continuous, then so are the tangent vectors. -/
theorem continuousWithinAt_of_tangentMap_family [FiniteDimensional ℝ E]
    {θ : ℝ → M ≃ₘ^∞⟮I, I⟯ M}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × M => θ q.1 q.2) {X : Type*}
    [TopologicalSpace X] {s : Set X} {x₀ : X} {τ : X → ℝ} {G F : X → TangentBundle I M}
    (hGF : ∀ x ∈ insert x₀ s, tangentMap I I (θ (τ x)) (G x) = F x)
    (hτ : ContinuousWithinAt τ s x₀) (hG : ContinuousWithinAt (fun x => (G x).proj) s x₀)
    (hF : ContinuousWithinAt F s x₀) : ContinuousWithinAt G s x₀ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hz : ∀ {Y : X → TangentBundle I M}, ContinuousWithinAt Y s x₀ → ContinuousWithinAt
      (fun x => (equivTangentBundleProd 𝓘(ℝ) ℝ I M).symm
        ((⟨τ x, 0⟩ : TangentBundle 𝓘(ℝ) ℝ), Y x)) s x₀ := fun {Y} hY =>
    ContinuousAt.comp_continuousWithinAt
      (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ)) (M := ℝ) (I' := I) (M' := M)
        (n := 0)).continuous.continuousAt
      ((((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ) (M := ℝ)) (IB := 𝓘(ℝ))
        (n := 0)).continuous.continuousAt).comp_continuousWithinAt hτ).prodMk hY)
  have h := continuousWithinAt_of_tangentMap (f := fun p : ℝ × M => (p.1, θ p.1 p.2))
    (contMDiff_fst.prodMk hθ) (bijective_mfderiv_prodMk_fst hθ)
    (G := fun x => (equivTangentBundleProd 𝓘(ℝ) ℝ I M).symm
      ((⟨τ x, 0⟩ : TangentBundle 𝓘(ℝ) ℝ), G x))
    (F := fun x => (equivTangentBundleProd 𝓘(ℝ) ℝ I M).symm
      ((⟨τ x, 0⟩ : TangentBundle 𝓘(ℝ) ℝ), F x))
    (fun x hx => ?_) (hτ.prodMk hG) (hz hF)
  · exact (continuous_snd.continuousAt.comp_continuousWithinAt
      ((contMDiff_equivTangentBundleProd (I := 𝓘(ℝ)) (M := ℝ) (I' := I) (M' := M)
        (n := 0)).continuous.continuousAt.comp_continuousWithinAt h)).congr
      (fun x _ => by simp) (by simp)
  · rw [← hGF x hx]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (fun p : ℝ × M => (p.1, θ p.1 p.2))
      (τ x, (G x).proj) (0, (G x).2) = (0, mfderiv I I (θ (τ x)) (G x).proj (G x).2)
    exact mfderiv_apply_inr_of_fst_eq ((contMDiff_fst.prodMk hθ).mdifferentiableAt (by simp))
      (fun p => rfl) _

end Manifold

end
