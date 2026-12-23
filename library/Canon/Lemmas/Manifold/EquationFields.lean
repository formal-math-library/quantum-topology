/-
Fields which preserve a submanifold of codimension two with its local equations.
-/
import Canon.Lemmas.Manifold.EquationSystem
import Canon.Lemmas.Manifold.DerivativeSection
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Fields which multiply local equations by factors

Let `f` be a local equation of a submanifold of codimension two.  A field `Y` with `Y f = k f` for
a smooth function `k` is tangent to the submanifold, and its flow carries local equations to local
equations.

## Main definitions

* `Manifold.derivAlong`: the derivative of a complex function along a field.
* `Manifold.IsScaledAt`: the derivative along a field is a multiple of the function.

## Main results

* `Manifold.IsScaledAt.of_isConformalAt`: the condition does not depend on the local equation.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The derivative of the complex function `f` along the field `Y`. -/
def derivAlong (Y : (x : M) → TangentSpace I x) (f : M → ℂ) (x : M) : ℂ :=
  mfderiv I 𝓘(ℝ, ℂ) f x (Y x)

/-- Near `x` the derivative of `f` along the field `Y` is a smooth multiple of `f`. -/
def IsScaledAt (Y : (x : M) → TangentSpace I x) (f : M → ℂ) (x : M) : Prop :=
  ∃ k : M → ℂ, ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ k y ∧ derivAlong Y f y = k y * f y

variable {Y : (x : M) → TangentSpace I x} {f g : M → ℂ} {x : M}

theorem derivAlong_mul {a : M → ℂ} (ha : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ a x)
    (hg : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g x) :
    derivAlong Y (fun z => a z * g z) x = a x * derivAlong Y g x + g x * derivAlong Y a x :=
  congrArg (fun L : E →L[ℝ] ℂ => L (Y x)) ((ha.mdifferentiableAt (by simp)).hasMFDerivAt.mul
    (hg.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv

theorem derivAlong_conj (hg : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g x) :
    derivAlong Y (fun z => conj (g z)) x = conj (derivAlong Y g x) :=
  congrArg (fun L : E →L[ℝ] ℂ => L (Y x))
    (Complex.conjCLE.toContinuousLinearMap.hasMFDerivAt.comp x
      (hg.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv

theorem derivAlong_congr (h : f =ᶠ[𝓝 x] g) : derivAlong Y f x = derivAlong Y g x :=
  congrArg (fun L : E →L[ℝ] ℂ => L (Y x)) h.mfderiv_eq

namespace IsScaledAt

variable [IsManifold I ∞ M]

theorem of_ne_zero
    (hY : ∀ᶠ y in 𝓝 x, ContMDiffAt I I.tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle I M)) y)
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f y) (h0 : f x ≠ 0) : IsScaledAt Y f x := by
  refine ⟨fun y => derivAlong Y f y * (f y)⁻¹, ?_⟩
  filter_upwards [hY, hf.eventually_nhds, hf.self_of_nhds.continuousAt.eventually_ne h0] with
    y hy hfy hy0
  obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.1 hfy
  exact ⟨contMDiffAt_complex_mul (contMDiffAt_mfderiv_section hOo hyO
    (fun z hz => (hO z hz).contMDiffWithinAt) hy) (contMDiffAt_complex_inv
      hfy.self_of_nhds hy0), (inv_mul_cancel_right₀ hy0 _).symm⟩

/-- The condition does not depend on the local equation. -/
theorem of_isConformalAt
    (hY : ∀ᶠ y in 𝓝 x, ContMDiffAt I I.tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle I M)) y)
    (hg : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g y) (h : IsConformalAt I f g x)
    (hs : IsScaledAt Y g x) : IsScaledAt Y f x := by
  obtain ⟨a, ha, h0, h⟩ := h
  obtain ⟨b, hb⟩ := of_ne_zero hY ha h0
  obtain ⟨k, hk⟩ := hs
  rcases h with h | h
  · refine ⟨fun y => b y + k y, ?_⟩
    filter_upwards [ha, hb, hk, hg, h.eventually_nhds] with y hay hby hky hgy hy
    refine ⟨hby.1.add hky.1, ?_⟩
    rw [derivAlong_congr hy, hy.self_of_nhds, derivAlong_mul hay hgy, hby.2, hky.2]
    ring
  · refine ⟨fun y => b y + conj (k y), ?_⟩
    filter_upwards [ha, hb, hk, hg, h.eventually_nhds] with y hay hby hky hgy hy
    refine ⟨hby.1.add (contMDiffAt_complex_conj hky.1), ?_⟩
    rw [derivAlong_congr hy, hy.self_of_nhds, derivAlong_mul hay
      (contMDiffAt_complex_conj hgy), derivAlong_conj hgy, hby.2, hky.2, map_mul]
    ring

end IsScaledAt

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

/-- **Local fields which scale functions are glued** by a partition of unity. -/
theorem exists_field_isScaledAt {t : (x : M) → Set (TangentSpace I x)} (ht : ∀ x, Convex ℝ (t x))
    {P : M → Set (M → ℂ)}
    (hloc : ∀ p : M, ∃ O ∈ 𝓝 p, ∃ Y : (x : M) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M)) O ∧
        ∀ q ∈ O, Y q ∈ t q ∧ ∀ f ∈ P q, IsScaledAt Y f q) :
    ∃ W : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle I M)) ∧
        ∀ q, W q ∈ t q ∧ ∀ f ∈ P q, IsScaledAt W f q := by
  choose O hO Y hY hq using hloc
  obtain ⟨ρ, hρ⟩ : ∃ ρ : SmoothPartitionOfUnity M I M univ,
      ρ.IsSubordinate fun x => interior (O x) :=
    SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ _ (fun _ => isOpen_interior)
      fun x _ => mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hO x)⟩
  have hmem : ∀ {x j}, x ∈ tsupport (ρ j) → x ∈ O j := fun {x j} hx => interior_subset (hρ j hx)
  refine ⟨fun x => ∑ᶠ j, ρ j x • Y j x, ?_, fun q => ⟨?_, fun f hf => ?_⟩⟩
  · refine ContMDiff.finsum_section_of_locallyFinite (ρ.locallyFinite.subset fun j x hx => ?_)
      fun j => ?_
    · exact left_ne_zero_of_smul hx
    · exact ContMDiffOn.smul_section_of_tsupport (ρ j).contMDiff.contMDiffOn isOpen_interior (hρ j)
        ((hY j).mono interior_subset)
  · exact (ht q).finsum_mem (fun j => ρ.nonneg j q) (ρ.sum_eq_one (mem_univ q)) fun j hj =>
      (hq j q (hmem (subset_closure (mem_support.2 hj)))).1
  · have hk : ∀ j, ∃ k : M → ℂ, j ∈ ρ.fintsupport q → ∀ᶠ y in 𝓝 q, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ k y ∧
        derivAlong (Y j) f y = k y * f y := fun j => by
      by_cases hj : j ∈ ρ.fintsupport q
      · obtain ⟨k, hk⟩ := (hq j q (hmem ((ρ.mem_fintsupport_iff q j).1 hj))).2 f hf
        exact ⟨k, fun _ => hk⟩
      · exact ⟨0, fun h => (hj h).elim⟩
    choose k hk using hk
    refine ⟨fun y => ∑ j ∈ ρ.fintsupport q, (ρ j y : ℂ) * k j y, ?_⟩
    filter_upwards [(Finset.eventually_all _).2 hk, ρ.eventually_finsupport_subset q] with y hy hs
    refine ⟨contMDiffAt_finsetSum fun j hj => contMDiffAt_complex_mul
      (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp y (ρ j).contMDiff.contMDiffAt)
        (hy j hj).1, ?_⟩
    have h1 : (∑ᶠ j, ρ j y • Y j y) = ∑ j ∈ ρ.fintsupport q, ρ j y • Y j y :=
      finsum_eq_sum_of_support_subset _ fun j hj => hs (by
        rw [ρ.mem_finsupport]
        exact left_ne_zero_of_smul hj)
    have h2 : derivAlong (fun x => ∑ᶠ j, ρ j x • Y j x) f y =
        ∑ j ∈ ρ.fintsupport q, (ρ j y : ℂ) * derivAlong (Y j) f y := by
      refine (congrArg (mfderiv I 𝓘(ℝ, ℂ) f y) h1).trans ((map_sum _ _ _).trans ?_)
      exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans Complex.real_smul
    rw [h2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj => by rw [(hy j hj).2, mul_assoc]

end Manifold
