/-
Generic linear shears of a manifold immersed in `E × ℝ`: the height becomes a Morse function.
-/
import Canon.Lemmas.Analysis.GenericShear
import Canon.Lemmas.Analysis.VerticalShear
import Canon.Lemmas.Manifold.MorseGeneric
import Canon.Lemmas.Bordism.MorseValues
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Generic shears of an immersed manifold

Let `f` be a smooth map from a manifold `M`, with or without boundary, to `E × ℝ`, with `E`
finite-dimensional; the second coordinate of `E × ℝ` is the height.  The linear shear
`(x, s) ↦ (x, s + ℓ x)` by a linear functional `ℓ` on `E` replaces the height `y ↦ (f y).2` on `M`
by `y ↦ (f y).2 + ℓ (f y).1`.

* `Manifold.ae_forall_isNondegenerateCriticalPoint_shear`: for almost every `ℓ`, every critical
  point of the sheared height which is an interior point of `M` at which `f` is an immersion is
  non-degenerate.
* `Manifold.eventually_forall_not_isCriticalPoint_comp`: for a continuous family `ψ p` of
  functions on a normed space and a map `f` into it, having no critical point of `ψ p ∘ f` on a
  compact set is an open condition on the parameter `p`.
* `Manifold.injective_mfderiv_vertical`: a map `(x, s) ↦ (x, s + σ (x, s))` of `E × ℝ` keeps an
  immersion an immersion where the derivative of `s ↦ s + σ (x, s)` does not vanish.
* `Manifold.exists_norm_lt_forall_isNondegenerateCriticalPoint_shear`: on a compact manifold,
  for a shear cut off by a function `β` of the height, `(x, s) ↦ (x, s + β s * ℓ x)`: if the
  critical points of the height lie at heights near which `β` is `1`, and the points at these
  heights are interior points at which `f` is an immersion, then for arbitrarily small generic
  `ℓ` the sheared height has only non-degenerate critical points, at such heights.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Chart

variable [IsManifold I ∞ M] {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- A smooth map whose differential is injective at a point has injective derivative there when
read in a chart, at the interior points of the target of the chart. -/
theorem injective_fderiv_comp_extChartAt_symm {f : M → A} (hf : ContMDiff I 𝓘(ℝ, A) ∞ f)
    (x₀ : M) {y : V} (hy : y ∈ interior (extChartAt I x₀).target)
    (h : Function.Injective (mfderiv I 𝓘(ℝ, A) f ((extChartAt I x₀).symm y))) :
    Function.Injective (fderiv ℝ (f ∘ (extChartAt I x₀).symm) y) := by
  have hφ := isLocalDiffeomorphAt_extChartAt_symm (I := I) x₀ hy
  have hφd : MDifferentiableAt 𝓘(ℝ, V) I (extChartAt I x₀).symm y :=
    hφ.mdifferentiableAt (by simp)
  have hfd : MDifferentiableAt I 𝓘(ℝ, A) f ((extChartAt I x₀).symm y) :=
    hf.mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, A) (f ∘ (extChartAt I x₀).symm) y =
      (mfderiv I 𝓘(ℝ, A) f ((extChartAt I x₀).symm y)).comp
        (mfderiv 𝓘(ℝ, V) I (extChartAt I x₀).symm y) := mfderiv_comp y hfd hφd
  rw [← mfderiv_eq_fderiv, hcomp]
  exact h.comp (hφ.mfderivToContinuousLinearEquiv (by simp)).injective

end Chart

section Generic

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I ∞ M]
  [SecondCountableTopology M]

/-- **Generic linear shears make the height a Morse function.**  Let `f` be a smooth map from a
manifold `M` to `E × ℝ`.  For almost every linear functional `ℓ` on `E`, every critical point of
the sheared height `y ↦ (f y).2 + ℓ (f y).1` which is an interior point of `M` at which the
differential of `f` is injective is a non-degenerate critical point. -/
theorem ae_forall_isNondegenerateCriticalPoint_shear [MeasurableSpace (E →L[ℝ] ℝ)]
    [BorelSpace (E →L[ℝ] ℝ)] (μ : Measure (E →L[ℝ] ℝ)) [μ.IsAddHaarMeasure] {f : M → E × ℝ}
    (hf : ContMDiff I 𝓘(ℝ, E × ℝ) ∞ f) :
    ∀ᵐ ℓ ∂μ, ∀ x, I.IsInteriorPoint x → Function.Injective (mfderiv I 𝓘(ℝ, E × ℝ) f x) →
      IsCriticalPoint I (fun y => (f y).2 + ℓ (f y).1) x →
        IsNondegenerateCriticalPointB I (fun y => (f y).2 + ℓ (f y).1) x := by
  -- the part of the chart domain at `x₀` that the chart sends to the interior of its target
  set N : M → Set M := fun x₀ =>
    (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' interior (extChartAt I x₀).target with hN
  have hNo : ∀ x₀, IsOpen (N x₀) := fun x₀ =>
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀)
      isOpen_interior
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable N hNo
  have hchart : ∀ x₀ : M, ∀ᵐ ℓ ∂μ, ∀ y ∈ interior (extChartAt I x₀).target,
      Function.Injective (fderiv ℝ (f ∘ (extChartAt I x₀).symm) y) →
      fderiv ℝ (fun q => ((f ∘ (extChartAt I x₀).symm) q).2 +
        ℓ ((f ∘ (extChartAt I x₀).symm) q).1) y = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ fun q => ((f ∘ (extChartAt I x₀).symm) q).2 +
        ℓ ((f ∘ (extChartAt I x₀).symm) q).1) y) := fun x₀ =>
    GenericShear.ae_forall_injective_fderiv_shear μ isOpen_interior
      (contDiffOn_comp_extChartAt_symm hf x₀)
  filter_upwards [(ae_ball_iff hT).2 fun x₀ _ => hchart x₀] with ℓ hℓ x hx himm hcrit
  have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y => (f y).2 + ℓ (f y).1 :=
    ((ContinuousLinearMap.snd ℝ E ℝ).contMDiff.comp hf).add
      ((ℓ.comp (ContinuousLinearMap.fst ℝ E ℝ)).contMDiff.comp hf)
  have hxN : x ∈ ⋃ x₀ ∈ T, N x₀ := by
    rw [hcov]
    exact mem_iUnion.2 ⟨x, mem_extChartAt_source x, ModelWithCorners.isInteriorPoint_iff.1 hx⟩
  obtain ⟨x₀, hx₀, hxs, hy⟩ := mem_iUnion₂.1 hxN
  have hxy : (extChartAt I x₀).symm (extChartAt I x₀ x) = x := (extChartAt I x₀).left_inv hxs
  have hy' : extChartAt I x₀ x ∈ interior (extChartAt I x₀).target := hy
  rw [← hxy] at himm hcrit ⊢
  have h1 := hℓ x₀ hx₀ _ hy' (injective_fderiv_comp_extChartAt_symm hf x₀ hy' himm)
    ((isCriticalPoint_extChartAt_symm_iff hsm x₀ hy').1 hcrit)
  refine (isNondegenerateCriticalPoint_extChartAt_symm_iff hsm x₀ hy').2
    ⟨(isCriticalPoint_extChartAt_symm_iff hsm x₀ hy').1 hcrit, fun u hu => ?_⟩
  by_contra hcon
  push Not at hcon
  exact hu (h1 ((ContinuousLinearMap.ext hcon).trans (map_zero _).symm))

end Generic

section Stability

variable [IsManifold I 1 M] {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {P : Type*} [TopologicalSpace P]

/-- The differential of a continuously differentiable map from a manifold to a normed space is a
continuous map on the tangent bundle. -/
theorem continuous_mfderiv_apply_of_contMDiff {f : M → A} (hf : ContMDiff I 𝓘(ℝ, A) 1 f) :
    Continuous fun ξ : TangentBundle I M => (mfderiv I 𝓘(ℝ, A) f ξ.1 ξ.2 : A) := by
  have h1 : Continuous (tangentMap I 𝓘(ℝ, A) f) := hf.continuous_tangentMap le_rfl
  have h2 : Continuous fun q : TangentBundle 𝓘(ℝ, A) A => (q.2 : A) :=
    continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, A)).continuous
  exact h2.comp h1

/-- **Having no critical point on a compact set is an open condition.**  Let `f` be a
continuously differentiable map from a manifold to a normed space `A` and let `ψ p` be
differentiable functions on `A` whose derivatives depend continuously on the parameter `p` and on
the point.  If `ψ p₀ ∘ f` has no critical point on the compact set `K`, then `ψ p ∘ f` has no
critical point on `K` for all `p` near `p₀`. -/
theorem eventually_forall_not_isCriticalPoint_comp {f : M → A} (hf : ContMDiff I 𝓘(ℝ, A) 1 f)
    {ψ : P → A → ℝ} (hψ : ∀ p z, DifferentiableAt ℝ (ψ p) z)
    (hψc : Continuous fun q : P × A => fderiv ℝ (ψ q.1) q.2) {p₀ : P} {K : Set M}
    (hK : IsCompact K) (h : ∀ x ∈ K, ¬ IsCriticalPoint I (ψ p₀ ∘ f) x) :
    ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K, ¬ IsCriticalPoint I (ψ p ∘ f) x := by
  have hfd : ∀ x, MDifferentiableAt I 𝓘(ℝ, A) f x := fun x =>
    (hf x).mdifferentiableAt one_ne_zero
  have hψd : ∀ p x, MDifferentiableAt 𝓘(ℝ, A) 𝓘(ℝ, ℝ) (ψ p) (f x) := fun p x =>
    (hψ p (f x)).mdifferentiableAt
  -- the differential of `ψ p ∘ f` as a function of the parameter and the tangent vector
  let G : P × TangentBundle I M → ℝ := fun q =>
    fderiv ℝ (ψ q.1) (f q.2.1) (mfderiv I 𝓘(ℝ, A) f q.2.1 q.2.2)
  have hG : Continuous G := by
    have h1 : Continuous fun q : P × TangentBundle I M => fderiv ℝ (ψ q.1) (f q.2.1) :=
      hψc.comp (continuous_fst.prodMk
        (hf.continuous.comp ((FiberBundle.continuous_proj V (TangentSpace I (M := M))).comp
          continuous_snd)))
    exact h1.clm_apply ((continuous_mfderiv_apply_of_contMDiff hf).comp continuous_snd)
  have hder : ∀ (p : P) (ξ : TangentBundle I M),
      mfderiv I 𝓘(ℝ, ℝ) (ψ p ∘ f) ξ.1 ξ.2 = G (p, ξ) := by
    intro p ξ
    rw [mfderiv_comp ξ.1 (hψd p ξ.1) (hfd ξ.1), mfderiv_eq_fderiv]
    rfl
  refine hK.induction_on (p := fun S => ∀ᶠ p in 𝓝 p₀, ∀ x ∈ S, ¬ IsCriticalPoint I (ψ p ∘ f) x)
    (Eventually.of_forall fun _ _ hx => absurd hx (notMem_empty _)) ?_ ?_ ?_
  · intro S T hST hT
    exact hT.mono fun p hp x hx => hp x (hST hx)
  · intro S T hS hT
    filter_upwards [hS, hT] with p hpS hpT x hx
    rcases hx with hx | hx
    · exact hpS x hx
    · exact hpT x hx
  · intro x₀ hx₀
    have hne : mfderiv I 𝓘(ℝ, ℝ) (ψ p₀ ∘ f) x₀ ≠ 0 := fun h0 =>
      h x₀ hx₀ ⟨(hψd p₀ x₀).comp x₀ (hfd x₀), h0⟩
    obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, G (p₀, ⟨x₀, v⟩) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (ContinuousLinearMap.ext fun v => (hder p₀ ⟨x₀, v⟩).trans (hcon v))
    have hopen : IsOpen {q | G q ≠ 0} := isOpen_ne_fun hG continuous_const
    obtain ⟨U, N, hU, hN, hp₀U, hξN, hUN⟩ := isOpen_prod_iff.1 hopen p₀ ⟨x₀, v⟩ hv
    have hproj : IsOpen (Bundle.TotalSpace.proj '' N) :=
      (FiberBundle.isOpenMap_proj V (TangentSpace I (M := M))) N hN
    refine ⟨Bundle.TotalSpace.proj '' N,
      mem_nhdsWithin_of_mem_nhds (hproj.mem_nhds ⟨⟨x₀, v⟩, hξN, rfl⟩), ?_⟩
    filter_upwards [hU.mem_nhds hp₀U] with p hp
    rintro _ ⟨ξ, hξ, rfl⟩ ⟨-, hcrit⟩
    refine hUN (mk_mem_prod hp hξ) ?_
    rw [← hder p ξ, hcrit]
    rfl

end Stability

section Cutoff

/-- The differential of the height sheared by a linear functional `ℓ`, the shear being cut off by
a function `β` of the height. -/
theorem hasFDerivAt_cutoffShear {β : ℝ → ℝ} (hβ : Differentiable ℝ β) (ℓ : E →L[ℝ] ℝ)
    (z : E × ℝ) :
    HasFDerivAt (fun z : E × ℝ => z.2 + β z.2 * ℓ z.1)
      (ContinuousLinearMap.snd ℝ E ℝ + (β z.2 • ℓ.comp (ContinuousLinearMap.fst ℝ E ℝ) +
        ℓ z.1 • deriv β z.2 • ContinuousLinearMap.snd ℝ E ℝ)) z :=
  hasFDerivAt_snd.add
    (((hβ z.2).hasDerivAt.comp_hasFDerivAt z hasFDerivAt_snd).mul
      (ℓ.hasFDerivAt.comp z hasFDerivAt_fst))

/-- **A vertical map keeps an immersion an immersion.**  If the differential of `f` at `x` is
injective and the derivative of `s ↦ s + σ (x, s)` does not vanish at the point `f x`, then the
differential of `y ↦ ((f y).1, (f y).2 + σ (f y))` at `x` is injective. -/
theorem injective_mfderiv_vertical {f : M → E × ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, E × ℝ) f x)
    (h : Function.Injective (mfderiv I 𝓘(ℝ, E × ℝ) f x)) {σ : E × ℝ → ℝ}
    (hσ : DifferentiableAt ℝ σ (f x)) (hne : 1 + fderiv ℝ σ (f x) (0, 1) ≠ 0) :
    Function.Injective
      (mfderiv I 𝓘(ℝ, E × ℝ) (fun y => ((f y).1, (f y).2 + σ (f y))) x) := by
  have hΨ : MDifferentiableAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ)
      (fun z : E × ℝ => (z.1, z.2 + σ z)) (f x) :=
    (VerticalShear.hasFDerivAt_vertical hσ).differentiableAt.mdifferentiableAt
  have hcomp : mfderiv I 𝓘(ℝ, E × ℝ) ((fun z : E × ℝ => (z.1, z.2 + σ z)) ∘ f) x =
      (mfderiv 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) (fun z : E × ℝ => (z.1, z.2 + σ z)) (f x)).comp
        (mfderiv I 𝓘(ℝ, E × ℝ) f x) := mfderiv_comp x hΨ hf
  show Function.Injective
    (mfderiv I 𝓘(ℝ, E × ℝ) ((fun z : E × ℝ => (z.1, z.2 + σ z)) ∘ f) x)
  rw [hcomp, mfderiv_eq_fderiv]
  exact (VerticalShear.injective_fderiv hσ hne).comp h

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I ∞ M] [CompactSpace M]

/-- **A generic small shear, cut off in the height, makes the height a Morse function.**  Let
`f` be a smooth map from a compact manifold `M` to `E × ℝ` and let `β` be a smooth function of
the height.  Suppose that every critical point of the height `y ↦ (f y).2` lies at a height near
which `β` is `1`, and that the points at such heights are interior points of `M` at which the
differential of `f` is injective.  Then there are arbitrarily small linear functionals `ℓ` on `E`
such that every critical point of the sheared height `y ↦ (f y).2 + β (f y).2 * ℓ (f y).1` lies at
a height near which `β` is `1` and is non-degenerate. -/
theorem exists_norm_lt_forall_isNondegenerateCriticalPoint_shear {f : M → E × ℝ}
    (hf : ContMDiff I 𝓘(ℝ, E × ℝ) ∞ f) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hcrit : ∀ x, IsCriticalPoint I (fun y => (f y).2) x → β =ᶠ[𝓝 (f x).2] 1)
    (hint : ∀ x, β =ᶠ[𝓝 (f x).2] 1 →
      I.IsInteriorPoint x ∧ Function.Injective (mfderiv I 𝓘(ℝ, E × ℝ) f x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ : E →L[ℝ] ℝ, ‖ℓ‖ < ε ∧
      ∀ x, IsCriticalPoint I (fun y => (f y).2 + β (f y).2 * ℓ (f y).1) x →
        β =ᶠ[𝓝 (f x).2] 1 ∧
          IsNondegenerateCriticalPointB I (fun y => (f y).2 + β (f y).2 * ℓ (f y).1) x := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hβd : Differentiable ℝ β := hβ.differentiable (by simp)
  have hT : Continuous fun y => (f y).2 := continuous_snd.comp hf.continuous
  -- the transition region
  set K : Set M := {x | ¬ β =ᶠ[𝓝 (f x).2] 0 ∧ ¬ β =ᶠ[𝓝 (f x).2] 1} with hKdef
  have hopen : ∀ c : ℝ, IsOpen {x : M | β =ᶠ[𝓝 (f x).2] fun _ => c} := by
    intro c
    have h1 : IsOpen {t : ℝ | β =ᶠ[𝓝 t] fun _ => c} :=
      isOpen_iff_mem_nhds.2 fun t ht => eventually_eventually_nhds.2 ht
    exact h1.preimage hT
  have hK : IsCompact K := by
    have hcl : IsClosed K := by
      have : K = {x : M | β =ᶠ[𝓝 (f x).2] fun _ => 0}ᶜ ∩ {x : M | β =ᶠ[𝓝 (f x).2] fun _ => 1}ᶜ :=
        rfl
      rw [this]
      exact (hopen 0).isClosed_compl.inter (hopen 1).isClosed_compl
    exact hcl.isCompact
  -- the sheared heights as a family of functions on `E × ℝ`
  set ψ : (E →L[ℝ] ℝ) → E × ℝ → ℝ := fun ℓ z => z.2 + β z.2 * ℓ z.1 with hψdef
  have hψ : ∀ ℓ z, DifferentiableAt ℝ (ψ ℓ) z := fun ℓ z =>
    (hasFDerivAt_cutoffShear hβd ℓ z).differentiableAt
  have hψc : Continuous fun q : (E →L[ℝ] ℝ) × (E × ℝ) => fderiv ℝ (ψ q.1) q.2 := by
    have hβ' : Continuous (deriv β) := hβ.continuous_deriv (by simp)
    have e : (fun q : (E →L[ℝ] ℝ) × (E × ℝ) => fderiv ℝ (ψ q.1) q.2) = fun q =>
        ContinuousLinearMap.snd ℝ E ℝ + (β q.2.2 • q.1.comp (ContinuousLinearMap.fst ℝ E ℝ) +
          q.1 q.2.1 • deriv β q.2.2 • ContinuousLinearMap.snd ℝ E ℝ) :=
      funext fun q => (hasFDerivAt_cutoffShear hβd q.1 q.2).fderiv
    rw [e]
    have c1 : Continuous fun q : (E →L[ℝ] ℝ) × (E × ℝ) => β q.2.2 :=
      hβ.continuous.comp (continuous_snd.comp continuous_snd)
    have c2 : Continuous fun q : (E →L[ℝ] ℝ) × (E × ℝ) =>
        q.1.comp (ContinuousLinearMap.fst ℝ E ℝ) := continuous_fst.clm_comp continuous_const
    have c3 : Continuous fun q : (E →L[ℝ] ℝ) × (E × ℝ) => q.1 q.2.1 :=
      continuous_fst.clm_apply (continuous_fst.comp continuous_snd)
    have c4 : Continuous fun q : (E →L[ℝ] ℝ) × (E × ℝ) => deriv β q.2.2 :=
      hβ'.comp (continuous_snd.comp continuous_snd)
    exact continuous_const.add ((c1.smul c2).add (c3.smul (c4.smul continuous_const)))
  have h0 : ψ 0 ∘ f = fun y => (f y).2 := by
    funext y
    simp [hψdef]
  have hev : ∀ᶠ ℓ in 𝓝 (0 : E →L[ℝ] ℝ), ∀ x ∈ K, ¬ IsCriticalPoint I (ψ ℓ ∘ f) x := by
    refine eventually_forall_not_isCriticalPoint_comp
      (hf.of_le (by exact_mod_cast le_top)) hψ hψc hK fun x hx hc => ?_
    rw [h0] at hc
    exact hx.2 (hcrit x hc)
  obtain ⟨t, htsub, hto, h0t⟩ := eventually_nhds_iff.1 hev
  -- a generic small functional
  let _ : MeasurableSpace (E →L[ℝ] ℝ) := borel _
  have : BorelSpace (E →L[ℝ] ℝ) := ⟨rfl⟩
  have hae := ae_forall_isNondegenerateCriticalPoint_shear
    (Measure.addHaar : Measure (E →L[ℝ] ℝ)) hf
  have hO : IsOpen (Metric.ball (0 : E →L[ℝ] ℝ) ε ∩ t) := Metric.isOpen_ball.inter hto
  have hpos : (Measure.addHaar : Measure (E →L[ℝ] ℝ)) (Metric.ball (0 : E →L[ℝ] ℝ) ε ∩ t) ≠ 0 :=
    (hO.measure_pos _ ⟨0, Metric.mem_ball_self hε, h0t⟩).ne'
  obtain ⟨ℓ, hℓ, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae hae)
  refine ⟨ℓ, mem_ball_zero_iff.1 hℓ.1, fun x hx => ?_⟩
  have hxK : x ∉ K := fun hxK => htsub ℓ hℓ.2 x hxK hx
  have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y => (f y).2 + ℓ (f y).1 :=
    ((ContinuousLinearMap.snd ℝ E ℝ).contMDiff.comp hf).add
      ((ℓ.comp (ContinuousLinearMap.fst ℝ E ℝ)).contMDiff.comp hf)
  by_cases h1 : β =ᶠ[𝓝 (f x).2] 1
  · refine ⟨h1, ?_⟩
    have hloc : ∀ᶠ y in 𝓝 x, (f y).2 + β (f y).2 * ℓ (f y).1 = (f y).2 + ℓ (f y).1 + 0 := by
      filter_upwards [hT.continuousAt.eventually h1] with y hy
      rw [hy]
      simp
    obtain ⟨hxi, himm⟩ := hint x h1
    have hc : IsCriticalPoint I (fun y => (f y).2 + ℓ (f y).1) x :=
      (isCriticalPoint_congr_add_const hloc).1 hx
    exact (isNondegenerateCriticalPoint_congr_add_const hxi
      ((hsm x).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) hloc).2
      (hgood x hxi himm hc)
  · exfalso
    have h2 : β =ᶠ[𝓝 (f x).2] 0 := by
      by_contra h2
      exact hxK ⟨h2, h1⟩
    have hloc : ∀ᶠ y in 𝓝 x, (f y).2 + β (f y).2 * ℓ (f y).1 = (f y).2 + 0 := by
      filter_upwards [hT.continuousAt.eventually h2] with y hy
      rw [hy]
      simp
    exact h1 (hcrit x ((isCriticalPoint_congr_add_const hloc).1 hx))

end Cutoff

end Manifold
