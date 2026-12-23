/-
Transversality of a moving curve and a fixed one is stable under small perturbations.
-/
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.Transparency.HitSet

/-!
# Transversality is an open condition

Let `Φ (v, q)` be a family of moving curves, smooth jointly in the parameter `v` and in
`q = (θ, u)`, and let `c` be a fixed curve.  If for the parameter `v₀` every meeting
`Φ (v₀, q) = c s` with `(q, s)` in a compact set is transverse, the same holds for all parameters
near `v₀`.

## Main results

* `Skein.Transparency.eventually_injective_of_meeting`: near a transverse meeting every meeting
  is transverse.
* `Skein.Transparency.eventually_forall_injective`: the statement for a compact set.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Transparency

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The derivative of a smooth map of a normed space read in a chart is the differential of the
map followed by the differential of the chart. -/
theorem fderiv_extChartAt_comp_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → M} (hf : ContMDiff 𝓘(ℝ, F) I ∞ f) (y : M) {x : F}
    (hx : f x ∈ (extChartAt I y).source) :
    fderiv ℝ (extChartAt I y ∘ f) x =
      (mfderiv I 𝓘(ℝ, E) (extChartAt I y) (f x) : E →L[ℝ] E).comp
        (mfderiv 𝓘(ℝ, F) I f x : F →L[ℝ] E) := by
  have hfd : MDifferentiableAt 𝓘(ℝ, F) I f x := (hf.mdifferentiable (by simp)) x
  have hcd : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I y) (f x) :=
    mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hx)
  have hcomp := mfderiv_comp x hcd hfd
  rw [mfderiv_eq_fderiv] at hcomp
  exact hcomp

omit [IsManifold I ∞ M] in
/-- The member of parameter `v` of a smooth family of maps of the plane is smooth. -/
theorem contMDiff_member {Φ : P × (ℝ × ℝ) → M} (hΦ : ContMDiff 𝓘(ℝ, P × (ℝ × ℝ)) I ∞ Φ) (v : P) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => Φ (v, q) :=
  hΦ.comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id))

/-- A linear map after two linear maps of the factors is the linear map after their difference. -/
theorem comp_fst_sub_comp_snd (L : E →L[ℝ] E) (A : ℝ × ℝ →L[ℝ] E) (B : ℝ →L[ℝ] E) :
    (L.comp A).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) -
      (L.comp B).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) = L.comp (A.coprod (-B)) := by
  ext <;> simp


/-- Near a meeting at which the joint differential of the moving curve and the fixed one is
injective, this holds at every meeting, also for nearby parameters of the family. -/
theorem eventually_injective_of_meeting {Φ : P × (ℝ × ℝ) → M} {c : ℝ → M}
    (hΦ : ContMDiff 𝓘(ℝ, P × (ℝ × ℝ)) I ∞ Φ) (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c)
    {v₀ : P} {q₀ : ℝ × ℝ} {s₀ : ℝ} (h₀ : Φ (v₀, q₀) = c s₀)
    (hinj : Function.Injective
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => Φ (v₀, q)) q₀ : ℝ × ℝ →L[ℝ] E).coprod
        (-(mfderiv 𝓘(ℝ, ℝ) I c s₀ : ℝ →L[ℝ] E)))) :
    ∀ᶠ z in 𝓝 (v₀, q₀, s₀), Φ (z.1, z.2.1) = c z.2.2 → Function.Injective
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => Φ (z.1, q)) z.2.1 : ℝ × ℝ →L[ℝ] E).coprod
        (-(mfderiv 𝓘(ℝ, ℝ) I c z.2.2 : ℝ →L[ℝ] E))) := by
  set φ := extChartAt I (c s₀) with hφ
  have hpair : Continuous fun z : P × (ℝ × ℝ) × ℝ => (z.1, z.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  set W : Set (P × (ℝ × ℝ) × ℝ) :=
    {z | Φ (z.1, z.2.1) ∈ φ.source} ∩ {z | c z.2.2 ∈ φ.source} with hWdef
  have hWo : IsOpen W :=
    ((isOpen_preimage_extChartAt_source hΦ.continuous _).preimage hpair).inter
      ((isOpen_preimage_extChartAt_source hc.continuous _).preimage
        (continuous_snd.comp continuous_snd))
  let g : P × (ℝ × ℝ) × ℝ → E := fun z => φ (Φ (z.1, z.2.1)) - φ (c z.2.2)
  have hg : ContDiffOn ℝ ∞ g W := by
    refine ContDiffOn.sub ?_ ?_
    · exact (contDiffOn_extChartAt_comp hΦ (c s₀)).comp
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn fun z hz => hz.1
    · exact (contDiffOn_extChartAt_comp hc (c s₀)).comp
        (contDiff_snd.comp contDiff_snd).contDiffOn fun z hz => hz.2
  let D : P × (ℝ × ℝ) × ℝ → ((ℝ × ℝ) × ℝ →L[ℝ] E) := fun z =>
    (fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ P ((ℝ × ℝ) × ℝ))
  have key : ∀ z ∈ W, Φ (z.1, z.2.1) = c z.2.2 →
      D z = (mfderiv I 𝓘(ℝ, E) φ (Φ (z.1, z.2.1)) : E →L[ℝ] E).comp
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => Φ (z.1, q)) z.2.1 : ℝ × ℝ →L[ℝ] E).coprod
          (-(mfderiv 𝓘(ℝ, ℝ) I c z.2.2 : ℝ →L[ℝ] E))) := by
    rintro ⟨v, q, s⟩ ⟨hz1, hz2⟩ he
    dsimp only at hz1 hz2 he ⊢
    have h1 : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ => g (v, p)) (D (v, q, s)) (q, s) := by
      have hd : HasFDerivAt g (fderiv ℝ g (v, q, s)) (v, q, s) :=
        ((hg.differentiableOn (by simp)).differentiableAt
          (hWo.mem_nhds ⟨hz1, hz2⟩)).hasFDerivAt
      exact hd.comp (q, s) (hasFDerivAt_prodMk_right v (q, s))
    have hA : HasFDerivAt (φ ∘ fun q => Φ (v, q)) (fderiv ℝ (φ ∘ fun q => Φ (v, q)) q) q :=
      (((contDiffOn_extChartAt_comp (contMDiff_member hΦ v) (c s₀)).differentiableOn
        (by simp)).differentiableAt
        ((isOpen_preimage_extChartAt_source (contMDiff_member hΦ v).continuous _).mem_nhds
          hz1)).hasFDerivAt
    have hB : HasFDerivAt (φ ∘ c) (fderiv ℝ (φ ∘ c) s) s :=
      (((contDiffOn_extChartAt_comp hc (c s₀)).differentiableOn (by simp)).differentiableAt
        ((isOpen_preimage_extChartAt_source hc.continuous _).mem_nhds hz2)).hasFDerivAt
    have h2 := (hA.comp (q, s) (hasFDerivAt_fst (𝕜 := ℝ) (p := (q, s)))).sub
      (hB.comp (q, s) (hasFDerivAt_snd (𝕜 := ℝ) (p := (q, s))))
    rw [h1.unique h2, fderiv_extChartAt_comp_eq (contMDiff_member hΦ v) _ hz1,
      fderiv_extChartAt_comp_eq hc _ hz2, ← he]
    exact comp_fst_sub_comp_snd _ _ _
  have hLinj : ∀ x ∈ φ.source, Function.Injective (mfderiv I 𝓘(ℝ, E) φ x : E →L[ℝ] E) :=
    fun x hx => (isInvertible_mfderiv_extChartAt hx).injective
  have hDc : ContinuousOn D W :=
    (hg.continuousOn_fderiv_of_isOpen hWo (by simp)).clm_comp continuousOn_const
  have hz₀ : (v₀, q₀, s₀) ∈ W :=
    ⟨show Φ (v₀, q₀) ∈ φ.source from h₀ ▸ mem_extChartAt_source (c s₀),
      mem_extChartAt_source (c s₀)⟩
  have hmem : (v₀, q₀, s₀) ∈ W ∩ D ⁻¹' {L | Function.Injective L} := by
    refine ⟨hz₀, ?_⟩
    rw [mem_preimage, mem_ofPred_eq, key _ hz₀ h₀]
    exact (hLinj _ hz₀.1).comp hinj
  filter_upwards [(hDc.isOpen_inter_preimage hWo
    ContinuousLinearMap.isOpen_injective).mem_nhds hmem] with z ⟨hzW, hzD⟩ he
  rw [mem_preimage, mem_ofPred_eq, key z hzW he] at hzD
  exact Function.Injective.of_comp hzD

/-- **Transversality is stable.**  If the meetings of the curve of parameter `v₀` with `c` in a
compact set of parameters are all transverse, so are those of the curves of nearby parameters. -/
theorem eventually_forall_injective [T2Space M] {Φ : P × (ℝ × ℝ) → M} {c : ℝ → M}
    (hΦ : ContMDiff 𝓘(ℝ, P × (ℝ × ℝ)) I ∞ Φ) (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c)
    {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K) {v₀ : P}
    (h : ∀ p ∈ K, Φ (v₀, p.1) = c p.2 → Function.Injective
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => Φ (v₀, q)) p.1 : ℝ × ℝ →L[ℝ] E).coprod
        (-(mfderiv 𝓘(ℝ, ℝ) I c p.2 : ℝ →L[ℝ] E)))) :
    ∀ᶠ v in 𝓝 v₀, ∀ p ∈ K, Φ (v, p.1) = c p.2 → Function.Injective
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => Φ (v, q)) p.1 : ℝ × ℝ →L[ℝ] E).coprod
        (-(mfderiv 𝓘(ℝ, ℝ) I c p.2 : ℝ →L[ℝ] E))) := by
  refine hK.eventually_forall_of_forall_eventually fun p hp => ?_
  by_cases he : Φ (v₀, p.1) = c p.2
  · exact eventually_injective_of_meeting hΦ hc (q₀ := p.1) (s₀ := p.2) he (h p hp he)
  · have hcl : IsClosed {z : P × (ℝ × ℝ) × ℝ | Φ (z.1, z.2.1) = c z.2.2} :=
      isClosed_eq (hΦ.continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))) (hc.continuous.comp
          (continuous_snd.comp continuous_snd))
    filter_upwards [hcl.isOpen_compl.mem_nhds (x := (v₀, p)) he] with z hz he'
    exact absurd he' hz

end Skein.Transparency
