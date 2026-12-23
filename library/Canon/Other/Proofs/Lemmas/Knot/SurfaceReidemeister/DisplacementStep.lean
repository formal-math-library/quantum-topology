import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Windows
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Displacements inside a window

A small displacement of the coordinates of a window, depending on a parameter, is carried out by
diffeomorphisms of the surface that move nothing outside the window and depend smoothly on the
parameter.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {φ : ℝ × ℝ → F}

open Classical in
/-- A function given in the coordinates of a window on its image and by a second function off
it. -/
def windowExtend {N : Type*} (φ : ℝ × ℝ → F) (G : Z × ℝ × ℝ → N) (d : Z × F → N) (p : Z × F) :
    N :=
  if p.2 ∈ range φ then G (p.1, invFun φ p.2) else d p

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [T2Space F]
  [NormedSpace ℝ Z] [TopologicalSpace F] [NormedAddCommGroup Z] in
/-- On the image of the window an extension is its first part. -/
lemma windowExtend_of_mem {N : Type*} (hinj : Injective φ) (G : Z × ℝ × ℝ → N) (d : Z × F → N)
    (z : Z) (u : ℝ × ℝ) : windowExtend φ G d (z, φ u) = G (z, u) := by
  rw [windowExtend, if_pos ⟨u, rfl⟩, leftInverse_invFun hinj u]

/-- Two smooth functions that agree outside a compact set of a window make a smooth function. -/
lemma contMDiff_windowExtend {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {J : ModelWithCorners ℝ E'' H''}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H'' N]
    (hφ : IsSurfaceWindow I φ) (hE : Module.finrank ℝ E = 2)
    {G : Z × ℝ × ℝ → N} {d : Z × F → N}
    (hG : ContMDiff 𝓘(ℝ, Z × ℝ × ℝ) J ∞ G) (hd : ContMDiff (𝓘(ℝ, Z).prod I) J ∞ d)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hGd : ∀ z, ∀ u ∉ K, G (z, u) = d (z, φ u)) :
    ContMDiff (𝓘(ℝ, Z).prod I) J ∞ (windowExtend φ G d) := by
  intro p
  by_cases hp : p.2 ∈ range φ
  · have hpair : ContMDiffAt (𝓘(ℝ, Z).prod I) 𝓘(ℝ, Z × ℝ × ℝ) ∞
        (fun q : Z × F => (q.1, invFun φ q.2)) p :=
      contMDiffAt_fst.prodMk_space ((hφ.contMDiffAt_invFun hE hp).comp p contMDiffAt_snd)
    refine ((hG _).comp p hpair).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((hφ.isOpen_range hE).mem_nhds hp)] with q hq
    exact if_pos hq
  · refine (hd p).congr_of_eventuallyEq ?_
    have hout : p.2 ∈ (φ '' K)ᶜ := fun h => hp (image_subset_range _ _ h)
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((hK.image hφ.1.continuous).isClosed.isOpen_compl.mem_nhds hout)] with ⟨z, x⟩ hq
    by_cases hx : x ∈ range φ
    · obtain ⟨u, rfl⟩ := hx
      rw [windowExtend_of_mem hφ.2.1]
      exact hGd z u fun hu => hq ⟨u, hu, rfl⟩
    · exact if_neg hx

/-- For parameters near `z₀` the displacements `Y` of the coordinates of a window are carried out
on a compact set by diffeomorphisms of the surface that are the identity off the window and
wherever `Y` vanishes, and that are the identity at `z₀`. -/
theorem exists_windowDisplacement [FiniteDimensional ℝ Z] (hφ : IsSurfaceWindow I φ)
    (hE : Module.finrank ℝ E = 2) {z₀ : Z} {Y : Z × ℝ × ℝ → ℝ × ℝ} (hY : ContDiff ℝ ∞ Y)
    (hY₀ : ∀ u, Y (z₀, u) = 0) {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ S R : Z × F → F, ContMDiff (𝓘(ℝ, Z).prod I) I ∞ S ∧ ContMDiff (𝓘(ℝ, Z).prod I) I ∞ R ∧
      (∀ z x, R (z, S (z, x)) = x ∧ S (z, R (z, x)) = x) ∧ (∀ x, S (z₀, x) = x) ∧
      (∀ z, ∀ x ∉ range φ, S (z, x) = x) ∧
      ∀ᶠ z in 𝓝 z₀, ∀ u, (Y (z, u) = 0 → S (z, φ u) = φ u) ∧
        (u ∈ K → S (z, φ u) = φ (u + Y (z, u))) := by
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall 0
  let σ : ContDiffBump (0 : ℝ × ℝ) :=
    ⟨max ρ 1, max ρ 1 + 1, lt_of_lt_of_le one_pos (le_max_right _ _), by linarith⟩
  let β : ContDiffBump (0 : Z) := ⟨1, 2, one_pos, one_lt_two⟩
  have hσK : ∀ u ∈ K, σ u = 1 := fun u hu =>
    σ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (le_max_left _ _) (hρ hu))
  let C : Set (Z × ℝ × ℝ) := tsupport β ×ˢ tsupport σ
  have hC : IsCompact C := β.hasCompactSupport.isCompact.prod σ.hasCompactSupport.isCompact
  -- the displacement of the product, scaled in the parameter
  let G : ℝ → Z × ℝ × ℝ → Z × ℝ × ℝ := fun ε p =>
    (0, (β p.1 * σ p.2) • Y (z₀ + ε • p.1, p.2))
  have hG : ContDiff ℝ ∞ (uncurry G) :=
    contDiff_const.prodMk (((β.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
      (σ.contDiff.comp (contDiff_snd.comp contDiff_snd))).smul (hY.comp
      ((contDiff_const.add (contDiff_fst.smul (contDiff_fst.comp contDiff_snd))).prodMk
        (contDiff_snd.comp contDiff_snd))))
  have hGC : ∀ ε, ∀ p ∉ C, G ε p = 0 := fun ε p hp => by
    simp only [C, mem_prod, not_and_or] at hp
    rcases hp with h | h <;> simp [G, image_eq_zero_of_notMem_tsupport h]
  have hG0 : G 0 = 0 := funext fun p => by simp [G, hY₀]
  obtain ⟨ε, hsmall, hε⟩ : ∃ ε, (∀ p, ‖fderiv ℝ (G ε) p‖ ≤ 1 / 2) ∧ ε ≠ 0 := by
    have hfd : ∀ ε p, fderiv ℝ (G ε) p = (fderiv ℝ (uncurry G) (ε, p)).comp
        (ContinuousLinearMap.inr ℝ ℝ (Z × ℝ × ℝ)) := fun ε p =>
      ((hG.differentiable (by simp) (ε, p)).hasFDerivAt.comp p
        (hasFDerivAt_prodMk_right ε p)).fderiv
    have hc : Continuous fun q : ℝ × Z × ℝ × ℝ => ‖fderiv ℝ (G q.1) q.2‖ := by
      simp_rw [hfd]
      exact ((hG.continuous_fderiv (by simp)).clm_comp continuous_const).norm
    have hev : ∀ᶠ ε : ℝ in 𝓝 0, ∀ p ∈ C, ‖fderiv ℝ (G ε) p‖ < 1 / 2 :=
      hC.eventually_forall_of_forall_eventually fun p _ =>
        hc.continuousAt.eventually (gt_mem_nhds (by simp [hG0]))
    obtain ⟨ε, hev, hε⟩ := ((eventually_nhdsWithin_of_eventually_nhds hev).and
      self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[≠] 0, _ ∧ ε ∈ ({0}ᶜ : Set ℝ)).exists
    refine ⟨ε, fun p => ?_, hε⟩
    by_cases hp : p ∈ C
    · exact (hev p hp).le
    · have he : G ε =ᶠ[𝓝 p] 0 := by
        filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hp] with q hq using hGC ε q hq
      rw [he.fderiv_eq]
      simp
  obtain ⟨T, U, -, hU, hUT, hTU, -, hT₁, hTfix⟩ := exists_isotopy_of_small
    (hG.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ ∞ (G ε)) fun p => by
      rw [← NNReal.coe_le_coe]
      simpa [Function.comp_def] using hsmall p
  let Y' : Z × ℝ × ℝ → ℝ × ℝ := fun p => (β p.1 * σ p.2) • Y (z₀ + ε • p.1, p.2)
  have hT : ∀ p, T 1 p = (p.1, p.2 + Y' p) := fun p => by
    rw [hT₁]
    exact Prod.ext (add_zero _) rfl
  have hU₁ : ∀ p, (U 1 p).1 = p.1 := fun p => by
    have h := congrArg Prod.fst (hTU 1 p)
    rwa [hT] at h
  let ζ : Z → Z := fun z => ε⁻¹ • (z - z₀)
  have hζ : ∀ z, z₀ + ε • ζ z = z := fun z => by simp [ζ, hε]
  have hζs : ContDiff ℝ ∞ ζ := (contDiff_id.sub contDiff_const).const_smul _
  let GS : Z × ℝ × ℝ → F := fun q => φ (q.2 + Y' (ζ q.1, q.2))
  let GR : Z × ℝ × ℝ → F := fun q => φ (U 1 (ζ q.1, q.2)).2
  have hζq : ContDiff ℝ ∞ fun q : Z × ℝ × ℝ => (ζ q.1, q.2) :=
    (hζs.comp contDiff_fst).prodMk contDiff_snd
  have hY' : ContDiff ℝ ∞ Y' := (hG.comp (contDiff_const.prodMk contDiff_id) :
    ContDiff ℝ ∞ (G ε)).snd
  have hGS : ContMDiff 𝓘(ℝ, Z × ℝ × ℝ) I ∞ GS :=
    hφ.1.comp (contDiff_snd.add (hY'.comp hζq)).contMDiff
  have hGR : ContMDiff 𝓘(ℝ, Z × ℝ × ℝ) I ∞ GR :=
    hφ.1.comp (contDiff_snd.comp (hU.comp (contDiff_const.prodMk hζq))).contMDiff
  have hY'0 : ∀ z, ∀ u ∉ tsupport σ, Y' (z, u) = 0 := fun z u hu => by
    simp [Y', image_eq_zero_of_notMem_tsupport hu]
  have hUfix : ∀ p : Z × ℝ × ℝ, p.2 ∉ tsupport σ → U 1 p = p := fun p hp => by
    have h := hUT 1 p
    rwa [hTfix 1 p (hGC ε p fun h => hp h.2)] at h
  refine ⟨windowExtend φ GS Prod.snd, windowExtend φ GR Prod.snd,
    contMDiff_windowExtend hφ hE hGS contMDiff_snd σ.hasCompactSupport.isCompact
      fun z u hu => by simp [GS, hY'0 _ u hu],
    contMDiff_windowExtend hφ hE hGR contMDiff_snd σ.hasCompactSupport.isCompact
      fun z u hu => by simp [GR, hUfix (ζ z, u) hu],
    fun z x => ?_, fun x => ?_, fun z x hx => if_neg hx, ?_⟩
  · by_cases hx : x ∈ range φ
    · obtain ⟨u, rfl⟩ := hx
      simp only [windowExtend_of_mem hφ.2.1, GS, GR]
      constructor
      · have h := hUT 1 (ζ z, u)
        rw [hT] at h
        rw [h]
      · have h := congrArg Prod.snd (hTU 1 (ζ z, u))
        rw [hT] at h
        conv_rhs => rw [← show _ = u from h]
        rw [show ((ζ z), (U 1 (ζ z, u)).2) = U 1 (ζ z, u) from Prod.ext (hU₁ (ζ z, u)).symm rfl]
    · simp [windowExtend, hx]
  · by_cases hx : x ∈ range φ
    · obtain ⟨u, rfl⟩ := hx
      simp [windowExtend_of_mem hφ.2.1, GS, Y', ζ, hY₀]
    · simp [windowExtend, hx]
  · filter_upwards [hζs.continuous.continuousAt.preimage_mem_nhds
      (Metric.closedBall_mem_nhds_of_mem (show ζ z₀ ∈ Metric.ball (0 : Z) 1 by simp [ζ]))]
      with z hz u
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [windowExtend_of_mem hφ.2.1] <;>
      simp only [GS, Y', hζ]
    · simp [h]
    · rw [β.one_of_mem_closedBall hz, hσK u h, one_mul, one_smul]

end Canon
