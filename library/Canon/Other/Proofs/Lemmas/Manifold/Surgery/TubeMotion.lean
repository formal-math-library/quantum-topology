import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.PushForward
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Fibrewise motions of disjoint solid tori

A displacement of the fibres of disjoint periodic tubes, periodic, zero off the unit discs and
three-quarters Lipschitz in the fibre, moves the tubes by a bijection. It gives a homeomorphism
homotopic to the identity when it is continuous, a diffeomorphism isotopic to it when it is smooth.

## Main definitions

* `Canon.fibreShift`

## Main results

* `Canon.exists_homotopy_fibreShift_single`
* `Canon.exists_homeomorph_fibreShift`
* `Canon.exists_isIsotopicToIdIn_fibreShift`
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff NNReal

namespace Canon

/-- The map `(t, z) ↦ (t, z + d (t, z))`. -/
def fibreShift (d : ℝ × ℂ → ℂ) (q : ℝ × ℂ) : ℝ × ℂ := (q.1, q.2 + d q)

theorem fibreShift_of_eq_zero {d : ℝ × ℂ → ℂ} {q : ℝ × ℂ} (h : d q = 0) :
    fibreShift d q = q := by
  simp [fibreShift, h]

variable {d : ℝ × ℂ → ℂ}

/-- A contracting displacement of the fibres gives a bijection. -/
theorem bijective_fibreShift (hd : ∀ t, LipschitzWith (3 / 4) fun z => d (t, z)) :
    Bijective (fibreShift d) := by
  constructor
  · rintro ⟨t, z⟩ ⟨t', z'⟩ h
    simp only [fibreShift, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have h1 := (hd t).dist_le_mul z z'
    rw [dist_eq_norm, dist_eq_norm, show d (t, z) - d (t, z') = -(z - z') by
      linear_combination h, norm_neg] at h1
    push_cast at h1
    refine Prod.ext rfl (sub_eq_zero.1 (norm_eq_zero.1 ?_))
    linarith [norm_nonneg (z - z')]
  · rintro ⟨t, u⟩
    have hc : ContractingWith (3 / 4) fun z => u - d (t, z) :=
      ⟨by rw [← NNReal.coe_lt_coe]; push_cast; norm_num, LipschitzWith.of_dist_le_mul fun a b => by
        rw [dist_sub_left]
        exact (hd t).dist_le_mul a b⟩
    obtain ⟨z, hz, -, -⟩ := hc.exists_fixedPoint u (edist_ne_top _ _)
    have hz' : u - d (t, z) = z := hz
    refine ⟨(t, z), Prod.ext rfl ?_⟩
    show z + d (t, z) = u
    linear_combination -hz'

section Tubes

variable {M : Type*} {σ : ℝ × ℂ → M}

/-- A periodic displacement respects the periods of a tube. -/
theorem apply_fibreShift_eq (hσp : ∀ t z, σ (t + 1, z) = σ (t, z))
    (hσ : ∀ p q, σ p = σ q → q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    (hdp : ∀ t z, d (t + 1, z) = d (t, z)) {p q : ℝ × ℂ} (e : σ p = σ q) :
    σ (fibreShift d p) = σ (fibreShift d q) := by
  obtain ⟨h2, k, h1⟩ := hσ p q e
  obtain ⟨t, z⟩ := q
  simp only at h1 h2
  subst h1 h2
  have hd' : Periodic (fun t => d (t, p.2)) 1 := fun t => hdp t _
  have hd1 : d (p.1 + k, p.2) = d p := by simpa using hd'.int_mul k p.1
  have hs : Periodic (fun t => σ (t, p.2 + d p)) 1 := fun t => hσp t _
  simpa [fibreShift, hd1] using (hs.int_mul k p.1).symm

/-- The shift respects the periods backwards as well. -/
theorem apply_eq_of_apply_fibreShift_eq (hσp : ∀ t z, σ (t + 1, z) = σ (t, z))
    (hσ : ∀ p q, σ p = σ q → q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    (hdp : ∀ t z, d (t + 1, z) = d (t, z)) (hdL : ∀ t, LipschitzWith (3 / 4) fun z => d (t, z))
    {p q : ℝ × ℂ} (e : σ (fibreShift d p) = σ (fibreShift d q)) : σ p = σ q := by
  obtain ⟨h2, k, h1⟩ := hσ _ _ e
  simp only [fibreShift] at h1 h2
  have hd' : Periodic (fun t => d (t, q.2)) 1 := fun t => hdp t _
  have h3 := congrArg Prod.snd ((bijective_fibreShift hdL).1 (a₁ := (p.1, p.2))
    (a₂ := (p.1, q.2)) (Prod.ext rfl ?_))
  · have hs : Periodic (fun t => σ (t, q.2)) 1 := fun t => hσp t _
    rw [show p = (p.1, q.2) from Prod.ext rfl h3, ← Prod.mk.eta (p := q), h1]
    simpa using (hs.int_mul k p.1).symm
  · show p.2 + d (p.1, p.2) = q.2 + d (p.1, q.2)
    have e2 : d (p.1, q.2) = d q := by
      rw [← Prod.mk.eta (p := q), h1]
      simpa using (hd'.int_mul k p.1).symm
    rw [e2, h2]

/-- The image of the closed unit solid torus is compact. -/
theorem isCompact_image_closedDisc [TopologicalSpace M] (hσc : Continuous σ)
    (hσp : ∀ t z, σ (t + 1, z) = σ (t, z)) :
    IsCompact (σ '' {q : ℝ × ℂ | ‖q.2‖ ≤ 1}) := by
  have hsub : σ '' {q : ℝ × ℂ | ‖q.2‖ ≤ 1} =
      σ '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1) := by
    refine Subset.antisymm ?_ (image_mono fun q hq => mem_closedBall_zero_iff.1 hq.2)
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨(Int.fract q.1, q.2),
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, mem_closedBall_zero_iff.2 hq⟩, ?_⟩
    have hper : Periodic (fun t => σ (t, q.2)) 1 := fun t => hσp t q.2
    simpa [Int.self_sub_floor] using hper.sub_int_mul_eq ⌊q.1⌋ (x := q.1)
  rw [hsub]
  exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image hσc

end Tubes

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Over one tube a continuous displacement, scaled down to zero, is a homotopy that fixes the
points off the open tube. -/
theorem exists_homotopy_fibreShift_single [CompactSpace M] {σ : ℝ × ℂ → M}
    (hσd : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ σ p)
    (hσp : ∀ t z, σ (t + 1, z) = σ (t, z))
    (hσ : ∀ p q, σ p = σ q → q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    (hdc : Continuous d) (hdp : ∀ t z, d (t + 1, z) = d (t, z))
    (hd0 : ∀ q : ℝ × ℂ, 1 ≤ ‖q.2‖ → d q = 0)
    (hdL : ∀ t, LipschitzWith (3 / 4) fun z => d (t, z)) :
    ∃ G : C(unitInterval × M, M), (∀ x, G (0, x) = x) ∧
      (∀ s q, G (s, σ q) = σ (fibreShift (fun q => (s : ℝ) • d q) q)) ∧
      ∀ s x, x ∉ σ '' {q | ‖q.2‖ < 1} → G (s, x) = x := by
  set C : Set (ℝ × ℂ) := {q | ‖q.2‖ ≤ 1}
  let φ : unitInterval → ℝ × ℂ → ℝ × ℂ := fun s => fibreShift fun q => (s : ℝ) • d q
  have hL : ∀ (s : unitInterval) t, LipschitzWith (3 / 4) fun z => (s : ℝ) • d (t, z) := fun s t =>
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [dist_smul₀, Real.norm_of_nonneg s.2.1]
      exact (mul_le_of_le_one_left dist_nonneg s.2.2).trans ((hdL t).dist_le_mul a b)
  have hcomp : ∀ s p q, σ p = σ q → σ (φ s p) = σ (φ s q) := fun s p q e =>
    apply_fibreShift_eq hσp hσ (fun t z => by simp only [hdp]) e
  have hfix : ∀ s, ∀ q : ℝ × ℂ, 1 ≤ ‖q.2‖ → φ s q = q := fun s q hq =>
    fibreShift_of_eq_zero (by simp [hd0 q hq])
  let G : unitInterval × M → M := fun p => extendById σ (φ p.1) p.2
  have hG : ∀ s q, G (s, σ q) = σ (φ s q) := fun s q =>
    (show FactorsThrough (σ ∘ φ s) σ from fun a b h => hcomp s a b h).extend_apply _ q
  have hGfix : ∀ s x, x ∉ σ '' {q : ℝ × ℂ | ‖q.2‖ < 1} → G (s, x) = x := fun s x hx => by
    by_cases hr : x ∈ range σ
    · obtain ⟨q, rfl⟩ := hr
      rw [hG, hfix s q (not_lt.1 fun h => hx ⟨q, h, rfl⟩)]
    · exact extend_apply' _ _ _ hr
  have hK : IsClosed (σ '' C) := (isCompact_image_closedDisc
    (continuous_iff_continuousAt.2 fun q => (hσd q).contMDiffAt.continuousAt) hσp).isClosed
  have hGc : Continuous G := by
    refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ => ?_
    by_cases hx : x ∈ range σ
    · obtain ⟨q, rfl⟩ := hx
      have hσc : Continuous σ :=
        continuous_iff_continuousAt.2 fun q => (hσd q).contMDiffAt.continuousAt
      have h1 : ContinuousAt (fun p : unitInterval × M => σ (φ p.1 ((hσd q).localInverse p.2)))
          (s, σ q) :=
        hσc.continuousAt.comp ((show Continuous (fun p : unitInterval × ℝ × ℂ => φ p.1 p.2) by
          simp only [φ, fibreShift]; fun_prop).continuousAt.comp
            (continuousAt_fst.prodMk ((hσd q).localInverse_contMDiffAt.continuousAt.comp
              (x := (s, σ q)) continuousAt_snd)))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto (s, σ q)).eventually
        ((hσd q).localInverse.open_source.mem_nhds (hσd q).localInverse_mem_source)] with p hp
      rw [← hG, (hσd q).localInverse_right_inv hp]
    · refine (continuousAt_snd (p := (s, x))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto (s, x)).eventually
        (hK.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h))] with p hp
      exact hGfix p.1 p.2 fun ⟨q, hq, e⟩ => hp ⟨q, le_of_lt (show ‖q.2‖ < 1 from hq), e⟩
  refine ⟨⟨G, hGc⟩, fun x => ?_, hG, hGfix⟩
  show G (0, x) = x
  by_cases hx : x ∈ range σ
  · obtain ⟨q, rfl⟩ := hx
    rw [hG]
    simp [φ, fibreShift]
  · exact hGfix 0 x fun h => hx (image_subset_range _ _ h)

/-- Over one tube a continuous displacement gives a homeomorphism homotopic to the identity. -/
theorem exists_homeomorph_fibreShift_single [CompactSpace M] {σ : ℝ × ℂ → M}
    (hσd : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ σ p)
    (hσp : ∀ t z, σ (t + 1, z) = σ (t, z))
    (hσ : ∀ p q, σ p = σ q → q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    (hdc : Continuous d) (hdp : ∀ t z, d (t + 1, z) = d (t, z))
    (hd0 : ∀ q : ℝ × ℂ, 1 ≤ ‖q.2‖ → d q = 0)
    (hdL : ∀ t, LipschitzWith (3 / 4) fun z => d (t, z)) :
    ∃ h : M ≃ₜ M, (h : C(M, M)).Homotopic (ContinuousMap.id M) ∧
      (∀ q, h (σ q) = σ (fibreShift d q)) ∧
      ∀ x, x ∉ σ '' {q | ‖q.2‖ < 1} → h x = x := by
  obtain ⟨G, hG0, hG, hGfix⟩ := exists_homotopy_fibreShift_single hσd hσp hσ hdc hdp hd0 hdL
  have hG1 : ∀ q, G (1, σ q) = σ (fibreShift d q) := fun q => by simp [hG]
  have hbij : Bijective fun x => G (1, x) := by
    constructor
    · intro x y hxy
      simp only at hxy
      by_cases hx : x ∈ range σ <;> by_cases hy : y ∈ range σ
      · obtain ⟨p, rfl⟩ := hx
        obtain ⟨q, rfl⟩ := hy
        rw [hG1, hG1] at hxy
        exact apply_eq_of_apply_fibreShift_eq hσp hσ hdp hdL hxy
      · obtain ⟨p, rfl⟩ := hx
        rw [hG1, hGfix 1 y fun h => hy (image_subset_range _ _ h)] at hxy
        exact absurd ⟨_, hxy⟩ hy
      · obtain ⟨q, rfl⟩ := hy
        rw [hG1, hGfix 1 x fun h => hx (image_subset_range _ _ h)] at hxy
        exact absurd ⟨_, hxy.symm⟩ hx
      · rwa [hGfix 1 x fun h => hx (image_subset_range _ _ h),
          hGfix 1 y fun h => hy (image_subset_range _ _ h)] at hxy
    · intro y
      by_cases hy : y ∈ range σ
      · obtain ⟨u, rfl⟩ := hy
        obtain ⟨q, rfl⟩ := (bijective_fibreShift hdL).2 u
        exact ⟨σ q, hG1 q⟩
      · exact ⟨y, hGfix 1 y fun h => hy (image_subset_range _ _ h)⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
    (G.continuous.comp (Continuous.prodMk_right 1)),
    ⟨ContinuousMap.Homotopy.symm
      { toContinuousMap := G, map_zero_left := hG0, map_one_left := fun x => rfl }⟩, hG1,
    hGfix 1⟩

omit [T2Space M] in
/-- A smooth contracting displacement of the fibres, depending on a parameter, has a smooth
inverse. -/
theorem exists_contDiff_inverse_fibreShift {d : ℝ → ℝ × ℂ → ℂ}
    (hd : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => d p.1 p.2)
    (hdL : ∀ s t, LipschitzWith (3 / 4) fun z => d s (t, z)) :
    ∃ ψ : ℝ → ℝ × ℂ → ℝ × ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℂ => ψ p.1 p.2) ∧
      (∀ s q, ψ s (fibreShift (d s) q) = q) ∧ ∀ s q, fibreShift (d s) (ψ s q) = q := by
  let G : ℝ × ℝ × ℂ → ℝ × ℝ × ℂ := fun p => (p.1, fibreShift (d p.1) p.2)
  have hG : ContDiff ℝ ∞ G :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).add hd))
  have hGb : Bijective G := by
    refine ⟨fun p q h => ?_, fun p => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (h : G p = G q)
      simp only [G] at h1 h2
      rw [h1] at h2
      exact Prod.ext h1 ((bijective_fibreShift (hdL q.1)).1 h2)
    · obtain ⟨w, hw⟩ := (bijective_fibreShift (hdL p.1)).2 p.2
      exact ⟨(p.1, w), Prod.ext rfl hw⟩
  have hGl : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℂ) 𝓘(ℝ, ℝ × ℝ × ℂ) ∞ G := fun p => by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hG.contMDiff.contMDiffOn
      (mem_univ p) ?_
    rw [mfderiv_eq_fderiv]
    set D := fderiv ℝ (fun p : ℝ × ℝ × ℂ => d p.1 p.2) p
    have hGd : HasFDerivAt G ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)) + D))) p :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp p hasFDerivAt_snd).prodMk
        ((hasFDerivAt_snd.comp p hasFDerivAt_snd).add (hd.differentiable (by simp) p).hasFDerivAt))
    rw [hGd.fderiv]
    let j : ℂ →L[ℝ] ℝ × ℝ × ℂ :=
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
    have hDj : ‖D.comp j‖ ≤ 3 / 4 := by
      have h1 : HasFDerivAt (fun z => d p.1 (p.2.1, z)) (D.comp j) p.2.2 := by
        have h2 : HasFDerivAt (fun z : ℂ => (p.1, p.2.1, z)) j p.2.2 :=
          (hasFDerivAt_prodMk_right p.1 p.2).comp p.2.2 (hasFDerivAt_prodMk_right p.2.1 p.2.2)
        exact (hd.differentiable (by simp) p).hasFDerivAt.comp p.2.2 h2
      simpa using h1.le_of_lipschitz (hdL p.1 p.2.1)
    refine ⟨(injective_iff_map_eq_zero _).2 ?_, LinearMap.surjective_of_injective
      (f := ((_ : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) : ℝ × ℝ × ℂ →ₗ[ℝ] ℝ × ℝ × ℂ))
      ((injective_iff_map_eq_zero _).2 ?_)⟩
    all_goals
      intro (v : ℝ × ℝ × ℂ) h
      have h' : ((v.1, v.2.1, v.2.2 + D v) : ℝ × ℝ × ℂ) = 0 := h
      obtain ⟨a, b, w⟩ := v
      simp only [Prod.mk_eq_zero] at h'
      obtain ⟨rfl, rfl, hw⟩ := h'
      have h1 : ‖w‖ ≤ 3 / 4 * ‖w‖ := by
        calc ‖w‖ = ‖D.comp j w‖ := by
              show ‖w‖ = ‖D (0, 0, w)‖
              conv_lhs => rw [eq_neg_of_add_eq_zero_left hw, norm_neg]
          _ ≤ 3 / 4 * ‖w‖ := (D.comp j).le_of_opNorm_le hDj w
      rw [norm_eq_zero.1 (le_antisymm (show ‖w‖ ≤ 0 by linarith) (norm_nonneg w))]
      rfl
  let Gd := hGl.diffeomorphOfBijective hGb
  have hGd' : ⇑Gd = G := rfl
  refine ⟨fun s q => (Gd.symm (s, q)).2, contDiff_snd.comp Gd.symm.contMDiff.contDiff,
    fun s q => ?_, fun s q => ?_⟩
  · show (Gd.symm (Gd (s, q))).2 = q
    rw [Gd.symm_apply_apply]
  · have h : G (Gd.symm (s, q)) = (s, q) := by rw [← hGd']; exact Gd.apply_symm_apply _
    have h1 : (Gd.symm (s, q)).1 = s := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [G, h1] at h2
    exact h2

/-- Over one tube a smooth displacement gives a map isotopic to the identity inside the closed
tube. -/
theorem exists_isIsotopicToIdIn_fibreShift_single {σ : ℝ × ℂ → M}
    (hσd : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ σ p)
    (hσp : ∀ t z, σ (t + 1, z) = σ (t, z))
    (hσ : ∀ p q, σ p = σ q → q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    (hdc : ContDiff ℝ ∞ d) (hdp : ∀ t z, d (t + 1, z) = d (t, z))
    (hd0 : ∀ q : ℝ × ℂ, 1 ≤ ‖q.2‖ → d q = 0)
    (hdL : ∀ t, LipschitzWith (3 / 4) fun z => d (t, z)) :
    ∃ H : M → M, IsIsotopicToIdIn (𝓡 3) (σ '' {q | ‖q.2‖ ≤ 1}) H ∧
      (∀ q, H (σ q) = σ (fibreShift d q)) ∧
      ∀ x, x ∉ σ '' {q | ‖q.2‖ < 1} → H x = x := by
  let e : ℝ → ℝ × ℂ → ℂ := fun s q => Real.smoothTransition s • d q
  have he : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => e p.1 p.2 :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).smul (hdc.comp contDiff_snd)
  have heL : ∀ s t, LipschitzWith (3 / 4) fun z => e s (t, z) := fun s t =>
    LipschitzWith.of_dist_le_mul fun a b => by
      simp only [e]
      rw [dist_smul₀, Real.norm_of_nonneg (Real.smoothTransition.nonneg s)]
      exact (mul_le_of_le_one_left dist_nonneg (Real.smoothTransition.le_one s)).trans
        ((hdL t).dist_le_mul a b)
  have hep : ∀ s t z, e s (t + 1, z) = e s (t, z) := fun s t z => by simp only [e, hdp]
  obtain ⟨ψ, hψ, hψl, hψr⟩ := exists_contDiff_inverse_fibreShift he heL
  have hfix : ∀ s, ∀ q : ℝ × ℂ, 1 ≤ ‖q.2‖ → fibreShift (e s) q = q := fun s q hq =>
    fibreShift_of_eq_zero (by simp [e, hd0 q hq])
  have hK := isCompact_image_closedDisc
    (continuous_iff_continuousAt.2 fun q => (hσd q).contMDiffAt.continuousAt) hσp
  have hc : ∀ s p q, σ p = σ q → σ (fibreShift (e s) p) = σ (fibreShift (e s) q) :=
    fun s _ _ h => apply_fibreShift_eq hσp hσ (hep s) h
  have hiso := isIsotopicToIdIn_extendById (fun p => hσd p) hK
    (φ := fun s => fibreShift (e s))
    ((contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).add he)) hψ hψl hψr
    (fun q => fibreShift_of_eq_zero (by simp [e])) hc
    (fun s a b h => apply_eq_of_apply_fibreShift_eq hσp hσ (hep s) (heL s) (by
      rwa [hψr, hψr]))
    (fun s q hq => hfix s q (not_le.1 fun h => hq h).le) Subset.rfl
  have h1 : e 1 = d := by simp [e]
  refine ⟨_, hiso, fun q => ?_, fun x hx => ?_⟩
  · rw [extendById_apply_of_compatible hc, h1]
  · by_cases hr : x ∈ range σ
    · obtain ⟨q, rfl⟩ := hr
      rw [extendById_apply_of_compatible hc, hfix 1 q (not_lt.1 fun h => hx ⟨q, h, rfl⟩)]
    · exact extendById_of_notMem_range (φ := fun s => fibreShift (e s)) hr 1

variable {ι : Type*} {σ : ι → ℝ × ℂ → M} {d : ι → ℝ × ℂ → ℂ}

/-- Continuous displacements of finitely many disjoint tubes give a homeomorphism homotopic to
the identity which fixes the points off the open tubes. -/
theorem exists_homeomorph_fibreShift [CompactSpace M] [Fintype ι]
    (hσd : ∀ i p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (σ i) p)
    (hσp : ∀ i t z, σ i (t + 1, z) = σ i (t, z))
    (hσ : ∀ i j p q, σ i p = σ j q → i = j ∧ q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    (hdc : ∀ i, Continuous (d i)) (hdp : ∀ i t z, d i (t + 1, z) = d i (t, z))
    (hd0 : ∀ i (q : ℝ × ℂ), 1 ≤ ‖q.2‖ → d i q = 0)
    (hdL : ∀ i t, LipschitzWith (3 / 4) fun z => d i (t, z)) :
    ∃ h : M ≃ₜ M, (h : C(M, M)).Homotopic (ContinuousMap.id M) ∧
      (∀ i q, h (σ i q) = σ i (fibreShift (d i) q)) ∧
      ∀ x, (∀ i q, ‖q.2‖ < 1 → σ i q ≠ x) → h x = x := by
  classical
  choose h₁ hh₁ hf₁ hx₁ using fun i => exists_homeomorph_fibreShift_single (hσd i) (hσp i)
    (fun p q e => (hσ i i p q e).2) (hdc i) (hdp i) (hd0 i) (hdL i)
  suffices ∀ s : Finset ι, ∃ h : M ≃ₜ M, (h : C(M, M)).Homotopic (ContinuousMap.id M) ∧
      (∀ i ∈ s, ∀ q, h (σ i q) = σ i (fibreShift (d i) q)) ∧
      ∀ x, (∀ i ∈ s, ∀ q, ‖q.2‖ < 1 → σ i q ≠ x) → h x = x by
    obtain ⟨h, hh, hf, hx⟩ := this Finset.univ
    exact ⟨h, hh, fun i => hf i (Finset.mem_univ i), fun x hxs => hx x fun i _ => hxs i⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl M, .refl _, fun i hi => absurd hi (by simp), fun x _ => rfl⟩
  | insert a s ha ih =>
    obtain ⟨h, hh, hf, hx⟩ := ih
    refine ⟨h.trans (h₁ a), ?_, fun i hi q => ?_, fun x hxs => ?_⟩
    · exact ((hh₁ a).comp hh).trans (by rw [ContinuousMap.id_comp])
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [Homeomorph.trans_apply,
          hx _ fun j hj r _ e => ha (by obtain ⟨rfl, -⟩ := hσ _ _ _ _ e; exact hj), hf₁]
      · rw [Homeomorph.trans_apply, hf i hi, hx₁ a _ ?_]
        rintro ⟨r, -, e⟩
        exact ha ((hσ _ _ _ _ e).1 ▸ hi)
    · rw [Homeomorph.trans_apply, hx x fun i hi => hxs i (Finset.mem_insert_of_mem hi),
        hx₁ a x]
      rintro ⟨r, hr, e⟩
      exact hxs a (Finset.mem_insert_self a s) r hr e

/-- Smooth displacements of finitely many disjoint tubes give a map isotopic to the identity
inside the closed tubes which fixes the points off the open ones. -/
theorem exists_isIsotopicToIdIn_fibreShift [Fintype ι]
    (hσd : ∀ i p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (σ i) p)
    (hσp : ∀ i t z, σ i (t + 1, z) = σ i (t, z))
    (hσ : ∀ i j p q, σ i p = σ j q → i = j ∧ q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    (hdc : ∀ i, ContDiff ℝ ∞ (d i)) (hdp : ∀ i t z, d i (t + 1, z) = d i (t, z))
    (hd0 : ∀ i (q : ℝ × ℂ), 1 ≤ ‖q.2‖ → d i q = 0)
    (hdL : ∀ i t, LipschitzWith (3 / 4) fun z => d i (t, z)) :
    ∃ H : M → M, IsIsotopicToIdIn (𝓡 3) (⋃ i, σ i '' {q | ‖q.2‖ ≤ 1}) H ∧
      (∀ i q, H (σ i q) = σ i (fibreShift (d i) q)) ∧
      ∀ x, (∀ i q, ‖q.2‖ < 1 → σ i q ≠ x) → H x = x := by
  classical
  choose H₁ hH₁ hf₁ hx₁ using fun i => exists_isIsotopicToIdIn_fibreShift_single (hσd i) (hσp i)
    (fun p q e => (hσ i i p q e).2) (hdc i) (hdp i) (hd0 i) (hdL i)
  suffices ∀ s : Finset ι, ∃ H : M → M,
      IsIsotopicToIdIn (𝓡 3) (⋃ i, σ i '' {q | ‖q.2‖ ≤ 1}) H ∧
      (∀ i ∈ s, ∀ q, H (σ i q) = σ i (fibreShift (d i) q)) ∧
      ∀ x, (∀ i ∈ s, ∀ q, ‖q.2‖ < 1 → σ i q ≠ x) → H x = x by
    obtain ⟨H, hH, hf, hx⟩ := this Finset.univ
    exact ⟨H, hH, fun i => hf i (Finset.mem_univ i), fun x hxs => hx x fun i _ => hxs i⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, IsIsotopicToIdIn.id, fun i hi => absurd hi (by simp), fun x _ => rfl⟩
  | insert a s ha ih =>
    obtain ⟨H, hH, hf, hx⟩ := ih
    refine ⟨H₁ a ∘ H,
      ((hH₁ a).mono (subset_iUnion (fun i => σ i '' {q | ‖q.2‖ ≤ 1}) a)).comp hH,
      fun i hi q => ?_, fun x hxs => ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [comp_apply,
          hx _ fun j hj r _ e => ha (by obtain ⟨rfl, -⟩ := hσ _ _ _ _ e; exact hj), hf₁]
      · rw [comp_apply, hf i hi, hx₁ a _ ?_]
        rintro ⟨r, -, e⟩
        exact ha ((hσ _ _ _ _ e).1 ▸ hi)
    · rw [comp_apply, hx x fun i hi => hxs i (Finset.mem_insert_of_mem hi), hx₁ a x]
      rintro ⟨r, hr, e⟩
      exact hxs a (Finset.mem_insert_self a s) r hr e

end Canon

end
