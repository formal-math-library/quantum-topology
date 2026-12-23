/-
A smooth level from the witness of Haken in a closed manifold.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Orientable
import Canon.Manifold3.TopologicalHaken.Proofs.WitnessTree
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndSlab

/-!
# A smooth injective surface and the levels beside it

In any smooth structure on a closed manifold that is Haken some smooth two-sided surface is
injective on fundamental groups and has a component that is no sphere.  A global smooth function
has as its small levels two parallel copies of the surface.

## Main results

* `NormalSurfaces.Haken.exists_collared_surface`
* `NormalSurfaces.Haken.exists_parallel_levels`
-/

open Set Topology Metric
open scoped Manifold ContDiff

namespace NormalSurfaces.Haken

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- In a smooth structure on a closed Haken manifold there is an injective surface with a collar
on which a smooth function is a multiple of the height, and with a component that is no sphere. -/
theorem exists_collared_surface (hb : TopManifold.boundary 3 M = ∅)
    (hH : Manifold3.IsPi1Haken M) :
    ∃ (S U : Set M) (f : M → ℝ) (ε : ℝ) (c : S × Ioo (-1 : ℝ) 1 → M), IsOpen U ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U ∧ 0 < ε ∧ IsOpenEmbedding c ∧ range c ⊆ U ∧
      (∀ p, f (c p) = ε * (p.2 : ℝ)) ∧ (∀ s : S, c (s, ⟨0, by simp⟩) = s) ∧ IsCompact S ∧
      Manifold3.IsPi1Injective S ∧ LocallyPathConnectedSpace S ∧
      ∃ z ∈ S, IsEmpty
        (connectedComponentIn S z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨-, -, hM, ⟨o⟩, hirr, W, hW⟩ := hH
  have hor := isOrientableManifold_of_orientation hM o
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨V, T, act, hT, hadj, hinv, hfix⟩ := exists_tree_of_isWitness hM hb hW x₀
  let := Canon.spaceHalfCharts M
  have := Canon.isManifold_spaceHalfCharts M
  obtain ⟨S, hS, ⟨z, hz⟩, -, ⟨-, hinj⟩, hred⟩ := Canon.exists_reduced_surface_of_action
    (x₀ := x₀) hT hadj hinv (W₀ := ∅)
    { toFun := fun x hx => hx.elim, map_loop := fun x hx => hx.elim,
      map_path := fun x _ hx => hx.elim } (Or.inl rfl) hfix
  have hC := hS.smooth.component z
  obtain ⟨hScl, U, f, hU, hf, hSf, hreg⟩ := id hS.smooth
  obtain ⟨ε, r, c, hε, hc, hcU, -, -, hrf, hc0, -⟩ :=
    Canon.IsSmoothTwoSidedSurface.exists_productNeighbourhood hScl hU hf hSf hreg
  have := hS.smooth.isProperlyEmbeddedSurface.isSurface.locallyPathConnectedSpace
  exact ⟨S, U, f, ε, c, hU, hf.comp (Canon.contMDiff_id_to_halfSpace _ _).contMDiffOn fun _ h => h,
    hε, hc, hcU, fun p => (hrf p.1 p.2).2, hc0, hScl.isCompact, hinj, inferInstance, z, hz,
    ⟨fun φ => (hred z hz).1 ⟨φ⟩ ((hirr.toOther hM).2 _ ⟨φ⟩ hC.isTwoSided)⟩⟩

omit [ConnectedSpace M] in
/-- Beside a collared surface the small levels of a global smooth function are the two parallel
copies of the surface at one height. -/
theorem exists_parallel_levels {S U : Set M} {f : M → ℝ} {ε : ℝ}
    {c : S × Ioo (-1 : ℝ) 1 → M} (hU : IsOpen U) (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U)
    (hε : 0 < ε) (hc : IsOpenEmbedding c) (hcU : range c ⊆ U)
    (hfc : ∀ p, f (c p) = ε * (p.2 : ℝ)) (hS : IsCompact S) :
    ∃ (g : M → ℝ) (a : ℝ), 0 < a ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧
      ∀ τ ∈ Ioo (-a) a, ∃ t₀ ∈ Ioo (0 : ℝ) 1,
        ∀ y, g y = τ ↔ ∃ p, |(p.2 : ℝ)| = t₀ ∧ c p = y := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hband : ∀ r < (1 : ℝ), IsCompact (c '' {p | |(p.2 : ℝ)| ≤ r}) := fun r hr => by
    refine IsCompact.image ?_ hc.continuous
    have hI : IsCompact (Subtype.val ⁻¹' Icc (-r) r : Set (Ioo (-1 : ℝ) 1)) :=
      IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc (by
        rw [Subtype.range_coe]
        exact Icc_subset_Ioo (by linarith) hr)
    convert (isCompact_univ (X := S)).prod hI using 1
    ext p
    simp [abs_le]
  have hopen : IsOpen (c '' {p | |(p.2 : ℝ)| < 3 / 4}) :=
    hc.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  have hdisj : Disjoint (c '' {p | |(p.2 : ℝ)| < 3 / 4})ᶜ (c '' {p | |(p.2 : ℝ)| ≤ 1 / 2}) :=
    disjoint_compl_left.mono_right (image_mono fun p (hp : |(p.2 : ℝ)| ≤ 1 / 2) =>
      hp.trans_lt (by norm_num))
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_of_isClosed (I := 𝓡 3) (n := ⊤)
    hopen.isClosed_compl (hband _ (by norm_num)).isClosed hdisj
  set b := min (ε ^ 2 / 16) 1
  have hb : 0 < b := lt_min (by positivity) one_pos
  set g : M → ℝ := fun y => χ y * (b - f y ^ 2) - (1 - χ y) with hg
  have hsupp : tsupport (fun y => χ y) ⊆ range c := by
    refine (closure_minimal (fun y hy => ?_) (hband (3 / 4) (by norm_num)).isClosed).trans
      (image_subset_range _ _)
    by_contra h
    refine hy (hχ0 fun hmem => h ?_)
    exact image_mono (fun (p : S × Ioo (-1 : ℝ) 1) (hp : |(p.2 : ℝ)| < 3 / 4) => hp.le) hmem
  have hsm : ∀ y, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ g y := fun y => by
    by_cases hy : y ∈ range c
    · have hfy := hf.contMDiffAt (hU.mem_nhds (hcU hy))
      exact (χ.contMDiff.contMDiffAt.mul (contMDiffAt_const.sub (hfy.pow 2))).sub
        (contMDiffAt_const.sub χ.contMDiff.contMDiffAt)
    · refine (contMDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport (fun y => χ y)).isOpen_compl.mem_nhds
        fun h => hy (hsupp h)] with y' hy'
      simp [hg, show χ y' = 0 from image_eq_zero_of_notMem_tsupport hy']
  refine ⟨g, b / 2, half_pos hb, hsm, fun τ hτ => ⟨Real.sqrt (b - τ) / ε, ⟨?_, ?_⟩, fun y => ?_⟩⟩
  · exact div_pos (Real.sqrt_pos.2 (by linarith [hτ.2])) hε
  · rw [div_lt_one hε, Real.sqrt_lt' hε]
    nlinarith [hτ.1, min_le_left (ε ^ 2 / 16) 1]
  have ht₀ : (Real.sqrt (b - τ) / ε) ^ 2 * ε ^ 2 = b - τ := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hε.ne'), Real.sq_sqrt (by linarith [hτ.2])]
  have hhalf : (Real.sqrt (b - τ) / ε) ^ 2 < 1 / 4 := by
    rw [div_pow, Real.sq_sqrt (by linarith [hτ.2]), div_lt_iff₀ (by positivity)]
    nlinarith [hτ.1, min_le_left (ε ^ 2 / 16) 1]
  -- the value in the inner band
  have hin : ∀ p, |(p.2 : ℝ)| ≤ 1 / 2 → g (c p) = b - ε ^ 2 * (p.2 : ℝ) ^ 2 := fun p hp => by
    simp only [hg, show χ (c p) = 1 from hχ1 ⟨p, hp, rfl⟩, hfc]
    ring
  constructor
  · intro hy
    obtain ⟨p, rfl⟩ : y ∈ range c := by
      by_contra hyc
      have h0 : χ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hyc (hsupp h)
      simp only [hg, h0] at hy
      linarith [hτ.1, min_le_right (ε ^ 2 / 16) 1]
    refine ⟨p, ?_, rfl⟩
    by_cases hp : |(p.2 : ℝ)| ≤ 1 / 2
    · rw [hin p hp] at hy
      rw [← abs_of_nonneg (show (0 : ℝ) ≤ Real.sqrt (b - τ) / ε by positivity),
        ← sq_eq_sq_iff_abs_eq_abs]
      refine mul_right_cancel₀ (pow_ne_zero 2 hε.ne') ?_
      rw [ht₀]
      linarith
    · exfalso
      push Not at hp
      have hsq : 1 / 4 < (p.2 : ℝ) ^ 2 := by
        rw [← sq_abs]
        nlinarith
      obtain ⟨h0, h1⟩ := hχI (c p)
      simp only [hg, hfc] at hy
      nlinarith [hτ.1, min_le_left (ε ^ 2 / 16) 1, min_le_right (ε ^ 2 / 16) 1,
        mul_le_mul_of_nonneg_left hsq.le (sq_nonneg ε)]
  · rintro ⟨p, hp, rfl⟩
    have hp2 : (p.2 : ℝ) ^ 2 = (Real.sqrt (b - τ) / ε) ^ 2 := by rw [← hp, sq_abs]
    rw [hin p (by nlinarith [sq_abs (p.2 : ℝ), abs_nonneg (p.2 : ℝ)]), hp2, mul_comm, ht₀]
    ring

end NormalSurfaces.Haken
