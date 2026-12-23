/-
Collar neighbourhoods in space are smooth regular neighbourhoods.
-/
import Canon.Lemmas.Supplements.RegularNeighbourhood.Collar
import Canon.Lemmas.Supplements.RegularNeighbourhood.Flattening
import Canon.Lemmas.Supplements.RegularNeighbourhood.Level
import Canon.Lemmas.Supplements.RegularNeighbourhood.Proofs.Straightening
import Canon.Lemmas.Supplements.RegularNeighbourhood.Proofs.SurfaceProduct
import Canon.Lemmas.RegularNeighbourhood.Proofs.Uniqueness

/-!
# Collar neighbourhoods in space

A neighbourhood of a compact set of three-space which is a product of a surface and a half-line off
the set is isotopic with compact support to every smooth regular neighbourhood of the set.  The
product need only be a topological one.

## Main results

* `Supplements.RegularNeighbourhood.IsCollarAround.exists_isSmoothRegularNeighbourhood`: some
  isotopy carries the neighbourhood onto a smooth one.
* `Supplements.RegularNeighbourhood.IsCollarAround.isotopic_of_isSmoothRegularNeighbourhood`: all
  smooth ones are isotopic to it.
-/

open Set Filter Topology Function TopologicalSpace
open LowDimensionalTopology (IsMovedWithin)
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.RegularNeighbourhood

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The exponential of a coordinate is smooth without critical points. -/
theorem contDiffAt_and_fderiv_ne_zero {f : E3 → ℝ} {ψ : E3 → E3} {x : E3}
    (hψ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ x) (hf : f =ᶠ[𝓝 x] fun y => Real.exp (ψ y 0)) :
    ContDiffAt ℝ ∞ f x ∧ fderiv ℝ f x ≠ 0 := by
  have hs : ContDiffAt ℝ ∞ ψ x := contMDiffAt_iff_contDiffAt.1 hψ.contMDiffAt
  have h0 : ContDiffAt ℝ ∞ (fun y => ψ y 0) x :=
    (contDiff_euclidean.1 contDiff_id 0).contDiffAt.comp x hs
  refine ⟨(Real.contDiff_exp.contDiffAt.comp x h0).congr_of_eventuallyEq hf, fun h => ?_⟩
  have hd : DifferentiableAt ℝ ψ x := hs.differentiableAt (by simp)
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ ψ x v = EuclideanSpace.single 0 1 := by
    let L := hψ.mfderivToContinuousLinearEquiv (by simp)
    have hL : ∀ w, L w = fderiv ℝ ψ x w := fun w => by
      have := hψ.mfderivToContinuousLinearEquiv_coe (by simp)
      rw [mfderiv_eq_fderiv] at this
      exact congrArg (fun A => A w) this
    exact ⟨L.symm (EuclideanSpace.single 0 1), (hL _).symm.trans (L.apply_symm_apply _)⟩
  have h1 : HasFDerivAt (fun y => ψ y 0) ((EuclideanSpace.proj 0).comp (fderiv ℝ ψ x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp x hd.hasFDerivAt
  have h2 := (h1.exp.congr_of_eventuallyEq hf).fderiv
  rw [h] at h2
  have h3 := congrArg (fun A => A v) h2
  simp only [zero_apply, smul_apply, ContinuousLinearMap.comp_apply, hv] at h3
  exact Real.exp_ne_zero (ψ x 0) (by simpa using h3.symm)

/-- A motion of the image of a collar carries the collar to another one. -/
theorem IsCollarAround.comp_isMovedWithin {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
    {X : Set M} {G : S × ℝ → M} (h : IsCollarAround X G) {k : M ≃ₜ M}
    (hk : IsMovedWithin (range G) k) :
    IsCollarAround X (k ∘ G) ∧ ∀ A, k '' (X ∪ G '' A) = X ∪ (k ∘ G) '' A := by
  have hX : k '' X = X := by
    have h1 : ∀ x ∈ X, k x = x := fun x hx => hk.apply_eq fun ⟨z, hz⟩ => h.notMem z (hz ▸ hx)
    exact (image_congr h1).trans (image_id' X)
  have hA : ∀ A, k '' (X ∪ G '' A) = X ∪ (k ∘ G) '' A := fun A => by
    rw [image_union, hX, image_comp]
  refine ⟨⟨k.isOpenEmbedding.comp h.isOpenEmbedding, fun z hz => ?_, fun b => ?_, fun b => ?_⟩, hA⟩
  · rw [← hX] at hz
    obtain ⟨x, hx, he⟩ := hz
    exact h.notMem z (k.injective he ▸ hx)
  · exact hA _ ▸ (h.isCompact b).image k.continuous
  · exact hA _ ▸ k.isOpenMap _ (h.isOpen b)

variable {S : Type*} [TopologicalSpace S] {X : Set E3} {G : S × ℝ → E3}

/-- **Collar neighbourhoods are regular.**  In space a neighbourhood of a compact set given by a
collar with a surface as its base is carried onto a smooth regular neighbourhood of the set by an
isotopy with compact support in the collar. -/
theorem IsCollarAround.exists_isSmoothRegularNeighbourhood (h : IsCollarAround X G)
    (hS : Canon.HasPlaneCharts S) (b : ℝ) : ∃ k : E3 ≃ₜ E3, IsMovedWithin (range G) k ∧
      IsSmoothRegularNeighbourhood 3 X (k '' (X ∪ G '' {z | z.2 ≤ b})) := by
  -- the product of the surface and the line is a smooth manifold
  have hemb := h.isOpenEmbedding.isEmbedding
  have := h.compactSpace
  have := hemb.t2Space
  have : T2Space S := (isEmbedding_prodMkLeft b).t2Space
  have : SecondCountableTopology (S × ℝ) := hemb.secondCountableTopology
  have : SecondCountableTopology S := (isEmbedding_prodMkLeft b).secondCountableTopology
  obtain ⟨cs, hcs, hcoord⟩ := exists_smoothStructure_surfaceProduct hS
  let := cs
  -- the collar is regular between the heights `b` and `b + 1`, after an isotopy
  let N : Opens E3 := ⟨range G, h.isOpenEmbedding.isOpen_range⟩
  let F : S × ℝ ≃ₜ N := hemb.toHomeomorph
  obtain ⟨T, k, hk, hkT, hreg⟩ := exists_isMovedWithin_regular F
    N.isOpen.isOpenEmbedding_subtypeVal (K := univ ×ˢ Icc b (b + 1))
    (isCompact_univ.prod isCompact_Icc)
  rw [Subtype.range_val] at hk
  obtain ⟨h₁, hkA⟩ := h.comp_isMovedWithin hk
  refine ⟨k, hk, ?_⟩
  rw [hkA]
  set G₁ := k ∘ G
  have hreg₁ : ∀ z : S × ℝ, b ≤ z.2 → z.2 ≤ b + 1 →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G₁ z := fun z hz hz' => by
    have h2 : G₁ = Subtype.val ∘ (T.trans F) := funext hkT
    rw [h2]
    exact (hreg ⟨mem_univ _, hz, hz'⟩).comp (𝓡 3) E3 (N.isLocalDiffeomorph_val _)
  -- below `b + 1` it agrees from the height `b` on with a smooth one
  let Y : Opens (S × ℝ) := ⟨{z | z.2 < b + 1}, isOpen_lt continuous_snd continuous_const⟩
  have hYemb : IsOpenEmbedding fun y : Y => G₁ y :=
    h₁.isOpenEmbedding.comp Y.isOpen.isOpenEmbedding_subtypeVal
  have hYc : Continuous fun y : Y => y.1.2 := continuous_snd.comp continuous_subtype_val
  obtain ⟨Φ, hΦ, hΦd, hΦr, hΦP⟩ := exists_isLocalDiffeomorph_eqOn hYemb
    (P := {y | b ≤ y.1.2}) (isClosed_le continuous_const hYc) fun y hy =>
      (Y.isLocalDiffeomorph_val y).comp (𝓡 3) E3 (hreg₁ y hy (le_of_lt y.2))
  have hΦX : ∀ y, Φ y ∉ X := fun y hy => by
    obtain ⟨z, hz⟩ := hΦr.subset (mem_range_self y)
    exact h₁.notMem z (show G₁ z ∈ X from (show G₁ z = Φ y from hz) ▸ hy)
  -- the two have the same points at most at a height from `b` on
  have hsame : ∀ B : Set Y, (∀ y ∈ B, b ≤ y.1.2) → Φ '' Bᶜ = (fun y : Y => G₁ y) '' Bᶜ :=
    fun B hB => by
      rw [image_compl_eq_range_sdiff_image hΦ.injective,
        image_compl_eq_range_sdiff_image hYemb.injective, hΦr, (hΦP.mono hB).image_eq]
  have hle : ∀ c, b ≤ c → c < b + 1 → Φ '' {y | y.1.2 ≤ c} = G₁ '' {z | z.2 ≤ c} := by
    intro c hbc hc
    have h2 := hsame {y | c < y.1.2} fun y hy => hbc.trans (le_of_lt hy)
    rw [compl_ofPred] at h2
    simp only [not_lt] at h2
    rw [h2]
    ext x
    exact ⟨fun ⟨y, hy, hx⟩ => ⟨y, hy, hx⟩, fun ⟨z, hz, hx⟩ => ⟨⟨z, lt_of_le_of_lt hz hc⟩, hz, hx⟩⟩
  have hlt : ∀ c, b ≤ c → c ≤ b + 1 → Φ '' {y | y.1.2 < c} = G₁ '' {z | z.2 < c} := by
    intro c hbc hc
    have h2 := hsame {y | c ≤ y.1.2} fun y hy => hbc.trans hy
    rw [compl_ofPred] at h2
    simp only [not_le] at h2
    rw [h2]
    ext x
    exact ⟨fun ⟨y, hy, hx⟩ => ⟨y, hy, hx⟩, fun ⟨z, hz, hx⟩ => ⟨⟨z, lt_of_lt_of_le hz hc⟩, hz, hx⟩⟩
  have hmem : ∀ (A : Set Y) (y : Y), Φ y ∈ X ∪ Φ '' A ↔ y ∈ A := fun A y => by
    simp [hΦX y, hΦ.injective.mem_set_image]
  have hcomp : ∀ c < b + 1, IsCompact (X ∪ Φ '' {y | y.1.2 ≤ c}) := fun c hc => by
    have h2 : X ∪ Φ '' {y | y.1.2 ≤ c} =
        (X ∪ Φ '' {y | y.1.2 ≤ max c b}) \ Φ '' {y | c < y.1.2} := by
      ext x
      constructor
      · rintro (hx | ⟨y, hy, rfl⟩)
        · exact ⟨.inl hx, fun ⟨y, _, hy⟩ => hΦX y (hy ▸ hx)⟩
        · refine ⟨(hmem _ y).2 (show y.1.2 ≤ max c b from le_max_of_le_left hy), fun hy' => ?_⟩
          exact not_lt.2 hy (show c < y.1.2 from hΦ.injective.mem_set_image.1 hy')
      · rintro ⟨hx | ⟨y, -, rfl⟩, hx'⟩
        · exact .inl hx
        · exact (hmem _ y).2 (show y.1.2 ≤ c from not_lt.1 fun hy => hx' (mem_image_of_mem Φ hy))
    rw [h2, hle _ (le_max_right _ _) (max_lt hc (lt_add_one b))]
    exact (h₁.isCompact _).diff (hΦ.isOpenMap _ (isOpen_lt continuous_const hYc))
  have hopen : ∀ c ≤ b + 1, IsOpen (X ∪ Φ '' {y | y.1.2 < c}) := fun c hc => by
    rcases le_or_gt b c with hbc | hbc
    · exact hlt c hbc hc ▸ h₁.isOpen c
    have h2 : X ∪ Φ '' {y | y.1.2 < c} =
        (X ∪ Φ '' {y | y.1.2 < b}) \ Φ '' {y | c ≤ y.1.2 ∧ y.1.2 ≤ b} := by
      ext x
      constructor
      · rintro (hx | ⟨y, hy, rfl⟩)
        · exact ⟨.inl hx, fun ⟨y, _, hy⟩ => hΦX y (hy ▸ hx)⟩
        · refine ⟨(hmem _ y).2 (lt_trans hy hbc), fun hy' => ?_⟩
          exact not_le.2 hy (show c ≤ y.1.2 from (hΦ.injective.mem_set_image.1 hy').1)
      · rintro ⟨hx | ⟨y, hy, rfl⟩, hx'⟩
        · exact .inl hx
        · exact (hmem _ y).2 (show y.1.2 < c from
            not_le.1 fun hy' => hx' (mem_image_of_mem Φ ⟨hy', le_of_lt hy⟩))
    have h3 : IsCompact {y : Y | c ≤ y.1.2 ∧ y.1.2 ≤ b} := by
      rw [Subtype.isCompact_iff]
      convert isCompact_univ.prod (isCompact_Icc (a := c) (b := b)) (X := S)
      ext z
      simp only [mem_image, mem_prod, mem_univ, true_and]
      exact ⟨fun ⟨y, hy, hz⟩ => hz ▸ hy,
        fun hz => ⟨⟨z, lt_of_le_of_lt hz.2 (lt_add_one b)⟩, hz, rfl⟩⟩
    rw [h2, hlt b le_rfl (lt_add_one b).le]
    exact (h₁.isOpen b).sdiff (h3.image hΦ.continuous).isClosed
  -- the exponential of its height, flattened at `X`, defines the neighbourhood
  set f : E3 → ℝ := level X Φ (fun y => y.1.2) (b + 1)
  have hspec := level_spec hΦ.injective hΦX (t := fun y : Y => y.1.2) (c := b + 1) fun y => y.2
  have hf : Continuous f := continuous_level hΦ.injective hΦX (fun y => y.2) hcomp hopen
  have hfle : ∀ c < b + 1, {x | f x ≤ Real.exp c} = X ∪ Φ '' {y | y.1.2 ≤ c} := fun c hc =>
    ext fun x => level_le_exp_iff hΦ.injective hΦX hc x
  have hfX : {x | f x = 0} = X := ext fun x => (hspec x).1
  have hhalf : b + 1 / 2 < b + 1 := by linarith
  have key := isSmoothRegularNeighbourhood_of_continuous hf (fun x => (hspec x).2.1)
    (Real.exp_pos b) (Real.exp_lt_exp.2 (show b < b + 1 / 2 by linarith))
    (hfle _ hhalf ▸ hcomp _ hhalf) (fun x hx hxb => ?_) ?_
  · rw [hfle b (lt_add_one b), hle b le_rfl (lt_add_one b), hfX] at key
    exact key
  · -- about a point of the collar the height is a coordinate
    rcases (hfle _ hhalf).subset hxb with hxX | ⟨y, -, rfl⟩
    · exact absurd ((hspec x).1.2 hxX) hx.ne'
    obtain ⟨φ, hφ, hyφ, hφ0⟩ := hcoord y.1
    set ψ : E3 → E3 := extend Φ (fun y => φ y.1) fun _ => 0
    have hψ : ∀ y, ψ (Φ y) = φ y.1 := fun y => hΦ.injective.extend_apply _ _ y
    refine contDiffAt_and_fderiv_ne_zero (ψ := ψ)
      (Manifold.isLocalDiffeomorphAt_of_comp_right (hΦd y) ?_) ?_
    · rw [show ψ ∘ Φ = φ ∘ Subtype.val from funext hψ]
      exact (Y.isLocalDiffeomorph_val y).comp (𝓡 3) E3
        (Canon.Smoothing.isLocalDiffeomorphAt_of_mem_atlas hφ hyφ)
    · filter_upwards [(hΦ.isOpenMap _ (φ.open_source.preimage continuous_subtype_val)).mem_nhds
        (mem_image_of_mem Φ (show y ∈ Subtype.val ⁻¹' φ.source from hyφ))]
      rintro _ ⟨y', hy', rfl⟩
      rw [hψ, hφ0 _ hy']
      exact level_apply hΦ.injective y'
  · by_contra! hall
    have h2 := hcomp b (lt_add_one b)
    rw [← hfle b (lt_add_one b)] at h2
    exact h2.ne_univ (eq_univ_of_forall hall)

/-- **Smooth regular neighbourhoods are collar neighbourhoods.**  In space every smooth regular
neighbourhood of a set is isotopic with compact support to the neighbourhoods given by a collar with
a surface as its base. -/
theorem IsCollarAround.isotopic_of_isSmoothRegularNeighbourhood (h : IsCollarAround X G)
    (hS : Canon.HasPlaneCharts S) (b : ℝ) {N : Set E3} (hN : IsSmoothRegularNeighbourhood 3 X N) :
    Surface.IsotopicWithCompactSupport N (X ∪ G '' {z | z.2 ≤ b}) := by
  obtain ⟨k, ⟨F, K, hK, -, hF, h0, rfl, hfix⟩, hk⟩ :=
    h.exists_isSmoothRegularNeighbourhood hS b
  exact (ComparisonTheorems.RegularNeighbourhood.isotopic_of_isSmoothRegularNeighbourhood_three hN
    hk).trans (Surface.IsotopicWithCompactSupport.of_family F hF h0 hK hfix _).symm

end Supplements.RegularNeighbourhood
