/-
The Euler measure of a domain made from a piece by pushing fingers of its walls.
-/
import Canon.Lemmas.FloerAnalysis.CLS.SectionTurns
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.LINK.PieceMeasure
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExtension
import Canon.Lemmas.Sutured.NotTaut.StripPhase

/-!
# Walls pushed by fingers

On a closed surface let the circles `fixed` and `before` be disjoint walls, and let the circles
`after` be the circles `before` pushed in discs along the fingers.  Let a function be the indicator
of a piece of the walls off the closed fingers and jump only across the fixed and the pushed
circles.  Its Euler measure, with respect to any crossing families that hold these, is the Euler
characteristic of the piece: the quartic sections of the families and of the walls, the second
squeezed in the discs, turn against each other nowhere.

## Main definitions

* `Sutured.IsWallPush`: the picture.

## Main results

* `Sutured.IsWallPush.eulerMeasure_eq`: the Euler measure.
-/

noncomputable section

namespace Sutured

open Set Filter Topology Metric Function HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Diag
open FloerAnalysis.BP (IsDisc discDeriv)
open scoped Manifold ContDiff

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- Disjoint smooth circles `fixed` and `before`, and `after`, which is `before` pushed along
fingers in discs. -/
structure IsWallPush {m n : ℕ} {ι : Type*} (Φ : ι → ℂ → S) (fixed : Fin m → Circle → S)
    (before after : Fin n → Circle → S) : Prop where
  /-- The rectangles are discs. -/
  isDisc : ∀ C, IsDisc (Φ C) squeezeBox
  /-- They are disjoint. -/
  disc_disjoint : Pairwise fun C C' => Disjoint (Φ C '' squeezeBox) (Φ C' '' squeezeBox)
  /-- The fixed circles are smoothly embedded. -/
  fixed_isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fixed i)
  /-- The circles before the push are smoothly embedded. -/
  before_isSmoothEmbedding : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (before j)
  /-- The circles after the push are smoothly embedded. -/
  after_isSmoothEmbedding : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (after j)
  /-- The walls are disjoint. -/
  walls_disjoint : Pairwise fun k k' => Disjoint (range (Fin.append fixed before k))
    (range (Fin.append fixed before k'))
  /-- The pushed circles are disjoint. -/
  after_disjoint : Pairwise fun j j' => Disjoint (range (after j)) (range (after j'))
  /-- Fixed circles meet a rectangle in finitely many levels. -/
  levels : ∀ C, ∃ L : Set ℝ, L.Finite ∧
    ∀ z ∈ squeezeBox, Φ C z ∈ ⋃ i, range (fixed i) → z.re ∈ L
  /-- They are verticals there. -/
  vertical : ∀ C, ∀ z ∈ squeezeBox, Φ C z ∈ ⋃ i, range (fixed i) → ∀ w ∈ squeezeBox,
    w.re = z.re → Φ C w ∈ ⋃ i, range (fixed i)
  /-- The circles before the push are the axis there. -/
  mem_before : ∀ C, ∀ z ∈ squeezeBox, Φ C z ∈ ⋃ j, range (before j) ↔ z.re = 0
  /-- The circles after the push are the graph of the profile there. -/
  mem_after : ∀ C, ∀ z ∈ squeezeBox,
    Φ C z ∈ ⋃ j, range (after j) ↔ z.re = fingerProfile z.im
  /-- Off the closed fingers nothing has changed. -/
  before_iff_after : ∀ x ∉ ⋃ C, Φ C '' closedFingerStrip,
    x ∈ ⋃ j, range (before j) ↔ x ∈ ⋃ j, range (after j)

namespace IsWallPush

variable {m n : ℕ} {ι : Type*} {Φ : ι → ℂ → S} {fixed : Fin m → Circle → S}
  {before after : Fin n → Circle → S} (h : IsWallPush Φ fixed before after)

include h

omit [RiemannSurface S] in
/-- The walls are smoothly embedded. -/
theorem walls_isSmoothEmbedding (k : Fin (m + n)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Fin.append fixed before k) := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · rw [Fin.append_left]; exact h.fixed_isSmoothEmbedding i
  · rw [Fin.append_right]; exact h.before_isSmoothEmbedding j

/-- The walls are a family of circles. -/
theorem isCurveFamily_walls : IsCurveFamily (Fin.append fixed before) :=
  isCurveFamily_of_isSmoothEmbedding h.walls_isSmoothEmbedding h.walls_disjoint

/-- The pushed circles are a family of circles. -/
theorem isCurveFamily_after : IsCurveFamily after :=
  isCurveFamily_of_isSmoothEmbedding h.after_isSmoothEmbedding h.after_disjoint

omit h [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The union of the walls. -/
theorem iUnion_walls : ⋃ k, range (Fin.append fixed before k) =
    (⋃ i, range (fixed i)) ∪ ⋃ j, range (before j) := by
  refine Subset.antisymm (iUnion_subset fun k => ?_) (union_subset (iUnion_subset fun i => ?_)
    (iUnion_subset fun j => ?_))
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rw [Fin.append_left]
      exact subset_union_of_subset_left (subset_iUnion (fun i => range (fixed i)) i) _
    · rw [Fin.append_right]
      exact subset_union_of_subset_right (subset_iUnion (fun j => range (before j)) j) _
  · exact (Fin.append_left fixed before i).symm ▸
      subset_iUnion (fun k => range (Fin.append fixed before k)) (Fin.castAdd n i)
  · exact (Fin.append_right fixed before j).symm ▸
      subset_iUnion (fun k => range (Fin.append fixed before k)) (Fin.natAdd m j)

variable {σ τ : S → ℂ}
  (hσa : ∀ k t, ∃ r : ℝ, 0 < r ∧ σ (Fin.append fixed before k t) =
    r * velocity (Fin.append fixed before k) t ^ 4)
  {Θ : ι → ℂ → ℂ}
  (hτo : ∀ x, (∀ C, x ∉ Φ C '' squeezeBox) → τ x = σ x)
  (hΘ : ∀ C, ∀ z ∈ squeezeBox, Θ C z ∈ squeezeBox ∧ (Θ C z).re = z.re ∧
    τ (Φ C z) = discCoefficient σ (Φ C) (Θ C z) * discFrame (Φ C) z)

include hσa in
/-- On the walls in a disc the coefficient is positive. -/
theorem exists_coefficient_pos {C : ι} {z : ℂ} (hz : z ∈ squeezeBox)
    (hzW : Φ C z ∈ ⋃ k, range (Fin.append fixed before k)) :
    ∃ ρ : ℝ, 0 < ρ ∧ discCoefficient σ (Φ C) z = ρ := by
  obtain ⟨L, hL, hLre⟩ := h.levels C
  refine exists_discCoefficient_pos h.isCurveFamily_walls
    (fun k => (h.walls_isSmoothEmbedding k).contMDiff) hσa (h.isDisc C) (hL.insert 0)
    (fun w hw hwW => ?_) hz hzW
  rw [iUnion_walls] at hwW
  rcases hwW with hwW | hwW
  · exact mem_insert_of_mem _ (hLre w hw hwW)
  · exact mem_insert_iff.2 (Or.inl ((h.mem_before C w hw).1 hwW))

include hσa hτo hΘ in
/-- On the walls the squeezed section is a positive multiple of the old one. -/
theorem squeezed_on_walls {x : S} (hx : x ∈ ⋃ k, range (Fin.append fixed before k)) :
    σ x ≠ 0 ∧ ∃ ρ : ℝ, 0 < ρ ∧ τ x = ρ * σ x := by
  have h0 : σ x ≠ 0 := by
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨r, hr, e⟩ := hσa k t
    rw [e]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')
      (pow_ne_zero _ (h.isCurveFamily_walls.velocity_ne_zero k t))
  refine ⟨h0, ?_⟩
  by_cases hb : ∃ C, x ∈ Φ C '' squeezeBox
  · obtain ⟨C, z, hz, rfl⟩ := hb
    obtain ⟨hΘm, hΘre, hτ⟩ := hΘ C z hz
    have hW : Φ C (Θ C z) ∈ ⋃ k, range (Fin.append fixed before k) := by
      rw [iUnion_walls] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (h.vertical C z hz hx _ hΘm hΘre)
      · exact Or.inr ((h.mem_before C _ hΘm).2 (hΘre.trans ((h.mem_before C z hz).1 hx)))
    obtain ⟨ρ, hρ, e⟩ := h.exists_coefficient_pos hσa hz hx
    obtain ⟨ρ', hρ', e'⟩ := h.exists_coefficient_pos hσa hΘm hW
    refine ⟨ρ' / ρ, div_pos hρ' hρ, ?_⟩
    rw [discCoefficient, div_eq_iff (discFrame_ne_zero (h.isDisc C) hz)] at e
    rw [hτ, e', e, Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _
      (Complex.ofReal_ne_zero.2 hρ.ne')]
  · push Not at hb
    exact ⟨1, one_pos, by rw [hτo x hb, Complex.ofReal_one, one_mul]⟩

variable [Finite ι]

/-- The closed fingers are closed. -/
theorem isClosed_strips : IsClosed (⋃ C, Φ C '' closedFingerStrip) :=
  isClosed_iUnion_of_finite fun C => (Sutured.isCompact_closedStrip.image_of_continuousOn
    ((h.isDisc C).contMDiffOn.continuousOn.mono
      (closedFingerStrip_subset_squeezeCore.trans squeezeCore_subset))).isClosed

variable {σ₁ : S → ℂ} {ψ : S → ℝ}
  (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
    ContinuousOn (IND.quarticComponent σ φ) φ.source)
  (hψ : Continuous ψ)
  (hσb : ∀ j t, ∃ r : ℝ, 0 < r ∧
    σ₁ (after j t) = r * velocity (after j) t ^ 4 * Complex.exp (ψ (after j t) * Complex.I))
  (hΘc : ∀ C, Continuous (Θ C))
  (hcore : ∀ C, ∀ z ∈ squeezeCore, discCoefficient σ (Φ C) (Θ C z) ≠ 0)

include hσa hτo hΘ hσ hψ hσb hΘc hcore in
open scoped Classical in
/-- Along a pushed circle the two sections differ by a positive function and a phase. -/
theorem exists_phase_after (j : Fin n) :
    ∃ φ : Circle → ℝ, Continuous φ ∧ ∀ t, τ (after j t) ≠ 0 ∧
      ∃ ρ : ℝ, 0 < ρ ∧ σ₁ (after j t) =
        ρ * Complex.exp (φ t * Complex.I) * τ (after j t) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hκc : ∀ C, ContinuousOn (fun z => discCoefficient σ (Φ C) (Θ C z)) squeezeBox := fun C =>
    (continuousOn_discCoefficient hσ (h.isDisc C)).comp (hΘc C).continuousOn
      fun z hz => (hΘ C z hz).1
  have hκpos : ∀ C, ∀ z ∈ squeezeBox, z.re = 0 →
      ∃ ρ : ℝ, 0 < ρ ∧ discCoefficient σ (Φ C) (Θ C z) = ρ := fun C z hz hz0 =>
    h.exists_coefficient_pos hσa (hΘ C z hz).1 (by
      rw [iUnion_walls]
      exact Or.inr ((h.mem_before C _ (hΘ C z hz).1).2 ((hΘ C z hz).2.1.trans hz0)))
  choose χ hχc hχ0 hχ using fun C =>
    exists_stripPhase (h.isDisc C) (hκc C) (hcore C) (hκpos C)
  set X : S → ℝ := fun x => if hx : ∃ C, x ∈ Φ C '' squeezeBox then
    χ hx.choose (invFunOn (Φ hx.choose) squeezeBox x).im else 0 with hX
  have hXbox : ∀ C, ∀ z ∈ squeezeBox, X (Φ C z) = χ C z.im := by
    intro C z hz
    have hx : ∃ C', Φ C z ∈ Φ C' '' squeezeBox := ⟨C, mem_image_of_mem _ hz⟩
    have he : hx.choose = C := by_contra fun hne =>
      disjoint_left.1 (h.disc_disjoint hne) hx.choose_spec (mem_image_of_mem _ hz)
    simp only [hX, dif_pos hx]
    rw [he, (h.isDisc C).injOn.leftInvOn_invFunOn hz]
  have hXoff : ∀ x ∈ ⋃ l, range (after l), x ∉ ⋃ C, Φ C '' closedFingerStrip → X x = 0 := by
    intro x hxq hxs
    by_cases hb : ∃ C, x ∈ Φ C '' squeezeBox
    · obtain ⟨C, z, hz, rfl⟩ := hb
      rw [hXbox C z hz]
      refine hχ0 C _ (not_lt.1 fun hlt => hxs (mem_iUnion.2 ⟨C, mem_image_of_mem _ ?_⟩))
      have hre := (h.mem_after C z hz).1 hxq
      exact ⟨hre ▸ fingerProfile_nonneg _, hre.le, hlt.le⟩
    · simp only [hX, dif_neg hb]
  have hac : Continuous (after j) := h.isCurveFamily_after.continuous j
  have hXc : Continuous fun t => X (after j t) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    by_cases hb : ∃ C, after j t ∈ Φ C '' squeezeBox
    · obtain ⟨C, z, hz, he⟩ := hb
      have hopen : IsOpen (Φ C '' squeezeBox) :=
        (h.isDisc C).isOpen_image (h.isDisc C).isOpen subset_rfl
      have hinv : ContinuousAt (invFunOn (Φ C) squeezeBox) (after j t) :=
        he ▸ (Manifold.isLocalDiffeomorphAt_invFunOn (h.isDisc C).isOpen (h.isDisc C).injOn hz
          ((h.isDisc C).isLocalDiffeomorphAt hz)).contMDiffAt.continuousAt
      refine (((hχc C).comp Complex.continuous_im).continuousAt.comp
        (hinv.comp hac.continuousAt)).congr ?_
      filter_upwards [hac.continuousAt.preimage_mem_nhds (hopen.mem_nhds ⟨z, hz, he⟩)] with u hu
      obtain ⟨w, hw, hwu⟩ := hu
      simp only [comp_apply, ← hwu, hXbox C w hw, (h.isDisc C).injOn.leftInvOn_invFunOn hw]
    · have hts : after j t ∉ ⋃ C, Φ C '' closedFingerStrip := fun hs =>
        let ⟨C, hC⟩ := mem_iUnion.1 hs
        hb ⟨C, image_mono (closedFingerStrip_subset_squeezeCore.trans squeezeCore_subset) hC⟩
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hac.continuousAt.preimage_mem_nhds
        (h.isClosed_strips.isOpen_compl.mem_nhds hts)] with u hu
      exact (hXoff _ (mem_iUnion.2 ⟨j, mem_range_self u⟩) hu).symm
  refine ⟨fun t => ψ (after j t) + X (after j t), (hψ.comp hac).add hXc, fun t => ?_⟩
  obtain ⟨r, hr, e⟩ := hσb j t
  have hv := h.isCurveFamily_after.velocity_ne_zero j t
  by_cases hs : after j t ∈ ⋃ C, Φ C '' closedFingerStrip
  · obtain ⟨C, z, hzs, hzx⟩ := mem_iUnion.1 hs
    have hzc := closedFingerStrip_subset_squeezeCore hzs
    have hz := squeezeCore_subset hzc
    have hre : z.re = fingerProfile z.im := (h.mem_after C z hz).1
      (hzx.symm ▸ mem_iUnion.2 ⟨j, mem_range_self t⟩)
    have hze : (⟨fingerProfile z.im, z.im⟩ : ℂ) = z := Complex.ext hre.symm rfl
    obtain ⟨a, ha, hva⟩ := (h.isDisc C).exists_velocity_eq_graph
      (h.after_isSmoothEmbedding j).contMDiff hz hzx.symm hv
      ((contDiff_fingerProfile.differentiable (by simp) z.im).hasDerivAt) (by
        filter_upwards [(h.isDisc C).isOpen.mem_nhds hz] with w hw hwj
        exact (h.mem_after C w hw).1 (mem_iUnion.2 ⟨j, hwj⟩))
    obtain ⟨ρ, hρ, hD⟩ := hχ C z.im hzs.2.2
    rw [hze] at hD
    have hτx : τ (after j t) = discCoefficient σ (Φ C) (Θ C z) * discFrame (Φ C) z := by
      rw [← hzx]; exact (hΘ C z hz).2.2
    refine ⟨hτx ▸ mul_ne_zero (hcore C z hzc) (discFrame_ne_zero (h.isDisc C) hz),
      r * a ^ 4 * ρ, mul_pos (mul_pos hr ((show Even 4 by decide).pow_pos ha)) hρ, ?_⟩
    have hXz : X (after j t) = χ C z.im := by rw [← hzx, hXbox C z hz]
    simp only [hXz]
    rw [e, hva, mul_pow, hD, hτx]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  · have hxq : after j t ∈ ⋃ l, range (before l) :=
      (h.before_iff_after _ hs).2 (mem_iUnion.2 ⟨j, mem_range_self t⟩)
    obtain ⟨l, s, hls⟩ := mem_iUnion.1 hxq
    set k := Fin.natAdd m l with hk
    have hkl : Fin.append fixed before k = before l := Fin.append_right _ _ _
    have hnear : ∀ᶠ u in 𝓝 t, after j u ∈ range (before l) := by
      have hcl : IsClosed (⋃ l' ∈ {l' | l' ≠ l}, range (before l')) :=
        (Set.toFinite _).isClosed_biUnion fun l' _ =>
          (isCompact_range (h.before_isSmoothEmbedding l').isEmbedding.continuous).isClosed
      have hnot : after j t ∉ ⋃ l' ∈ {l' | l' ≠ l}, range (before l') := fun hm => by
        obtain ⟨l', hne, hl'⟩ := mem_iUnion₂.1 hm
        have hd := h.walls_disjoint (show Fin.natAdd m l' ≠ Fin.natAdd m l from fun e => hne
          (Fin.natAdd_injective _ _ e))
        simp only [Fin.append_right] at hd
        exact disjoint_left.1 hd hl' ⟨s, hls⟩
      filter_upwards [hac.continuousAt.preimage_mem_nhds
        ((h.isClosed_strips.isOpen_compl.inter hcl.isOpen_compl).mem_nhds ⟨hs, hnot⟩)] with u hu
      obtain ⟨l', hl'⟩ := mem_iUnion.1 ((h.before_iff_after _ hu.1).2
        (mem_iUnion.2 ⟨j, mem_range_self u⟩))
      by_contra hne
      exact hu.2 (mem_biUnion (fun e => hne (e ▸ hl')) hl')
    have hfam := h.isCurveFamily_walls
    obtain ⟨a, ha, hva⟩ := FloerAnalysis.BP.exists_velocity_eq_mul
      (h.isCurveFamily_after.contMDiff j) (hkl ▸ hfam.contMDiff k)
      (h.before_isSmoothEmbedding l).isEmbedding.injective hls.symm hnear hv
      (hkl ▸ hfam.velocity_ne_zero k s)
    obtain ⟨r', hr', e'⟩ := hσa k s
    rw [hkl, hls] at e'
    obtain ⟨h0, ρ, hρ, hτ⟩ := h.squeezed_on_walls hσa hτo hΘ (x := after j t)
      (mem_iUnion.2 ⟨k, s, by rw [hkl, hls]⟩)
    refine ⟨by rw [hτ]; exact mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') h0,
      r * a ^ 4 / (r' * ρ),
      div_pos (mul_pos hr ((show Even 4 by decide).pow_pos ha)) (mul_pos hr' hρ), ?_⟩
    simp only [hXoff _ (mem_iUnion.2 ⟨j, mem_range_self t⟩) hs, add_zero]
    rw [e, hva, hτ, e']
    push_cast
    field_simp [Complex.ofReal_ne_zero.2 hr'.ne', Complex.ofReal_ne_zero.2 hρ.ne']

end IsWallPush

end Sutured

end
