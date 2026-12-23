/-
Discs in parts of the plane.
-/
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Discs in parts of the plane

The inside of a simple closed curve in a part of the plane is an open disc, by the theorem of
Schoenflies. Where the curve and its inside do not touch the rim of the part there is room around
them, so they lie in a copy of the plane as the unit circle and the unit disc.

## Main results

* `Links5.exists_isOpenEmbedding_ball`: the plane as a round disc with the unit disc kept.
* `Links5.exists_homeomorph_image_eq_ball`: the inside of a simple closed curve is a disc.
* `Links5.exists_isOpenEmbedding_of_isOpen`: the neighbourhood of the disc.
-/

open Set Metric Topology

namespace Links5

/-- The plane as a round disc of radius more than one, with the unit disc kept. -/
theorem exists_isOpenEmbedding_ball {R : ℝ} (hR : 1 < R) : ∃ g : ℂ → ℂ, IsOpenEmbedding g ∧
    range g = ball 0 R ∧ ∀ z, (‖g z‖ < 1 ↔ ‖z‖ < 1) ∧ (‖g z‖ = 1 ↔ ‖z‖ = 1) := by
  have hR0 : 0 < R := by linarith
  have hk : 0 < R ^ 2 - 1 := by nlinarith
  set k := (√(R ^ 2 - 1))⁻¹ with hkdef
  have hk0 : 0 < k := by positivity
  have hk1 : k ^ 2 * (R ^ 2 - 1) = 1 := by
    rw [hkdef, inv_pow, Real.sq_sqrt hk.le, inv_mul_cancel₀ hk.ne']
  let e : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero k hk0.ne'
  let e' : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero R hR0.ne'
  refine ⟨fun z => e' (Homeomorph.unitBall (e z)), ?_, ?_, fun z => ?_⟩
  · exact e'.isOpenEmbedding.comp (isOpen_ball.isOpenEmbedding_subtypeVal.comp
      (Homeomorph.unitBall.isOpenEmbedding.comp e.isOpenEmbedding))
  · ext w
    constructor
    · rintro ⟨z, rfl⟩
      have := (Homeomorph.unitBall (e z)).2
      rw [mem_ball_zero_iff] at this ⊢
      show ‖R • (Homeomorph.unitBall (e z) : ℂ)‖ < R
      rw [norm_smul, Real.norm_of_nonneg hR0.le]
      nlinarith
    · intro hw
      rw [mem_ball_zero_iff] at hw
      refine ⟨e.symm (Homeomorph.unitBall.symm ⟨e'.symm w, ?_⟩), by simp⟩
      rw [mem_ball_zero_iff]
      show ‖R⁻¹ • w‖ < 1
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, inv_mul_lt_one₀ hR0]
      exact hw
  · have hD : 0 < √(1 + (k * ‖z‖) ^ 2) := by positivity
    have hD2 : √(1 + (k * ‖z‖) ^ 2) ^ 2 = 1 + (k * ‖z‖) ^ 2 := Real.sq_sqrt (by positivity)
    have hn : ‖e' (Homeomorph.unitBall (e z))‖ = R * k * ‖z‖ / √(1 + (k * ‖z‖) ^ 2) := by
      show ‖R • ((√(1 + ‖k • z‖ ^ 2))⁻¹ • k • z)‖ = _
      rw [norm_smul, norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le,
        Real.norm_of_nonneg hk0.le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      ring
    rw [hn, div_lt_one hD, div_eq_one_iff_eq hD.ne',
      ← pow_lt_pow_iff_left₀ (by positivity) hD.le two_ne_zero,
      ← pow_left_inj₀ (by positivity) hD.le two_ne_zero, hD2]
    have h0 := norm_nonneg z
    have key : (R * k * ‖z‖) ^ 2 - (1 + (k * ‖z‖) ^ 2) = ‖z‖ ^ 2 - 1 := by
      linear_combination ‖z‖ ^ 2 * hk1
    constructor
    · constructor <;> intro h <;> nlinarith
    · constructor
      · intro h
        nlinarith
      · intro h
        rw [h] at key ⊢
        linarith

/-- **The inside of a curve.** A bounded open set that ends at a simple closed curve is the unit
disc up to a homeomorphism of the plane. -/
theorem exists_homeomorph_image_eq_ball {γ : Circle → ℂ} (hγ : Continuous γ)
    (hi : Function.Injective γ) {A : Set ℂ} (hA : IsOpen A) (hne : A.Nonempty)
    (hb : Bornology.IsBounded A) (hcl : closure A ⊆ A ∪ range γ) (hd : Disjoint A (range γ)) :
    ∃ Ψ : ℂ ≃ₜ ℂ, Ψ '' A = ball 0 1 ∧ Ψ '' range γ = sphere 0 1 := by
  obtain ⟨Ψ, hΨ⟩ := Jordan.IsJordanCurve.exists_homeomorph_image_eq_sphere (J := range γ)
    ⟨γ, hγ, hi, rfl⟩
  have hΨA := Ψ.isOpenMap A hA
  have hΨcl : closure (Ψ '' A) ⊆ Ψ '' A ∪ sphere 0 1 := by
    rw [← Ψ.image_closure, ← hΨ, ← image_union]
    exact image_mono hcl
  have hΨd : Disjoint (Ψ '' A) (sphere 0 1) := by
    rw [← hΨ]
    exact (disjoint_image_iff Ψ.injective).2 hd
  have hΨb : Bornology.IsBounded (Ψ '' A) :=
    (hb.isCompact_closure.image Ψ.continuous).isBounded.subset (image_mono subset_closure)
  refine ⟨Ψ, ?_, hΨ⟩
  have hin : Ψ '' A ⊆ ball 0 1 := fun w hw => by
    refine (mem_closedBall.1 (not_not.1 fun h => ?_)).lt_of_ne fun e => disjoint_left.1 hΨd hw e
    -- otherwise the image would contain everything outside the circle
    have hsub := (Jordan.isPreconnected_compl_closedBall 0 1).subset_of_closure_inter_subset hΨA
      ⟨w, h, hw⟩ fun w hw => (hΨcl hw.1).resolve_right fun hw' =>
        hw.2 (sphere_subset_closedBall hw')
    refine NormedSpace.unbounded_univ ℝ ℂ ?_
    rw [← union_compl_self (closedBall (0 : ℂ) 1)]
    exact isBounded_closedBall.union (hΨb.subset hsub)
  refine hin.antisymm ((convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset hΨA
    ?_ fun w hw => (hΨcl hw.1).resolve_right fun hw' => (mem_ball.1 hw.2).ne hw')
  obtain ⟨w, hw⟩ := hne.image Ψ
  exact ⟨w, hin hw, hw⟩

/-- **A disc in a part of the plane**: the open set `A` inside the simple closed curve `γ` has a
neighbourhood that is a plane in which `A` is the unit disc. -/
theorem exists_isOpenEmbedding_of_isOpen {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → ℂ} (hf : IsClosedEmbedding f) {U : Set X} (hU : IsOpen (f '' U)) {γ : Circle → X}
    (hγ : Continuous γ) (hi : Function.Injective γ) {A : Set X} (hA : IsOpen A) (hne : A.Nonempty)
    (hcl : closure A ⊆ A ∪ range γ) (hd : Disjoint A (range γ)) (hAU : A ∪ range γ ⊆ U) :
    ∃ φ : ℂ → X, IsOpenEmbedding φ ∧ range φ ⊆ U ∧ φ ⁻¹' A = ball 0 1 ∧
      φ ⁻¹' range γ = sphere 0 1 ∧ A ∪ range γ ⊆ range φ := by
  have hfA : IsOpen (f '' A) := by
    obtain ⟨V, hV, rfl⟩ := hf.isInducing.isOpen_iff.1 hA
    rw [show f '' (f ⁻¹' V) = V ∩ f '' U by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx, x, hAU (.inl hx), rfl⟩
      · rintro ⟨hw, x, -, rfl⟩
        exact ⟨x, hw, rfl⟩]
    exact hV.inter hU
  obtain ⟨Ψ, hΨA, hΨγ⟩ := exists_homeomorph_image_eq_ball (hf.continuous.comp hγ)
    (hf.injective.comp hi) hfA (hne.image f)
    ((isCompact_range hf.continuous).isBounded.subset (image_subset_range _ _))
    (by rw [hf.closure_image_eq, range_comp, ← image_union]; exact image_mono hcl)
    (by rw [range_comp]; exact (disjoint_image_iff hf.injective).2 hd)
  rw [range_comp] at hΨγ
  rw [← image_comp] at hΨA hΨγ
  set F : X → ℂ := Ψ ∘ f with hFdef
  have hF : IsClosedEmbedding F := Ψ.isClosedEmbedding.comp hf
  have hFU : IsOpen (F '' U) := by
    rw [hFdef, image_comp]
    exact Ψ.isOpenMap _ hU
  -- there is room around the disc
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hFU <| by
    rw [← ball_union_sphere, ← hΨA, ← hΨγ, ← image_union]
    exact image_mono hAU
  rw [thickening_closedBall hδ zero_le_one] at hsub
  obtain ⟨g, hg, hgr, hgn⟩ := exists_isOpenEmbedding_ball (R := δ + 1) (by linarith)
  have hx : ∀ z, ∃ x ∈ U, F x = g z := fun z => hsub (hgr ▸ mem_range_self z)
  choose φ hφU hφ using hx
  have hpre : ∀ (B : Set X) (z : ℂ), φ z ∈ B ↔ g z ∈ F '' B := fun B z => by
    rw [← hφ, hF.injective.mem_set_image]
  refine ⟨φ, .of_continuous_injective_isOpenMap ?_ ?_ ?_, range_subset_iff.2 hφU, ?_, ?_, ?_⟩
  · rw [hF.isInducing.continuous_iff, show F ∘ φ = g from funext hφ]
    exact hg.continuous
  · intro z w e
    exact hg.injective (by rw [← hφ, e, hφ])
  · intro V hV
    convert (hg.isOpenMap V hV).preimage hF.continuous using 1
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hφ z).symm⟩
    · rintro ⟨z, hz, e⟩
      exact ⟨z, hz, hF.injective ((hφ z).trans e)⟩
  · ext z
    rw [mem_preimage, hpre, hΨA, mem_ball_zero_iff, mem_ball_zero_iff, (hgn z).1]
  · ext z
    rw [mem_preimage, hpre, hΨγ, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, (hgn z).2]
  · intro x hx
    have h1 : F x ∈ ball 0 1 ∪ sphere 0 1 := by
      rw [← hΨA, ← hΨγ, ← image_union]
      exact mem_image_of_mem F hx
    rw [ball_union_sphere] at h1
    obtain ⟨z, hz⟩ := hgr.ge (closedBall_subset_ball (by linarith : (1 : ℝ) < δ + 1) h1)
    exact ⟨z, hF.injective ((hφ z).trans hz)⟩

end Links5
