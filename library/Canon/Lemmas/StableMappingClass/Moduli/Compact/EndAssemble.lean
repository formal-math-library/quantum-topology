/-
Curves nearly within nodal data, from maps that are exact round the ends of bodies.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Assemble

/-!
# Nearly within, from bodies and ends

A compact surface has finitely many disjoint coordinate discs, its ends.  An almost conformal map
into a smooth curve `D` is given away from the discs of a quarter of the radius, and near the
boundary of each end it is exact: a holomorphic annulus of `D` joins two ends of a node, a
holomorphic disc fills every other end, and some of these discs are centred at the marks.  When
these annuli and discs and the image of the rest fill `D` without overlapping, `D` is nearly
within the surface with the nodes and marks at the centres of their ends, in the coordinates of
the ends shrunk by a fixed factor.

## Main definitions

* `StableMappingClass.Moduli.shrink`: a coordinate times four thirds.

## Main results

* `StableMappingClass.Moduli.isCoordinateSystem_shrink`
* `StableMappingClass.Moduli.isNearlyWithin_of_ends`
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A coordinate times four thirds: the disc of radius `3 / 4` becomes the unit disc. -/
def shrink (e : OpenPartialHomeomorph X ℂ) : OpenPartialHomeomorph X ℂ :=
  e.transHomeomorph (affineHomeomorph 0 (R := (4 / 3 : ℂ)) (by norm_num))

omit [ChartedSpace ℂ X] in
/-- The inverse of a shrunk coordinate. -/
theorem shrink_symm_apply (e : OpenPartialHomeomorph X ℂ) (u : ℂ) :
    (shrink e).symm u = e.symm (3 / 4 * u) := by
  change e.symm ((affineHomeomorph (0 : ℂ) (R := (4 / 3 : ℂ)) (by norm_num)).symm u) = _
  congr 1
  change (4 / 3 : ℂ)⁻¹ * (-0 + u) = _
  norm_num

/-- The norm in the unshrunk coordinate. -/
theorem norm_three_quarters_mul (u : ℂ) : ‖(3 / 4 : ℂ) * u‖ = 3 / 4 * ‖u‖ := by
  rw [norm_mul]
  norm_num

variable [RiemannSurface X] {κ Ε : Type*} {g n : ℕ}

/-- Shrunk coordinates of disjoint ends form a coordinate system at their centres. -/
theorem isCoordinateSystem_shrink {ι : Type*} {e : Ε → OpenPartialHomeomorph X ℂ}
    (he : ∀ s, e s ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧ (e s).target = ball 0 1)
    (hed : Pairwise (Disjoint on fun s => (e s).source)) {σ : ι → Ε} (hσ : Injective σ) :
    IsCoordinateSystem (fun s => (e (σ s)).symm 0) fun s => shrink (e (σ s)) := by
  have hin : ∀ u : ℂ, ‖u‖ ≤ 1 → (3 / 4 : ℂ) * u ∈ ball (0 : ℂ) 1 := fun u hu => by
    rw [mem_ball_zero_iff, norm_three_quarters_mul]
    linarith
  have h0 : ∀ s, (0 : ℂ) ∈ (e (σ s)).target := fun s => by
    rw [(he _).2]
    exact mem_ball_self one_pos
  refine ⟨fun s => ⟨transHomeomorph_affine_mem_maximalAtlas (he _).1 0 _,
    (e (σ s)).map_target (h0 s), ?_, fun u hu => ?_⟩, fun s t hst => ?_⟩
  · change (0 : ℂ) + 4 / 3 * e (σ s) ((e (σ s)).symm 0) = 0
    rw [(e (σ s)).right_inv (h0 s), mul_zero, add_zero]
  · change (affineHomeomorph (0 : ℂ) (R := (4 / 3 : ℂ)) (by norm_num)).symm u ∈ (e (σ s)).target
    rw [(he _).2]
    have h : (affineHomeomorph (0 : ℂ) (R := (4 / 3 : ℂ)) (by norm_num)).symm u = 3 / 4 * u := by
      change (4 / 3 : ℂ)⁻¹ * (-0 + u) = _
      norm_num
    rw [h]
    exact hin u (mem_closedBall_zero_iff.1 hu)
  · have hsub : ∀ s, (shrink (e (σ s))).symm '' closedBall 0 1 ⊆ (e (σ s)).source := fun s => by
      rintro _ ⟨u, hu, rfl⟩
      rw [shrink_symm_apply]
      exact (e (σ s)).map_target ((he _).2.symm ▸ hin u (mem_closedBall_zero_iff.1 hu))
    exact (hed fun h => hst (hσ h)).mono (hsub s) (hsub t)

variable [Finite κ] [Finite Ε]

/-- **Nearly within, from bodies and ends.**  The map `h` is almost conformal off the discs of
radius `1 / 4` of the ends `e` and injective off their discs of radius one.  It is `A k u` and
`A k (τ k / u)` on the two ends of the node `k` and `B s u` on every other end, where `B` carries
the centre of the end of the mark `i` to that mark; these pieces and the image of the rest fill `D`
and are disjoint.  Then `D` is nearly within outside the discs of radius `r`, by a map
holomorphic on the collars, when the `τ k` are small against `r`. -/
theorem isNearlyWithin_of_ends {e : Ε → OpenPartialHomeomorph X ℂ}
    (he : ∀ s, e s ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧ (e s).target = ball 0 1)
    (hed : Pairwise (Disjoint on fun s => (e s).source))
    {σ : (κ × Bool) ⊕ Fin n → Ε} (hσ : Injective σ)
    {D : StableNodalCurve g n} (hD : D.nodes = 0) {ε : ℝ} (hε : 0 ≤ ε) {h : X → D.carrier}
    (hh : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h {x | ∀ s, x ∉ (e s).symm '' closedBall 0 (1 / 4)})
    (hdil : HasDilatationLE h {x | ∀ s, x ∉ (e s).symm '' closedBall 0 (1 / 4)} ε)
    (hinj : InjOn h (⋃ s, (e s).source)ᶜ)
    (A : κ → ℂ → D.carrier) (τ : κ → ℝ) (hτ : ∀ k, 0 < τ k ∧ τ k < 1 / 16)
    (hA : ∀ k, ∀ u ∈ ring (τ k) 1, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (A k) u)
    (hAi : ∀ k, InjOn (A k) (ring (τ k) 1))
    (hA₀ : ∀ k, ∀ u ∈ ring (1 / 4) 1, h ((e (σ (.inl (k, false)))).symm u) = A k u)
    (hA₁ : ∀ k, ∀ u ∈ ring (1 / 4) 1,
      h ((e (σ (.inl (k, true)))).symm u) = A k ((τ k : ℂ) / u))
    (B : {s // s ∉ range (σ ∘ Sum.inl)} → ℂ → D.carrier)
    (hB : ∀ s, ∀ u ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (B s) u)
    (hBi : ∀ s, InjOn (B s) (ball 0 1))
    (hB₀ : ∀ s i, σ (.inr i) = s.1 → B s 0 = D.mark i)
    (hBh : ∀ s, ∀ u ∈ ring (1 / 4) 1, h ((e s.1).symm u) = B s u)
    (hdisj : Pairwise (Disjoint on Sum.elim (fun k => A k '' ring (τ k) 1)
      fun s => B s '' ball 0 1))
    (hΩ : ∀ c, Disjoint (h '' (⋃ s, (e s).source)ᶜ)
      (Sum.elim (fun k => A k '' ring (τ k) 1) (fun s => B s '' ball 0 1) c))
    (hcover : h '' (⋃ s, (e s).source)ᶜ ∪ (⋃ k, A k '' ring (τ k) 1) ∪
      (⋃ s, B s '' ball 0 1) = univ)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (ht : ∀ k, 16 / 9 * τ k < min r (2 / 3) ^ 4) :
    ∃ h' : X → D.carrier, IsNearlyWithinBy (fun s => shrink (e (σ s))) r ε D h' ∧
      ∀ s, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h' ((shrink (e (σ s))).symm '' ring r (1 / 2)) := by
  classical
  have hz := isCoordinateSystem_shrink he hed hσ
  -- the index of the piece and the exact map of every end
  let G : Ε → ℂ → D.carrier := fun s =>
    if hs : s ∈ range (σ ∘ Sum.inl) then
      if hs.choose.2 then fun u => A hs.choose.1 ((τ hs.choose.1 : ℂ) / u) else A hs.choose.1
    else B ⟨s, hs⟩
  have hGA : ∀ k b, G (σ (.inl (k, b))) =
      if b then fun u => A k ((τ k : ℂ) / u) else A k := fun k b => by
    have hs : σ (.inl (k, b)) ∈ range (σ ∘ Sum.inl) := ⟨(k, b), rfl⟩
    have h1 : hs.choose = (k, b) := Sum.inl_injective (hσ hs.choose_spec)
    simp only [G, dif_pos hs, h1]
  have hGB : ∀ s, G s.1 = B s := fun s => by simp only [G, dif_neg s.2]
  have hmem : ∀ s : Ε, (∃ k b, σ (.inl (k, b)) = s) ∨ s ∉ range (σ ∘ Sum.inl) := fun s => by
    by_cases hs : s ∈ range (σ ∘ Sum.inl)
    · obtain ⟨⟨k, b⟩, hkb⟩ := hs
      exact Or.inl ⟨k, b, hkb⟩
    · exact Or.inr hs
  have hG : ∀ s, ∀ u ∈ ring (1 / 4) 1, h ((e s).symm u) = G s u := fun s u hu => by
    rcases hmem s with ⟨k, b, rfl⟩ | hs
    · rw [hGA]
      cases b
      exacts [hA₀ k u hu, hA₁ k u hu]
    · rw [hGB ⟨s, hs⟩]
      exact hBh ⟨s, hs⟩ u hu
  -- representations in the ends
  have htgt : ∀ s (u : ℂ), ‖u‖ < 1 → u ∈ (e s).target := fun s u hu =>
    (he s).2.symm ▸ mem_ball_zero_iff.2 hu
  have hrep : ∀ s s' (u u' : ℂ), ‖u‖ < 1 → ‖u'‖ < 1 → (e s).symm u = (e s').symm u' →
      s = s' ∧ u = u' := fun s s' u u' hu hu' hee => by
    have hss : s = s' := by
      by_contra hne
      exact Set.disjoint_left.1 (hed hne) ((e s).map_target (htgt s u hu))
        (hee ▸ (e s').map_target (htgt s' u' hu'))
    subst hss
    exact ⟨rfl, (e s).symm.injOn (htgt s u hu) (htgt s u' hu') hee⟩
  have hsrc : ∀ x, x ∈ ⋃ s, (e s).source → ∃ s u, ‖u‖ < 1 ∧ (e s).symm u = x := fun x hx => by
    obtain ⟨s, hs⟩ := mem_iUnion.1 hx
    exact ⟨s, e s x, mem_ball_zero_iff.1 ((he s).2 ▸ (e s).map_source hs), (e s).left_inv hs⟩
  have h34 : ∀ u : ℂ, (3 / 4 : ℂ) * (4 / 3 * u) = u := fun u => by ring
  set O := {x | ∀ s, x ∉ (shrink (e (σ s))).symm '' closedBall 0 (2 / 3)}
  have hO : ∀ s (u : ℂ), ‖u‖ < 1 → ((e s).symm u ∈ O ↔ (s ∈ range σ → 1 / 2 < ‖u‖)) := by
    intro s u hu
    constructor
    · rintro H ⟨t, rfl⟩
      refine not_le.1 fun hle => H t ⟨4 / 3 * u, mem_closedBall_zero_iff.2 ?_, ?_⟩
      · rw [norm_mul]
        norm_num
        linarith
      · rw [shrink_symm_apply, h34]
    · intro H t ht'
      obtain ⟨w, hw, hwe⟩ := ht'
      rw [mem_closedBall_zero_iff] at hw
      rw [shrink_symm_apply] at hwe
      obtain ⟨rfl, rfl⟩ := hrep _ _ _ _ (by rw [norm_three_quarters_mul]; linarith) hu hwe
      have := H (mem_range_self t)
      rw [norm_three_quarters_mul] at this
      linarith
  -- the extension over the ends without node or mark
  let h₀ : X → D.carrier := fun x =>
    if hx : ∃ s, s ∉ range σ ∧ x ∈ (e s).source then G hx.choose (e hx.choose x) else h x
  have h₀cap : ∀ s ∉ range σ, ∀ x ∈ (e s).source, h₀ x = G s (e s x) := fun s hs x hx => by
    have hex : ∃ s, s ∉ range σ ∧ x ∈ (e s).source := ⟨s, hs, hx⟩
    have hss : hex.choose = s := by_contra fun hne =>
      Set.disjoint_left.1 (hed hne) hex.choose_spec.2 hx
    simp only [h₀, dif_pos hex, hss]
  have h₀U : EqOn h₀ h {x | ∀ s, x ∉ (e s).symm '' closedBall 0 (1 / 4)} := fun x hx => by
    by_cases hex : ∃ s, s ∉ range σ ∧ x ∈ (e s).source
    · obtain ⟨s, hs, hxs⟩ := hex
      have hu : e s x ∈ ring (1 / 4) 1 := ⟨not_le.1 fun hle =>
        hx s ⟨e s x, mem_closedBall_zero_iff.2 hle, (e s).left_inv hxs⟩,
        mem_ball_zero_iff.1 ((he s).2 ▸ (e s).map_source hxs)⟩
      rw [h₀cap s hs x hxs, ← hG s _ hu, (e s).left_inv hxs]
    · simp only [h₀, dif_neg hex]
  have hOU : ∀ x ∈ O, x ∈ {x | ∀ s, x ∉ (e s).symm '' closedBall 0 (1 / 4)} ∨
      ∃ s, s ∉ range σ ∧ x ∈ (e s).source := by
    refine fun x hx => or_iff_not_imp_left.2 fun hxU => ?_
    obtain ⟨s, u, hu, rfl⟩ := not_forall_not.1 hxU
    rw [mem_closedBall_zero_iff] at hu
    refine ⟨s, fun hs => ?_, (e s).map_target (htgt s u (by linarith))⟩
    linarith [(hO s u (by linarith)).1 hx hs]
  -- where the points of `O` go
  have hcase : ∀ x ∈ O, (x ∈ (⋃ s, (e s).source)ᶜ ∧ h₀ x = h x) ∨
      ∃ s u, ‖u‖ < 1 ∧ (e s).symm u = x ∧ (s ∈ range σ → 1 / 2 < ‖u‖) ∧ h₀ x = G s u := by
    intro x hx
    by_cases hxe : x ∈ ⋃ s, (e s).source
    · obtain ⟨s, u, hu, rfl⟩ := hsrc x hxe
      refine Or.inr ⟨s, u, hu, rfl, (hO s u hu).1 hx, ?_⟩
      by_cases hs : s ∈ range σ
      · have h2 := (hO s u hu).1 hx hs
        rw [h₀U, hG s u ⟨by linarith, hu⟩]
        rintro t ⟨w, hw, hwe⟩
        rw [mem_closedBall_zero_iff] at hw
        obtain ⟨rfl, rfl⟩ := hrep t s w u (by linarith) hu hwe
        linarith
      · rw [h₀cap s hs _ ((e s).map_target (htgt s u hu)), (e s).right_inv (htgt s u hu)]
    · refine Or.inl ⟨hxe, ?_⟩
      simp only [h₀, dif_neg (fun ⟨s, _, hs⟩ => hxe (mem_iUnion.2 ⟨s, hs⟩) :
        ¬∃ s, s ∉ range σ ∧ x ∈ (e s).source)]
  let P : κ ⊕ {s // s ∉ range (σ ∘ Sum.inl)} → Set D.carrier :=
    Sum.elim (fun k => A k '' ring (τ k) 1) fun s => B s '' ball 0 1
  have hdiv : ∀ k (u : ℂ), 1 / 2 < ‖u‖ → ‖u‖ < 1 → (τ k : ℂ) / u ∈ ring (τ k) 1 := by
    intro k u hu hu1
    have hn : ‖(τ k : ℂ) / u‖ = τ k / ‖u‖ := by simp [abs_of_pos (hτ k).1]
    have h0 : 0 < ‖u‖ := by linarith
    exact ⟨by rw [hn, lt_div_iff₀ h0]; exact mul_lt_of_lt_one_right (hτ k).1 hu1,
      by rw [hn, div_lt_one h0]; linarith [(hτ k).2]⟩
  have hGmem : ∀ s u, ‖u‖ < 1 → (s ∈ range σ → 1 / 2 < ‖u‖) →
      (∀ k b, σ (.inl (k, b)) = s → G s u ∈ P (.inl k)) ∧
      ∀ hs : s ∉ range (σ ∘ Sum.inl), G s u ∈ P (.inr ⟨s, hs⟩) := by
    refine fun s u hu hu' => ⟨fun k b hkb => ?_, fun hs => ?_⟩
    · subst hkb
      have hh := hu' (mem_range_self _)
      rw [hGA]
      cases b
      · exact mem_image_of_mem _ ⟨by linarith [(hτ k).2], hu⟩
      · exact mem_image_of_mem _ (hdiv k u hh hu)
    · rw [hGB ⟨s, hs⟩]
      exact mem_image_of_mem _ (mem_ball_zero_iff.2 hu)
  have hnotΩ : ∀ s u, ‖u‖ < 1 → (s ∈ range σ → 1 / 2 < ‖u‖) →
      G s u ∉ h '' (⋃ s, (e s).source)ᶜ := fun s u hu hu' hmem' => by
    rcases hmem s with ⟨k, b, hkb⟩ | hs
    · exact Set.disjoint_left.1 (hΩ (.inl k)) hmem' ((hGmem s u hu hu').1 k b hkb)
    · exact Set.disjoint_left.1 (hΩ (.inr ⟨s, hs⟩)) hmem' ((hGmem s u hu hu').2 hs)
  have hGi : ∀ s s' u u', ‖u‖ < 1 → ‖u'‖ < 1 → (s ∈ range σ → 1 / 2 < ‖u‖) →
      (s' ∈ range σ → 1 / 2 < ‖u'‖) → G s u = G s' u' → s = s' ∧ u = u' := by
    intro s s' u u' hu hu' hs₂ hs₂' hee
    rcases hmem s with ⟨k, b, hkb⟩ | hs <;> rcases hmem s' with ⟨k', b', hkb'⟩ | hs'
    · obtain rfl : k = k' := by_contra fun hne =>
        Set.disjoint_left.1 (hdisj (fun hh => hne (Sum.inl_injective hh)))
          ((hGmem s u hu hs₂).1 k b hkb) (hee ▸ (hGmem s' u' hu' hs₂').1 k' b' hkb')
      subst hkb hkb'
      have h1 := hs₂ (mem_range_self _)
      have h2 := hs₂' (mem_range_self _)
      have hr' : ∀ v : ℂ, ‖v‖ < 1 → 1 / 2 < ‖v‖ → v ∈ ring (τ k) 1 := fun v hv hv' =>
        ⟨by linarith [(hτ k).2], hv⟩
      have hprod : ∀ v w : ℂ, 1 / 2 < ‖v‖ → 1 / 2 < ‖w‖ → v ≠ (τ k : ℂ) / w :=
          fun v w hv hw he' => by
        have h3 := congrArg norm he'
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hτ k).1.le,
          eq_div_iff (by linarith)] at h3
        nlinarith [(hτ k).2]
      rw [hGA, hGA] at hee
      cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_false, if_true] at hee
      · exact ⟨rfl, hAi k (hr' u hu h1) (hr' u' hu' h2) hee⟩
      · exact absurd (hAi k (hr' u hu h1) (hdiv k u' h2 hu') hee) (hprod u u' h1 h2)
      · exact absurd (hAi k (hdiv k u h1 hu) (hr' u' hu' h2) hee).symm (hprod u' u h2 h1)
      · have := hAi k (hdiv k u h1 hu) (hdiv k u' h2 hu') hee
        exact ⟨rfl, inv_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hτ k).1.ne')
          (by simpa [div_eq_mul_inv] using this))⟩
    · exact absurd ((hGmem s' u' hu' hs₂').2 hs') (Set.disjoint_left.1
        (hdisj (i := Sum.inl k) (j := .inr ⟨s', hs'⟩) (by simp))
        (hee ▸ (hGmem s u hu hs₂).1 k b hkb))
    · exact absurd (hee ▸ (hGmem s u hu hs₂).2 hs) (Set.disjoint_left.1
        (hdisj (i := Sum.inl k') (j := .inr ⟨s, hs⟩) (by simp))
        ((hGmem s' u' hu' hs₂').1 k' b' hkb'))
    · obtain rfl : s = s' := by_contra fun hne =>
        Set.disjoint_left.1 (hdisj (fun hh => hne (congrArg Subtype.val (Sum.inr_injective hh))))
          ((hGmem s u hu hs₂).2 hs) (hee ▸ (hGmem s' u' hu' hs₂').2 hs')
      rw [hGB ⟨s, hs⟩] at hee
      exact ⟨rfl, hBi _ (mem_ball_zero_iff.2 hu) (mem_ball_zero_iff.2 hu') hee⟩
  have hinjO : InjOn h₀ O := by
    intro x hx y hy hxy
    rcases hcase x hx with ⟨hxΩ, hxh⟩ | ⟨s, u, hu, rfl, hu', hxh⟩ <;>
      rcases hcase y hy with ⟨hyΩ, hyh⟩ | ⟨s', v, hv, rfl, hv', hyh⟩ <;> rw [hxh, hyh] at hxy
    · exact hinj hxΩ hyΩ hxy
    · exact absurd ⟨x, hxΩ, hxy⟩ (hnotΩ s' v hv hv')
    · exact absurd ⟨y, hyΩ, hxy.symm⟩ (hnotΩ s u hu hu')
    · obtain ⟨rfl, rfl⟩ := hGi s s' u v hu hv hu' hv' hxy
      rfl
  -- almost conformal
  have hUo : IsOpen {x | ∀ s, x ∉ (e s).symm '' closedBall 0 (1 / 4)} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun s => (((isCompact_closedBall _ _).image_of_continuousOn
      ((e s).continuousOn_symm.mono fun u hu => htgt s u
        ((mem_closedBall_zero_iff.1 hu).trans_lt (by norm_num)))).isClosed).isOpen_compl
  have hcap : ∀ s ∉ range σ,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h₀ (e s).source ∧ HasDilatationLE h₀ (e s).source 0 :=
    fun s hs => contMDiffOn_and_hasDilatationLE_zero (e s).open_source fun x hx => by
      have hs' : s ∉ range (σ ∘ Sum.inl) := fun ⟨a, ha⟩ => hs ⟨_, ha⟩
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp 𝓘(ℂ) D.carrier
          (isLocalDiffeomorphAt_of_mem_maximalAtlas (he s).1 hx)
          (hB ⟨s, hs'⟩ _ ((he s).2 ▸ (e s).map_source hx))) ?_
      filter_upwards [(e s).open_source.mem_nhds hx] with y hy
      rw [h₀cap s hs y hy, hGB ⟨s, hs'⟩]
      rfl
  have hC1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h₀ O := fun x hx => by
    rcases hOU x hx with hxU | ⟨s, hs, hxs⟩
    · exact (((hh x hxU).contMDiffAt (hUo.mem_nhds hxU)).congr_of_eventuallyEq
        (h₀U.eventuallyEq_of_mem (hUo.mem_nhds hxU))).contMDiffWithinAt
    · exact (((hcap s hs).1 x hxs).contMDiffAt
        ((e s).open_source.mem_nhds hxs)).contMDiffWithinAt
  have hdilO : HasDilatationLE h₀ O ε := fun x hx L hL => by
    rcases hOU x hx with hxU | ⟨s, hs, hxs⟩
    · refine hdil x hxU L (hL.trans ?_)
      exact Filter.EventuallyEq.mfderiv_eq (h₀U.eventuallyEq_of_mem (hUo.mem_nhds hxU))
    · exact ((hcap s hs).2.mono subset_rfl hε) x hxs L hL
  -- the shrunk pieces
  have hmarkend : ∀ i, σ (.inr i) ∉ range (σ ∘ Sum.inl) := fun i ⟨a, ha⟩ => by
    simpa using hσ ha
  have hr34 : ∀ {a : ℝ} {u : ℂ}, u ∈ ring a 1 → (3 / 4 : ℂ) * u ∈ ring (3 / 4 * a) (3 / 4) :=
    fun {a u} hu => by
      simp only [ring, mem_ofPred, norm_three_quarters_mul]
      constructor <;> nlinarith [hu.1, hu.2]
  have hr34' : ∀ k {u : ℂ}, u ∈ ring (16 / 9 * τ k) 1 → (3 / 4 : ℂ) * u ∈ ring (τ k) 1 :=
    fun k {u} hu => by
      obtain ⟨h1, h2⟩ := hr34 hu
      exact ⟨by linarith [(hτ k).1], by linarith⟩
  have hb34 : ∀ u ∈ ball (0 : ℂ) 1, (3 / 4 : ℂ) * u ∈ ball (0 : ℂ) 1 := fun u hu => by
    rw [mem_ball_zero_iff, norm_three_quarters_mul]
    linarith [mem_ball_zero_iff.1 hu]
  have hmul : ∀ u : ℂ, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (fun v : ℂ => 3 / 4 * v) u := fun u => by
    refine ⟨{ toFun := fun v => 3 / 4 * v
              invFun := fun v => 4 / 3 * v
              source := univ
              target := univ
              map_source' := fun _ _ => mem_univ _
              map_target' := fun _ _ => mem_univ _
              left_inv' := fun v _ => by ring
              right_inv' := fun v _ => by ring
              open_source := isOpen_univ
              open_target := isOpen_univ
              contMDiffOn_toFun := (contDiffOn_const.mul contDiffOn_id).contMDiffOn
              contMDiffOn_invFun := (contDiffOn_const.mul contDiffOn_id).contMDiffOn },
      mem_univ u, fun _ _ => rfl⟩
  have hz₀ : 0 < min r (2 / 3) := lt_min hr.1 (by norm_num)
  have hOG : ∀ s u, ‖u‖ < 1 → (s ∈ range σ → 1 / 2 < ‖u‖) → G s u ∈ h₀ '' O := by
    intro s u hu hu'
    refine ⟨(e s).symm u, (hO s u hu).2 hu', ?_⟩
    rcases hcase _ ((hO s u hu).2 hu') with ⟨hΩ', -⟩ | ⟨s', v, hv, hee, -, hxh⟩
    · exact absurd (mem_iUnion.2 ⟨s, (e s).map_target (htgt s u hu)⟩) hΩ'
    · obtain ⟨rfl, rfl⟩ := hrep _ _ _ _ hv hu hee
      exact hxh
  have hmain := isNearlyWithin_of_necks (p := fun s => (e (σ s)).symm 0) hz hD
    (ρ := 2 / 3) (r := min r (2 / 3)) (ε := ε) (by norm_num) hz₀ (min_le_right _ _) hε hC1 hinjO
    hdilO (fun k u => A k (3 / 4 * u)) (fun k => 16 / 9 * τ k)
    (fun k => ⟨by linarith [(hτ k).1], ht k⟩)
    (fun k u hu => IsLocalDiffeomorphAt.comp 𝓘(ℂ) D.carrier (hmul u) (hA k _ (hr34' k hu)))
    (fun k u hu v hv h' => mul_left_cancel₀ (by norm_num) (hAi k (hr34' k hu) (hr34' k hv) h'))
    (fun k u hu => ?_) (fun k u hu => ?_) (fun i u => B ⟨_, hmarkend i⟩ (3 / 4 * u))
    (fun i u hu => IsLocalDiffeomorphAt.comp 𝓘(ℂ) D.carrier (hmul u) (hB _ _ (hb34 u hu)))
    (fun i u hu v hv h' => mul_left_cancel₀ (by norm_num) (hBi _ (hb34 u hu) (hb34 v hv) h'))
    (fun i => by rw [mul_zero]; exact hB₀ _ i rfl) (fun i u hu => ?_) ?_ (fun k u hu hm => ?_)
    (fun i u hu hm => ?_) ?_
  · obtain ⟨h', hh', hhol⟩ := hmain
    exact ⟨h', hh'.of_le hz hz₀ (min_le_left _ _) hr.2, fun s => (hhol s).mono
      (image_mono fun u hu => ⟨(min_le_left _ _).trans_lt hu.1, hu.2⟩)⟩
  · obtain ⟨h1, h2⟩ := hr34 hu
    rw [shrink_symm_apply, h₀U, hA₀ k _ ⟨by linarith, by linarith⟩]
    rintro t ⟨w, hw, hwe⟩
    rw [mem_closedBall_zero_iff] at hw
    obtain ⟨-, rfl⟩ := hrep _ _ _ _ (by linarith) (by linarith) hwe
    linarith
  · obtain ⟨h1, h2⟩ := hr34 hu
    rw [shrink_symm_apply, h₀U, hA₁ k _ ⟨by linarith, by linarith⟩]
    · congr 1
      push_cast
      field_simp
      ring
    rintro t ⟨w, hw, hwe⟩
    rw [mem_closedBall_zero_iff] at hw
    obtain ⟨-, rfl⟩ := hrep _ _ _ _ (by linarith) (by linarith) hwe
    linarith
  · obtain ⟨h1, h2⟩ := hr34 hu
    rw [shrink_symm_apply, h₀U, hBh ⟨_, hmarkend i⟩ _ ⟨by linarith, by linarith⟩]
    rintro t ⟨w, hw, hwe⟩
    rw [mem_closedBall_zero_iff] at hw
    obtain ⟨-, rfl⟩ := hrep _ _ _ _ (by linarith) (by linarith) hwe
    linarith
  · have hsub : ∀ c : κ ⊕ Fin n,
        Sum.elim (fun k => (fun u => A k (3 / 4 * u)) '' ring (16 / 9 * τ k) 1)
            (fun i => (fun u => B ⟨_, hmarkend i⟩ (3 / 4 * u)) '' ball 0 1) c ⊆
          P (Sum.map id (fun i => ⟨σ (.inr i), hmarkend i⟩) c) := by
      rintro (k | i) _ ⟨u, hu, rfl⟩
      exacts [mem_image_of_mem _ (hr34' k hu), mem_image_of_mem _ (hb34 u hu)]
    refine fun c c' hcc => (hdisj fun hh => hcc ?_).mono (hsub c) (hsub c')
    refine Sum.map_injective.2 ⟨injective_id, fun i j hij => ?_⟩ hh
    simpa using hσ (congrArg Subtype.val hij)
  · obtain ⟨x, hx, hxe⟩ := hm
    have hAP : A k (3 / 4 * u) ∈ P (.inl k) := mem_image_of_mem _ (hr34' k hu)
    rcases hcase x hx with ⟨hxΩ, hxh⟩ | ⟨s, v, hv, -, hv', hxh⟩
    · exact absurd hAP (Set.disjoint_left.1 (hΩ (.inl k)) ⟨x, hxΩ, hxh.symm.trans hxe⟩)
    rw [hxh] at hxe
    rcases hmem s with ⟨k', b, hkb⟩ | hs
    · obtain rfl : k' = k := by_contra fun hne =>
        Set.disjoint_left.1 (hdisj (fun hh => hne (Sum.inl_injective hh)))
          ((hGmem s v hv hv').1 k' b hkb) (hxe ▸ hAP)
      subst hkb
      have h2 := hv' (mem_range_self _)
      rw [hGA] at hxe
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hxe
      · have h3 := congrArg norm (hAi k' ⟨by linarith [(hτ k').2], hv⟩ (hr34' k' hu) hxe)
        rw [norm_three_quarters_mul] at h3
        left
        linarith
      · have h3 := congrArg norm (hAi k' (hdiv k' v h2 hv) (hr34' k' hu) hxe)
        rw [norm_three_quarters_mul, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (hτ k').1.le, div_eq_iff (by linarith)] at h3
        right
        nlinarith [(hτ k').1]
    · exact absurd hAP (Set.disjoint_right.1 (hdisj (i := Sum.inl k) (j := .inr ⟨s, hs⟩)
        (by simp)) (hxe ▸ (hGmem s v hv hv').2 hs))
  · obtain ⟨x, hx, hxe⟩ := hm
    have hBP : B ⟨_, hmarkend i⟩ (3 / 4 * u) ∈ P (.inr ⟨_, hmarkend i⟩) :=
      mem_image_of_mem _ (hb34 u hu)
    rcases hcase x hx with ⟨hxΩ, hxh⟩ | ⟨s, v, hv, -, hv', hxh⟩
    · exact absurd hBP (Set.disjoint_left.1 (hΩ _) ⟨x, hxΩ, hxh.symm.trans hxe⟩)
    rw [hxh] at hxe
    rcases hmem s with ⟨k, b, hkb⟩ | hs
    · exact absurd hBP (Set.disjoint_left.1 (hdisj (i := Sum.inl k)
        (j := .inr ⟨_, hmarkend i⟩) (by simp)) (hxe ▸ (hGmem s v hv hv').1 k b hkb))
    · obtain rfl : s = σ (.inr i) := by_contra fun hne =>
        Set.disjoint_left.1 (hdisj (fun hh => hne (congrArg Subtype.val (Sum.inr_injective hh))))
          ((hGmem s v hv hv').2 hs) (hxe ▸ hBP)
      rw [hGB ⟨_, hs⟩] at hxe
      have h3 := congrArg norm (hBi _ (mem_ball_zero_iff.2 hv) (hb34 u hu) hxe)
      rw [norm_three_quarters_mul] at h3
      linarith [hv' (mem_range_self _)]
  · refine eq_univ_of_forall fun y => ?_
    rcases hcover.symm.subset (mem_univ y) with (hy | hy) | hy
    · obtain ⟨x, hx, rfl⟩ := hy
      have hxO : x ∈ O := by
        rintro t ⟨w, hw, rfl⟩
        rw [mem_closedBall_zero_iff] at hw
        rw [shrink_symm_apply] at hx
        exact hx (mem_iUnion.2 ⟨σ t, (e (σ t)).map_target (htgt _ _
          (by rw [norm_three_quarters_mul]; linarith))⟩)
      refine Or.inl (Or.inl ⟨x, hxO, ?_⟩)
      rcases hcase x hxO with ⟨-, hxh⟩ | ⟨s, v, hv, rfl, -, -⟩
      · exact hxh
      · exact absurd (mem_iUnion.2 ⟨s, (e s).map_target (htgt s v hv)⟩) hx
    · obtain ⟨k, v, hv, rfl⟩ := mem_iUnion.1 hy
      by_cases h1 : 3 / 4 ≤ ‖v‖
      · refine Or.inl (Or.inl ?_)
        have := hOG (σ (.inl (k, false))) v hv.2 fun _ => by linarith
        simpa only [hGA, Bool.false_eq_true, if_false] using this
      have hv0 : 0 < ‖v‖ := (hτ k).1.trans hv.1
      by_cases h2 : ‖v‖ ≤ 4 / 3 * τ k
      · refine Or.inl (Or.inl ?_)
        have hn : ‖(τ k : ℂ) / v‖ = τ k / ‖v‖ := by simp [abs_of_pos (hτ k).1]
        have h4 : 1 / 2 < ‖(τ k : ℂ) / v‖ := by
          rw [hn, lt_div_iff₀ hv0]
          nlinarith [(hτ k).1]
        have := hOG (σ (.inl (k, true))) ((τ k : ℂ) / v)
          (by rw [hn]; exact (div_lt_one hv0).2 hv.1) fun _ => h4
        simpa only [hGA, if_true, div_div_cancel₀ (Complex.ofReal_ne_zero.2 (hτ k).1.ne')]
          using this
      refine Or.inl (Or.inr (mem_iUnion.2 ⟨k, 4 / 3 * v, ⟨?_, ?_⟩, by simp only [h34]⟩))
      all_goals rw [norm_mul]; norm_num; linarith
    · obtain ⟨⟨s, hs⟩, v, hv, rfl⟩ := mem_iUnion.1 hy
      rw [mem_ball_zero_iff] at hv
      by_cases hσs : s ∈ range σ
      · obtain ⟨t, rfl⟩ := hσs
        rcases t with a | i
        · exact absurd ⟨a, rfl⟩ hs
        by_cases h1 : 3 / 4 ≤ ‖v‖
        · refine Or.inl (Or.inl ?_)
          rw [← hGB ⟨_, hs⟩]
          exact hOG _ v hv fun _ => by linarith
        refine Or.inr (mem_iUnion.2 ⟨i, 4 / 3 * v, mem_ball_zero_iff.2 ?_, by simp only [h34]⟩)
        rw [norm_mul]
        norm_num
        linarith
      · refine Or.inl (Or.inl ?_)
        rw [← hGB ⟨s, hs⟩]
        exact hOG s v hv fun h' => absurd h' hσs

end StableMappingClass.Moduli
