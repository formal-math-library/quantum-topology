/-
Finite covers cut out of a compact piece with collars.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Necks.Plumbing

/-!
# Covers from compact pieces and necks

Let `N` be a compact piece of a surface and `F` holomorphic near it, with the values on the
frontier outside a closed disc.  The part of `N` over the open disc is then a finite cover of it.
When `N` is a neck, with two collars on each of which `F` is injective onto a ring, the degree is
two, the number of critical points is even, and it is not zero if the middle joins the collars.

## Main results

* `StableMappingClass.Moduli.Necks.exists_isFiniteCover`: the cover cut out of a compact piece.
* `StableMappingClass.Moduli.Necks.exists_neck_cover`: the neck.
-/

open Set Metric Filter Topology Complex Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.Necks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {F : X → ℂ} {N : Set X} {Ω : Set X} {m : ℂ} {ρ : ℝ}

/-- Beside a point where it is not locally constant a holomorphic function is locally injective. -/
theorem eventually_exists_injOn (hΩ : IsOpen Ω) (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F Ω) {x : X}
    (hx : x ∈ Ω) (hne : ¬∀ᶠ y in 𝓝 x, F y = F x) :
    ∀ᶠ y in 𝓝[≠] x, ∃ V ∈ 𝓝 y, InjOn F V := by
  obtain ⟨k, W, ζ, hk, hWo, hxW, -, hζ, hinj, hζ0, hpow⟩ := exists_power hΩ hF hx hne
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds hxW), self_mem_nhdsWithin] with y hy hyx
  have hy0 : ζ y ≠ 0 := fun h => hyx (hinj hy hxW (h.trans hζ0.symm))
  have hd : HasStrictDerivAt (fun v : ℂ => v ^ k) (k * ζ y ^ (k - 1)) (ζ y) :=
    hasStrictDerivAt_pow k (ζ y)
  set h := hd.hasStrictFDerivAt_equiv
    (mul_ne_zero (Nat.cast_ne_zero.2 hk) (pow_ne_zero _ hy0)) with hh
  set B := h.toOpenPartialHomeomorph (fun v : ℂ => v ^ k) with hB
  have hco : ∀ v, B v = v ^ k := fun v => by rw [hB, h.toOpenPartialHomeomorph_coe]
  refine ⟨W ∩ ζ ⁻¹' B.source, (hζ.continuousOn.isOpen_inter_preimage hWo B.open_source).mem_nhds
    ⟨hy, h.mem_toOpenPartialHomeomorph_source⟩, fun a ha b hb he => hinj ha.1 hb.1 ?_⟩
  refine B.injOn ha.2 hb.2 ?_
  rw [hco, hco]
  linear_combination he - hpow a ha.1 + hpow b hb.1

/-- The part over an open disc of a compact piece whose frontier is mapped outside the closed
disc is a finite cover of the disc. -/
theorem exists_isFiniteCover (hΩ : IsOpen Ω) (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F Ω)
    (hN : IsCompact N) (hNΩ : N ⊆ Ω) (hfront : ∀ x ∈ frontier N, F x ∉ closedBall m ρ)
    (hne : ∀ x ∈ N, F x ∈ closedBall m ρ → ¬∀ᶠ y in 𝓝 x, F y = F x) {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball m ρ) (hreg : ∀ x ∈ N ∩ F ⁻¹' {z₀}, ∃ V ∈ 𝓝 x, InjOn F V) :
    ∃ P : Finset X,
      IsFiniteCover F (N ∩ F ⁻¹' ball m ρ) (ball m ρ) P (N ∩ F ⁻¹' {z₀}).ncard := by
  classical
  have hint : ∀ x ∈ N, F x ∈ closedBall m ρ → x ∈ interior N := fun x hx hxb => by
    by_contra h
    exact hfront x ⟨subset_closure hx, h⟩ hxb
  have hK : IsCompact (N ∩ F ⁻¹' closedBall m ρ) := hN.of_isClosed_subset
    ((hF.continuousOn.mono hNΩ).preimage_isClosed_of_isClosed hN.isClosed isClosed_closedBall)
    inter_subset_left
  set C := {x ∈ N ∩ F ⁻¹' closedBall m ρ | ∀ V ∈ 𝓝 x, ¬InjOn F V}
  have hC : C.Finite := by
    obtain ⟨T, -, hT⟩ := hK.elim_nhds_subcover
      (fun x => {y | y = x ∨ ∃ V ∈ 𝓝 y, InjOn F V}) fun x hx => by
        have h := eventually_nhdsWithin_iff.1
          (eventually_exists_injOn hΩ hF (hNΩ hx.1) (hne x hx.1 hx.2))
        exact h.mono fun y hy => (eq_or_ne y x).imp id hy
    refine T.finite_toSet.subset fun y hy => ?_
    obtain ⟨x, hxT, hyx⟩ := mem_iUnion₂.1 (hT hy.1)
    rcases hyx with rfl | ⟨V, hV, hinj⟩
    · exact hxT
    · exact absurd hinj (hy.2 V hV)
  refine ⟨hC.toFinset.filter fun x => F x ∈ ball m ρ, ?_, hF.mono (inter_subset_left.trans hNΩ),
    fun x hx => hx.2, fun K hKU hKc => ?_,
    fun x hx => hne x hx.1 (ball_subset_closedBall hx.2), fun x hx => ?_, fun x hx hxP => ?_,
    fun x hx => ?_, z₀, hz₀, ?_, ?_⟩
  · have : N ∩ F ⁻¹' ball m ρ = (Ω ∩ F ⁻¹' ball m ρ) ∩ interior N := by
      refine Subset.antisymm (fun x hx => ⟨⟨hNΩ hx.1, hx.2⟩,
        hint x hx.1 (ball_subset_closedBall hx.2)⟩) fun x hx => ⟨interior_subset hx.2, hx.1.2⟩
    rw [this]
    exact (hF.continuousOn.isOpen_inter_preimage hΩ isOpen_ball).inter isOpen_interior
  · refine hN.of_isClosed_subset ?_ fun x hx => hx.1.1
    rw [show (N ∩ F ⁻¹' ball m ρ) ∩ F ⁻¹' K = N ∩ F ⁻¹' K from
      Subset.antisymm (fun x hx => ⟨hx.1.1, hx.2⟩) fun x hx => ⟨⟨hx.1, hKU hx.2⟩, hx.2⟩]
    exact (hF.continuousOn.mono hNΩ).preimage_isClosed_of_isClosed hN.isClosed hKc.isClosed
  · simp only [Finset.coe_filter, Finite.mem_toFinset, mem_ofPred_eq] at hx
    exact ⟨hx.1.1.1, hx.2⟩
  · simp only [Finset.mem_filter, Finite.mem_toFinset] at hxP
    by_contra h
    exact hxP ⟨⟨⟨hx.1, ball_subset_closedBall hx.2⟩, fun V hV hinj => h ⟨V, hV, hinj⟩⟩, hx.2⟩
  · exact ((Finite.mem_toFinset hC).1 (Finset.mem_filter.1 hx).1).2
  · rintro ⟨x, hx, he⟩
    simp only [Finset.coe_filter, Finite.mem_toFinset, mem_ofPred_eq] at hx
    obtain ⟨V, hV, hinj⟩ := hreg x ⟨hx.1.1.1, he⟩
    exact hx.1.2 V hV hinj
  · congr 1
    ext x
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, by
      rw [mem_preimage, show F x = z₀ from hx.2]; exact hz₀⟩, hx.2⟩⟩

/-- A cover without critical points has two sheets that no connected set joins. -/
theorem eq_of_isPreconnected {S : Set X} (hF : IsFiniteCover F S (ball m ρ) ∅ 2) (hρ : 0 < ρ)
    {T : Set X} (hT : IsPreconnected T) (hTS : T ⊆ S) {a b : X} (ha : a ∈ T) (hb : b ∈ T)
    (he : F a = F b) : a = b := by
  obtain ⟨W, hW⟩ := hF.exists_isOddRoot hρ
  have hmem : ∀ x ∈ T, x ∈ S ∩ F ⁻¹' ball m ρ := fun x hx => ⟨hTS hx, hF.mapsTo (hTS hx)⟩
  have hmaps : MapsTo W T ({1, -1} : Set ℂ) := fun x hx => by
    simpa using sq_eq_one_iff.1 ((hW.sq_eq x (hmem x hx)).trans (by simp [branchProd]))
  exact hW.injOn (hmem a ha) (hmem b hb) (Prod.ext he (hT.constant_of_mapsTo
    (Set.toFinite _).isDiscrete (hW.mdifferentiableOn.continuousOn.mono hmem) hmaps ha hb))

/-- A round ring is preconnected. -/
theorem isPreconnected_ring (m : ℂ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    IsPreconnected (ball m b \ closedBall m a) := by
  have himg : ball m b \ closedBall m a =
      (fun p : ℝ × ℝ => m + p.1 * Complex.exp (p.2 * I)) '' (Ioo a b ×ˢ (univ : Set ℝ)) := by
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_closedBall, dist_eq_norm, not_le] at hz'
      exact ⟨(‖z - m‖, (z - m).arg), ⟨⟨hz', hz⟩, mem_univ _⟩, by simp [norm_mul_exp_arg_mul_I]⟩
    · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
      simp [mem_ball, mem_closedBall, dist_eq_norm, abs_of_pos (ha.trans_lt ht.1), ht.1, ht.2]
  rw [himg]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn
    (by fun_prop))

/-- **A neck is a double cover.**  The piece `N` has two disjoint open collars on each of which
`F` is injective onto the ring `r₁ < |z - m| < ρ`; elsewhere in `N` its values are within `r` of
`m` or beyond `ρ`, where `r₁ < r < ρ`, and the frontier goes outside the closed disc of radius
`ρ`.  The part over the disc is then of degree two with an even number of critical points, at
least two when a connected part over the disc meets both collars. -/
theorem exists_neck_cover (hΩ : IsOpen Ω) (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F Ω)
    (hN : IsCompact N) (hNΩ : N ⊆ Ω) (hfront : ∀ x ∈ frontier N, F x ∉ closedBall m ρ)
    (hne : ∀ x ∈ N, F x ∈ closedBall m ρ → ¬∀ᶠ y in 𝓝 x, F y = F x) {r₁ r : ℝ} (hr₁ : 0 ≤ r₁)
    (hr : r₁ < r) (hr' : r < ρ) {C : Bool → Set X} (hCo : ∀ b, IsOpen (C b))
    (hCN : ∀ b, C b ⊆ N) (hd : Disjoint (C false) (C true))
    (hC : ∀ b, BijOn F (C b) (ball m ρ \ closedBall m r₁))
    (hin : ∀ x ∈ N, (∀ b, x ∉ C b) → F x ∈ ball m r ∨ ρ ≤ dist (F x) m) :
    ∃ P : Finset X, IsFiniteCover F (N ∩ F ⁻¹' ball m ρ) (ball m ρ) P 2 ∧ Even P.card ∧
      (∀ x ∈ P, F x ∈ ball m r) ∧
      ((∃ M : Set X, IsPreconnected M ∧ M ⊆ N ∩ F ⁻¹' ball m ρ ∧ ∀ b, (M ∩ C b).Nonempty) →
        P.Nonempty) := by
  have hr0 : 0 < r := hr₁.trans_lt hr
  have hρ : 0 < ρ := hr0.trans hr'
  set z₀ := m + (r : ℂ)
  have hz₀d : dist z₀ m = r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg hr0.le]
  have hsphere : ∀ z ∈ sphere m r, z ∈ ball m ρ \ closedBall m r₁ := fun z hz => by
    rw [mem_sphere] at hz
    exact ⟨by rw [mem_ball, hz]; exact hr', fun h => by
      rw [mem_closedBall, hz] at h; exact hr.not_ge h⟩
  have hz₀ring := hsphere _ (mem_sphere.2 hz₀d)
  have hmemC : ∀ x ∈ N, F x = z₀ → ∃ b, x ∈ C b := fun x hx hxz => by
    by_contra h
    have hd' : dist (F x) m = r := by rw [hxz, hz₀d]
    rcases hin x hx (not_exists.1 h) with h' | h'
    · exact (mem_ball.1 h').ne hd'
    · exact (hd' ▸ h').not_gt hr'
  have hreg : ∀ x ∈ N ∩ F ⁻¹' {z₀}, ∃ V ∈ 𝓝 x, InjOn F V := fun x hx => by
    obtain ⟨b, hb⟩ := hmemC x hx.1 hx.2
    exact ⟨C b, (hCo b).mem_nhds hb, (hC b).injOn⟩
  obtain ⟨P, hP⟩ := exists_isFiniteCover hΩ hF hN hNΩ hfront hne (z₀ := z₀) hz₀ring.1 hreg
  choose p hp hpz using fun b => (hC b).surjOn hz₀ring
  have h2 : (N ∩ F ⁻¹' {z₀}).ncard = 2 := by
    refine ncard_eq_two.2 ⟨p false, p true, fun e => disjoint_left.1 hd (hp false) (e ▸ hp true),
      Subset.antisymm (fun x hx => ?_) (by
        rintro x (rfl | rfl) <;> exact ⟨hCN _ (hp _), hpz _⟩)⟩
    obtain ⟨b, hb⟩ := hmemC x hx.1 hx.2
    have hxp := (hC b).injOn hb (hp b) (hx.2.trans (hpz b).symm)
    cases b <;> simp [hxp]
  rw [h2] at hP
  have hPr : ∀ x ∈ P, F x ∈ ball m r := fun x hx => by
    have hxS := hP.subset hx
    refine (hin x hxS.1 fun b hb => ?_).resolve_right (not_le.2 (mem_ball.1 hxS.2))
    exact hP.not_injOn x hx (C b) ((hCo b).mem_nhds hb) (hC b).injOn
  have hchart : ∀ b, ∃ e : OpenPartialHomeomorph X ℂ, e.source = C b ∧
      e.target = ball m ρ \ closedBall m r₁ ∧ ∀ x, e x = F x := fun b => by
    obtain ⟨e, -, hsrc, htgt, he⟩ := exists_chart_of_injOn (hCo b)
      (hF.mono ((hCN b).trans hNΩ)) (hC b).injOn ⟨p b, hp b⟩
    exact ⟨e, hsrc, htgt.trans (hC b).image_eq, he⟩
  choose e hsrc htgt he using hchart
  refine ⟨P, hP, ?_, hPr, fun hM => ?_⟩
  · have hsub : sphere m r ⊆ (e false).target := fun z hz => htgt false ▸ hsphere z hz
    have hmem : ∀ z ∈ sphere m r, (e false).symm z ∈ C false := fun z hz =>
      hsrc false ▸ (e false).map_target (hsub hz)
    have hFs : ∀ z ∈ sphere m r, F ((e false).symm z) = z := fun z hz => by
      rw [← he, (e false).right_inv (hsub hz)]
    exact hP.even_card hr0 hr' hPr ((e false).continuousOn_symm.mono hsub)
      (fun z hz => ⟨hCN false (hmem z hz), by
        rw [mem_preimage, hFs z hz]; exact (hsphere z hz).1⟩) hFs
  · obtain ⟨M, hM, hMS, hMC⟩ := hM
    by_contra hP0
    rw [Finset.not_nonempty_iff_eq_empty] at hP0
    subst hP0
    have hconn : ∀ b, IsPreconnected (C b) := fun b => by
      rw [← hsrc b, ← (e b).symm_image_target_eq_source]
      refine IsPreconnected.image ?_ _ (e b).continuousOn_symm
      rw [htgt b]
      exact isPreconnected_ring m hr₁ ρ
    have hT : IsPreconnected (C false ∪ M ∪ C true) := by
      refine ((hconn false).union' ?_ hM).union' ?_ (hconn true)
      · obtain ⟨x, hx⟩ := hMC false
        exact ⟨x, hx.2, hx.1⟩
      · obtain ⟨x, hx⟩ := hMC true
        exact ⟨x, Or.inr hx.1, hx.2⟩
    have hCS : ∀ b, C b ⊆ N ∩ F ⁻¹' ball m ρ := fun b x hx => ⟨hCN b hx, ((hC b).mapsTo hx).1⟩
    exact disjoint_left.1 hd (hp false) (eq_of_isPreconnected hP hρ hT
      (union_subset (union_subset (hCS false) hMS) (hCS true)) (Or.inl (Or.inl (hp false)))
      (Or.inr (hp true)) ((hpz false).trans (hpz true).symm) ▸ hp true)

end StableMappingClass.Moduli.Necks
