/-
The ends of a body as pieces over annuli and discs.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Compact.BodyImage
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Match

/-!
# The ends of a body as pieces

Seen in the parameter of one end, the coordinate discs of a body at that end fill an annulus
below the unit circle.  The pieces of a proper function over a larger annulus, or over the whole
disc, are then indexed by these coordinate discs and continue them.

## Main definitions

* `StableMappingClass.Moduli.endCoord`: the parameter of an end, read from the plane.
* `StableMappingClass.Moduli.IsBodyMap`: what the map of a body does at one member of a family.

## Main results

* `StableMappingClass.Moduli.IsBodyMap.end_fills`
* `StableMappingClass.Moduli.exists_end_annuli`, `StableMappingClass.Moduli.exists_end_discs`
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {ι : Type*} {c : ι → ℂ} {ρ R t : ℝ}

/-- The parameter of an end of the plane minus the points `c`, read from the plane. -/
def endCoord (c : ι → ℂ) (ρ R : ℝ) : Option ι → ℂ → ℂ
  | none, v => R / v
  | some i, v => (v - c i) / ρ

/-- A non-zero parameter gives back its value. -/
theorem endValue_endCoord (hρ : ρ ≠ 0) (hR : R ≠ 0) {e : Option ι} {v : ℂ}
    (hv : endCoord c ρ R e v ≠ 0) : endValue c (fun _ => ρ) R e (endCoord c ρ R e v) = v := by
  cases e with
  | none =>
    have : v ≠ 0 := fun h => hv (by simp [endCoord, h])
    simp [endValue, endCoord, div_div_cancel₀, hR]
  | some i => simp [endValue, endCoord, mul_div_cancel₀, hρ]

/-- The value of a parameter has that parameter. -/
theorem endCoord_endValue (hρ : ρ ≠ 0) (hR : R ≠ 0) (e : Option ι) (w : ℂ) :
    endCoord c ρ R e (endValue c (fun _ => ρ) R e w) = w := by
  cases e with
  | none => simp [endValue, endCoord, div_div_cancel₀, hR]
  | some i => simp [endValue, endCoord, hρ]

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]

/-- At one member of the family the map `h` of a body is an open embedding of the complement of the
discs `|uᵏ| ≤ t` and reads `F` in each disc as the parameter of its end; there are `d` sheets over
the body, which contains the ends beyond `t`. -/
structure IsBodyMap {m : ℕ} (c : ι → ℂ) (ρ R t : ℝ) (d : ℕ) (o : Fin m → Option ι)
    (k : Fin m → ℕ) (z : Fin m → OpenPartialHomeomorph X ℂ) (F : E → ℂ) (h : X → E) : Prop where
  /-- The map is continuous off the small discs. -/
  continuousOn : ContinuousOn h (⋃ a, (z a).symm '' {u | ‖u‖ < 1 ∧ ‖u‖ ^ k a ≤ t})ᶜ
  /-- The map is injective there. -/
  injOn : InjOn h (⋃ a, (z a).symm '' {u | ‖u‖ < 1 ∧ ‖u‖ ^ k a ≤ t})ᶜ
  /-- The map is open there. -/
  isOpen_image : ∀ W ⊆ (⋃ a, (z a).symm '' {u | ‖u‖ < 1 ∧ ‖u‖ ^ k a ≤ t})ᶜ,
    IsOpen W → IsOpen (h '' W)
  /-- There are `d` sheets over the body. -/
  card : ∀ w ∈ bodySet c ρ R t, (F ⁻¹' {w}).encard = d
  /-- The ends beyond `t` are in the body. -/
  mem_body : ∀ e, ∀ w ∈ ring t 1, endValue c (fun _ => ρ) R e w ∈ bodySet c ρ R t
  /-- The discs read `F` as the parameters of their ends. -/
  endValue_eq : ∀ a u, ‖u‖ < 1 → t < ‖u‖ ^ k a →
    F (h ((z a).symm u)) = endValue c (fun _ => ρ) R (o a) (u ^ k a)

variable {m : ℕ} {o : Fin m → Option ι} {k : Fin m → ℕ}
  {z : Fin m → OpenPartialHomeomorph X ℂ} {F : E → ℂ} {h : X → E} {d : ℕ}

/-- **The discs of one end fill its annulus.**  Seen in the parameter of the end `e`, the discs at
`e` are disjoint open power maps which fill the points with parameter between `t` and one. -/
theorem IsBodyMap.end_fills [DecidableEq ι] (hb : IsBodyMap c ρ R t d o k z F h) (hρ : ρ ≠ 0)
    (hR : R ≠ 0) (ht : 0 ≤ t) (hk : ∀ a, 0 < k a)
    (hz : ∀ a, (z a).target = ball 0 1) (hzd : Pairwise (Disjoint on fun a => (z a).source))
    (hsum : ∀ e, ∑ a with o a = e, k a = d) {Y : Type*} [TopologicalSpace Y] {i : E → Y}
    (hi : IsOpenEmbedding i) (e : Option ι) :
    (∀ a : {a // o a = e}, ∀ u ∈ ring (t ^ ((k a.1 : ℝ)⁻¹)) ((1 : ℝ) ^ ((k a.1 : ℝ)⁻¹)),
      endCoord c ρ R e (F (h ((z a.1).symm u))) = u ^ k a.1) ∧
    (∀ a : {a // o a = e}, ContinuousOn (fun u => i (h ((z a.1).symm u)))
      (ring (t ^ ((k a.1 : ℝ)⁻¹)) ((1 : ℝ) ^ ((k a.1 : ℝ)⁻¹)))) ∧
    (∀ a : {a // o a = e}, InjOn (fun u => i (h ((z a.1).symm u)))
      (ring (t ^ ((k a.1 : ℝ)⁻¹)) ((1 : ℝ) ^ ((k a.1 : ℝ)⁻¹)))) ∧
    Pairwise (Disjoint on fun a : {a // o a = e} => (fun u => i (h ((z a.1).symm u))) ''
      ring (t ^ ((k a.1 : ℝ)⁻¹)) ((1 : ℝ) ^ ((k a.1 : ℝ)⁻¹))) ∧
    (∀ a : {a // o a = e}, IsOpen ((fun u => i (h ((z a.1).symm u))) ''
      ring (t ^ ((k a.1 : ℝ)⁻¹)) ((1 : ℝ) ^ ((k a.1 : ℝ)⁻¹)))) ∧
    ∀ y, (∃ a : {a // o a = e}, y ∈ (fun u => i (h ((z a.1).symm u))) ''
      ring (t ^ ((k a.1 : ℝ)⁻¹)) ((1 : ℝ) ^ ((k a.1 : ℝ)⁻¹))) ↔
        ∃ x, i x = y ∧ endCoord c ρ R e (F x) ∈ ring t 1 := by
  set Ω : Fin m → Set ℂ := fun a => ring (t ^ ((k a : ℝ)⁻¹)) ((1 : ℝ) ^ ((k a : ℝ)⁻¹))
  have hΩ : ∀ a, ∀ u ∈ Ω a, u ^ k a ∈ ring t 1 ∧ ‖u‖ < 1 ∧ t < ‖u‖ ^ k a := fun a u hu => by
    have h := (pow_mem_ring_iff_rpow (hk a) ht zero_le_one u).2 hu
    refine ⟨h, ?_, norm_pow u (k a) ▸ h.1⟩
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg u) (hk a).ne').1 (norm_pow u (k a) ▸ h.2)
  have hU : ∀ a, ∀ u ∈ Ω a,
      (z a).symm u ∈ (⋃ b, (z b).symm '' {v | ‖v‖ < 1 ∧ ‖v‖ ^ k b ≤ t})ᶜ := fun a u hu =>
    symm_mem_compl_of_lt hz hzd (hΩ a u hu).2.1 (hΩ a u hu).2.2
  have hT : ∀ a, Ω a ⊆ (z a).target := fun a u hu =>
    (hz a).symm ▸ mem_ball_zero_iff.2 (hΩ a u hu).2.1
  have hkey : ∀ a b, ∀ u ∈ Ω a, ∀ v ∈ Ω b,
      i (h ((z a).symm u)) = i (h ((z b).symm v)) → a = b ∧ u = v := by
    intro a b u hu v hv he
    have h1 := hb.injOn (hU a u hu) (hU b v hv) (hi.injective he)
    obtain rfl : a = b := by_contra fun hne => Set.disjoint_left.1 (hzd hne)
      ((z a).map_target (hT a hu)) (h1 ▸ (z b).map_target (hT b hv))
    exact ⟨rfl, (z a).symm.injOn (hT a hu) (hT a hv) h1⟩
  refine ⟨fun a u hu => ?_, fun a => hi.continuous.comp_continuousOn
      (hb.continuousOn.comp ((z a.1).continuousOn_symm.mono (hT a.1)) fun u hu => hU a.1 u hu),
    fun a u hu v hv he => (hkey _ _ u hu v hv he).2, fun a b hab => ?_, fun a => ?_,
    fun y => ⟨?_, ?_⟩⟩
  · rw [hb.endValue_eq a.1 u (hΩ a.1 u hu).2.1 (hΩ a.1 u hu).2.2, a.2,
      endCoord_endValue hρ hR]
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    exact hab (Subtype.ext (hkey _ _ v hv u hu he).1.symm)
  · rw [show (fun u => i (h ((z a.1).symm u))) '' Ω a.1 = i '' (h '' ((z a.1).symm '' Ω a.1)) by
      simp only [image_image]]
    refine hi.isOpenMap _ (hb.isOpen_image _ (image_subset_iff.2 (hU a.1)) ?_)
    exact (z a.1).isOpen_image_symm_of_subset_target (isOpen_ring _ _) (hT a.1)
  · rintro ⟨a, u, hu, rfl⟩
    refine ⟨h ((z a.1).symm u), rfl, ?_⟩
    rw [hb.endValue_eq a.1 u (hΩ a.1 u hu).2.1 (hΩ a.1 u hu).2.2, a.2, endCoord_endValue hρ hR]
    exact (hΩ a.1 u hu).1
  · rintro ⟨x, rfl, hx⟩
    have hev := endValue_endCoord (c := c) hρ hR (v := F x) (ne_zero_of_mem_ring ht hx)
    obtain ⟨a, u, hae, hu, huw, hux⟩ := exists_eq_of_endValue hk hz hzd ht (hsum e) hb.injOn
      hb.endValue_eq hx (hb.card _ (hb.mem_body e _ hx)) hev.symm
    exact ⟨⟨a, hae⟩, u, (pow_mem_ring_iff_rpow (hk a) ht zero_le_one u).1 (huw.symm ▸ hx),
      congrArg i hux⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  {G : Y → ℂ} {S : Set Y} {J : Type*} {κ : J → ℕ} {β : J → ℂ → Y} {t₀ : ℝ}

/-- **The pieces over an annulus, continuing the ends.** -/
theorem exists_end_annuli (hS : IsOpen S) (ht : 0 ≤ t) (htt : t ≤ t₀) (ht₀ : t₀ < 1)
    (hreg : ∀ x ∈ S, G x ∈ ring t 1 → IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω G x)
    (hK : ∀ K ⊆ ring t 1, IsCompact K → IsCompact (S ∩ G ⁻¹' K)) (hκ : ∀ a, 0 < κ a)
    (hβc : ∀ a, ContinuousOn (β a) (ring (t₀ ^ ((κ a : ℝ)⁻¹)) ((1 : ℝ) ^ ((κ a : ℝ)⁻¹))))
    (hβG : ∀ a, ∀ u ∈ ring (t₀ ^ ((κ a : ℝ)⁻¹)) ((1 : ℝ) ^ ((κ a : ℝ)⁻¹)),
      G (β a u) = u ^ κ a)
    (hβi : ∀ a, InjOn (β a) (ring (t₀ ^ ((κ a : ℝ)⁻¹)) ((1 : ℝ) ^ ((κ a : ℝ)⁻¹))))
    (hβd : Pairwise (Disjoint on fun a =>
      β a '' ring (t₀ ^ ((κ a : ℝ)⁻¹)) ((1 : ℝ) ^ ((κ a : ℝ)⁻¹))))
    (hβo : ∀ a, IsOpen (β a '' ring (t₀ ^ ((κ a : ℝ)⁻¹)) ((1 : ℝ) ^ ((κ a : ℝ)⁻¹))))
    (hβU : ∀ y, (∃ a, y ∈ β a '' ring (t₀ ^ ((κ a : ℝ)⁻¹)) ((1 : ℝ) ^ ((κ a : ℝ)⁻¹))) ↔
      y ∈ S ∧ G y ∈ ring t₀ 1) :
    ∃ Γ : J → ℂ → Y,
      (∀ a, ∀ u ∈ ring (t ^ ((κ a : ℝ)⁻¹)) 1, G (Γ a u) = u ^ κ a) ∧
      (∀ a, ∀ u ∈ ring (t ^ ((κ a : ℝ)⁻¹)) 1, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (Γ a) u) ∧
      (∀ a, InjOn (Γ a) (ring (t ^ ((κ a : ℝ)⁻¹)) 1)) ∧
      Pairwise (Disjoint on fun a => Γ a '' ring (t ^ ((κ a : ℝ)⁻¹)) 1) ∧
      ⋃ a, Γ a '' ring (t ^ ((κ a : ℝ)⁻¹)) 1 = S ∩ G ⁻¹' ring t 1 ∧
      ∀ a, ∀ u ∈ ring (t₀ ^ ((κ a : ℝ)⁻¹)) 1, β a u = Γ a u := by
  obtain ⟨M, k, A, hk, hAG, hAd, hAi, hAdisj, hAU⟩ :=
    exists_annuli hS ht (htt.trans_lt ht₀) hreg hK
  obtain ⟨σ, hσ, hdeg, ξ, hξ, hβA⟩ := exists_match ht htt ht₀ le_rfl (V := S) hk hAG hAd hAi
    hAdisj (fun y hy => ⟨fun h => mem_iUnion.1 (hAU.symm.subset
      ⟨h, htt.trans_lt hy.1, hy.2⟩), fun h => (hAU.subset (mem_iUnion.2 h)).1⟩)
    κ hκ β hβc hβG hβi hβd hβo hβU
  have hn : ∀ a, ‖ξ a‖ = 1 := fun a => Complex.norm_eq_one_of_pow_eq_one (hξ a) (hκ a).ne'
  have hmem : ∀ a u, u ∈ ring (t ^ ((κ a : ℝ)⁻¹)) 1 →
      ξ a * u ∈ ring (t ^ ((k (σ a) : ℝ)⁻¹)) 1 := fun a u hu => by
    rw [hdeg]
    simpa [ring, hn a] using hu
  have hsur : ∀ a, (fun u => ξ a * u) '' ring (t ^ ((κ a : ℝ)⁻¹)) 1 =
      ring (t ^ ((k (σ a) : ℝ)⁻¹)) 1 := fun a => by
    refine Subset.antisymm (image_subset_iff.2 (hmem a)) fun v hv => ⟨(ξ a)⁻¹ * v, ?_, ?_⟩
    · rw [hdeg] at hv
      simpa [ring, hn a] using hv
    · have h0 : ξ a ≠ 0 := fun h => by simpa [h] using hn a
      simp [mul_inv_cancel_left₀ h0]
  have himg : ∀ a, (fun u => A (σ a) (ξ a * u)) '' ring (t ^ ((κ a : ℝ)⁻¹)) 1 =
      A (σ a) '' ring (t ^ ((k (σ a) : ℝ)⁻¹)) 1 := fun a => by
    rw [← hsur a, image_image]
  refine ⟨fun a u => A (σ a) (ξ a * u), fun a u hu => ?_, fun a u hu => ?_, fun a u hu v hv h => ?_,
    fun a b hab => ?_, ?_, fun a u hu => hβA a u (by rwa [Real.one_rpow])⟩
  · rw [hAG _ _ (hmem a u hu), mul_pow, hdeg, hξ, one_mul]
  · refine IsLocalDiffeomorphAt.comp 𝓘(ℂ) Y (isLocalDiffeomorphAt_of_deriv_ne_zero
      (h := fun v : ℂ => ξ a * v) (Eventually.of_forall fun v =>
        contDiffAt_const.mul contDiffAt_id) ?_) (hAd _ _ (hmem a u hu))
    simpa using fun h : ξ a = 0 => by simpa [h] using hn a
  · exact mul_left_cancel₀ (fun h0 => by simpa [h0] using hn a)
      (hAi _ (hmem a u hu) (hmem a v hv) h)
  · simp only [onFun, himg]
    exact hAdisj fun h => hab (hσ.1 h)
  · simp only [himg]
    rw [hσ.2.iUnion_comp (fun j => A j '' ring (t ^ ((k j : ℝ)⁻¹)) 1), hAU]

/-- **The pieces over a disc, continuing the ends.** -/
theorem exists_end_discs [Nonempty Y] (hS : IsOpen S) (ht₀ : 0 ≤ t₀) (ht₁ : t₀ < 1)
    (hG : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G S)
    (hreg : ∀ x ∈ S, G x ∈ ring 0 1 → IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω G x)
    (hne : ∀ x ∈ S, G x = 0 → ¬∀ᶠ y in 𝓝 x, G y = G x)
    (hK : ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → IsCompact (S ∩ G ⁻¹' K)) (hκ : ∀ a, 0 < κ a)
    (hβc : ∀ a, ContinuousOn (β a) (ring (t₀ ^ ((κ a : ℝ)⁻¹)) ((1 : ℝ) ^ ((κ a : ℝ)⁻¹))))
    (hβG : ∀ a, ∀ u ∈ ring (t₀ ^ ((κ a : ℝ)⁻¹)) ((1 : ℝ) ^ ((κ a : ℝ)⁻¹)),
      G (β a u) = u ^ κ a)
    (hβi : ∀ a, InjOn (β a) (ring (t₀ ^ ((κ a : ℝ)⁻¹)) ((1 : ℝ) ^ ((κ a : ℝ)⁻¹))))
    (hβd : Pairwise (Disjoint on fun a =>
      β a '' ring (t₀ ^ ((κ a : ℝ)⁻¹)) ((1 : ℝ) ^ ((κ a : ℝ)⁻¹))))
    (hβo : ∀ a, IsOpen (β a '' ring (t₀ ^ ((κ a : ℝ)⁻¹)) ((1 : ℝ) ^ ((κ a : ℝ)⁻¹))))
    (hβU : ∀ y, (∃ a, y ∈ β a '' ring (t₀ ^ ((κ a : ℝ)⁻¹)) ((1 : ℝ) ^ ((κ a : ℝ)⁻¹))) ↔
      y ∈ S ∧ G y ∈ ring t₀ 1) :
    ∃ Γ : J → ℂ → Y,
      (∀ a, ∀ u ∈ ball (0 : ℂ) 1, G (Γ a u) = u ^ κ a) ∧
      (∀ a, ∀ u ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (Γ a) u) ∧
      (∀ a, InjOn (Γ a) (ball 0 1)) ∧
      Pairwise (Disjoint on fun a => Γ a '' ball 0 1) ∧
      ⋃ a, Γ a '' ball 0 1 = S ∩ G ⁻¹' ball 0 1 ∧
      ∀ a, ∀ u ∈ ring (t₀ ^ ((κ a : ℝ)⁻¹)) 1, β a u = Γ a u := by
  obtain ⟨M, k, A, hk, hAG, hAd, hAi, hAdisj, hAU⟩ := exists_discs hS hG hreg hne hK
  have hsub : ∀ j, ring ((0 : ℝ) ^ ((k j : ℝ)⁻¹)) 1 ⊆ ball (0 : ℂ) 1 := fun j u hu =>
    mem_ball_zero_iff.2 hu.2
  obtain ⟨σ, hσ, hdeg, ξ, hξ, hβA⟩ := exists_match le_rfl ht₀ ht₁ le_rfl (V := S) hk
    (fun j u hu => hAG j u (hsub j hu)) (fun j u hu => hAd j u (hsub j hu))
    (fun j => (hAi j).mono (hsub j))
    (fun i j hij => (hAdisj hij).mono (image_mono (hsub i)) (image_mono (hsub j)))
    (fun y hy => ⟨fun h => by
      obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 (hAU.symm.subset ⟨h, mem_ball_zero_iff.2 hy.2⟩)
      refine ⟨j, mem_image_of_mem _ ⟨?_, mem_ball_zero_iff.1 hu⟩⟩
      rw [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 (hk j).ne'))]
      rw [hAG j u hu] at hy
      refine norm_pos_iff.2 fun h0 => ?_
      have h1 := hy.1
      rw [h0, zero_pow (hk j).ne', norm_zero] at h1
      linarith, fun ⟨j, hj⟩ =>
        (hAU.subset (mem_iUnion.2 ⟨j, image_mono (hsub j) hj⟩)).1⟩)
    κ hκ β hβc hβG hβi hβd hβo hβU
  have hn : ∀ a, ‖ξ a‖ = 1 := fun a => Complex.norm_eq_one_of_pow_eq_one (hξ a) (hκ a).ne'
  have hmem : ∀ a u, u ∈ ball (0 : ℂ) 1 → ξ a * u ∈ ball (0 : ℂ) 1 := fun a u hu => by
    simpa [hn a] using hu
  have himg : ∀ a, (fun u => A (σ a) (ξ a * u)) '' ball 0 1 = A (σ a) '' ball 0 1 := fun a => by
    have h0 : ξ a ≠ 0 := fun h => by simpa [h] using hn a
    conv_rhs => rw [show ball (0 : ℂ) 1 = (fun u => ξ a * u) '' ball 0 1 from
      Subset.antisymm (fun v hv => ⟨(ξ a)⁻¹ * v, by simpa [hn a] using hv,
        by simp [mul_inv_cancel_left₀ h0]⟩) (image_subset_iff.2 (hmem a)), image_image]
  refine ⟨fun a u => A (σ a) (ξ a * u), fun a u hu => ?_, fun a u hu => ?_, fun a u hu v hv h => ?_,
    fun a b hab => ?_, ?_, fun a u hu => hβA a u (by rwa [Real.one_rpow])⟩
  · rw [hAG _ _ (hmem a u hu), mul_pow, hdeg, hξ, one_mul]
  · refine IsLocalDiffeomorphAt.comp 𝓘(ℂ) Y (isLocalDiffeomorphAt_of_deriv_ne_zero
      (h := fun v : ℂ => ξ a * v) (Eventually.of_forall fun v =>
        contDiffAt_const.mul contDiffAt_id) ?_) (hAd _ _ (hmem a u hu))
    simpa using fun h : ξ a = 0 => by simpa [h] using hn a
  · exact mul_left_cancel₀ (fun h0 => by simpa [h0] using hn a)
      (hAi _ (hmem a u hu) (hmem a v hv) h)
  · simp only [onFun, himg]
    exact hAdisj fun h => hab (hσ.1 h)
  · simp only [himg]
    rw [hσ.2.iUnion_comp (fun j => A j '' ball (0 : ℂ) 1), hAU]

end StableMappingClass.Moduli
