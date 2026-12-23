/-
A finger move in a chart of a four-manifold.
-/
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.SimplyConnectedFour.Position.FingerMove
import Canon.Lemmas.SimplyConnectedFour.Position.FingerShift
import Canon.Lemmas.SimplyConnectedFour.Position.PathDrag

/-!
# A finger move in a chart

In a chart in which `A` and `B` are the planes `x = y = 0` and `x = 1, z = 0`, and whose fibres
`z₂ = const` near two points of `A` lie in fibres of a chart of `A`, the model moves are
implanted: a family with support in the chart carries `B` to a surface which meets `A` in two more
points, along those fibres, and which a second diffeomorphism, fixed on `A` and off the box,
carries back to the pushed plane.

## Main results

* `SimplyConnectedFour.Finger.exists_implant`: a supported family of the model in a chart.
* `SimplyConnectedFour.Finger.exists_fingerMove`: the move.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour.Finger

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A B : Set M} {e fA : ℂ × ℂ → M}

/-- A supported family of the model, implanted by a chart. -/
theorem exists_implant [T2Space M] (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I ∞ e) (hinj : Injective e)
    {O : Set (ℂ × ℂ)} {Θ : ℝ → ℂ × ℂ → ℂ × ℂ} (hΘ : Manifold.IsSupportedFamily O Θ) :
    ∃ Ξ : ℝ → M ≃ₘ⟮I, I⟯ M, Manifold.IsSupportedIn (range e) Ξ ∧
      (∀ t q, Ξ t (e q) = e (Θ t q)) ∧ ∀ t, ∀ x ∉ e '' O, Ξ t x = x := by
  obtain ⟨hs, h0, ⟨Θ', hs', hinv⟩, C, hC, hCO, hfix⟩ := hΘ
  obtain ⟨Ξ, hΞ, hΞ0, hΞq, hΞfix⟩ := Manifold.exists_diffeomorph_family_implant hinj he hC
    (k := Θ) (l := Θ') (hs.comp_contMDiff (contMDiff_fst.prodMk_space contMDiff_snd))
    (hs'.comp_contMDiff (contMDiff_fst.prodMk_space contMDiff_snd))
    (fun t x => (hinv t x).2) (fun t x => (hinv t x).1) h0 hfix
  exact ⟨Ξ, ⟨hΞ, hΞ0, e '' C, hC.image he.contMDiff.continuous, image_subset_range e C, hΞfix⟩,
    hΞq, fun t x hx => hΞfix t x fun hc => hx (image_mono hCO hc)⟩

/-- A bijection of the model read in a chart. -/
theorem preimage_image_of_comm {α β : Type*} {e : α → β} {θ : α → α} {Ξ : β → β}
    (hΞ : Injective Ξ) (hθ : Surjective θ) (hcomm : ∀ q, Ξ (e q) = e (θ q))
    (S : Set β) : e ⁻¹' (Ξ '' S) = θ '' (e ⁻¹' S) := by
  ext q
  constructor
  · rintro ⟨x, hx, hxq⟩
    obtain ⟨p, rfl⟩ := hθ q
    exact ⟨p, show e p ∈ S from hΞ (hxq.trans (hcomm p).symm) ▸ hx, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨e p, hp, hcomm p⟩

/-- **The move.** -/
theorem exists_fingerMove [T2Space M] (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I ∞ e)
    (hinj : Injective e) (hA : ∀ q, e q ∈ A ↔ q.1 = 0) (hB : ∀ q, e q ∈ B ↔ q ∈ plane)
    (hfA : Injective fA) {β : ℂ → ℂ} (hβ : Injective β)
    (hnear : ∀ w : ℂ, ∀ᶠ q in 𝓝 ((0 : ℂ), w), ∃ v, e q = fA (v, β q.2)) :
    ∃ (Θ : ℝ → M ≃ₘ⟮I, I⟯ M) (σ : M ≃ₘ⟮I, I⟯ M), Manifold.IsSupportedIn (range e) Θ ∧
      (∀ x ∉ e '' box, Θ 1 x = x) ∧ (∀ x ∈ A, σ x = x) ∧ (∀ x ∉ e '' box, σ x = x) ∧
      IsFingerChart A B (σ.symm '' (Θ 1 '' B)) fingerProfile e ∧
      A ∩ Θ 1 '' B = A ∩ B ∪ {e (pt 0 0 0 2), e (pt 0 0 0 (-2))} ∧
      ∀ s : ℝ, s = 1 ∨ s = -1 → ∃ U, IsOpen U ∧ e (pt 0 0 0 (2 * s)) ∈ U ∧
        Θ 1 '' B ∩ U = fA '' {z | z.2 = β ⟨0, 2 * s⟩} ∩ U := by
  have hemb : IsOpenEmbedding e := he.isLocalHomeomorph.isOpenEmbedding_of_injective hinj
  obtain ⟨Φ, S, hΦ, hS, hS0, himg, hzero, hfib⟩ := exists_shift
  obtain ⟨Θ, hΘ, hΘq, hΘfix⟩ := exists_implant he hinj hΦ
  obtain ⟨σ', hσ, hσq, hσfix⟩ := exists_implant he hinj hS
  have hbox : e '' openBox ⊆ e '' box := image_mono openBox_subset_box
  have hfix : ∀ {Ξ : ℝ → M ≃ₘ⟮I, I⟯ M}, (∀ t, ∀ x ∉ e '' openBox, Ξ t x = x) →
      ∀ x ∉ e '' box, Ξ 1 x = x := fun h x hx => h 1 x fun hc => hx (hbox hc)
  -- off the box the surfaces are unchanged
  have hout : ∀ x ∉ e '' box, (x ∈ Θ 1 '' B ↔ x ∈ B) := fun x hx => by
    constructor
    · rintro ⟨y, hy, rfl⟩
      have e1 : Θ 1 y = y := (Θ 1).injective (hfix hΘfix _ hx)
      rwa [e1]
    · exact fun h => ⟨x, h, hfix hΘfix x hx⟩
  have hpre : e ⁻¹' (Θ 1 '' B) = S 1 '' graph := by
    rw [preimage_image_of_comm (Ξ := ⇑(Θ 1)) (Θ 1).injective (hΦ.bijective 1).2 (hΘq 1),
      show e ⁻¹' B = plane from Set.ext hB, himg]
  have hσfixA : ∀ x ∈ A, σ' 1 x = x := fun x hx => by
    by_cases hr : x ∈ range e
    · obtain ⟨q, rfl⟩ := hr
      rw [hσq, hS0 1 q ((hA q).1 hx)]
    · exact hσfix 1 x fun hc => hr (image_subset_range e _ hc)
  refine ⟨Θ, σ' 1, hΘ, hfix hΘfix, hσfixA, hfix hσfix,
    ⟨hemb, isProfile_fingerProfile, fun y hy => fingerProfile_zero (hy.trans (by norm_num)), hA,
      hB, fun q => ?_, fun x hx => ?_⟩, Set.ext fun x => ?_, fun s hs => ?_⟩
  · have h1 : e q ∈ (σ' 1).symm '' (Θ 1 '' B) ↔ e (S 1 q) ∈ Θ 1 '' B := by
      rw [← hσq]
      exact ⟨fun ⟨y, hy, hyq⟩ => by rwa [← hyq, (σ' 1).apply_symm_apply],
        fun h => ⟨_, h, (σ' 1).symm_apply_apply _⟩⟩
    refine h1.trans ((Set.ext_iff.1 hpre (S 1 q)).trans ?_)
    exact (hS.bijective 1).1.mem_set_image
  · refine Iff.trans ?_ (hout x hx)
    constructor
    · rintro ⟨y, hy, hyx⟩
      have e1 : y = σ' 1 x := by rw [← hyx, (σ' 1).apply_symm_apply]
      rwa [e1, hfix hσfix x hx] at hy
    · refine fun h => ⟨x, h, ?_⟩
      conv_lhs => rw [← hfix hσfix x hx]
      exact (σ' 1).symm_apply_apply x
  · have hmem : ∀ s : ℝ, s = 1 ∨ s = -1 →
        e (pt 0 0 0 (2 * s)) ∈ A ∧ e (pt 0 0 0 (2 * s)) ∈ Θ 1 '' B := fun s hs => by
      obtain ⟨V, -, hV, hSV⟩ := hfib s hs
      refine ⟨(hA _).2 (by simp [pt, Complex.ext_iff]), ?_⟩
      exact hpre.superset ((Set.ext_iff.1 hSV _).2 ⟨rfl, hV⟩).1
    constructor
    · rintro ⟨hxA, hxB⟩
      by_cases hb : x ∈ e '' box
      · obtain ⟨q, -, rfl⟩ := hb
        exact Or.inr ((hzero q (hpre.subset hxB) ((hA q).1 hxA)).imp (congrArg e) (congrArg e))
      · exact Or.inl ⟨hxA, (hout x hb).1 hxB⟩
    · rintro (⟨hxA, hxB⟩ | rfl | hx)
      · refine ⟨hxA, (hout x fun ⟨q, _, hq⟩ => ?_).2 hxB⟩
        subst hq
        have := ((hA q).1 hxA)
        have h1 := ((hB q).1 hxB).2
        rw [this, Complex.zero_re] at h1
        exact zero_ne_one h1
      · simpa using hmem 1 (Or.inl rfl)
      · obtain rfl : x = _ := hx
        simpa using hmem (-1) (Or.inr rfl)
  · obtain ⟨V, hV, hsV, hSV⟩ := hfib s hs
    obtain ⟨V', hV', hV'o, hsV'⟩ := mem_nhds_iff.1
      (show {q | ∃ v, e q = fA (v, β q.2)} ∈ 𝓝 (pt 0 0 0 (2 * s)) by
        simpa [pt, Filter.Eventually, show (⟨0, 0⟩ : ℂ) = 0 from rfl] using hnear ⟨0, 2 * s⟩)
    refine ⟨e '' (V ∩ V'), hemb.isOpenMap _ (hV.inter hV'o), mem_image_of_mem e ⟨hsV, hsV'⟩,
      Set.ext fun x => and_congr_left fun hx => ?_⟩
    obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨v, hv⟩ := hV' hq.2
    refine (Set.ext_iff.1 hpre q).trans ⟨fun h => ?_, ?_⟩
    · have h2 : q.2 = ⟨0, 2 * s⟩ := ((Set.ext_iff.1 hSV q).1 ⟨h, hq.1⟩).1
      exact ⟨(v, β q.2), congrArg β h2, hv.symm⟩
    · rintro ⟨z, hz, hzq⟩
      obtain rfl : z = (v, β q.2) := hfA (hzq.trans hv)
      exact ((Set.ext_iff.1 hSV q).2 ⟨hβ hz, hq.1⟩).1

end SimplyConnectedFour.Finger
