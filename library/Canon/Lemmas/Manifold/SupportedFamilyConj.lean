/-
Conjugation of supported families by injective local diffeomorphisms.
-/
import Canon.Lemmas.Manifold.SupportedFamily
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Conjugation of supported families

A family supported in an open set `G` on which `φ` is an injective local diffeomorphism gives, by
conjugation, a family supported in `φ '' G`.

## Main results

* `Manifold.contDiffOn_invFunOn_of_bijective_fderiv`: the inverse is smooth.
* `Manifold.IsSupportedFamily.exists_conj`: the conjugated family.
-/

open Set Function Filter
open scoped ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An injective smooth map of an open set with bijective differentials has an open image and a
smooth inverse. -/
theorem contDiffOn_invFunOn_of_bijective_fderiv {f : E → E} {G : Set E} (hG : IsOpen G)
    (hf : ContDiffOn ℝ ∞ f G) (hinj : InjOn f G) (hder : ∀ x ∈ G, Bijective (fderiv ℝ f x)) :
    IsOpen (f '' G) ∧ ContDiffOn ℝ ∞ (invFunOn f G) (f '' G) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have key : ∀ x ∈ G, f '' G ∈ 𝓝 (f x) ∧ ContDiffAt ℝ ∞ (invFunOn f G) (f x) := by
    intro x hx
    have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hG.mem_nhds hx)
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    let f' : E ≃L[ℝ] E :=
      (LinearEquiv.ofBijective (fderiv ℝ f x : E →ₗ[ℝ] E) (hder x hx)).toContinuousLinearEquiv
    have hf' : HasFDerivAt f (f' : E →L[ℝ] E) x := (hfx.differentiableAt hn).hasFDerivAt
    have hr : ∀ᶠ z in 𝓝 (f x), f (hfx.localInverse hf' hn z) = z :=
      (hfx.hasStrictFDerivAt' hf' hn).eventually_right_inverse
    have hmem : ∀ᶠ z in 𝓝 (f x), hfx.localInverse hf' hn z ∈ G := by
      have hl : hfx.localInverse hf' hn (f x) = x := hfx.localInverse_apply_image hf' hn
      exact (hfx.to_localInverse hf' hn).continuousAt.preimage_mem_nhds
        (hG.mem_nhds (by rw [hl]; exact hx))
    refine ⟨?_, (hfx.to_localInverse hf' hn).congr_of_eventuallyEq ?_⟩
    · filter_upwards [hr, hmem] with z hz hzG using ⟨_, hzG, hz⟩
    · filter_upwards [hr, hmem] with z hz hzG
      have h : z ∈ f '' G := ⟨_, hzG, hz⟩
      exact hinj (invFunOn_mem h) hzG ((invFunOn_eq h).trans hz.symm)
  refine ⟨isOpen_iff_mem_nhds.2 ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (key x hx).1
  · rintro _ ⟨x, hx, rfl⟩
    exact (key x hx).2.contDiffWithinAt

namespace IsSupportedFamily

/-- **Conjugation** of a supported family by an injective local diffeomorphism. -/
theorem exists_conj {φ : E → E} {G : Set E} {Θ : ℝ → E → E} (h : IsSupportedFamily G Θ)
    (hG : IsOpen G) (hφ : ContDiffOn ℝ ∞ φ G) (hinj : InjOn φ G)
    (hder : ∀ x ∈ G, Bijective (fderiv ℝ φ x)) :
    ∃ R : ℝ → E → E, IsSupportedFamily (φ '' G) R ∧
      ∀ t, ∀ y ∈ G, R t (φ y) = φ (Θ t y) := by
  classical
  obtain ⟨hopen, hψ⟩ := contDiffOn_invFunOn_of_bijective_fderiv hG hφ hinj hder
  obtain ⟨-, h0, -, C, hC, hCG, hid⟩ := id h
  obtain ⟨Θ', hΘ', hinv⟩ := h.exists_inverse
  let conj : (ℝ → E → E) → ℝ → E → E := fun F t z =>
    if z ∈ φ '' G then φ (F t (invFunOn φ G z)) else z
  have hCc : IsClosed (φ '' C) := (hC.image_of_continuousOn (hφ.continuousOn.mono hCG)).isClosed
  have hψφ : ∀ y ∈ G, invFunOn φ G (φ y) = y := fun y hy =>
    hinj (invFunOn_mem (mem_image_of_mem φ hy)) hy (invFunOn_eq (mem_image_of_mem φ hy))
  have hout : ∀ F : ℝ → E → E, (∀ t, ∀ y ∉ C, F t y = y) → ∀ t, ∀ z ∉ φ '' C, conj F t z = z := by
    intro F hF t z hz
    by_cases hzG : z ∈ φ '' G
    · obtain ⟨y, hy, rfl⟩ := hzG
      simp only [conj, if_pos (mem_image_of_mem φ hy), hψφ y hy,
        hF t y fun hyC => hz (mem_image_of_mem φ hyC)]
    · simp only [conj, if_neg hzG]
  have hsmooth : ∀ F : ℝ → E → E, ContDiff ℝ ∞ (uncurry F) → (∀ t, MapsTo (F t) G G) →
      (∀ t, ∀ y ∉ C, F t y = y) → ContDiff ℝ ∞ (uncurry (conj F)) := by
    intro F hF hFG hFC
    rw [contDiff_iff_contDiffAt]
    rintro ⟨t, z⟩
    by_cases hz : z ∈ φ '' G
    · have hψz : ContDiffAt ℝ ∞ (fun q : ℝ × E => invFunOn φ G q.2) (t, z) :=
        ContDiffAt.comp (g := invFunOn φ G) (t, z) (hψ.contDiffAt (hopen.mem_nhds hz))
          contDiffAt_snd
      have hF' : ContDiffAt ℝ ∞ (fun q : ℝ × E => F q.1 (invFunOn φ G q.2)) (t, z) :=
        hF.contDiffAt.comp _ (contDiffAt_fst.prodMk hψz)
      refine (ContDiffAt.comp (g := φ) (f := fun q : ℝ × E => F q.1 (invFunOn φ G q.2)) (t, z)
        (hφ.contDiffAt (hG.mem_nhds (hFG t (invFunOn_mem hz)))) hF').congr_of_eventuallyEq ?_
      filter_upwards [(hopen.preimage continuous_snd).mem_nhds hz] with q hq
      simp only [uncurry, conj, Function.comp_apply, if_pos (show q.2 ∈ φ '' G from hq)]
    · have hzC : z ∉ φ '' C := fun hzC => hz (image_mono hCG hzC)
      refine contDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(hCc.isOpen_compl.preimage continuous_snd).mem_nhds hzC] with q hq
      exact hout F hFC q.1 q.2 hq
  have hid' : ∀ t, ∀ y ∉ C, Θ' t y = y := fun t y hy => by
    simpa [hid t y hy] using (hinv t y).1
  have hcancel : ∀ F F' : ℝ → E → E, (∀ t, MapsTo (F t) G G) → (∀ t y, F' t (F t y) = y) →
      ∀ t z, conj F' t (conj F t z) = z := by
    intro F F' hFG hFF t z
    by_cases hz : z ∈ φ '' G
    · obtain ⟨y, hy, rfl⟩ := hz
      simp only [conj, if_pos (mem_image_of_mem φ hy), hψφ y hy,
        if_pos (mem_image_of_mem φ (hFG t hy)), hψφ _ (hFG t hy), hFF]
    · simp only [conj, if_neg hz]
  refine ⟨conj Θ, ⟨hsmooth Θ h.1 h.mapsTo hid, fun z => ?_, ⟨conj Θ',
    hsmooth Θ' hΘ'.1 hΘ'.mapsTo hid', fun t z =>
      ⟨hcancel Θ Θ' h.mapsTo (fun t y => (hinv t y).1) t z,
        hcancel Θ' Θ hΘ'.mapsTo (fun t y => (hinv t y).2) t z⟩⟩,
    φ '' C, hC.image_of_continuousOn (hφ.continuousOn.mono hCG), image_mono hCG,
    hout Θ hid⟩, fun t y hy => ?_⟩
  · by_cases hz : z ∈ φ '' G
    · simp only [conj, if_pos hz, h0, invFunOn_eq hz]
    · simp only [conj, if_neg hz]
  · simp only [conj, if_pos (mem_image_of_mem φ hy), hψφ y hy]

end IsSupportedFamily

end Manifold
