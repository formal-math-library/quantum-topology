import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CompactIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Pushing isotopies of a vector space through a parametrisation

A parametrisation is a local diffeomorphism from a vector space, such as a chart or a band. A
family of diffeomorphisms of the vector space that respects the fibres of the parametrisation and
moves nothing outside a set with compact image gives an isotopy of the manifold inside that
image.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {e : P → F} {C : Set P}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace F] in
/-- The pushed map read in the parametrisation is the given map. -/
theorem extendById_apply_of_compatible {φ : ℝ → P → P}
    (hc : ∀ t a b, e a = e b → e (φ t a) = e (φ t b))
    (t : ℝ) (q : P) : extendById e (φ t) (e q) = e (φ t q) :=
  (show FactorsThrough (e ∘ φ t) e from fun a b h => hc t a b h).extend_apply _ q

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace F] in
/-- The pushed map moves no point outside the parametrisation. -/
theorem extendById_of_notMem_range {φ : ℝ → P → P} {x : F} (hx : x ∉ range e) (t : ℝ) :
    extendById e (φ t) x = x :=
  extend_apply' _ _ _ hx

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace F] in
/-- The pushed map moves no point outside the image of the support. -/
theorem extendById_of_notMem_image {φ : ℝ → P → P}
    (hc : ∀ t a b, e a = e b → e (φ t a) = e (φ t b)) (hC : ∀ t, ∀ q ∉ C, φ t q = q) {x : F}
    (hx : x ∉ e '' C) (t : ℝ) : extendById e (φ t) x = x := by
  by_cases hr : x ∈ range e
  · obtain ⟨q, rfl⟩ := hr
    rw [extendById_apply_of_compatible hc, hC t q fun hq => hx ⟨q, hq, rfl⟩]
  · exact extendById_of_notMem_range hr t

variable [T2Space F] (he : IsLocalDiffeomorph 𝓘(ℝ, P) I ∞ e) (hK : IsCompact (e '' C))

include he hK in
/-- The pushed family is smooth in time and space together. -/
theorem contMDiff_extendById_of_compatible {φ : ℝ → P → P}
    (hφ : ContDiff ℝ ∞ fun p : ℝ × P => φ p.1 p.2)
    (hc : ∀ t a b, e a = e b → e (φ t a) = e (φ t b)) (hC : ∀ t, ∀ q ∉ C, φ t q = q) :
    ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × F => extendById e (φ p.1) p.2 := by
  rintro ⟨t, x⟩
  by_cases hx : x ∈ range e
  · obtain ⟨q, rfl⟩ := hx
    have hs : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, ℝ × P) ∞
        (fun p : ℝ × F => (p.1, (he q).localInverse p.2)) (t, e q) :=
      contMDiffAt_fst.prodMk_space
        ((he q).localInverse_contMDiffAt.comp (t, e q) contMDiffAt_snd)
    refine ((he.contMDiff.contMDiffAt.comp _
      (hφ.contMDiff.contMDiffAt.comp (t, e q) hs)).congr_of_eventuallyEq ?_)
    filter_upwards [(continuous_snd.tendsto (t, e q)).eventually
      (((he q).localInverse.open_source).mem_nhds (he q).localInverse_mem_source)] with p hp
    change extendById e (φ p.1) p.2 = e (φ p.1 ((he q).localInverse p.2))
    conv_lhs => rw [← (he q).localInverse_right_inv hp]
    exact extendById_apply_of_compatible hc _ _
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto (t, x)).eventually
      (hK.isClosed.isOpen_compl.mem_nhds (x := x) fun h => hx (image_subset_range e C h))] with p hp
    exact extendById_of_notMem_image hc hC hp _

include he hK in
/-- A family of diffeomorphisms of the parameters starting at the identity, respecting the fibres
and supported in `C`, pushes to an isotopy supported in the image of `C`. -/
theorem isIsotopicToIdIn_extendById {φ ψ : ℝ → P → P}
    (hφ : ContDiff ℝ ∞ fun p : ℝ × P => φ p.1 p.2) (hψ : ContDiff ℝ ∞ fun p : ℝ × P => ψ p.1 p.2)
    (hψφ : ∀ t q, ψ t (φ t q) = q) (hφψ : ∀ t q, φ t (ψ t q) = q) (h0 : ∀ q, φ 0 q = q)
    (hcφ : ∀ t a b, e a = e b → e (φ t a) = e (φ t b))
    (hcψ : ∀ t a b, e a = e b → e (ψ t a) = e (ψ t b))
    (hC : ∀ t, ∀ q ∉ C, φ t q = q) {U : Set F} (hU : e '' C ⊆ U) :
    IsIsotopicToIdIn I U (extendById e (φ 1)) := by
  have hC' : ∀ t, ∀ q ∉ C, ψ t q = q := fun t q hq => by
    conv_lhs => rw [← hC t q hq]
    exact hψφ t q
  have hinv : ∀ {α β : ℝ → P → P}, (∀ t q, α t (β t q) = q) →
      (∀ t a b, e a = e b → e (α t a) = e (α t b)) → (∀ t a b, e a = e b → e (β t a) = e (β t b)) →
      ∀ t x, extendById e (α t) (extendById e (β t) x) = x := by
    intro α β h hα hβ t x
    by_cases hx : x ∈ range e
    · obtain ⟨q, rfl⟩ := hx
      rw [extendById_apply_of_compatible hβ, extendById_apply_of_compatible hα, h]
    · rw [extendById_of_notMem_range hx, extendById_of_notMem_range hx]
  have hsm := contMDiff_extendById_of_compatible he hK hφ hcφ hC
  have hsm' := contMDiff_extendById_of_compatible he hK hψ hcψ hC'
  let Φ : ℝ → (F ≃ₘ⟮I, I⟯ F) := fun t =>
    { toFun := extendById e (φ t)
      invFun := extendById e (ψ t)
      left_inv := hinv hψφ hcψ hcφ t
      right_inv := hinv hφψ hcφ hcψ t
      contMDiff_toFun := hsm.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hsm'.comp (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨Φ, hsm, hsm', fun x => ?_, rfl, e '' C, hK, hU,
    fun t x hx => extendById_of_notMem_image hcφ hC hx t⟩
  change extendById e (φ 0) x = x
  by_cases hx : x ∈ range e
  · obtain ⟨q, rfl⟩ := hx
    rw [extendById_apply_of_compatible hcφ, h0]
  · exact extendById_of_notMem_range hx 0

end Canon
