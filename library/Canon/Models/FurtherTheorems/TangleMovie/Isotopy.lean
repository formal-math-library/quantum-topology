/-
Isotopy of tangle cobordisms relative to the boundary is an equivalence relation.
-/
import Canon.FurtherTheorems.TangleMovie
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.SingularHomology.EulerAdditivity

/-!
# Isotopies of tangle cobordisms

Isotopy relative to the boundary is an equivalence relation on the cobordisms between two tangles.
Isotopic cobordisms have one boundary and homeomorphic surfaces.

## Main results

* `FurtherTheorems.TangleMovie.TangleCobordism.IsotopicB.refl`, `symm`, `trans`.
* `FurtherTheorems.TangleMovie.TangleCobordism.IsotopicB.boundary_eq`.
* `FurtherTheorems.TangleMovie.TangleCobordism.IsotopicB.eulerCharacteristic_eq`.
-/

open Set
open scoped Manifold ContDiff Topology

namespace FurtherTheorems.TangleMovie

/-- If a diffeomorphism maps a surface with a field of pairs of forms onto a second one, and
positive parametrizations to positive ones, then so does its inverse. -/
theorem isPositiveChart_symm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S S' : Set E} {c c' : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} (Ψ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)
    (himg : Ψ '' S = S')
    (hch : ∀ V φ, Knot.IsPositiveChart S c V φ → Knot.IsPositiveChart S' c' V (Ψ ∘ φ))
    (hS : ∀ p ∈ S, ∃ V φ, Knot.IsPositiveChart S c V φ ∧ p ∈ φ '' V)
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E} (hφ : Knot.IsPositiveChart S' c' V φ) :
    Knot.IsPositiveChart S c V (Ψ.symm ∘ φ) := by
  have hΨ : ContDiff ℝ ∞ Ψ := Ψ.contMDiff.contDiff
  have hΨs : ContDiff ℝ ∞ Ψ.symm := Ψ.symm.contMDiff.contDiff
  refine ⟨hφ.isOpen, hΨs.comp_contDiffOn hφ.contDiffOn, Ψ.symm.injective.comp_injOn hφ.injOn,
    fun V' hV' hV'o => ?_, fun q hq => ?_⟩
  · obtain ⟨U, hU, hVU⟩ := hφ.exists_isOpen_image hV' hV'o
    refine ⟨Ψ ⁻¹' U, hU.preimage Ψ.continuous, ?_⟩
    rw [image_comp, hVU, ← himg]
    ext p
    constructor
    · rintro ⟨_, ⟨⟨s, hs, rfl⟩, hsU⟩, rfl⟩
      rw [Diffeomorph.symm_apply_apply]
      exact ⟨hs, hsU⟩
    · rintro ⟨hp, hpU⟩
      exact ⟨Ψ p, ⟨⟨p, hp, rfl⟩, hpU⟩, Ψ.symm_apply_apply p⟩
  · obtain ⟨p, hp, hpq⟩ : φ q ∈ Ψ '' S := himg ▸ hφ.mapsTo hq
    obtain ⟨W, χ, hχ, r, hr, rfl⟩ := hS p hp
    obtain ⟨a, b, c₀, d, hdet, h1, h2⟩ :=
      hφ.exists_fderiv_eq (hch W χ hχ) hq hr (show φ q = (Ψ ∘ χ) r from hpq.symm)
    have hinv : ∀ z, fderiv ℝ Ψ.symm (φ q) (fderiv ℝ (Ψ ∘ χ) r z) = fderiv ℝ χ r z := by
      intro z
      have h3 : HasFDerivAt Ψ.symm (fderiv ℝ Ψ.symm (φ q)) ((Ψ ∘ χ) r) := by
        rw [show (Ψ ∘ χ) r = φ q from hpq]
        exact (hΨs.differentiable (by simp) _).hasFDerivAt
      have h4 := h3.comp r ((hch W χ hχ).differentiableAt hr).hasFDerivAt
      rw [← Function.comp_assoc, show ⇑Ψ.symm ∘ ⇑Ψ = id from funext Ψ.symm_apply_apply,
        Function.id_comp] at h4
      exact (DFunLike.congr_fun h4.fderiv z).symm
    have hcomp : fderiv ℝ (Ψ.symm ∘ φ) q = (fderiv ℝ Ψ.symm (φ q)).comp (fderiv ℝ φ q) :=
      fderiv_comp q (hΨs.differentiable (by simp) _) (hφ.differentiableAt hq)
    have hpt : (Ψ.symm ∘ φ) q = χ r := by
      rw [Function.comp_apply, ← hpq, Diffeomorph.symm_apply_apply]
    have hpos := hχ.wedge_pos hr
    rw [hpt, hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, h2]
    simp only [map_add, map_smul, hinv, Knot.wedge, smul_eq_mul] at hpos ⊢
    nlinarith [mul_pos hdet hpos]

namespace TangleCobordism

variable {k l k' l' : ℕ} {T₀ : TangleB k l} {T₁ : TangleB k' l'} {S S' S'' : TangleCobordism T₀ T₁}

namespace IsotopicB

/-- Every cobordism is isotopic to itself. -/
theorem refl (S : TangleCobordism T₀ T₁) : S.IsotopicB S :=
  ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl, image_id _,
    fun _ _ h => h⟩

/-- Isotopy of cobordisms is symmetric. -/
theorem symm (h : S.IsotopicB S') : S'.IsotopicB S := by
  obtain ⟨ψ, hsm, h0, hfix, himg, hch⟩ := h
  have hfix' : ∀ p ∉ TangleB.openBox T₀.width T₀.height ×ˢ Ioo (0 : ℝ) 1, (ψ 1).symm p = p := by
    intro p hp
    have h1 := congrArg (ψ 1).symm (hfix 1 p hp)
    rw [Diffeomorph.symm_apply_apply] at h1
    exact h1.symm
  have hone : ⇑((ψ 1).symm.trans (ψ (1 - 1))) = (ψ 1).symm := by
    funext p
    show ψ (1 - 1) ((ψ 1).symm p) = _
    rw [sub_self, h0]
  refine ⟨fun u => (ψ 1).symm.trans (ψ (1 - u)), ?_, fun p => ?_, fun u p hp => ?_, ?_,
    fun V φ hφ => ?_⟩
  · show ContDiff ℝ ∞ fun p : ℝ × ((ℝ × ℝ × ℝ) × ℝ) => ψ (1 - p.1) ((ψ 1).symm p.2)
    exact hsm.comp ((contDiff_const.sub contDiff_fst).prodMk
      ((ψ 1).symm.contMDiff.contDiff.comp contDiff_snd))
  · show ψ (1 - 0) ((ψ 1).symm p) = p
    rw [sub_zero, Diffeomorph.apply_symm_apply]
  · show ψ (1 - u) ((ψ 1).symm p) = p
    rw [hfix' p hp, hfix _ p hp]
  · rw [hone, ← himg, image_image]
    simp
  · rw [hone]
    exact isPositiveChart_symm_comp (ψ 1) himg hch S.exists_chart' hφ

/-- Isotopy of cobordisms is transitive. -/
theorem trans (h : S.IsotopicB S') (h' : S'.IsotopicB S'') : S.IsotopicB S'' := by
  obtain ⟨ψ, hsm, h0, hfix, himg, hch⟩ := h
  obtain ⟨χ, hsm', h0', hfix', himg', hch'⟩ := h'
  refine ⟨fun u => (ψ u).trans (χ u), hsm'.comp (contDiff_fst.prodMk hsm), fun p => ?_,
    fun u p hp => ?_, ?_, fun V φ hφ => hch' V _ (hch V φ hφ)⟩
  · show χ 0 (ψ 0 p) = p
    rw [h0, h0']
  · show χ u (ψ u p) = p
    rw [hfix u p hp, hfix' u p hp]
  · rw [← himg', ← himg, image_image]
    rfl

/-- Isotopic cobordisms have the same boundary. -/
theorem boundary_eq (h : S.IsotopicB S') : S.boundary = S'.boundary := by
  have key : ∀ {S S' : TangleCobordism T₀ T₁}, S.IsotopicB S' → S.boundary ⊆ S'.boundary := by
    rintro S S' ⟨ψ, -, -, hfix, himg, -⟩ p ⟨⟨hp, hbox⟩, hn⟩
    refine ⟨⟨?_, hbox⟩, hn⟩
    rw [← himg]
    exact ⟨p, hp, hfix 1 p hn⟩
  exact (key h).antisymm (key h.symm)

/-- Isotopic cobordisms have homeomorphic surfaces. -/
theorem nonempty_homeomorph (h : S.IsotopicB S') : Nonempty (S.surface ≃ₜ S'.surface) := by
  obtain ⟨ψ, -, -, hfix, himg, -⟩ := h
  have hB : TangleB.openBox T₀.width T₀.height ×ˢ Ioo (0 : ℝ) 1 ⊆
      closure (TangleB.openBox T₀.width T₀.height) ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioo_subset_Icc_self
  have hmem : ∀ p, ψ 1 p ∈ closure (TangleB.openBox T₀.width T₀.height) ×ˢ Icc (0 : ℝ) 1 ↔
      p ∈ closure (TangleB.openBox T₀.width T₀.height) ×ˢ Icc (0 : ℝ) 1 := by
    intro p
    by_cases hp : p ∈ TangleB.openBox T₀.width T₀.height ×ˢ Ioo (0 : ℝ) 1
    · have h1 : ψ 1 p ∈ TangleB.openBox T₀.width T₀.height ×ˢ Ioo (0 : ℝ) 1 := by
        by_contra hcon
        have h2 : ψ 1 p = p := (ψ 1).injective (hfix 1 _ hcon)
        exact hcon (by rwa [h2])
      exact ⟨fun _ => hB hp, fun _ => hB h1⟩
    · rw [hfix 1 p hp]
  have himage : ψ 1 '' S.surface = S'.surface := by
    ext p
    constructor
    · rintro ⟨q, ⟨hq, hbox⟩, rfl⟩
      exact ⟨himg ▸ mem_image_of_mem _ hq, (hmem q).2 hbox⟩
    · rintro ⟨hp, hbox⟩
      rw [← himg] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact ⟨q, ⟨hq, (hmem q).1 hbox⟩, rfl⟩
  exact ⟨((ψ 1).toHomeomorph.image S.surface).trans (Homeomorph.setCongr himage)⟩

/-- Isotopic cobordisms have surfaces of one Euler characteristic. -/
theorem eulerCharacteristic_eq (h : S.IsotopicB S') :
    AlgebraicTopology.eulerCharacteristic S.surface =
      AlgebraicTopology.eulerCharacteristic S'.surface :=
  h.nonempty_homeomorph.elim fun e =>
    AlgebraicTopology.eulerCharacteristic_eq_of_homotopyEquiv e.toHomotopyEquiv

end IsotopicB

end TangleCobordism

end FurtherTheorems.TangleMovie
