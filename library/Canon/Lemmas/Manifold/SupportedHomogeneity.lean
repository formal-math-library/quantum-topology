/-
Homogeneity of connected open subsets of a finite-dimensional real vector space.
-/
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.Analysis.BumpTranslation
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Homogeneity of connected open sets of a vector space

Milnor's homogeneity lemma: any two points of a connected open set of a finite-dimensional real
normed space are exchanged by the last member of a smooth family of diffeomorphisms of the space
which starts at the identity and moves points only inside one compact subset of the open set.

Nearby points are exchanged by the translation of a small ball cut off by a bump function; the
set of points that can be reached is then open and closed in the open set.

## Main results

* `Manifold.exists_isSupportedFamily_apply_eq`: the lemma for supported families of maps.
* `Manifold.exists_supported_isotopy_apply_eq`: the lemma for families of diffeomorphisms.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set E}

/-- A point of an open set is carried to every point near it by a family supported in the set. -/
theorem eventually_exists_isSupportedFamily_apply_eq (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, ∃ Θ, IsSupportedFamily U Θ ∧ Θ 1 x = y := by
  obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  obtain ⟨ε, T, hε, hT, hT', hfix, htr, h0⟩ :=
    BumpTranslation.exists_family x (r := R / 2) (half_pos hR)
  filter_upwards [closedBall_mem_nhds x hε] with y hy
  refine ⟨fun t z => T (t • (y - x)) z, ⟨?_, fun z => by simp [h0], ⟨fun t z =>
    (T (t • (y - x))).symm z, ?_, fun t z => ⟨(T _).symm_apply_apply z,
      (T _).apply_symm_apply z⟩⟩, closedBall x R, isCompact_closedBall x R, hRU,
    fun t z hz => hfix _ z fun hz' => hz ?_⟩, ?_⟩
  · exact hT.comp ((contDiff_fst.smul contDiff_const).prodMk contDiff_snd)
  · exact hT'.comp ((contDiff_fst.smul contDiff_const).prodMk contDiff_snd)
  · have : 2 * (R / 2) = R := by ring
    rw [this] at hz'
    exact ball_subset_closedBall hz'
  · have hv : ‖(1 : ℝ) • (y - x)‖ ≤ ε := by
      simpa [one_smul, ← dist_eq_norm] using hy
    simp [htr _ (by simpa using hv) x (mem_closedBall_self (half_pos hR).le)]

/-- **Homogeneity lemma.** Any two points of a connected open set of a finite-dimensional real
normed space are exchanged by a supported family. -/
theorem exists_isSupportedFamily_apply_eq (hU : IsOpen U) (hc : IsPreconnected U) {x y : E}
    (hx : x ∈ U) (hy : y ∈ U) : ∃ Θ, IsSupportedFamily U Θ ∧ Θ 1 x = y := by
  refine hc.induction₂' (fun a b => ∃ Θ, IsSupportedFamily U Θ ∧ Θ 1 a = b) (fun a ha => ?_)
    (fun a b c _ _ _ ⟨Θ, hΘ, hab⟩ ⟨Θ', hΘ', hbc⟩ =>
      ⟨fun t z => Θ' t (Θ t z), hΘ'.comp hΘ, by simp only [hab, hbc]⟩) hx hy
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (eventually_exists_isSupportedFamily_apply_eq hU ha)] with b hb
  obtain ⟨Θ, hΘ, rfl⟩ := hb
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  exact ⟨⟨Θ, hΘ, rfl⟩, Θ', hΘ', (hinv 1 a).1⟩

/-- **Homogeneity lemma**, for diffeomorphisms: a connected open set contains a compact set such
that a smooth family of diffeomorphisms, with smooth inverse family, starting at the identity and
fixing every point outside the compact set, ends in one exchanging two given points. -/
theorem exists_supported_isotopy_apply_eq (hU : IsOpen U) (hc : IsPreconnected U) {x y : E}
    (hx : x ∈ U) (hy : y ∈ U) :
    ∃ ψ : ℝ → E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × E => ψ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × E => (ψ p.1).symm p.2) ∧
      ψ 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ ∧ ψ 1 x = y ∧
      ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ t, ∀ z ∉ K, ψ t z = z := by
  obtain ⟨Θ, ⟨h1, h2, ⟨Θ', h3, h4⟩, K, hK, hKU, hid⟩, hxy⟩ :=
    exists_isSupportedFamily_apply_eq hU hc hx hy
  have hs : ∀ t, ContDiff ℝ ∞ (Θ t) := fun t => h1.comp (contDiff_const.prodMk contDiff_id)
  have hs' : ∀ t, ContDiff ℝ ∞ (Θ' t) := fun t => h3.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun t =>
    { toFun := Θ t
      invFun := Θ' t
      left_inv := fun z => (h4 t z).1
      right_inv := fun z => (h4 t z).2
      contMDiff_toFun := (hs t).contMDiff
      contMDiff_invFun := (hs' t).contMDiff }, ?_, ?_, ?_, hxy, K, hK, hKU, hid⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h1.contMDiff
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h3.contMDiff
  · exact Diffeomorph.ext h2

end Manifold
