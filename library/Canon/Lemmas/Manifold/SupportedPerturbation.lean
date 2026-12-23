/-
Small compactly supported perturbations of the identity as supported families.
-/
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Lemmas.PlaneIsotopy.Bijective
import Canon.Lemmas.PlaneIsotopy.Linearize
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Small supported perturbations of the identity

Let `G q`, for `q` in a normed space, be a smooth family of maps of a finite-dimensional space
which vanish outside one compact subset of an open set `O`, with `G 0 = 0`.  Along every smooth
path of small parameters from `0` the maps `x ↦ x + G q x` are a family of diffeomorphisms
supported in `O`.

## Main results

* `Manifold.isSupportedFamily_add`, `Manifold.exists_forall_isSupportedFamily_add`.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [FiniteDimensional ℝ E] in
/-- The differentials in `x` of maps `G q` which vanish outside a compact set and for `q = 0`
everywhere are small for small `q`. -/
theorem eventually_nnnorm_fderiv_le {G : P → E → E} (hG : ContDiff ℝ ∞ (uncurry G))
    (h0 : ∀ x, G 0 x = 0) {C : Set E} (hC : IsCompact C) (hG0 : ∀ q, ∀ x ∉ C, G q x = 0)
    {η : ℝ≥0} (hη : 0 < η) : ∀ᶠ q in 𝓝 0, ∀ x, ‖fderiv ℝ (G q) x‖₊ ≤ η := by
  have hcd : Continuous fun z : P × E => fderiv ℝ (G z.1) z.2 :=
    (ContDiff.fderiv (f := fun z : P × E => G z.1) (g := fun z : P × E => z.2) (n := 0) (m := 1)
      ((hG.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).of_le (by simp)) contDiff_snd
      (by norm_num)).continuous
  have key : ∀ᶠ q in 𝓝 (0 : P), ∀ x ∈ C, ‖fderiv ℝ (G q) x‖₊ < η :=
    hC.eventually_forall_of_forall_eventually fun x _ => by
      refine (isOpen_lt hcd.nnnorm continuous_const).mem_nhds (?_ : ‖fderiv ℝ (G 0) x‖₊ < η)
      rw [show G 0 = fun _ => 0 from funext h0]
      simpa using hη
  filter_upwards [key] with q hq x
  by_cases hx : x ∈ C
  · exact (hq x hx).le
  · have he : G q =ᶠ[𝓝 x] fun _ => (0 : E) :=
      Filter.eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hG0 q y hy
    rw [he.fderiv_eq]
    simp

/-- **Perturbations with small differential.**  A smooth family of maps which starts at zero,
vanishes outside a compact subset of `O` and has differentials of norm at most a half gives, added
to the identity, a supported family. -/
theorem isSupportedFamily_add {O : Set E} {g : ℝ → E → E} (hg : ContDiff ℝ ∞ (uncurry g))
    (h0 : ∀ x, g 0 x = 0) {C : Set E} (hC : IsCompact C) (hCO : C ⊆ O)
    (hg0 : ∀ t, ∀ x ∉ C, g t x = 0) (hs : ∀ t x, ‖fderiv ℝ (g t) x‖₊ ≤ 1 / 2) :
    IsSupportedFamily O fun t x => x + g t x := by
  have hcomplete : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hhalf : (1 / 2 : ℝ≥0) < 1 := by
    rw [← NNReal.coe_lt_coe]
    norm_num
  have hgs : ∀ t, ContDiff ℝ ∞ (g t) := fun t => hg.comp (contDiff_const.prodMk contDiff_id)
  have hh : ContDiff ℝ ∞ fun p : ℝ × E => p.2 + g p.1 p.2 := contDiff_snd.add hg
  have hbij : ∀ t, Bijective fun x => x + g t x := fun t => by
    obtain ⟨J, -, hl, hr⟩ :=
      IsotopyExtension.exists_contDiff_inverse_id_add (by simp) (hgs t) hhalf (hs t)
    exact bijective_iff_has_inverse.2 ⟨J, hl, hr⟩
  have hequiv : ∀ t x, ∃ f' : E ≃L[ℝ] E,
      HasFDerivAt (fun y => y + g t y) (f' : E →L[ℝ] E) x := fun t x =>
    PlaneIsotopy.exists_equiv_hasFDerivAt_id_add hhalf
      (lipschitzWith_of_nnnorm_fderiv_le ((hgs t).differentiable (by simp)) (hs t))
      ((hgs t).differentiable (by simp)) x
  obtain ⟨Φ, hΦ⟩ := PlaneIsotopy.exists_isotopy_of_bijective hh hbij hequiv
  let inv : ℝ → E → E := fun t x => (Φ.symm (t, x)).2
  have hinv : ContDiff ℝ ∞ (uncurry inv) := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun q => (Φ.symm q).2 :=
      contMDiff_snd.comp Φ.symm.contMDiff
    have h : ∀ k : ℝ × E → E, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ k →
        ContDiff ℝ ∞ k := fun k hk => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hk
      exact hk.contDiff
    exact h _ h1
  have hl : ∀ t x, inv t (x + g t x) = x := fun t x => by
    simp only [inv, ← hΦ, Diffeomorph.symm_apply_apply]
  refine ⟨hh, fun x => by simp [h0], ⟨inv, hinv, fun t x => ⟨hl t x, ?_⟩⟩, C, hC, hCO,
    fun t x hx => by simp [hg0 _ x hx]⟩
  obtain ⟨z, hz⟩ := (hbij t).2 x
  simp only at hz
  show inv t x + g t (inv t x) = x
  rw [← hz, hl, hz]

/-- **Small perturbations.**  Along small parameters starting at `0` the perturbations of the
identity form a supported family. -/
theorem exists_forall_isSupportedFamily_add {O : Set E} {G : P → E → E}
    (hG : ContDiff ℝ ∞ (uncurry G)) (h0 : ∀ x, G 0 x = 0) {C : Set E} (hC : IsCompact C)
    (hCO : C ⊆ O) (hG0 : ∀ q, ∀ x ∉ C, G q x = 0) :
    ∃ δ > (0 : ℝ), ∀ σ : ℝ → P, ContDiff ℝ ∞ σ → σ 0 = 0 → (∀ t, ‖σ t‖ < δ) →
      IsSupportedFamily O fun t x => x + G (σ t) x := by
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.1
    (eventually_nnnorm_fderiv_le hG h0 hC hG0 (η := 1 / 2) (by norm_num))
  exact ⟨δ, hδ, fun σ hσ hσ0 hσδ => isSupportedFamily_add
    (hG.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd)) (fun x => by simp [hσ0, h0]) hC hCO
    (fun t x hx => hG0 _ x hx) fun t => hsmall (by simpa using hσδ t)⟩

end Manifold

end
