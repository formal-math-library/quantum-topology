/-
The functions with simple poles on stable curves of one genus have one dimension.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarIndependence
import Canon.Lemmas.StableMappingClass.Moduli.Covers.SharpSeries
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Dimension
import Canon.Lemmas.StableMappingClass.Moduli.Basic.NodalCurve

/-!
# The dimension on stable curves

On a stable curve of genus `g` the functions with simple poles at `N` points form a space of
dimension at least `N + 1 - g`, with equality when each component has many of the points.  So the
dimension on a curve with many poles on each component bounds from below that on any stable curve
of the same genus with as many poles, as the perturbation of functions asks.

## Main results

* `StableMappingClass.Moduli.le_finrank_polarFunctions_add_genus`.
* `StableMappingClass.Moduli.finrank_polarFunctions_add_genus`.
* `StableMappingClass.Moduli.finrank_polarFunctions_le`.
-/

open Set Module

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {ι : Type*} [Fintype ι]

/-- **The Riemann inequality on a stable curve.** -/
theorem le_finrank_polarFunctions_add_genus (D : StableNodalCurve g n)
    {q : ι → D.carrier} (hq : Function.Injective q) :
    Fintype.card ι + 1 ≤ finrank ℂ (polarFunctions D.node q) + g := by
  have := D.compactSpace
  have h := le_finrank_polarFunctions (node := D.node) hq
  rw [finrank_holomorphicOneForms_eq_finsum_genus, Fintype.card_fin] at h
  have := D.genus_eq
  omega

/-- **The dimension on a stable curve with many poles on each component.** -/
theorem finrank_polarFunctions_add_genus (C : StableNodalCurve g n)
    {p : ι → C.carrier} (hp : Function.Injective p) (hpb : ∀ j, p j ∉ C.branchSet)
    (hmany : ∀ x, 2 * finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) + 1 + 2 * C.nodes ≤
      (range p ∩ connectedComponent x).ncard) :
    finrank ℂ (polarFunctions C.node p) + g = Fintype.card ι + 1 := by
  have := C.compactSpace
  have h := finrank_polarFunctions_eq_of_hasSharpSeries (node := C.node) hasSharpSeries hp
    C.injective_branch
    (fun k => ⟨fun ⟨j, hj⟩ => hpb j (hj ▸ Or.inl ⟨k, rfl⟩),
      fun ⟨j, hj⟩ => hpb j (hj ▸ Or.inr ⟨k, rfl⟩)⟩)
    (fun x => by
      rw [Fintype.card_fin]
      exact_mod_cast hmany x)
  rw [finrank_holomorphicOneForms_eq_finsum_genus, Fintype.card_fin] at h
  have := C.genus_eq
  omega

/-- **Comparison.**  A stable curve with many poles on each component has no more functions with
simple poles there than any stable curve of the same genus with as many poles. -/
theorem finrank_polarFunctions_le {m : ℕ} (C : StableNodalCurve g n) (D : StableNodalCurve g m)
    {p : ι → C.carrier} (hp : Function.Injective p) (hpb : ∀ j, p j ∉ C.branchSet)
    (hmany : ∀ x, 2 * finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) + 1 + 2 * C.nodes ≤
      (range p ∩ connectedComponent x).ncard)
    {q : ι → D.carrier} (hq : Function.Injective q) :
    finrank ℂ (polarFunctions C.node p) ≤ finrank ℂ (polarFunctions D.node q) := by
  have := finrank_polarFunctions_add_genus C hp hpb hmany
  have := le_finrank_polarFunctions_add_genus D hq
  omega

end StableMappingClass.Moduli
