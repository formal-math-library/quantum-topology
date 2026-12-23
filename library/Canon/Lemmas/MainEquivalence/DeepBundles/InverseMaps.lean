import Canon.Lemmas.AffineGroup.Torsor.HomInjective
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.FrameLocus
import Canon.Lemmas.MainEquivalence.Reduced.LeviReduction
import Canon.Lemmas.MainEquivalence.Regular.ChartFunctions

/-!
# Families of bundles over isomorphic algebras

A map of families of torsors over an isomorphism of the algebras has an inverse. A family has no
sections if it has none over a larger algebra.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.nonempty_symm`: inverse maps.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.sections_eq_bot`: families without sections.
-/

noncomputable section

universe u

open HopfAlgebra LanglandsSpectral PositiveGradedBialgebra SatakeTheory.Parabolic
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped TensorProduct

namespace ClassicalLanglands.BunG.TwoChartTorsor.Hom

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {f : R →ₐ[k] R'} {T : TwoChartTorsor H C R}
  {T' : TwoChartTorsor H C R'}

/-- Maps of families over an isomorphism of the algebras have inverses. -/
theorem nonempty_symm {g : R' →ₐ[k] R} (hgf : g.comp f = AlgHom.id k R) (h : Hom f T T') :
    Nonempty (Hom g T' T) := by
  obtain ⟨U, ⟨u⟩⟩ := T'.exists_hom g
  obtain ⟨v, -⟩ := Hom.exists_inverse (T := T) (T₁ := U) (hgf ▸ u.comp h)
  exact ⟨v.comp u⟩

/-- A family of bundles has no sections if it has none over a larger algebra. -/
theorem sections_eq_bot (h : Hom f T T') (hf : Function.Injective f) {n : ℕ} {c : Fin n → Fin n → H}
    {m : ℤ} (hT' : T'.sections c m = ⊥) : T.sections c m = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ ?_
  have h0 : h.mapPair x = 0 := by
    have := h.mapPair_mem_sections hx
    rwa [hT'] at this
  have h₀ := h.hom₀.injective
    (Module.Flat.rTensor_preserves_injective_linearMap (M := C.A₀) f.toLinearMap hf)
  have h₁ := h.hom₁.injective
    (Module.Flat.rTensor_preserves_injective_linearMap (M := C.A₁) f.toLinearMap hf)
  exact Prod.ext
    (Subtype.ext (funext fun j ↦ h₀ ((congrFun (congrArg (fun y ↦ y.1.1) h0) j).trans
      (map_zero _).symm)))
    (Subtype.ext (funext fun j ↦ h₁ ((congrFun (congrArg (fun y ↦ y.2.1) h0) j).trans
      (map_zero _).symm)))

end ClassicalLanglands.BunG.TwoChartTorsor.Hom

end
