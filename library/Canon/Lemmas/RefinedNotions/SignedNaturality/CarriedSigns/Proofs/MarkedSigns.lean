/-
Existence of the signs of the generators of a diagram that is carried to another one.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.Proofs.ExistingSigns
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.CarriedDiagrams
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.MarkedExchange

/-!
# Carried signs on marked surfaces

A diffeomorphism carries one pointed diagram to another one, and a biholomorphism of two marked
surfaces fits to it.  When classes of degree one of the two surfaces have the same values modulo two
on the windings that the lower and the upper circles have in common, the signs on the marked
surfaces are carried up to signs of the generators.

## Main results

* `RefinedNotions.SignedNaturality.exists_hasCarriedSigns_marked`,
  `RefinedNotions.SignedNaturality.exists_hasCarriedSigns_lower`: the signs of the generators.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FurtherTheory.FloerNaturality
open Bruschlinsky
open FurtherProofs.FloerNaturality (IsCarriedDiagram comp_pullback_mem_windingSpan markedDiagram)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

theorem upper_ne_lower (D : PointedDiagram) : D.upper ≠ D.lower := fun h => by
  refine D.transverse ⟨0, D.d_pos⟩ ⟨0, D.d_pos⟩ 1 1 (congrFun (congrFun h.symm _) _) ?_
  rw [h, mul_comm, Complex.mul_conj]
  exact Complex.ofReal_im _

variable {D D' : PointedDiagram} {Φ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface}
  {Z : MarkedSurface D.Surface} {Z' : MarkedSurface D'.Surface} {κ : Z.Carrier ≃ₜ Z'.Carrier}

/-- Windings along circles on a marked surface are windings along the circles below them. -/
theorem comp_pullback_mem_of_marked {d : ℕ} {c : Fin d → Circle → D.Surface}
    {l : H1 Z.Carrier →ₗ[ℤ] ℤ} (hl : l ∈ windingSpan (range (range ∘ fun k => Z.map ∘ c k))) :
    l.comp (pullback (Z.map.symm.toHomeomorph : C(Z.Carrier, D.Surface))) ∈
      windingSpan (range (range ∘ c)) := by
  have h := comp_pullback_mem_windingSpan Z.map.symm.toHomeomorph _ hl
  have hc : (fun k => Z.map.symm.toHomeomorph ∘ (Z.map ∘ c k)) = c :=
    funext fun k => funext fun t => Z.map.symm_apply_apply _
  rwa [hc] at h

/-- Classes of degree one with the same values below a winding have the same values on it. -/
theorem modEq_of_comp_pullback (hΦ : ∀ p, κ (Z.map p) = Z'.map (Φ p)) {W : C(D.Surface, Circle)}
    {W' : C(D'.Surface, Circle)} {l : H1 Z.Carrier →ₗ[ℤ] ℤ}
    (h : l.comp (pullback (Z.map.symm.toHomeomorph : C(Z.Carrier, D.Surface))) (cls W) ≡
      l.comp (pullback (Z.map.symm.toHomeomorph : C(Z.Carrier, D.Surface)))
        (pullback (Φ.toHomeomorph : C(D.Surface, D'.Surface)) (cls W')) [ZMOD 2]) :
    l (cls ((W'.comp (Z'.map.symm.toHomeomorph : C(Z'.Carrier, D'.Surface))).comp
      (κ : C(Z.Carrier, Z'.Carrier)))) ≡
        l (cls (W.comp (Z.map.symm.toHomeomorph : C(Z.Carrier, D.Surface)))) [ZMOD 2] := by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pullback_cls, pullback_cls, pullback_cls] at h
  convert h.symm using 3
  refine ContinuousMap.ext fun p => congrArg W' ?_
  obtain ⟨q, rfl⟩ := Z.map.surjective p
  show Z'.map.symm (κ (Z.map q)) = Φ (Z.map.symm (Z.map q))
  rw [hΦ, Z'.map.symm_apply_apply, Z.map.symm_apply_apply]

/-- **Carried signs on marked surfaces.** -/
theorem exists_hasCarriedSigns_marked (h : IsCarriedDiagram D D' Φ)
    (hκ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ.symm)
    (hΦ : ∀ p, κ (Z.map p) = Z'.map (Φ p)) {W : C(D.Surface, Circle)} {W' : C(D'.Surface, Circle)}
    {A : Set (Fin D.d → Circle → Z.Carrier)} {A' : Set (Fin D'.d → Circle → Z'.Carrier)}
    (ha : (markedDiagram D Z).lower ∈ A ↔ (markedDiagram D' Z').lower ∈ A')
    (hb : (markedDiagram D Z).upper ∈ A ↔ (markedDiagram D' Z').upper ∈ A')
    (hA : (markedDiagram D Z).upper ∈ A → (markedDiagram D Z).lower ∈ A)
    (hW : (markedDiagram D Z).lower ∈ A → (markedDiagram D Z).upper ∉ A →
      ∀ l ∈ windingSpan (range (range ∘ D.lower)) ⊓ windingSpan (range (range ∘ D.upper)),
        l (cls W) ≡ l (pullback (Φ.toHomeomorph : C(D.Surface, D'.Surface)) (cls W')) [ZMOD 2]) :
    ∃ ε, HasCarriedSigns κ (markedDiagram D Z).lower (markedDiagram D Z).upper
      (classTwist (W.comp (Z.map.symm.toHomeomorph : C(Z.Carrier, D.Surface))) A) ε
      (markedDiagram D' Z').lower (markedDiagram D' Z').upper
      (classTwist (W'.comp (Z'.map.symm.toHomeomorph : C(Z'.Carrier, D'.Surface))) A') := by
  have : NeZero D.d := ⟨D.d_pos.ne'⟩
  have hs : ∀ E : PointedDiagram, IsSmoothFamily E.lower ∧
      IsSmoothFamily E.upper ∧ CurveFamily.Crosses E.lower E.upper := fun E =>
    ⟨⟨E.isCurveFamily_lower, E.contMDiff_lower⟩, ⟨E.isCurveFamily_upper, E.contMDiff_upper⟩,
      E.crosses⟩
  obtain ⟨π, ρ, hπ, hρ⟩ := h.exists_equiv_circles
  have hc : ∀ {c : Circle → D.Surface} {c' : Circle → D'.Surface}, range c' = range (Φ ∘ c) →
      range (Z'.map ∘ c') = κ '' range (Z.map ∘ c) := fun {c c'} e => by
    rw [range_comp, e, ← range_comp, ← range_comp]
    exact congrArg range (funext fun t => (hΦ _).symm)
  exact exists_hasCarriedSigns h.d_eq hκ (hs _) (hs _) (fun k => hc (hπ k)) (fun k => hc (hρ k))
    ha hb hA fun haA hbA l hl => modEq_of_comp_pullback hΦ (hW haA hbA _
      ⟨comp_pullback_mem_of_marked hl.1, comp_pullback_mem_of_marked hl.2⟩)

/-- The same when the edges on the lower circles alone count. -/
theorem exists_hasCarriedSigns_lower (h : IsCarriedDiagram D D' Φ)
    (hκ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ.symm)
    (hΦ : ∀ p, κ (Z.map p) = Z'.map (Φ p)) {W : C(D.Surface, Circle)} {W' : C(D'.Surface, Circle)}
    (hW : ∀ l ∈ windingSpan (range (range ∘ D.lower)) ⊓ windingSpan (range (range ∘ D.upper)),
      l (cls W) ≡ l (pullback (Φ.toHomeomorph : C(D.Surface, D'.Surface)) (cls W')) [ZMOD 2]) :
    ∃ ε, HasCarriedSigns κ (markedDiagram D Z).lower (markedDiagram D Z).upper
      (classTwist (W.comp (Z.map.symm.toHomeomorph : C(Z.Carrier, D.Surface)))
        {(markedDiagram D Z).lower}) ε
      (markedDiagram D' Z').lower (markedDiagram D' Z').upper
      (classTwist (W'.comp (Z'.map.symm.toHomeomorph : C(Z'.Carrier, D'.Surface)))
        {(markedDiagram D' Z').lower}) :=
  exists_hasCarriedSigns_marked h hκ hΦ (iff_of_true rfl rfl)
    (iff_of_false (upper_ne_lower _) (upper_ne_lower _)) (fun h => (upper_ne_lower _ h).elim)
    fun _ _ => hW

end RefinedNotions.SignedNaturality
