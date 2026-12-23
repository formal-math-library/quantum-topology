/-
Unique morphisms of hat tops in the first corner over marked surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CommonHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.LowerSurfaces
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CornerGerms

/-!
# Unique morphisms of hat tops in the first corner

A signed rule of a multi-diagram has lower morphisms if, for all data, hat tops of the families `i`
and `j` make exactly one morphism of any two regular paths of the pairs `(j, l)` and `(i, l)`.  For
a marked surface and the rule of the side of a map to the circle this says that the changes of the
lower circles exist, and that they are the same for any two data.

## Main definitions

* `RefinedNotions.SignedNaturality.SignRule.HasLowerHoms`: unique morphisms of hat tops.

## Main results

* `RefinedNotions.SignedNaturality.IsSurfaceLowerHom.isIso`: isomorphisms over marked surfaces.
* `RefinedNotions.SignedNaturality.SignRule.HasLowerHoms.exists_isSurfaceLowerHom`: existence.
* `RefinedNotions.SignedNaturality.SignRule.HasLowerHoms.eq_surface`: uniqueness for any two data.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- For all data hat tops of the families `i` and `j` make exactly one morphism of any two regular
paths of the other pairs. -/
structure SignRule.HasLowerHoms {N : ℕ} {D : MultiDiagram N} (σ : SignRule D.Surface D.d)
    (m : Fin D.k) {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (S₂ : Set (D.Generator j l)) (S₃ : Set (D.Generator i l)) : Prop where
  /-- The corner of the triangles. -/
  corner : IsLowerCorner D m S₂ S₃
  /-- Hat tops exist. -/
  hasHatTop (Δ : MultiAnalyticData D) {P : D.PathOn} :
    Δ.IsRegularPath 3 i j hij P → σ.HasHatTop m i j P
  /-- The morphisms are unique. -/
  eq (Δ : MultiAnalyticData D) {Q R : D.PathOn} : Δ.IsRegularPath 3 j l hjl Q →
    Δ.IsRegularPath 3 i l hil R →
      ∀ φ φ' : (σ.pathComplex m Q S₂).group ⟶ (σ.pathComplex m R S₃).group,
        σ.IsLowerHom Δ m hij Q R φ → σ.IsLowerHom Δ m hij Q R φ' → φ = φ'

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
  {W : C(M.Surface, Circle)} {T : Set (Fin N)} {m : Fin M.k} {X : MarkedSurface M.Surface}
  {S₂ : Set (M.Generator j l)} {S₃ : Set (M.Generator i l)}

/-- Changes of the lower circles over a marked surface are isomorphisms if those of the families on
the surface are. -/
theorem IsSurfaceLowerHom.isIso {Δ : MultiAnalyticData M} {Q R : MarkedPath (M := M) X}
    {φ : (surfaceComplex (M.pair j l hjl) W m S₂ Q).group ⟶
      (surfaceComplex (M.pair i l hil) W m S₃ R).group}
    (hφ : IsSurfaceLowerHom W T m hij hjl hil S₂ S₃ Δ Q R φ)
    (h : ∀ ψ : (SignRule.pathComplex (D := markedMulti M X) (sideRule W T X) m Q
      (markedPoint M X j l '' S₂)).group ⟶ (SignRule.pathComplex (D := markedMulti M X)
        (sideRule W T X) m R (markedPoint M X i l '' S₃)).group,
      SignRule.IsLowerHom (D := markedMulti M X) (sideRule W T X) (markedMultiData X Δ) m hij Q R
        ψ → IsIso ψ) : IsIso φ := by
  obtain ⟨ψ, h₁, h₃, hψ, e⟩ := hφ
  have := h₁.isIso_hom ((markedPoint M X j l).image S₂).surjective
  have := h₃.isIso_hom ((markedPoint M X i l).image S₃).surjective
  have := h ψ hψ
  have : IsIso (φ ≫ ClassComplex.hom _ h₃.isMap) := e ▸ inferInstance
  exact IsIso.of_isIso_comp_right φ (ClassComplex.hom _ h₃.isMap)

variable (H : (sideRule W T X).HasLowerHoms (D := markedMulti M X) m hij hjl hil
    (markedPoint M X j l '' S₂) (markedPoint M X i l '' S₃))
  {Δ Δ' : MultiAnalyticData M} {Q R : MarkedPath (M := M) X}
  (hQ : (markedMultiData X Δ).IsRegularPath 3 j l hjl Q)
  (hR : (markedMultiData X Δ).IsRegularPath 3 i l hil R)
include H hQ hR

/-- **Changes of the lower circles exist** over marked surfaces. -/
theorem SignRule.HasLowerHoms.exists_isSurfaceLowerHom (hi : i ∈ T) (hj : j ∈ T) (hl : l ∉ T) :
    ∃ φ, IsSurfaceLowerHom W T m hij hjl hil S₂ S₃ Δ Q R φ := by
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData X Δ) hij
  obtain ⟨θ, hθ⟩ := exists_isHatTop_surface hij (H.hasHatTop _ hP)
  obtain ⟨n, hn⟩ := SignRule.IsHatTop.exists_hasParity (D := markedMulti M X) (J := fun _ _ => P)
    (isLawful_twist_absoluteRule (D := markedMulti M X) _ m) hP hθ
  obtain ⟨L, K, rfl, rfl, rfl, hK⟩ :=
    exists_isRegularFamily_of_isPath hij hjl hil hP.path hQ.path hR.path
  obtain ⟨h, hφ⟩ := isSurfaceLowerHom_hom hij hjl hil hi hj hl H.corner hP hQ hR hK hθ hn
  exact ⟨_, hφ⟩

/-- **Changes of the lower circles are unique** over marked surfaces, for all data. -/
theorem SignRule.HasLowerHoms.eq_surface (hQ' : (markedMultiData X Δ').IsRegularPath 3 j l hjl Q)
    (hR' : (markedMultiData X Δ').IsRegularPath 3 i l hil R)
    {φ φ' : (surfaceComplex (M.pair j l hjl) W m S₂ Q).group ⟶
      (surfaceComplex (M.pair i l hil) W m S₃ R).group}
    (hφ : IsSurfaceLowerHom W T m hij hjl hil S₂ S₃ Δ Q R φ)
    (hφ' : IsSurfaceLowerHom W T m hij hjl hil S₂ S₃ Δ' Q R φ') : φ = φ' := by
  obtain ⟨ψ, h, h', hψ, e⟩ := hφ
  obtain ⟨ψ', _, _, hψ', e'⟩ := hφ'
  obtain rfl : ψ = ψ' := SignRule.IsLowerHom.eq_of_common
    (isLawful_twist_absoluteRule (D := markedMulti M X) _ m) H.corner (fun P => H.hasHatTop _)
      (fun B => H.eq B) hQ hR hQ' hR' hψ hψ'
  have := h'.mono_hom
  exact (cancel_mono _).1 (e.trans e'.symm)

end RefinedNotions.SignedNaturality
