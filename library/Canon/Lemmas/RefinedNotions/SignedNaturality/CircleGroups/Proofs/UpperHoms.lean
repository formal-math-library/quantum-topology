/-
Unique morphisms of hat tops over marked surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CommonHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.SurfaceChanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CornerGerms

/-!
# Unique morphisms of hat tops

A signed rule of a multi-diagram has upper morphisms if, for all data, hat tops of the families `j`
and `l` make exactly one morphism of any two regular paths of the pairs `(i, j)` and `(i, l)`.  For
a marked surface and the rule of the side of a map to the circle this says that the changes of the
upper circles exist, and that they are the same for any two data.

## Main definitions

* `RefinedNotions.SignedNaturality.SignRule.HasUpperHoms`: unique morphisms of hat tops.

## Main results

* `RefinedNotions.SignedNaturality.SignRule.HasUpperHoms.exists_isSurfaceUpperHom`: existence.
* `RefinedNotions.SignedNaturality.SignRule.HasUpperHoms.eq_surface`: uniqueness for any two data.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- For all data hat tops of the families `j` and `l` make exactly one morphism of any two regular
paths of the other pairs. -/
structure SignRule.HasUpperHoms {N : ℕ} {D : MultiDiagram N} (σ : SignRule D.Surface D.d)
    (m : Fin D.k) {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (S₁ : Set (D.Generator i j)) (S₃ : Set (D.Generator i l)) : Prop where
  /-- The corner of the triangles. -/
  corner : IsUpperCorner D m S₁ S₃
  /-- Hat tops exist. -/
  hasHatTop (Δ : MultiAnalyticData D) {Q : D.PathOn} :
    Δ.IsRegularPath 3 j l hjl Q → σ.HasHatTop m j l Q
  /-- The morphisms are unique. -/
  eq (Δ : MultiAnalyticData D) {P R : D.PathOn} : Δ.IsRegularPath 3 i j hij P →
    Δ.IsRegularPath 3 i l hil R →
      ∀ φ φ' : (σ.pathComplex m P S₁).group ⟶ (σ.pathComplex m R S₃).group,
        σ.IsUpperHom Δ m hjl P R φ → σ.IsUpperHom Δ m hjl P R φ' → φ = φ'

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
  {W : C(M.Surface, Circle)} {T : Set (Fin N)} {m : Fin M.k} {X : MarkedSurface M.Surface}
  {S₁ : Set (M.Generator i j)} {S₃ : Set (M.Generator i l)}

/-- Changes of the upper circles over a marked surface are isomorphisms if the morphisms of hat tops
are. -/
theorem IsSurfaceUpperHom.isIso {Δ : MultiAnalyticData M} {P R : MarkedPath (M := M) X}
    {φ : (surfaceComplex (M.pair i j hij) W m S₁ P).group ⟶
      (surfaceComplex (M.pair i l hil) W m S₃ R).group}
    (hφ : IsSurfaceUpperHom W T m hij hjl hil S₁ S₃ Δ P R φ)
    (h : ∀ ψ : (SignRule.pathComplex (D := markedMulti M X) (sideRule W T X) m P
      (markedPoint M X i j '' S₁)).group ⟶ (SignRule.pathComplex (D := markedMulti M X)
        (sideRule W T X) m R (markedPoint M X i l '' S₃)).group,
      SignRule.IsUpperHom (D := markedMulti M X) (sideRule W T X) (markedMultiData X Δ) m hjl P R
        ψ → IsIso ψ) : IsIso φ := by
  obtain ⟨ψ, h₁, h₃, hψ, e⟩ := hφ
  have := h₁.isIso_hom ((markedPoint M X i j).image S₁).surjective
  have := h₃.isIso_hom ((markedPoint M X i l).image S₃).surjective
  have := h ψ hψ
  have : IsIso (φ ≫ ClassComplex.hom _ h₃.isMap) := e ▸ inferInstance
  exact IsIso.of_isIso_comp_right φ (ClassComplex.hom _ h₃.isMap)

variable (H : (sideRule W T X).HasUpperHoms (D := markedMulti M X) m hij hjl hil
    (markedPoint M X i j '' S₁) (markedPoint M X i l '' S₃))
  {Δ Δ' : MultiAnalyticData M} {P R : MarkedPath (M := M) X}
  (hP : (markedMultiData X Δ).IsRegularPath 3 i j hij P)
  (hR : (markedMultiData X Δ).IsRegularPath 3 i l hil R)
include H hP hR

/-- **Changes of the upper circles exist** over marked surfaces. -/
theorem SignRule.HasUpperHoms.exists_isSurfaceUpperHom (hi : i ∈ T) (hj : j ∉ T) (hl : l ∉ T) :
    ∃ φ, IsSurfaceUpperHom W T m hij hjl hil S₁ S₃ Δ P R φ := by
  obtain ⟨Q, hQ⟩ := exists_regularPath (markedMultiData X Δ) hjl
  obtain ⟨θ, hθ⟩ := exists_isHatTop_surface hjl (H.hasHatTop _ hQ)
  obtain ⟨L, K, rfl, rfl, rfl, hK⟩ :=
    exists_isRegularFamily_of_isPath hij hjl hil hP.path hQ.path hR.path
  obtain ⟨h, hφ⟩ := isSurfaceUpperHom_hom hij hjl hil hi hj hl H.corner hP hQ hR hK hθ
  exact ⟨_, hφ⟩

/-- **Changes of the upper circles are unique** over marked surfaces, for all data. -/
theorem SignRule.HasUpperHoms.eq_surface (hP' : (markedMultiData X Δ').IsRegularPath 3 i j hij P)
    (hR' : (markedMultiData X Δ').IsRegularPath 3 i l hil R)
    {φ φ' : (surfaceComplex (M.pair i j hij) W m S₁ P).group ⟶
      (surfaceComplex (M.pair i l hil) W m S₃ R).group}
    (hφ : IsSurfaceUpperHom W T m hij hjl hil S₁ S₃ Δ P R φ)
    (hφ' : IsSurfaceUpperHom W T m hij hjl hil S₁ S₃ Δ' P R φ') : φ = φ' := by
  obtain ⟨ψ, h, h', hψ, e⟩ := hφ
  obtain ⟨ψ', _, _, hψ', e'⟩ := hφ'
  obtain rfl : ψ = ψ' := SignRule.IsUpperHom.eq_of_common
    (isLawful_twist_absoluteRule (D := markedMulti M X) _ m) H.corner (fun Q => H.hasHatTop _)
      (fun B => H.eq B) hP hR hP' hR' hψ hψ'
  have := h'.mono_hom
  exact (cancel_mono _).1 (e.trans e'.symm)

end RefinedNotions.SignedNaturality
