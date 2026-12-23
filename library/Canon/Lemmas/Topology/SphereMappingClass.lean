/-
Homeomorphisms of the 2-sphere up to isotopy.
-/
import Canon.Lemmas.Topology.SphereMappingClass.Alexander
import Canon.Lemmas.Topology.SphereMappingClass.Circle
import Canon.Lemmas.Topology.SphereMappingClass.Curve
import Canon.Lemmas.Topology.SphereMappingClass.Homogeneous
import Canon.Lemmas.Topology.SphereMappingClass.Model

/-!
# Homeomorphisms of the 2-sphere up to isotopy

A homeomorphism of the 2-sphere is isotopic to the identity or to a reflection.

The sphere is the one-point compactification of the plane, on which the reflection in the plane
`x₂ = 0` is the complex conjugation (`SphereMappingClass.exists_homeomorph_sphere_onePoint`).  A
homeomorphism of the compactified plane is moved so that it fixes the point at infinity
(`SphereMappingClass.exists_isotopicB_refl_apply_eq`); then it is the extension of a
homeomorphism of the plane (`Homeomorph.exists_eq_onePointCongr`).  The image of the unit circle
is made round (`Homeomorph.exists_isotopicB_image_sphere`, from the Jordan–Schoenflies theorem),
then the circle is fixed pointwise, after a conjugation if the circle is reversed
(`Homeomorph.exists_isotopicB_fix_sphere`), and a homeomorphism that fixes the unit circle
pointwise is isotopic to the identity by the Alexander trick on the two sides of the circle
(`Homeomorph.isotopicB_refl_of_fix_sphere`).

## Main statements

* `Homeomorph.isotopicB_refl_or_conj_onePoint`: a homeomorphism of the one-point
  compactification of the plane is isotopic to the identity or to the complex conjugation.
* `Homeomorph.isotopicB_refl_or_reflection_sphere`: a homeomorphism of the unit sphere of `ℝ³` is
  isotopic to the identity or to the reflection in the plane `x₂ = 0`.
-/

open Metric OnePoint

namespace Homeomorph

/-- If the extension of a homeomorphism `g` of the plane to the one-point compactification is
isotopic to the identity, then the extension of `g` after the complex conjugation is isotopic to
the complex conjugation. -/
theorem isotopicB_conj_trans_onePointCongr {g : ℂ ≃ₜ ℂ}
    (hg : g.onePointCongr.IsotopicB (Homeomorph.refl (OnePoint ℂ))) :
    (Complex.conjCLE.toHomeomorph.trans g).onePointCongr.IsotopicB
      Complex.conjCLE.toHomeomorph.onePointCongr := by
  have h := (IsotopicB.refl Complex.conjCLE.toHomeomorph.onePointCongr).trans_homeomorph hg
  have h' : Complex.conjCLE.toHomeomorph.onePointCongr.trans (Homeomorph.refl (OnePoint ℂ)) =
      Complex.conjCLE.toHomeomorph.onePointCongr := by
    ext x
    rfl
  rwa [← onePointCongr_trans, h'] at h

/-- **Homeomorphisms of the compactified plane.**  A homeomorphism of the one-point
compactification of the plane is isotopic to the identity or to the complex conjugation. -/
theorem isotopicB_refl_or_conj_onePoint (ψ : OnePoint ℂ ≃ₜ OnePoint ℂ) :
    ψ.IsotopicB (Homeomorph.refl _) ∨
      ψ.IsotopicB Complex.conjCLE.toHomeomorph.onePointCongr := by
  obtain ⟨e, -⟩ := SphereMappingClass.exists_homeomorph_sphere_onePoint
  obtain ⟨h, hh, hpq⟩ :=
    SphereMappingClass.exists_isotopicB_refl_apply_eq (e.symm (ψ ∞)) (e.symm ∞)
  -- a homeomorphism isotopic to the identity that moves `ψ ∞` back to `∞`
  have hh' : (e.symm.trans (h.trans e)).IsotopicB (Homeomorph.refl (OnePoint ℂ)) := by
    have h1 := (IsotopicB.refl e.symm).trans_homeomorph (hh.trans_homeomorph (IsotopicB.refl e))
    have h2 : e.symm.trans ((Homeomorph.refl _).trans e) = Homeomorph.refl (OnePoint ℂ) := by
      ext x
      simp
    rwa [h2] at h1
  have hψ : ψ.IsotopicB (ψ.trans (e.symm.trans (h.trans e))) := by
    have h1 := (IsotopicB.refl ψ).trans_homeomorph hh'
    have h2 : ψ.trans (Homeomorph.refl (OnePoint ℂ)) = ψ := by
      ext x
      rfl
    rw [h2] at h1
    exact h1.symm
  have hfix : (ψ.trans (e.symm.trans (h.trans e))) ∞ = ∞ := by
    change e (h (e.symm (ψ ∞))) = ∞
    rw [hpq, e.apply_symm_apply]
  -- now it is a homeomorphism of the plane, which is made to fix the unit circle pointwise
  obtain ⟨g, hg⟩ := exists_eq_onePointCongr _ hfix
  rw [hg] at hψ
  obtain ⟨g', hg', hgg'⟩ := exists_isotopicB_image_sphere g
  obtain ⟨g'', hg'', h3⟩ := exists_isotopicB_fix_sphere g' hg'
  have h4 := isotopicB_refl_of_fix_sphere g'' hg''
  rcases h3 with h3 | h3
  · exact Or.inl (hψ.trans (hgg'.trans (h3.trans h4)))
  · exact Or.inr (hψ.trans (hgg'.trans (h3.trans (isotopicB_conj_trans_onePointCongr h4))))

/-- **Homeomorphisms of the 2-sphere.**  A homeomorphism of the unit sphere of `ℝ³` is isotopic
to the identity or to the reflection in the plane `x₂ = 0`. -/
theorem isotopicB_refl_or_reflection_sphere
    (φ ρ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hρ : ∀ x, (ρ x).1 0 = x.1 0 ∧ (ρ x).1 1 = x.1 1 ∧ (ρ x).1 2 = -x.1 2) :
    φ.IsotopicB (Homeomorph.refl _) ∨ φ.IsotopicB ρ := by
  obtain ⟨e, he⟩ := SphereMappingClass.exists_homeomorph_sphere_onePoint
  have hφ : φ = e.trans ((e.symm.trans (φ.trans e)).trans e.symm) := by
    ext x
    simp
  -- an isotopy of the compactified plane is carried to the sphere
  have key : ∀ χ : OnePoint ℂ ≃ₜ OnePoint ℂ, (e.symm.trans (φ.trans e)).IsotopicB χ →
      φ.IsotopicB (e.trans (χ.trans e.symm)) := fun χ hχ => by
    have h1 := (IsotopicB.refl e).trans_homeomorph
      (hχ.trans_homeomorph (IsotopicB.refl e.symm))
    rwa [← hφ] at h1
  rcases isotopicB_refl_or_conj_onePoint (e.symm.trans (φ.trans e)) with h | h
  · left
    have h1 := key _ h
    have h2 : e.trans ((Homeomorph.refl (OnePoint ℂ)).trans e.symm) = Homeomorph.refl _ := by
      ext x
      simp
    rwa [h2] at h1
  · right
    have h1 := key _ h
    have h2 : e.trans (Complex.conjCLE.toHomeomorph.onePointCongr.trans e.symm) = ρ := by
      ext x
      change (e.symm (Complex.conjCLE.toHomeomorph.onePointCongr (e x))).1 _ = _
      rw [← he x (ρ x) (hρ x).1 (hρ x).2.1 (hρ x).2.2, e.symm_apply_apply]
    rwa [h2] at h1

end Homeomorph
