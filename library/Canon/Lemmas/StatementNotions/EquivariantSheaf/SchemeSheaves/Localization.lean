import Canon.Lemmas.FurtherNotions.CautisKamnitzer.GradedSystems
import Canon.Lemmas.StatementNotions.EquivariantSheaf.CoverScheme.Basic
import Canon.Lemmas.StatementNotions.EquivariantSheaf.Quasicoherent

/-!
# Quasi-coherent modules as families of graded modules

A module on a stable affine cover is quasi-coherent if and only if its sections localise: where a
smaller member is cut out by a function, the sections over it are fractions.

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.SectionsLocalize`
* `FurtherTheory.EquivariantSheaf.sectionsLocalize_toGradedSystem_iff`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram StatementNotions.EquivariantSheaf

noncomputable section

namespace FurtherTheory.EquivariantSheaf

/-- A semilinear map is a localisation at an element `g` with invertible image if every element is a
fraction and only torsion goes to zero. -/
theorem isLocalizedModule_powers_iff {R R' : Type} [CommRing R] [CommRing R'] {f : R →+* R'} {g : R}
    (hg : IsUnit (f g)) {M : ModuleCat.{0} R} {M' : ModuleCat.{0} R'}
    (m : M ⟶ (ModuleCat.restrictScalars f).obj M') :
    IsLocalizedModule (Submonoid.powers g) m.hom ↔
      (∀ y : M', ∃ (n : ℕ) (x : M), m x = (show M' from f g ^ n • y)) ∧
        ∀ x : M, m x = 0 → ∃ n : ℕ, g ^ n • x = 0 := by
  have hs (n : ℕ) (y : M') : (g ^ n • (show (ModuleCat.restrictScalars f).obj M' from y)) =
      (show M' from f g ^ n • y) := congrArg (· • y) (map_pow f g n)
  refine ⟨fun h => ⟨fun y => ?_, fun x hx => ?_⟩, fun h => ⟨?_, fun y => ?_, fun {x₁ x₂} hx => ?_⟩⟩
  · obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hx⟩ := h.surj y
    exact ⟨n, x, hx.symm.trans (hs n y)⟩
  · obtain ⟨⟨_, n, rfl⟩, hn⟩ := h.exists_of_eq (x₁ := x) (x₂ := 0) (hx.trans (map_zero m.hom).symm)
    exact ⟨n, hn.trans (smul_zero _)⟩
  · rintro ⟨_, n, rfl⟩
    refine (Module.End.isUnit_iff _).2 ?_
    exact (congrArg Function.Bijective (funext (hs n))).mpr (MulAction.bijective (hg.pow n).unit)
  · obtain ⟨n, x, hx⟩ := h.1 y
    exact ⟨(x, ⟨g ^ n, n, rfl⟩), (hs n y).trans hx.symm⟩
  · obtain ⟨n, hn⟩ := h.2 (x₁ - x₂) ((map_sub m.hom _ _).trans (sub_eq_zero.2 hx))
    exact ⟨⟨g ^ n, n, rfl⟩, sub_eq_zero.1 ((smul_sub _ _ _).symm.trans hn)⟩

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- The sections of a family of graded modules localise. -/
def SectionsLocalize (F : GradedSystem X) : Prop :=
  ∀ ⦃U V : P⦄ (h : U ≤ V) (g : X.ring U),
    (letI := (X.res h).toRingHom.toAlgebra; IsLocalization.Away g (X.ring V)) →
      (∀ m : F.sec V, ∃ (n : ℕ) (l : F.sec U), F.res h l = X.res h g ^ n • m) ∧
        ∀ m : F.sec U, F.res h m = 0 → ∃ n : ℕ, g ^ n • m = 0

/-- This does not change along isomorphisms. -/
theorem SectionsLocalize.of_iso {F G : GradedSystem X} (e : F ≅ G) (hF : SectionsLocalize F) :
    SectionsLocalize G := by
  intro U V h g hg
  have hinv {U : P} (m : G.sec U) : e.hom.app U (e.inv.app U m) = m :=
    congr(($(e.inv_hom_id)).app U m)
  refine ⟨fun m => ?_, fun m hm => ?_⟩
  · obtain ⟨n, l, hl⟩ := (hF h g hg).1 (e.inv.app V m)
    refine ⟨n, e.hom.app U l, ?_⟩
    rw [← e.hom.app_res, hl, map_smul, hinv]
  · obtain ⟨n, hn⟩ := (hF h g hg).2 (e.inv.app U m) (by rw [← e.inv.app_res, hm, map_zero])
    exact ⟨n, by rw [← hinv m, ← map_smul, hn, map_zero]⟩

/-- **Quasi-coherent modules** are those with localising sections. -/
theorem sectionsLocalize_toGradedSystem_iff [IsSmoothVariety X] {M : X.Modules} :
    SectionsLocalize ((toGradedSystem X).obj M) ↔ isQuasicoherent X M := by
  have hu {U V : P} (h : U ≤ V) (g : X.ring U)
      (hg : letI := (X.res h).toRingHom.toAlgebra; IsLocalization.Away g (X.ring V)) :
      IsUnit ((X.res h).toRingHom g) :=
    letI := (X.res h).toRingHom.toAlgebra
    IsLocalization.Away.algebraMap_isUnit g
  refine ⟨fun hM => isQuasicoherent_of_isLocalizedModule fun {U V} h => ?_, fun hM U V h g hg => ?_⟩
  · obtain ⟨g, hg⟩ := exists_isLocalizationAway X h
    exact ⟨g, hg, (isLocalizedModule_powers_iff (hu h g hg) _).2 (hM h g hg)⟩
  · exact (isLocalizedModule_powers_iff (hu h g hg) _).1
      (isLocalizedModule_of_isQuasicoherent h g hg hM)

end FurtherTheory.EquivariantSheaf
