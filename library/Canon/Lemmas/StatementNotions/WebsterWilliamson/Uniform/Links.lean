import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.EtaleNeighbourhoods
import Canon.StatementNotions.WebsterWilliamson.ConstantSheaf

/-!
# Common étale neighbourhoods

Two étale neighbourhoods of points of an irreducible closed subset of a scheme have a common point
in every nonempty open subset.

## Main results

* `WebsterWilliamson.QuotientStack.exists_link`
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Weil LisseEtale

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [IsAlgClosed F]

/-- Every point of an open subset specialises to a closed point of the subset. -/
theorem exists_point {s : LisseEtale S F} {T : PrimeSpectrum s.ring}
    {W : Set (PrimeSpectrum s.ring)} (hW : IsOpen W) (hT : T ∈ W) :
    ∃ (P : GeometricPoint S F) (g : P.scheme ⟶ s), IsEtale g ∧ spectrumMap g P.prime ∈ W ∧
      T ≤ spectrumMap g P.prime := by
  obtain ⟨_, ⟨d, rfl⟩, hd, hdW⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hT hW
  let A := Localization.Away d
  have : Algebra.Etale s.ring A := .of_isLocalizationAway d
  have h := PrimeSpectrum.localization_away_comap_range A d
  obtain ⟨T', rfl⟩ : T ∈ Set.range (PrimeSpectrum.comap (algebraMap s.ring A)) := h ▸ hd
  obtain ⟨z, hz, hT'⟩ := (s.ofEtale A).exists_value T'
  exact ⟨⟨s.ofEtale A, z, hz⟩, s.ofEtaleMap A, s.isEtale_ofEtaleMap A,
    hdW (h.subset ⟨_, rfl⟩), fun x hx ↦ hT' _ hx⟩

variable {p q₁ q₂ : LisseEtale S F} {h₁ : q₁ ⟶ p} {h₂ : q₂ ⟶ p} {Z W : Set (PrimeSpectrum p.ring)}

/-- Two étale neighbourhoods of points of an irreducible closed subset have a common point in every
nonempty open subset. -/
theorem exists_link (hh₁ : IsEtale h₁) (hh₂ : IsEtale h₂) (hZ : IsClosed Z) (hZ' : IsIrreducible Z)
    (hW : IsOpen W) (hW' : (Z ∩ W).Nonempty) (h₁' : (Z ∩ Set.range (spectrumMap h₁)).Nonempty)
    (h₂' : (Z ∩ Set.range (spectrumMap h₂)).Nonempty) :
    ∃ (P : GeometricPoint S F) (g₁ : P.scheme ⟶ q₁) (g₂ : P.scheme ⟶ q₂), IsEtale g₁ ∧
      IsEtale g₂ ∧ g₁ ≫ h₁ = g₂ ≫ h₂ ∧ spectrumMap (g₁ ≫ h₁) P.prime ∈ Z ∩ W := by
  have o₁ := (isOpenMap_spectrumMap hh₁).isOpen_range
  have o₂ := (isOpenMap_spectrumMap hh₂).isOpen_range
  obtain ⟨_, hT, hTW, ⟨T₁, rfl⟩, ⟨T₂, hT₂⟩⟩ :=
    hZ'.2 _ _ hW (o₁.inter o₂) hW' (hZ'.2 _ _ o₁ o₂ h₁' h₂')
  obtain ⟨s, a, b, T, ha, e, rfl, rfl⟩ := hh₂.exists_pullback (f := h₁) T₁ T₂ hT₂.symm
  have hb : IsEtale b := .of_comp hh₂ (e ▸ ha.comp hh₁)
  obtain ⟨P, g, hg, hP, hP'⟩ := exists_point (T := T)
    (hW.preimage (spectrumMap (a ≫ h₁)).continuous) hTW
  refine ⟨P, g ≫ a, g ≫ b, hg.comp ha, hg.comp hb, by simp only [Category.assoc, e], ?_, hP⟩
  exact hZ.stableUnderSpecialization ((PrimeSpectrum.le_iff_specializes _ _).1 fun _ hx ↦ hP' hx) hT

end WebsterWilliamson.QuotientStack
