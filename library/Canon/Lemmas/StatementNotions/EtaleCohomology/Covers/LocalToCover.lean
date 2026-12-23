import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.StrictLocalization
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-!
# From strict localisations to étale covers

What holds at the strict localisations of a ring at all its maximal ideals holds on an étale cover,
if it passes to finite products and is of finite nature.
-/

universe u

open CategoryTheory Limits

namespace StatementNotions.EtaleCohomology

variable {R : Type u} [CommRing R]

/-- A property of finite nature that holds at a strict localisation at `p` holds on an étale algebra
with a prime ideal over `p`. -/
lemma IsStrictLocalization.exists_etale {C : Type u} [CommRing C] [Algebra R C]
    (hC : IsStrictLocalization R C) {p : PrimeSpectrum R}
    (hp : ∀ r, IsUnit (algebraMap R C r) ↔ r ∉ p.asIdeal) {P : CommAlgCat.{u} R → Prop}
    (hP : ∀ {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ CommAlgCat.{u} R} {c : Cocone F},
      IsColimit c → P c.pt → ∃ j, P (F.obj j)) (h : P (.of R C)) :
    ∃ A : CommAlgCat.{u} R, Algebra.Etale R A ∧ P A ∧
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap R A)) := by
  have := hC.isLocalRing
  obtain ⟨J, _, _, D, hD⟩ := hC.ind_etaleAlgebras
  obtain ⟨j, hj⟩ := hP D.isColimit h
  refine ⟨D.diag.obj j, hD j, hj, PrimeSpectrum.comap (D.ι.app j).hom.toRingHom
    (IsLocalRing.closedPoint C), ?_⟩
  ext r
  rw [← not_iff_not, ← hp]
  exact (not_congr (Iff.of_eq (congr_arg (· ∈ IsLocalRing.maximalIdeal C)
    ((D.ι.app j).hom.commutes r)))).trans IsLocalRing.notMem_maximalIdeal

/-- What holds at the strict localisations at all maximal ideals holds on an étale cover. -/
theorem exists_etale_of_forall_isStrictLocalization {P : CommAlgCat.{u} R → Prop}
    (hpi : ∀ {ι : Type u} [Finite ι] (A : ι → CommAlgCat.{u} R), (∀ i, P (A i)) →
      P (.of R (∀ i, A i)))
    (hP : ∀ {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ CommAlgCat.{u} R} {c : Cocone F},
      IsColimit c → P c.pt → ∃ j, P (F.obj j))
    (h : ∀ (C : Type u) [CommRing C] [Algebra R C], IsStrictLocalization R C →
      ∀ m : Ideal R, m.IsMaximal → (∀ r, IsUnit (algebraMap R C r) ↔ r ∉ m) → P (.of R C)) :
    ∃ S : CommAlgCat.{u} R, Algebra.Etale R S ∧ Module.FaithfullyFlat R S ∧ P S := by
  have hA (m : MaximalSpectrum R) : ∃ A : CommAlgCat.{u} R, Algebra.Etale R A ∧ P A ∧
      m.toPrimeSpectrum ∈ Set.range (PrimeSpectrum.comap (algebraMap R A)) := by
    obtain ⟨C, _, _, hC, hm⟩ := exists_isStrictLocalization m.asIdeal
    exact hC.exists_etale (p := m.toPrimeSpectrum) hm hP (h C hC _ m.isMaximal hm)
  choose A hA hAP hAm using hA
  have hopen (m) : IsOpen (Set.range (PrimeSpectrum.comap (algebraMap R (A m)))) :=
    PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation.isOpen_range
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen fun p _ ↦ by
    obtain ⟨m, hm, hpm⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
    refine Set.mem_iUnion.2 ⟨⟨m, hm⟩, ?_⟩
    exact ((PrimeSpectrum.le_iff_specializes _ _).1 hpm).mem_open (hopen _) (hAm ⟨m, hm⟩)
  refine ⟨.of R (∀ m : t, A m), inferInstanceAs (Algebra.Etale R (∀ m : t, A m)),
    Module.FaithfullyFlat.of_comap_surjective (B := ∀ m : t, A m) fun p ↦ ?_,
    hpi _ fun m ↦ hAP m⟩
  obtain ⟨m, hm, q, rfl⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ p))
  exact ⟨PrimeSpectrum.comap (Pi.evalRingHom (fun m : t ↦ A m) ⟨m, hm⟩) q, rfl⟩

end StatementNotions.EtaleCohomology
