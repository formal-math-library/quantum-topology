import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.TargetCharts
import Canon.Lemmas.SatakeTheory.MainEquivalence.ChartImages.Proofs.ChartFunctors
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-!
# Open parts of prestacks

Let a family of points of a prestack be closed under localisation.  If it reaches a point of an open
part of the prestack smooth locally, then so do finitely many of its members in this part.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsOpenPart`: open sets of points.
* `SatakeTheory.MainEquivalence.exists_finset_isLocallyReached`: finitely many charts reach a point.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : ClassicalPrestack k}

/-- A set of points of a prestack is *open* if it is closed under maps and, for each map from a
point `a` to a member `c`, it contains basic open subsets of `a` near the image of each prime of
`c`. -/
structure IsOpenPart (O : Set X.obj) : Prop where
  mem_of_hom {a c : X.obj} (m : a ⟶ c) (ha : a ∈ O) : c ∈ O
  exists_away {a c : X.obj} (m : a ⟶ c) (hc : c ∈ O) (p : PrimeSpectrum (X.p.obj c)) :
    ∃ f : X.p.obj a, (X.p.map m).hom f ∉ p.asIdeal ∧ ∀ {b : X.obj} (t : a ⟶ b),
      letI := (X.p.map t).hom.toRingHom.toAlgebra
      IsLocalization.Away f (X.p.obj b) → b ∈ O

/-- Maps from basic open subsets of a point. -/
theorem exists_hom_of_isUnit {a b c : X.obj} (t : a ⟶ b) (n : a ⟶ c) (f : X.p.obj a)
    (ht : letI := (X.p.map t).hom.toRingHom.toAlgebra
      IsLocalization.Away f (X.p.obj b)) (hf : IsUnit ((X.p.map n).hom f)) : Nonempty (b ⟶ c) := by
  let _ := (X.p.map t).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj a) (X.p.obj b) :=
    .of_algebraMap_eq fun r => ((X.p.map t).hom.commutes r).symm
  have : IsLocalization.Away f (X.p.obj b) := ht
  obtain ⟨χ, -⟩ := X.exists_factor t n (CommAlgCat.ofHom (IsLocalization.liftAlgHom
    (M := Submonoid.powers f) (f := (X.p.map n).hom) (fun ⟨_, i, hi⟩ => by
      subst hi
      rw [map_pow]
      exact hf.pow i))) (by
    ext r
    exact (IsLocalization.lift_eq _ r).symm)
  exact ⟨χ⟩

/-- **Finitely many charts in an open part** reach a point of it. -/
theorem exists_finset_isLocallyReached {Λ : Type*} {a : Λ → X.obj} (ha : IsClosedUnderAway a)
    {O : Set X.obj} (hO : IsOpenPart O) {b : X.obj} (hb : b ∈ O)
    (h : X.IsLocallyReached RingHom.Smooth a b) :
    ∃ l : Finset Λ, (∀ i ∈ l, a i ∈ O) ∧
      X.IsLocallyReached RingHom.Smooth (fun i : l => a i) b := by
  classical
  have key (p : PrimeSpectrum (X.p.obj b)) : ∃ (j : Λ) (c : X.obj) (m : b ⟶ c), a j ∈ O ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) ∧ Nonempty (a j ⟶ c) := by
    obtain ⟨c, m, hm, ⟨q, rfl⟩, i, ⟨n⟩⟩ := h p
    obtain ⟨f, hf, hfO⟩ := hO.exists_away n (hO.mem_of_hom m hb) q
    obtain ⟨j, t, ht⟩ := ha i f
    obtain ⟨d, s, e, hs, hs', q', rfl⟩ := CoarseFunctor.Joint.exists_away c hf
    refine ⟨j, d, m ≫ s, hfO t ht, ?_, ⟨q', ?_⟩, exists_hom_of_isUnit t (n ≫ s) f ht ?_⟩
    · rw [Functor.map_comp]
      exact hm.comp hs'
    · rw [Functor.map_comp]
      rfl
    · rw [Functor.map_comp, hs]
      exact (IsLocalization.Away.algebraMap_isUnit ((X.p.map n).hom f)).map e.hom.hom
  choose j c m hj hm hp hc using key
  have hopen (p) : IsOpen (Set.range (PrimeSpectrum.comap (X.p.map (m p)).hom.toRingHom)) := by
    let _ := (X.p.map (m p)).hom.toRingHom.toAlgebra
    have : Algebra.Smooth (X.p.obj b) (X.p.obj (c p)) := hm p
    exact PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation.isOpen_range
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopen
    fun p _ => Set.mem_iUnion.2 ⟨p, hp p⟩
  refine ⟨s.image j, by simp [hj], fun q => ?_⟩
  obtain ⟨p, hps, hq⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ q))
  exact ⟨c p, m p, hm p, hq, ⟨j p, Finset.mem_image_of_mem _ hps⟩, hc p⟩

end SatakeTheory.MainEquivalence
