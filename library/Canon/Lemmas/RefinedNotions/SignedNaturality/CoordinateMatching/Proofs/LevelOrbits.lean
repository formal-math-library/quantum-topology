/-
Pointed diagrams with corresponding discs are matched for coordinate systems of orientations.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.StabilisationMatched
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.TamedContinuation
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateMatching.Basic

/-!
# Matchings from corresponding discs

The homology of a pointed diagram over the integers does not depend on the regular path.  So two
diagrams are matched for coordinate systems when one pair of coordinate systems has isomorphic
homology at one pair of regular paths, in particular when the discs of low multiplicity correspond
with their signs.

## Main results

* `RefinedNotions.SignedNaturality.coordinateMatched_of_isPlusRegular`: one pair of regular paths.
* `RefinedNotions.SignedNaturality.coordinateMatched_of_levelOrbits`: corresponding discs.
-/

open Set HeegaardFloer HeegaardFloer.SignedStages FloerTheory.HFInvariance FloerAnalysis
open FloerAnalysis.Degeneration FloerAnalysis.FlavourLevels FarFloer.Signs
open scoped Manifold ContDiff Polynomial ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D D' : PointedDiagram} {f : Flavour} {S : Set D.Generator} {S' : Set D'.Generator}

/-- **One pair of regular paths is enough.** -/
theorem coordinateMatched_of_isPlusRegular (hk : D.k = 1) (hk' : D'.k = 1)
    (hS : IsClassClosed D S) (hS' : IsClassClosed D' S') (hf : AdmitsFlavour D S f)
    (hf' : AdmitsFlavour D' S' f) {A₀ : AnalyticData D} {J₀ : PlusPath D}
    (hJ₀ : IsPlusRegular A₀ J₀) {A₁ : AnalyticData D'} {J₁ : PlusPath D'}
    (hJ₁ : IsPlusRegular A₁ J₁) {o₀ : TamedOrientations D} {o₁ : TamedOrientations D'}
    (ho₀ : IsCoordinateSystem o₀) (ho₁ : IsCoordinateSystem o₁) (m₀ : Fin D.k) (m₁ : Fin D'.k)
    (h : Nonempty (levelHomology (tamedCount o₀ m₀ J₀ S) f.levels ≃ₗ[ℤ[X]]
      levelHomology (tamedCount o₁ m₁ J₁ S') f.levels)) : CoordinateMatched f D D' S S' := by
  intro o o' ho ho' A A'
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : Subsingleton (Fin D'.k) := by rw [hk']; infer_instance
  refine ⟨_, _, holdsForGenericPath_isPlusRegular A, holdsForGenericPath_isPlusRegular A',
    fun J J' hJ hJ' m m' => ?_⟩
  obtain rfl := Subsingleton.elim m₀ m
  obtain rfl := Subsingleton.elim m₁ m'
  obtain ⟨a⟩ := nonempty_tamedHomology_equiv A hp hp' hk m₀ hJ.1 hJ.2 hJ₀.2 A₀ hJ₀.1 o hS hf
  obtain ⟨b⟩ := nonempty_levelHomology_equiv_of_isCoordinateSystem ho ho₀ m₀ J₀ S f.levels
  obtain ⟨c⟩ := h
  obtain ⟨b'⟩ := nonempty_levelHomology_equiv_of_isCoordinateSystem ho₁ ho' m₁ J₁ S' f.levels
  obtain ⟨a'⟩ := nonempty_tamedHomology_equiv A₁ hp hp' hk' m₁ hJ₁.1 hJ₁.2 hJ'.2 A' hJ'.1 o' hS' hf'
  exact ⟨(((a.trans b).trans c).trans b').trans a'⟩

/-- **Corresponding discs of low multiplicity** with equal signs match two diagrams. -/
theorem coordinateMatched_of_levelOrbits (hk : D.k = 1) (hk' : D'.k = 1) (hadm : D'.IsAdmissible)
    (hS : IsClassClosed D S) (hS' : IsClassClosed D' S') (hf : AdmitsFlavour D S f)
    (hf' : AdmitsFlavour D' S' f) {N : ℕ} (hN : HasMultiplicityBound N D S)
    (hN' : HasMultiplicityBound N D' S') (e : D.Generator ≃ D'.Generator)
    (he : ∀ x, x ∈ S ↔ e x ∈ S') (m₀ : Fin D.k) (m₁ : Fin D'.k) {A₀ : AnalyticData D}
    {J₀ : PlusPath D} (hJ₀ : IsPlusRegular A₀ J₀) {A₁ : AnalyticData D'} {J₁ : PlusPath D'}
    (hJ₁ : IsPlusRegularUpTo A₁ J₁ N) {o₀ : TamedOrientations D} {o₁ : TamedOrientations D'}
    (ho₀ : IsCoordinateSystem o₀) (ho₁ : IsCoordinateSystem o₁)
    (horb : ∀ x ∈ S, ∀ y ∈ S, ∀ n : ℤ, 0 ≤ n → n ≤ (N : ℤ) →
      ∃ g : levelOrbits D m₀ J₀ x y n ≃ levelOrbits D' m₁ J₁ (e x) (e y) n,
        ∀ O (φ : Cls D.lower D.upper x y) (ψ : Cls D'.lower D'.upper (e x) (e y)),
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
          O.1 ∈ Orbits D.lower D.upper J₀ φ → (g O).1 ∈ Orbits D'.lower D'.upper J₁ ψ →
          o₁.diskSign (x := e x) (y := e y) J₁ ψ (g O).1 =
            o₀.diskSign (x := x) (y := y) J₀ φ O.1) : CoordinateMatched f D D' S S' := by
  obtain ⟨K, -, hK, hKc⟩ := exists_tamedCount_eq_of_regularUpTo hk' hadm hJ₁
    (P := fun _ => True) (holdsForGenericPath_isPlusRegular A₁ |>.imp
      fun _ hG => ⟨hG.1, hG.2.1, fun _ _ => trivial⟩)
  refine coordinateMatched_of_isPlusRegular hk hk' hS hS' hf hf' hJ₀ hK ho₀ ho₁ m₀ m₁
    (nonempty_levelHomology_equiv_of_tamedCount_eq hJ₀ hK hN hN' o₀ o₁ m₀ m₁ (e.subtypeEquiv he)
      (fun x y n h0 hn => (hKc o₁ m₁ S' _ _ n hn).trans ?_) f.levels)
  obtain ⟨g, hg⟩ := horb x.1 x.2 y.1 y.2 n h0 hn
  exact tamedCount_eq_of_levelOrbits o₀ o₁ m₀ m₁ J₀ J₁ g hg

end RefinedNotions.SignedNaturality

end
