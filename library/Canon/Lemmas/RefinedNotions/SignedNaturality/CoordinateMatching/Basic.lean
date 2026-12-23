/-
Pointed diagrams whose homology for coordinate systems of orientations is isomorphic.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateTriples
import Canon.Lemmas.FloerApplications.Signs.CoordinateUnique
import Canon.Lemmas.FloerApplications.Signs.RatioSign
import Canon.Lemmas.FloerTheory.HFInvariance.PointedMatching

/-!
# Diagrams matched for coordinate systems

The coordinate systems of orientations of a pointed diagram differ by signs of the generators only,
so they have one homology over the integers at each path.  Two diagrams with sets of generators are
matched when this homology is the same at generic paths.

## Main definitions

* `RefinedNotions.SignedNaturality.CoordinateMatched`: the relation.

## Main results

* `RefinedNotions.SignedNaturality.CoordinateMatched.trans`: composition.
* `RefinedNotions.SignedNaturality.nonempty_levelHomology_equiv_of_isCoordinateSystem`: two coordinate
  systems of one diagram.
-/

open Function Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.FlavourLevels
open FloerAnalysis.Orientation (HasSignRatio)
open FarFloer.Signs
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D D' D'' : PointedDiagram} {f : Flavour} {S : Set D.Generator} {S' : Set D'.Generator}
  {S'' : Set D''.Generator}

/-- Two pointed diagrams with sets of generators are *matched for coordinate systems*: for
coordinate systems of orientations their homology over the integers is isomorphic at generic paths
of any data. -/
def CoordinateMatched (f : Flavour) (D D' : PointedDiagram) (S : Set D.Generator)
    (S' : Set D'.Generator) : Prop :=
  ∀ (o : TamedOrientations D) (o' : TamedOrientations D'), IsCoordinateSystem o →
    IsCoordinateSystem o' → ∀ (A : AnalyticData D) (A' : AnalyticData D'), ∃ Good Good',
      A.HoldsForGenericPath Good ∧ A'.HoldsForGenericPath Good' ∧
      ∀ J J', Good J → Good' J' → ∀ (m : Fin D.k) (m' : Fin D'.k),
        Nonempty (levelHomology (tamedCount o m J S) f.levels ≃ₗ[ℤ[X]]
          levelHomology (tamedCount o' m' J' S') f.levels)

/-- The matching is symmetric. -/
theorem CoordinateMatched.symm (h : CoordinateMatched f D D' S S') :
    CoordinateMatched f D' D S' S := fun o' o ho' ho A' A =>
  let ⟨G, G', hG, hG', e⟩ := h o o' ho ho' A A'
  ⟨G', G, hG', hG, fun J' J hJ' hJ m' m => ⟨(e J J' hJ hJ' m m').some.symm⟩⟩

/-- Systems that differ by signs of the generators have isomorphic homology at every path, and the
same holds for the transposed counts. -/
theorem nonempty_levelHomology_equiv_of_hasSignRatio {o o' : TamedOrientations D}
    {μ : D.Generator → ℤˣ} (h : ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y),
      HasSignRatio (x := x) (y := y) o o' φ (μ x * μ y)) (m : Fin D.k)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (S : Set D.Generator) (L : Set ℤ) :
    Nonempty (levelHomology (tamedCount o m J S) L ≃ₗ[ℤ[X]]
        levelHomology (tamedCount o' m J S) L) ∧
      Nonempty (levelHomology (swap (tamedCount o m J S)) L ≃ₗ[ℤ[X]]
        levelHomology (swap (tamedCount o' m J S)) L) := by
  have e : ∀ x y n, tamedCount o' m J S x y n =
      ((μ x.1 * μ y.1 : ℤˣ) : ℤ) * tamedCount o m J S x y n := fun x y n =>
    Eq.trans (finsum_congr fun _ => diskSign_eq_mul_of_hasSignRatio (h x.1 y.1 _) J _)
      (smul_finsum ((μ x.1 * μ y.1 : ℤˣ) : ℤ) fun _ : DiscLevels.Counted _ _ x.1 y.1 n => _).symm
  constructor <;> refine nonempty_linearEquiv_of_units (.refl _) (fun x => μ x.1) fun x y n => ?_
  · rw [Equiv.refl_apply, Equiv.refl_apply, e, ← mul_assoc, ← Units.val_mul, ← mul_assoc,
      Int.units_mul_self, one_mul, mul_comm]
  · rw [Equiv.refl_apply, Equiv.refl_apply, swap, e, mul_comm (μ y.1), ← mul_assoc,
      ← Units.val_mul, ← mul_assoc, Int.units_mul_self, one_mul, mul_comm]

/-- Two coordinate systems give isomorphic homology at every path. -/
theorem nonempty_levelHomology_equiv_of_isCoordinateSystem {o o' : TamedOrientations D}
    (ho : IsCoordinateSystem o) (ho' : IsCoordinateSystem o') (m : Fin D.k)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (S : Set D.Generator) (L : Set ℤ) :
    Nonempty (levelHomology (tamedCount o m J S) L ≃ₗ[ℤ[X]]
      levelHomology (tamedCount o' m J S) L) :=
  (nonempty_levelHomology_equiv_of_hasSignRatio (ho.exists_hasSignRatio ho').choose_spec m J S L).1

/-- Every pointed diagram has a coordinate system. -/
theorem exists_isCoordinateSystem_pointed (D : PointedDiagram) :
    ∃ o : TamedOrientations D, IsCoordinateSystem o :=
  exists_isCoordinateSystem D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    D.contMDiff_lower D.contMDiff_upper

/-- **Matchings compose.** -/
theorem CoordinateMatched.trans (h : CoordinateMatched f D D' S S')
    (h' : CoordinateMatched f D' D'' S' S'') (hk : 0 < D'.k) : CoordinateMatched f D D'' S S'' := by
  intro o o'' ho ho'' A A''
  obtain ⟨o', ho'⟩ := exists_isCoordinateSystem_pointed D'
  obtain ⟨A'⟩ := Diag.nonempty_analyticData D'
  obtain ⟨G₀, G₁, hG₀, hG₁, e₁⟩ := h o o' ho ho' A A'
  obtain ⟨G₁', G₂, hG₁', hG₂, e₂⟩ := h' o' o'' ho' ho'' A' A''
  obtain ⟨K, hK, hK'⟩ := A'.toNearlySymmetricData.exists_of_holdsForGenericPath hG₁ hG₁'
  exact ⟨G₀, G₂, hG₀, hG₂, fun J J' hJ hJ' m m' =>
    ⟨(e₁ J K hJ hK m ⟨0, hk⟩).some.trans (e₂ K J' hK' hJ' ⟨0, hk⟩ m').some⟩⟩

end RefinedNotions.SignedNaturality

end
