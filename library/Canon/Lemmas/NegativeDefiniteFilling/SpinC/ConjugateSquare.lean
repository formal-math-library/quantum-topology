/-
The Chern class and the square of a conjugate Spin^c structure.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Algebra
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.Conjugate
import Canon.Lemmas.OpenCochains.ComplexOrientation
import Canon.Lemmas.RelativeCohomology.OrientationInvariance
import Mathlib.Analysis.Complex.Basic

/-!
# Squares of conjugate `Spin^c` structures

A complex linear frame of `-J` is the complex conjugate of one of `J`, and its determinant the
conjugate of that one's.  As the conjugation of `ℂ` pulls the generator of `H²(ℂ, ℂ ∖ 0)` back to
its negative, the Chern class of the conjugate pair is the negative one, so the square is the same.

## Main results

* `FloerAnalysis.AlmostComplexPair.IsChernClass.conjugate`: `c₁(-J, P) = -c₁(J, P)`.
* `FloerAnalysis.IsChernSquare.conjugate`: `c₁(s̄)² = c₁(s)²`.
-/

open scoped Manifold ContDiff
open Set Module AlgebraicTopology OpenCochains

noncomputable section

namespace FloerAnalysis

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}

namespace AlmostComplexPair

/-- Pairs independent over `-J` are independent over `J`. -/
theorem mapsTo_independentPairs_conjugate (S : AlmostComplexPair oX) :
    MapsTo (ContinuousMap.id S.Pairs) S.conjugate.independentPairs S.independentPairs := by
  intro p hp
  have h := LinearIndependent.units_smul hp (![1, -1, 1, -1] : Fin 4 → ℝˣ)
  change LinearIndependent ℝ ![p.1.2.1, S.J p.1.proj p.1.2.1, p.1.2.2, S.J p.1.proj p.1.2.2]
  convert h using 1
  funext i
  fin_cases i <;> simp [conjugate]

/-- **The Chern class of the conjugate pair is the negative one.** -/
theorem IsChernClass.conjugate {S : AlmostComplexPair oX}
    {c : relativeCohomology ℤ X ℤ (∅ : Set X) 2} (h : S.IsChernClass c) :
    S.conjugate.IsChernClass (-c) := by
  obtain ⟨τ, hτ, hc⟩ := h
  have key : ∀ {T : Type} [TopologicalSpace T] (f : C(T, S.Pairs)) (A : Set T)
      (hf : MapsTo f A (S.conjugate.independentPairs : Set S.Pairs))
      (hf' : MapsTo f A S.independentPairs),
      relativeCohomology.map ℤ ℤ 2 f hf (relativeCohomology.map ℤ ℤ 2 (ContinuousMap.id S.Pairs)
          S.mapsTo_independentPairs_conjugate (-τ)) =
        -relativeCohomology.map ℤ ℤ 2 f hf' τ := by
    intro T _ f A hf hf'
    rw [map_neg, map_neg]
    exact congrArg Neg.neg (relativeCohomology.map_map ℤ ℤ 2 (ContinuousMap.id S.Pairs) f
      S.mapsTo_independentPairs_conjugate hf τ hf')
  refine ⟨relativeCohomology.map ℤ ℤ 2 (ContinuousMap.id S.Pairs)
    S.mapsTo_independentPairs_conjugate (-τ), fun x hx φ hφ => ?_, ?_⟩
  · let ψ : TangentSpace (𝓡∂ 4) x ≃L[ℝ] ℂ × ℂ :=
      φ.trans (Complex.conjCLE.toContinuousLinearEquiv.prodCongr
        Complex.conjCLE.toContinuousLinearEquiv)
    have hψ : ∀ v, ψ (S.J x v) = Complex.I • ψ v := fun v => by
      have h1 : φ (S.J x v) = -(Complex.I • φ v) := by
        rw [← hφ v, ← map_neg]
        simp [AlmostComplexPair.conjugate]
      refine Prod.ext ?_ ?_ <;> simp [ψ, h1]
    let d (φ : TangentSpace (𝓡∂ 4) x ≃L[ℝ] ℂ × ℂ) :=
      complexCoords.comp (oneCoord.comp (determinant x φ))
    have hd : (⟨relativeCohomology.reflectLast 1,
          (relativeCohomology.reflectLast 1).continuous⟩ : C(Fin 2 → ℝ, Fin 2 → ℝ)).comp
        (d ψ) = d φ := by
      refine ContinuousMap.ext fun p => funext fun i => ?_
      fin_cases i <;> (simp [d, complexCoords, oneCoord, determinant, ψ,
        relativeCohomology.reflectLast_apply]; try ring)
    have hm : MapsTo (S.pairsAt x hx) (S.conjugate.pairsAt x hx ⁻¹' S.conjugate.independentPairs)
        S.independentPairs := fun p hp => S.mapsTo_independentPairs_conjugate hp
    have hi : MapsTo (ContinuousMap.id (TangentSpace (𝓡∂ 4) x × TangentSpace (𝓡∂ 4) x))
        (S.conjugate.pairsAt x hx ⁻¹' S.conjugate.independentPairs)
        (S.pairsAt x hx ⁻¹' S.independentPairs) := hm
    have hψm : MapsTo (d ψ) (S.conjugate.pairsAt x hx ⁻¹' S.conjugate.independentPairs) {0}ᶜ :=
      fun p hp => mapsTo_complexCoords (mapsTo_oneCoord (S.mapsTo_determinant x hx ψ hψ (hm hp)))
    have e1 := (relativeCohomology.map_map ℤ ℤ 2 (S.pairsAt x hx) (ContinuousMap.id _)
      (mapsTo_preimage _ _) hi τ hm).symm
    rw [hτ x hx ψ hψ, map_complexGenerator_one] at e1
    have e2 := e1.trans (relativeCohomology.map_map ℤ ℤ 2 (d ψ) (ContinuousMap.id _)
      _ hi (-relativeCohomology.euclideanGenerator ℤ 2) hψm)
    have e3 := relativeCohomology.map_map ℤ ℤ 2
      (⟨relativeCohomology.reflectLast 1, (relativeCohomology.reflectLast 1).continuous⟩ :
        C(Fin 2 → ℝ, Fin 2 → ℝ)) (d ψ)
      (relativeCohomology.reflectLast 1).mapsTo_compl_zero hψm
      (-relativeCohomology.euclideanGenerator ℤ 2)
      (fun p hp => (relativeCohomology.reflectLast 1).mapsTo_compl_zero (hψm hp))
    rw [map_neg, relativeCohomology.map_reflectLast_euclideanGenerator ℤ 1, map_neg] at e3
    rw [map_complexGenerator_one]
    refine (key (S.pairsAt x hx) _ (mapsTo_preimage _ _) hm).trans ?_
    refine ((congrArg Neg.neg e2).trans e3).trans ?_
    congr 1
    congr 1
  · refine Eq.trans ?_ (key S.zeroPair ∅ (mapsTo_empty _ _) (mapsTo_empty _ _)).symm
    rw [map_neg]
    exact congrArg Neg.neg hc

end AlmostComplexPair

omit [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] in
/-- The negative of an integral class has the negative image. -/
theorem IsRationalImage.neg {c : relativeCohomology ℤ X ℤ (∅ : Set X) 2}
    {c' : relativeCohomology ℚ X ℚ (∅ : Set X) 2} (h : IsRationalImage c c') :
    IsRationalImage (-c) (-c') := by
  obtain ⟨φ, ψ, hφ, rfl, rfl⟩ := h
  exact ⟨-φ, -ψ, fun σ => by simp [hφ σ], Submodule.Quotient.mk_neg _,
    Submodule.Quotient.mk_neg _⟩

/-- **The conjugate structure has the same square.** -/
theorem IsChernSquare.conjugate {s : SpinCStructure oX} {q : ℚ} (h : IsChernSquare oX s q) :
    IsChernSquare oX s.conjugate q := by
  obtain ⟨S, c, c', rfl, hc, hc', hq⟩ := h
  refine ⟨S.conjugate, -c, -c', rfl, hc.conjugate, hc'.neg, ?_⟩
  simpa using hq.smul (-1)

end FloerAnalysis

end
