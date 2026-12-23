import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.Basic
import Canon.Lemmas.MainEquivalence.Eigenobjects.FieldSums
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.Representations
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.RetractedValues

/-!
# Eigenobjects are summands of their values

A representation of the dual group takes an eigenobject to a finite sum of copies of itself. The sum
is not empty if the representation is not zero.

## Main results

* `SatakeTheory.MainEquivalence.IsEigenobjectFor.nonempty_retract`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial MonoidalCategory ClassicalLanglands
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsTheory LanglandsSpectral
  LanglandsStatement SatakeTheory.CoarseFunctor SatakeTheory.Tori SSet
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  (hHd : HopfAlgebra.IsReductive k Hd)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : IsSatakeMap P Pd η S} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (hb : IsColourValue hS.1 hG b) (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))
  {N : StableHomotopy (isStableCategory_halfTwisted L)} {K : Type u} [Field K] [Algebra k K]
  {α : K →ₐ[k] End ((ofHalfTwisted L).obj N)}

include hH hHd hη hb

/-- **An eigenobject is a summand** of its value at a representation that is not zero. -/
theorem IsEigenobjectFor.nonempty_retract (hN : IsEigenobjectFor η b α) {V : FDComod.{u, u} k Hd}
    [Nontrivial V] {c : SheafClasses BG} (hV : IsRepresentationClass η (degreeZero V) c)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (entryValue X BG ⟨0⟩) c) :
    Nonempty (Retract N ((hoActionAtPoint b x O).obj N)) := by
  obtain ⟨n, i, p, h, h', -⟩ := hN.exists_sum hV hO x
  rcases n with _ | n
  · have h₀ : IsZero ((hoActionAtPoint b x O).obj N) := by
      rw [IsZero.iff_id_eq_zero, ← h', Fin.sum_univ_zero]
    obtain ⟨O₁, ⟨e⟩⟩ := exists_satakeAt_iso_id hH (hS := hS) hη hb x
    obtain ⟨⟨O', V', c', hV', hO'⟩, h₁⟩ := exists_retract_hoActionAtPoint hH hHd hη (hS := hS) hb x
      (O₀ := ⟨O, V, c, hV, hO⟩) ⟨V, c, inferInstance, hV, hO⟩ O₁
    obtain ⟨r⟩ := h₁ N
    obtain ⟨m, j, q, -, h₂, -⟩ := hN.exists_sum hV' hO' x
    have h₃ : IsZero ((hoActionAtPoint b x O).obj ((hoActionAtPoint b x O').obj N)) := by
      obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
        (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_halfTwisted L)
        (preservesSmallColimits_actionAtPoint x O hH hb)
      rw [IsZero.iff_id_eq_zero, ← (hoActionAtPoint b x O).map_id, ← h₂, Functor.map_sum]
      exact Finset.sum_eq_zero fun a _ => by
        rw [Functor.map_comp, h₀.eq_zero_of_tgt ((hoActionAtPoint b x O).map (q a)), zero_comp]
    have h₄ : IsZero N := h₃.of_mono (e.inv.app N ≫ r.i)
    exact ⟨⟨0, 0, h₄.eq_of_src _ _⟩⟩
  · exact ⟨⟨i 0, p 0, by simpa using h 0 0⟩⟩

end SatakeTheory.MainEquivalence
