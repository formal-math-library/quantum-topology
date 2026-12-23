import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.ActionLaws
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.CompactValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualRepresentations
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.ExteriorClasses

/-!
# Representations at one point of the curve

The finite-dimensional representations of the dual group act on half-twisted crystals at a point of
the curve.  The functors of two representations compose to that of a representation, the trivial
representation acts trivially, and the functor of a representation has that of the dual as its left
and right adjoint.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.MainEquivalence.exists_satakeAt_comp_iso`: tensor products.
* `SatakeTheory.MainEquivalence.exists_satakeAt_iso_id`: the trivial representation.
* `SatakeTheory.MainEquivalence.exists_satakeAt_adjunction`: duals.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement SatakeTheory.CoarseFunctor SSet
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : IsSatakeMap P Pd η S} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (hb : IsColourValue hS.1 hG b) (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))

include hH hη hb

/-- **Tensor products of representations act in turn** at a point. -/
theorem exists_satakeAt_comp_iso (O O' : RepresentationSheaf X η) :
    ∃ O'' : RepresentationSheaf X η,
      Nonempty (satakeAt η b x O'' ≅ satakeAt η b x O ⋙ satakeAt η b x O') := by
  obtain ⟨V, v, hV, hO⟩ := O.2
  obtain ⟨W, w, hW, hO'⟩ := O'.2
  obtain ⟨c, hc, h⟩ := exists_representationClass hη
  obtain ⟨O'', h''⟩ := exists_sheafClass_eq
    (pullbackClass (Tori.entryValue X BG (⟨0⟩ : Labels.{u} 0)) (v * w))
  refine ⟨⟨O'', V ⊗ W, v * w, ?_, h''⟩, nonempty_actionAtPoint_comp_iso hH (hS := hS) hb x ?_⟩
  · rw [hV.unique hη (hc V), hW.unique hη (hc W), ← h]
    exact hc _
  · rw [h'', hO, hO', map_mul]

/-- **The trivial representation acts trivially** at a point. -/
theorem exists_satakeAt_iso_id :
    ∃ O : RepresentationSheaf X η, Nonempty (satakeAt η b x O ≅ 𝟭 _) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨c, hc, -⟩ := exists_representationClass hη
  obtain ⟨o, ho⟩ := exists_sheafClass_eq (c (𝟙_ _))
  obtain ⟨O, h⟩ := exists_sheafClass_eq
    (pullbackClass (Tori.entryValue X BG (⟨0⟩ : Labels.{u} 0)) (sheafClass o))
  have h₁ := hc (𝟙_ _)
  rw [← ho] at h₁
  exact ⟨⟨O, _, _, h₁, h⟩, nonempty_actionAtPoint_iso_id hH (hS := hS) hb x
    (h.trans (by rw [sheafClass_unit_eq_one hη h₁, map_one]))⟩

/-- **Dual representations act by adjoint functors** at a point, on both sides. -/
theorem exists_satakeAt_adjunction (O : RepresentationSheaf X η) :
    ∃ O' : RepresentationSheaf X η, Nonempty (satakeAt η b x O ⊣ satakeAt η b x O') ∧
      Nonempty (satakeAt η b x O' ⊣ satakeAt η b x O) := by
  obtain ⟨V, v, hV, hO⟩ := O.2
  obtain ⟨W, -, h⟩ := exists_exactPairing_of_isRepresentationClass hη V
  obtain ⟨c, hc, -⟩ := exists_representationClass hη
  obtain ⟨o, rfl⟩ := v.exists_rep
  obtain ⟨o', ho'⟩ := (c W).exists_rep
  have hW := hc W
  rw [← ho'] at hW
  obtain ⟨O', h'⟩ := exists_sheafClass_eq
    (pullbackClass (Tori.entryValue X BG (⟨0⟩ : Labels.{u} 0)) (toSkeleton o'))
  obtain ⟨_⟩ := h hV hW
  have : ExactPairing o' o := BraidedCategory.exactPairing_swap o o'
  exact ⟨⟨O', W, _, hW, h'⟩, nonempty_actionAtPoint_adjunction hH (hS := hS) hb x o o' hO h',
    nonempty_actionAtPoint_adjunction hH (hS := hS) hb x o' o h' hO⟩

end SatakeTheory.MainEquivalence

end
