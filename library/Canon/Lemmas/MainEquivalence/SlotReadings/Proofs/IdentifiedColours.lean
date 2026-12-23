import Canon.LanglandsStatement.SatakeFunctor.SatakeMap
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.DiagonalMoves
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.ColourMoves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.RepresentationReading

/-!
# Hecke colours of symmetric sheaves where labels coincide

The permutations of the labels act on the Hecke colour of a symmetric sheaf near tuples of points.
If a permutation acts trivially on the sheaf on the strata that it fixes, then the restriction of
the colour to tuples whose points coincide does not see the permutations of these points.

## Main result

* `SatakeTheory.MainEquivalence.exists_identified_colour`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSpectral
  InfinityCat SSet SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo)
open LanglandsStatement.HeckeActionOperad (colourDiagonal heckeObject)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG) (automorphicFamily.proj k H X)
    S) (hα : IsCoCartesianFibration (automorphicFamily.proj k H X)) {n r : ℕ}
  {Q : ActedSheaf (s := fun σ : Equiv.Perm (ULift.{u} (Fin (n + 1))) => spreadDiagonal X BG σ)
    fun σ τ => (spreadDiagonal_comp X BG τ σ).symm}
  (hQ : ∀ {r : ℕ} (q : ULift.{u} (Fin (n + 1)) → ULift.{u} (Fin (r + 1)))
    (σ : Equiv.Perm (ULift.{u} (Fin (n + 1)))), (∀ i, q (σ i) = q i) →
      ∃ h, (colourPullback (Tori.distinctSpreadInclusion X BG (ULift.{u} (Fin (r + 1))) ≫
        spreadDiagonal X BG q)).map (Q.move σ).hom = eqToHom h)
  {l : Fin (n + 1) → Fin (r + 1)} (hl : Function.Surjective l)
  {Z : ((SSet.truncation 2).obj (automorphicFamily k H X : SSet.{u + 1})).HomotopyCategory}
  {i : Z ≅ (mapHo S).obj (((representationReading X BG hm).colour n).obj Q.obj)}
  (hi : (indexFunctor (automorphicFamily.proj k H X)).IsHomLift (𝟙 (heckeObject.{u + 1} n).points)
    i.hom)

include hS hα hQ hi in
/-- **Colours where labels coincide** do not see the permutations of these labels. -/
theorem exists_identified_colour :
    ∃ (y : ((SSet.truncation 2).obj (automorphicFamily k H X : SSet.{u + 1})).HomotopyCategory)
      (θ : Z ⟶ y), (indexFunctor (automorphicFamily.proj k H X)).IsStronglyCocartesian
        (HeckeActionOperad.Hom.points (colourDiagonal l hl)) θ ∧
      ∀ σ : Equiv.Perm (ULift.{u} (Fin (n + 1))), (∀ i, l (σ ⟨i⟩).down = l i) → ∀ m : Z ⟶ Z,
        m ≫ i.hom = i.hom ≫ (mapHo S).map (colourMove (representationReading X BG hm) Q σ) →
          m ≫ θ = θ := by
  let R := representationReading X BG hm
  let q : (⟨n, Fin.elim0⟩ : NewLabels.{u + 1} 0) ⟶ ⟨r, Fin.elim0⟩ :=
    (⟨l, hl, fun i => i.elim0⟩ : NewLabels.Hom _ _)
  let φ : (R.colour n).obj Q.obj ⟶
      (R.colour r).obj ((sheafRelabel (NewLabels.Hom.label q)).obj Q.obj) :=
    (R.restrictHom q Q.obj).total
  have hφ : colourOver R q (𝟙 _) = φ :=
    (congrArg (fun f => BaseChange.Hom.total (R.restrictHom q Q.obj ≫ f))
      ((R.point r).map_id _)).trans (congrArg BaseChange.Hom.total (Category.comp_id _))
  obtain ⟨hp, hS, -⟩ := hS
  have hr := isCoCartesianFibration_representationFamily X BG
  have := hα.1
  have := hr.1
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  have := quasicategory_of_innerFibration (representationFamily.proj X BG)
  have : (indexFunctor (automorphicFamily.proj k H X)).IsStronglyCocartesian
      (HeckeActionOperad.Hom.points (colourDiagonal l hl)) ((mapHo S).map φ) :=
    isStronglyCocartesian_map hr S hp (fun e he =>
      (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hα _).2 (hS _
        ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge hr _).1 he))) _ φ
          (R.isStronglyCocartesian_restrictHom q Q.obj)
  refine ⟨_, i.hom ≫ (mapHo S).map φ, ?_, fun σ hσ m hm => ?_⟩
  · have := Functor.IsStronglyCocartesian.of_iso (indexFunctor (automorphicFamily.proj k H X))
      (𝟙 (heckeObject.{u + 1} n).points) i
    have : (indexFunctor (automorphicFamily.proj k H X)).IsStronglyCocartesian
        (𝟙 (heckeObject.{u + 1} n).points ≫ HeckeActionOperad.Hom.points (colourDiagonal l hl))
          (i.hom ≫ (mapHo S).map φ) := inferInstance
    exact Category.id_comp (HeckeActionOperad.Hom.points (colourDiagonal l hl)) ▸ this
  · rw [← Category.assoc, hm, Category.assoc, ← Functor.map_comp, ← hφ]
    have e : permutation σ ≫ q = q := NewLabels.Hom.ext (funext fun i => hσ i)
    refine congrArg (fun f => i.hom ≫ (mapHo S).map f) (colourMove_comp_colourOver R e ?_ _)
    exact exists_map_move_spreadDiagonal Q (fun q h => hQ q σ h) (fun i => ⟨l i.down⟩)
      fun i => congrArg ULift.up (hσ i.down)

end SatakeTheory.MainEquivalence

end
