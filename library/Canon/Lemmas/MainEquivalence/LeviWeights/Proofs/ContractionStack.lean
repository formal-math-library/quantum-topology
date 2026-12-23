import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.ContractionFunctor
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.PointExtensions

/-!
# The contraction of a classifying stack

Let an affine group `P` contract onto a subgroup `M`. The quotient stack of the affine line by
scaling acts on the classifying stack of `P`: the point `1` acts as the identity and `0` as the
projection to `M`, and on torsors of `M` the action is the twist by a central one-parameter group.

## Main results

* `SatakeTheory.MainEquivalence.exists_contraction`: the action.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

variable (k) in
/-- The point is the classifying stack of the trivial group. -/
theorem exists_isClassifyingStack_trivial :
    ∃ η : classifyingPoints k k ⟶ (point k).obj, IsClassifyingStack k k η :=
  LanglandsSpectral.exists_isClassifyingStack_point fun _ => ⟨fun _ _ =>
    Units.ext (WithConv.ext (Subsingleton.elim _ _))⟩

variable {BGm BP BM D : Prestack k}
  {ηG : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BGm.obj}
  {ηD : (quotient (scaledLine k)).animatedPoints ⟶ D.obj} {δ : D ⟶ BGm}
  {η₀ : classifyingPoints k k ⟶ (point k).obj} {one zero : point k ⟶ D}
  {B C : Type u} [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C]
  {ηP : classifyingPoints k B ⟶ BP.obj} {ηM : classifyingPoints k C ⟶ BM.obj}

omit [CharZero k] in
/-- The map to the point extends the map that forgets automorphisms. -/
theorem isExtension_toPoint : IsExtension ηP η₀ (toTrivial (affineGroupFunctor k B)) (toPoint BP) :=
  isExtension_of_eq (Over.mkIdTerminal.hom_ext _ _)

omit [CharZero k] in
/-- The identity extends the identity. -/
theorem isExtension_id : IsExtension ηP ηP (BasedFunctor.id _) (𝟙 BP) :=
  isExtension_of_eq ((Category.comp_id _).trans (Category.id_comp _).symm)

omit [CharZero k] in
/-- A constant point of the scaled line, with a trivial torsor. -/
theorem isExtension_lineSection {c : k} {i : point k ⟶ D} (hi : IsExtension η₀ ηD (linePoint c) i) :
    IsExtension ηP (pairPoints ηD ηP (withFactorFst (scaledLine k) (affineGroupFunctor k B))
        (withFactorSnd (scaledLine k) (affineGroupFunctor k B)))
      (lineSection (affineGroupFunctor k B) c) (prod.lift (toPoint BP ≫ i) (𝟙 BP)) := by
  have h₁ : IsExtension ηP ηD ((lineSection (affineGroupFunctor k B) c).comp
      (withFactorFst (scaledLine k) (affineGroupFunctor k B))) (toPoint BP ≫ i) := by
    rw [lineSection_fst]
    exact isExtension_toPoint.comp hi
  have h₂ : IsExtension ηP ηP ((lineSection (affineGroupFunctor k B) c).comp
      (withFactorSnd (scaledLine k) (affineGroupFunctor k B))) (𝟙 BP) := by
    rw [lineSection_snd]
    exact isExtension_id
  exact h₁.lift h₂

omit [CharZero k] in
/-- The pair of trivial torsors under a point of the scaled line and a trivial torsor. -/
theorem isExtension_linePair {π : C →ₐc[k] B} {p : BP ⟶ BM}
    (hδ : IsExtension ηD ηG (scaledLine k).projection δ) (hp : IsInducedClassifyingMap π ηP ηM p) :
    IsExtension (pairPoints ηD ηP (withFactorFst (scaledLine k) (affineGroupFunctor k B))
        (withFactorSnd (scaledLine k) (affineGroupFunctor k B)))
      (pairPoints ηG ηM (withFactorFst (ActedFunctor.point _) (affineGroupFunctor k C))
        (withFactorSnd (ActedFunctor.point _) (affineGroupFunctor k C)))
      (linePairFunctor π) (prod.map δ p) := by
  refine IsExtension.lift ?_ ?_
  · rw [linePairFunctor_fst]
    exact isExtension_fst.comp hδ
  · rw [linePairFunctor_snd]
    exact isExtension_snd.comp hp

/-- **The contraction of a classifying stack.** -/
theorem exists_contraction (hD : IsUniversalMapTo IsDerivedStack ηD)
    (hδ : IsExtension ηD ηG (scaledLine k).projection δ)
    (h₁ : IsExtension η₀ ηD (linePoint 1) one) (h₀ : IsExtension η₀ ηD (linePoint 0) zero)
    (hP : IsClassifyingStack k B ηP) (hM : IsClassifyingStack k C ηM)
    {ι : B →ₐc[k] C} {π : C →ₐc[k] B} {z : C →ₐc[k] AddMonoidAlgebra k ℤ}
    (c : GroupContraction ι π z) {p : BP ⟶ BM} (hp : IsInducedClassifyingMap π ηP ηM p)
    {s : BM ⟶ BP} (hs : IsInducedClassifyingMap ι ηM ηP s) {a : prod BGm BM ⟶ BM}
    (ha : IsExtension (pairPoints ηG ηM
        (withFactorFst (ActedFunctor.point _) (affineGroupFunctor k C))
        (withFactorSnd (ActedFunctor.point _) (affineGroupFunctor k C)))
      ηM (centralTwistFunctor c.central) a) :
    ∃ h : prod D BP ⟶ BP,
      AreNaturallyEquivalentOver BP.proj
          (Hom.points (prod.lift (toPoint BP ≫ one) (𝟙 BP) ≫ h)) (Hom.points (𝟙 BP)) ∧
        AreNaturallyEquivalentOver BP.proj
          (Hom.points (prod.lift (toPoint BP ≫ zero) (𝟙 BP) ≫ h)) (Hom.points (p ≫ s)) ∧
        AreNaturallyEquivalentOver BM.proj (Hom.points (h ≫ p))
          (Hom.points (prod.map δ p ≫ a)) := by
  have sq := isPullback_withFactor (scaledLine k) (affineGroupFunctor k B)
  obtain ⟨h, hh⟩ := exists_isExtension (isLocalAlong_pairPoints hD hP sq hP.2.1) ηP
    (contractionFunctor c)
  refine ⟨h, ?_, ?_, ?_⟩
  · refine IsExtension.areNaturallyEquivalentOver (hP.2.2 _ hP.1 hP.2.1)
      ((isExtension_lineSection h₁).comp hh) ?_
    rw [lineSection_one]
    exact isExtension_id
  · refine IsExtension.areNaturallyEquivalentOver (hP.2.2 _ hP.1 hP.2.1)
      ((isExtension_lineSection h₀).comp hh) ?_
    rw [lineSection_zero]
    exact IsExtension.comp hp hs
  · refine IsExtension.areNaturallyEquivalentOver (isLocalAlong_pairPoints hD hP sq hM.2.1)
      (hh.comp hp) ?_
    rw [contractionFunctor_comp]
    exact (isExtension_linePair hδ hp).comp ha

end SatakeTheory.MainEquivalence

end
