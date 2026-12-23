import Canon.Lemmas.Comodule.Dimension
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.ActionLaws
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.DominantWeights
import Canon.Lemmas.MainEquivalence.HighestParts.InverseMatrix
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.InvariantSections

/-!
# Characters of the dual group at points of the curve

The sheaf of a character of the dual group is invertible, so it acts on half-twisted crystals at a
point of the curve by an equivalence. Its value at a point is the simple object of its weight.

## Main results

* `SatakeTheory.MainEquivalence.isEquivalence_hoActionAtPoint`: actions of invertible sheaves.
* `SatakeTheory.MainEquivalence.exists_isUnit_forall_isSimpleOfWeightAt`: sheaves of characters.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory ClassicalLanglands DerivedGeometry
  HopfAlgebra LanglandsTheory LanglandsStatement SatakeTheory.CoarseFunctor SSet
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.Prestack (QCoh SheafClasses exists_sheafClass_eq pullbackClass sheafClass)
open scoped TensorProduct

namespace FDComod

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]

/-- The line of a character has its weight as highest weight. -/
theorem isHighestWeight_characterObj {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (P : BorelTorus k H Λ) {g : H}
    (hg : IsGroupLikeElem k g) {μ : Λ} (h : P.torus g = AddMonoidAlgebra.single μ 1) :
    P.IsHighestWeight (characterObj g hg) μ := by
  refine ⟨⊤, ⟨(finrank_top k _).trans (Module.finrank_self k), fun v _ => ?_⟩, fun v _ => ?_⟩
  · exact LinearMap.rTensor_surjective _ (fun v => ⟨⟨v, trivial⟩, rfl⟩) _
  · exact mem_weightSpace.2 (congrArg (v ⊗ₜ[k] ·) h)

end FDComod

namespace SatakeTheory.MainEquivalence

/-- **Characters are invertible.** -/
theorem isUnit_of_isRepresentationClass_characterObj {k H : Type u} [Field k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}
    (hη : IsClassifyingStack k H η) {g : H} (hg : IsGroupLikeElem k g) {c : SheafClasses Z}
    (hc : IsRepresentationClass η (degreeZero (FDComod.characterObj g hg)) c) : IsUnit c := by
  obtain ⟨χ, hχ, h₁, hmul⟩ := exists_isRepresentationClass hη
  rw [hc.unique hη (hχ _)]
  have h₁ : χ (degreeZero (𝟙_ (FDComod k H))) = 1 := by
    have := quasicategory_dgAlgebra k
    obtain ⟨x, hx⟩ := exists_sheafClass_eq (χ (degreeZero (𝟙_ (FDComod k H))))
    exact hx.symm.trans (sheafClass_unit_eq_one hη ((congrArg _ hx).mpr (hχ _)))
  refine IsUnit.of_mul_eq_one (χ (degreeZero (FDComod.characterObj _ hg.antipode))) ?_
  refine (hmul _ _ (degreeZero (𝟙_ (FDComod k H))) ?_).symm.trans h₁
  refine nonempty_tensorPoint_iso rfl rfl rfl (TensorProduct.lid k k) fun x y => ?_
  change (x • y) ⊗ₜ[k] (1 : H) = (x • y) ⊗ₜ[k] (g * HopfAlgebra.antipode k g)
  rw [hg.mul_antipode_cancel]

/-- **The sheaf of a character** of the dual group is invertible. That of the inverse character has
the opposite weight at all points of the curve. -/
theorem exists_isUnit_forall_isSimpleOfWeightAt {k H : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {P : Pinning k H Λ}
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] (hHd : IsReductive k Hd)
    {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
    {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) {g : Hd} (hg : IsGroupLikeElem k g)
    {μ : Module.Dual ℤ Λ} (h : Pd.torus g = AddMonoidAlgebra.single μ 1) :
    ∃ O : RepresentationSheaf X η, IsUnit (sheafClass O.1) ∧ ∀ y hM, IsSimpleOfWeightAt
      P.toBorelTorus ((S ≫ (automorphicFamily k H X).ι).app _
        ((fromSpreadSheaves X BG 0).app _ O.1).1) hM y (-μ.toAddMonoidHom) := by
  have : Algebra.Smooth k Hd := hHd.1
  obtain ⟨d, hd, -⟩ := exists_isRepresentationClass hη
  let V := FDComod.characterObj _ hg.antipode
  have hV : Simple V := FDComod.simple_of_finrank_eq_one _ (Module.finrank_self k)
  have hV' : Pd.toBorelTorus.IsHighestWeight V (-μ) := by
    refine FDComod.isHighestWeight_characterObj _ _ (left_inv_eq_right_inv
      (a := AddMonoidAlgebra.single μ 1) (by
        rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul, AddMonoidAlgebra.one_def])
      ?_).symm
    exact h ▸ (map_mul Pd.torus _ _).symm.trans ((congrArg _ hg.mul_antipode_cancel).trans
      (map_one _))
  obtain ⟨O, hO⟩ : ∃ O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌,
    sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) (d (degreeZero V)) :=
    exists_sheafClass_eq _
  refine ⟨⟨O, V, _, hd _, hO⟩, ?_, fun y hM =>
    hS.2.2.2.1 V _ _ hV hV' (isGivenByRepresentation_ofComodule (hd _) hO) hM y⟩
  exact (congrArg IsUnit hO).mpr
    ((isUnit_of_isRepresentationClass_characterObj hη hg.antipode (hd _)).map _)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : IsSatakeMap P Pd η S} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (hb : IsColourValue hS.1 hG b) (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))

include hH hb in
/-- **Invertible sheaves act by equivalences** at a point. -/
theorem isEquivalence_hoActionAtPoint
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (h : IsUnit (sheafClass O)) : (hoActionAtPoint b x O).IsEquivalence := by
  obtain ⟨v, hv, hv'⟩ := isUnit_iff_exists.1 h
  obtain ⟨O', rfl⟩ := exists_sheafClass_eq v
  obtain ⟨U, hU⟩ := exists_sheafClass_eq (1 : SheafClasses (spreadPrestack X BG (Labels.{u} 0)))
  obtain ⟨i⟩ := nonempty_actionAtPoint_iso_id hH (hS := hS) hb x hU
  obtain ⟨j⟩ := nonempty_actionAtPoint_comp_iso hH (hS := hS) hb x (hU.trans hv.symm)
  obtain ⟨j'⟩ := nonempty_actionAtPoint_comp_iso hH (hS := hS) hb x (hU.trans hv'.symm)
  exact (CategoryTheory.Equivalence.mk _ (hoActionAtPoint b x O') (i.symm ≪≫ j)
    (j'.symm ≪≫ i)).isEquivalence_functor

end SatakeTheory.MainEquivalence

end
