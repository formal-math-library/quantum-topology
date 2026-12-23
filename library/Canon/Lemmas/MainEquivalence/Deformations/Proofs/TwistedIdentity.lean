import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PointThickening
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.FamilyMaps
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.PrestackProducts

/-!
# Deformations of the identity of local systems

Let `B` act on the values `Z` of local systems, as the torsors of a central one-parameter group act
on those of a group.  A family of local systems in `B` over a derived point that is trivial over the
closed point gives a deformation of the identity of the local systems in `Z`.

## Main results

* `SatakeTheory.MainEquivalence.exists_twistedIdentity`: the deformation.
* `SatakeTheory.MainEquivalence.pullbackClass_twist`: the classes of its inverse images.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsSpectral LanglandsSpectral.RankOne LanglandsStatement SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {O B Y Z : Prestack k}

/-- **The class of a twist** of a family of local systems. -/
theorem pullbackClass_twist {φ : prod O (schemeDeRham X) ⟶ B} {a : prod B Z ⟶ Z}
    {f : prod O (localSystems X Z) ⟶ localSystems X Z} (hf : familyOfMap f =
      prod.lift (prod.map (prod.fst _ _) (𝟙 _) ≫ φ) (familyOfMap (prod.snd _ _)) ≫ a)
    {l : SheafClasses B} {c : SheafClasses Z} (h : pullbackClass a c =
      pullbackClass (prod.fst B Z) l * pullbackClass (prod.snd B Z) c) (e : Y ⟶ schemeDeRham X) :
    pullbackClass (prod.map f e ≫ universalMap X Z) c =
      pullbackClass (prod.map (prod.fst O _) e ≫ φ) l *
        pullbackClass (prod.map (prod.snd O _) e ≫ universalMap X Z) c := by
  have h₁ (g : prod O (localSystems X Z) ⟶ localSystems X Z) :
      prod.map g e ≫ universalMap X Z = prod.map (𝟙 _) e ≫ familyOfMap g := by
    rw [familyOfMap, ← Category.assoc, prod.map_map, Category.id_comp, Category.comp_id]
  rw [h₁, h₁, hf, ← pullbackClass_pullbackClass, ← pullbackClass_pullbackClass _ a, h, map_mul,
    map_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass, pullbackClass_pullbackClass,
    pullbackClass_pullbackClass, Category.assoc, prod.lift_fst, Category.assoc, prod.lift_snd,
    ← Category.assoc, prod.map_map, Category.id_comp, Category.comp_id]

variable [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Deformations of the identity of local systems** by twists with a family of torsors that is
trivial over the closed point. -/
theorem exists_twistedIdentity (D : DerivedPoint hm O) {o : point k ⟶ B} {a : prod B Z ⟶ Z}
    (ha : AreNaturallyEquivalentOver Z.proj (Hom.points (prod.lift (toPoint Z ≫ o) (𝟙 Z) ≫ a))
      (Hom.points (𝟙 Z))) {φ : prod O (schemeDeRham X) ⟶ B}
    (hφ : AreNaturallyEquivalentOver B.proj (Hom.points (prod.map D.baseIncl (𝟙 _) ≫ φ))
      (Hom.points (toPoint _ ≫ o))) :
    ∃ f : prod O (localSystems X Z) ⟶ localSystems X Z, familyOfMap f =
        prod.lift (prod.map (prod.fst _ _) (𝟙 _) ≫ φ) (familyOfMap (prod.snd _ _)) ≫ a ∧
      IsPointwiseEquivalence (D.incl (prod.fst _ _) ≫ f) := by
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  obtain ⟨f, hf⟩ := exists_familyOfMap_eq (prod.lift
    (prod.map (prod.fst O (localSystems X Z)) (𝟙 _) ≫ φ) (familyOfMap (prod.snd _ _)) ≫ a)
  refine ⟨f, hf, (isPointwiseEquivalence_iff_of_equivalent ?_).2
    (pointThickening D (localSystems X Z)).isPointwiseEquivalence_comp⟩
  let i := D.incl (prod.fst O (localSystems X Z))
  let t := prod.map (D.toBase (prod.fst O (localSystems X Z))) (𝟙 (schemeDeRham X))
  let ψ := familyOfMap (i ≫ prod.snd O (localSystems X Z))
  have h₁ : i ≫ prod.fst O (localSystems X Z) = D.toBase (prod.fst _ _) ≫ D.baseIncl :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (D.isPullback _).w.symm)
  have h₂ : AreNaturallyEquivalentOver (prod B Z).proj
      (Hom.points (prod.lift (t ≫ prod.map D.baseIncl (𝟙 _) ≫ φ) ψ))
      (Hom.points (prod.lift (t ≫ toPoint _ ≫ o) ψ)) :=
    areNaturallyEquivalentOver_lift ψ (CatTransfer.areNaturallyEquivalentOver_comp_left
      (Hom.points t) hφ)
  have h₃ : AreNaturallyEquivalentOver Z.proj
      (Hom.points (prod.lift (t ≫ prod.map D.baseIncl (𝟙 _) ≫ φ) ψ ≫ a))
      (Hom.points (prod.lift (t ≫ toPoint _ ≫ o) ψ ≫ a)) :=
    CatTransfer.areNaturallyEquivalentOver_comp_right (Hom.points a) (Hom.points_proj a) h₂
  have h₄ : AreNaturallyEquivalentOver Z.proj
      (Hom.points (ψ ≫ prod.lift (toPoint Z ≫ o) (𝟙 Z) ≫ a)) (Hom.points (ψ ≫ 𝟙 Z)) :=
    CatTransfer.areNaturallyEquivalentOver_comp_left (Hom.points ψ) ha
  have e₁ : familyOfMap (i ≫ f) = prod.lift (t ≫ prod.map D.baseIncl (𝟙 _) ≫ φ) ψ ≫ a := by
    rw [familyOfMap_comp, hf, ← Category.assoc]
    refine congrArg (· ≫ a) (prod.hom_ext ?_ ?_)
    · rw [Category.assoc, prod.lift_fst, prod.lift_fst, ← Category.assoc, ← Category.assoc,
        prod.map_map, prod.map_map, h₁]
    · rw [Category.assoc, prod.lift_snd, prod.lift_snd, ← familyOfMap_comp]
  have e₂ : prod.lift (t ≫ toPoint _ ≫ o) ψ ≫ a = ψ ≫ prod.lift (toPoint Z ≫ o) (𝟙 Z) ≫ a := by
    refine (congrArg (· ≫ a) (prod.hom_ext ?_ ?_)).trans (Category.assoc _ _ _)
    · rw [Category.assoc, prod.lift_fst, prod.lift_fst, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ o) (toPoint_ext _ _)
    · rw [Category.assoc, prod.lift_snd, prod.lift_snd, Category.comp_id]
  refine areNaturallyEquivalentOver_of_familyOfMap ?_
  rw [← e₁, e₂] at h₃
  rw [Category.comp_id] at h₄
  exact CatTransfer.areNaturallyEquivalentOver_trans Z.property.isCoCartesianFibration h₃ h₄

end SatakeTheory.MainEquivalence

end
