import Canon.Lemmas.LanglandsSpectral.TORI.Proofs.ClassifyingProduct
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.GeneratorMultiplicative
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.PointExtensions
import Canon.Lemmas.SatakeTheory.Unique.CharacterPoints
import Canon.Lemmas.SatakeTheory.Unique.Proofs.WeightClasses

/-!
# Characters at trivial torsors

The sheaf of a character of a diagonalisable group is trivial on every prestack with an initial
point that goes to a trivial torsor, since the map to the classifying stack factors through the
point.

## Main results

* `SatakeTheory.MainEquivalence.pullbackClass_eq_one_of_isStronglyInitial`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Type} [AddCommGroup X] {P Z : Prestack k}
  {η : classifyingPoints k (AddMonoidAlgebra k X) ⟶ Z.obj}

/-- The sheaf of a character is trivial on a prestack with an initial point that goes to a trivial
torsor. -/
theorem pullbackClass_eq_one_of_isStronglyInitial
    (hη : IsClassifyingStack k (AddMonoidAlgebra k X) η) {f : P ⟶ Z} {z : P.points _⦋0⦌}
    (hz : IsStronglyInitial z) {a : TrivialTorsors k (AddMonoidAlgebra k X)}
    (ha : (Hom.points f).app _ z = η.left.app (op ⦋0⦌) (nerveEquiv.symm a)) {χ : X}
    {c : SheafClasses Z}
    (hc : ∀ M : ComoduleComplex k _, M.IsWeightLine χ → IsRepresentationClass η M c) :
    pullbackClass f c = 1 := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨η₀, hη₀⟩ := LanglandsSpectral.exists_isClassifyingStack_point (k := k)
    (H := AddMonoidAlgebra k (Fin 0 → ℤ)) fun R => ⟨fun _ _ =>
      characterHom_injective (AddMonoidHom.ext fun χ => by
        rw [Subsingleton.elim χ 0, map_zero, map_zero])⟩
  let ζ : X →+ (Fin 0 → ℤ) := 0
  obtain ⟨t, ht⟩ := exists_isExtension (hη₀.2.2 Z.obj Z.property hη.2.1) η
    (classifyingFunctor (AddMonoidAlgebra.mapDomainBialgHom k ζ))
  obtain ⟨E, hE⟩ := exists_weightClass hη₀
  have h₁ : pullbackClass t c = 1 :=
    (pullbackClass_weightClass ζ hη₀ ht hc fun M hM => hE 0 M hM).trans (map_one E)
  have h₂ : AreNaturallyEquivalentOver Z.proj (Hom.points f) (Hom.points (toPoint P ≫ t)) := by
    refine leftFibrations.areNaturallyEquivalentOver_of_vertex Z.property z
      (SSet.yonedaEquiv_symm_zero z ▸ hz.leftAnodyne) ?_ ?_
    · rw [Hom.points_proj, Hom.points_proj]
    · let b : TrivialTorsors k (AddMonoidAlgebra k (Fin 0 → ℤ)) := ⟨a.base, PUnit.unit⟩
      have h := CatTransfer.areNaturallyEquivalentOver_comp_left
        (SSet.const (nerveEquiv.symm b) : (Δ[0] : SSet.{u + 1}) ⟶ _) ht
      have e₁ : (Hom.points (toPoint P ≫ t)).app _ z =
          (η₀.left ≫ Hom.points t).app (op ⦋0⦌) (nerveEquiv.symm b) := by
        have e : (Hom.points (toPoint P)).app _ z = η₀.left.app (op ⦋0⦌) (nerveEquiv.symm b) := by
          have h' {x y : (Prestack.point k).points _⦋0⦌}
              (h : (Prestack.point k).proj.app _ x = (Prestack.point k).proj.app _ y) : x = y := h
          have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app ((Hom.points_proj
            (toPoint P)).trans (Hom.points_proj f).symm) (op ⦋0⦌)) z
          have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌))
            (nerveEquiv.symm a)
          have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η₀) (op ⦋0⦌))
            (nerveEquiv.symm b)
          refine h' (h₁.trans ((congrArg (Z.proj.app _) ha).trans (h₂.trans (Eq.trans ?_ h₃.symm))))
          exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
            (ComposableArrows.ext₀ rfl)
        exact congrArg ((Hom.points t).app (op ⦋0⦌)) e
      have e₂ : (Hom.points f).app _ z = ((ClassicalPrestack.animatedPointsMap (classifyingFunctor
          (AddMonoidAlgebra.mapDomainBialgHom k ζ))).left ≫ η.left).app (op ⦋0⦌)
            (nerveEquiv.symm b) :=
        ha.trans (congrArg (η.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
      rw [e₁, e₂]
      exact CatTransfer.areNaturallyEquivalentOver_symm Z.property.isCoCartesianFibration
        ((congrArg₂ (AreNaturallyEquivalentOver Z.proj) (SSet.const_comp _ _)
          (SSet.const_comp _ _)).mp h)
  rw [pullbackClass_eq_of_areNaturallyEquivalentOver h₂, ← pullbackClass_pullbackClass, h₁, map_one]

end SatakeTheory.MainEquivalence

end
