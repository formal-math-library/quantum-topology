import Canon.Lemmas.LanglandsSpectral.RK1.InitialObjectUnique
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.TwistClasses
import Canon.MainEquivalence.ParabolicLevel

/-!
# The twist of torsors by a central one-parameter group

A central one-parameter group of an affine group `M` gives a map that twists torsors of `M` by
torsors of the multiplicative group.  The twist by the trivial torsor is the identity, and along the
twist the sheaf of a representation of `M` of weight `w` is multiplied by the sheaf of the character
`w`.

## Main results

* `SatakeTheory.MainEquivalence.exists_trivialPoint`: the trivial torsor as a point of a classifying
  stack.
* `SatakeTheory.MainEquivalence.exists_centralTwist`: the twist.
-/

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.ClassicalPrestack InfinityCat Simplicial Opposite

noncomputable section

namespace SatakeTheory.MainEquivalence

section Functors

variable {k : Type u} [CommRing k] (K : CommAlgCat.{u} k ⥤ GrpCat.{u})

/-- The trivial torsors as a map from the torsors of the trivial group. -/
def ofTrivial : (classifying (affineGroupFunctor k k)).toBasedCategory ⥤ᵇ
    (classifying K).toBasedCategory where
  obj a := ⟨a.base, PUnit.unit⟩
  map f := ⟨f.base, 1, rfl⟩
  map_id _ := rfl
  map_comp _ g := ActedFunctor.QuotientPoint.Hom.ext rfl
    ((mul_one _).symm.trans (congrArg (_ * ·) (map_one (K.map g.base).hom).symm))
  w := rfl

variable (k) in
/-- A trivial torsor with the trivial torsor of the multiplicative group. -/
def withTrivial (C : Type u) [CommRing C] [HopfAlgebra k C] :
    (classifying (affineGroupFunctor k C)).toBasedCategory ⥤ᵇ
      (torsorPairs k C).toBasedCategory where
  obj a := ⟨a.base, PUnit.unit⟩
  map f := ⟨f.base, (1, f.elem), rfl⟩
  map_id _ := rfl
  map_comp _ g := ActedFunctor.QuotientPoint.Hom.ext rfl (Prod.ext ((mul_one _).symm.trans
    (congrArg (_ * ·)
      (map_one ((affineGroupFunctor k (AddMonoidAlgebra k ℤ)).map g.base).hom).symm)) rfl)
  w := rfl

end Functors

variable {k : Type u} [Field k]

/-- **The trivial torsor** as a point of a classifying stack. -/
theorem exists_trivialPoint {H : Type u} [CommRing H] [HopfAlgebra k H] {BH : Prestack k}
    (η : classifyingPoints k H ⟶ BH.obj) (η₀ : classifyingPoints k k ⟶ (point k).obj) :
    ∃ o : point k ⟶ BH,
      (Hom.points o).app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (nerveEquiv.symm (CommAlgCat.of k k))) = η.left.app (op ⦋0⦌) (trivialTorsor k H) ∧
      IsExtension η₀ η (ofTrivial (affineGroupFunctor k H)) o := by
  have := animatedAlgebras.quasicategory k
  have := BH.property.innerFibration
  obtain ⟨σ, hσ, hσa⟩ := BH.property.exists_map_of_isStronglyInitial (𝟙 _)
    (isStronglyInitial_ofAlgebraFunctor_ground k) (η.left.app _ (trivialTorsor k H))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _)
  refine ⟨ObjectProperty.homMk (Over.homMk σ hσ), hσa, ?_⟩
  refine LanglandsSpectral.areNaturallyEquivalentOver_of_initial BH.property
    (x₀ := ⟨CommAlgCat.of k k, PUnit.unit⟩) ?_ ?_ ?_
  · exact IsInitial.ofUniqueHom (fun b => ⟨CommAlgCat.isInitialSelf.to b.base, 1, rfl⟩) fun b m =>
      ActedFunctor.QuotientPoint.Hom.ext (CommAlgCat.isInitialSelf.hom_ext _ _)
        (Units.ext (WithConv.ext (Subsingleton.elim _ _)))
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w η)).trans
      (Over.w (animatedPointsMap (ofTrivial (affineGroupFunctor k H)))))).trans ?_
    refine (Over.w η₀).symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (η₀.left ≫ ·) hσ.symm
  · have e : η₀.left.app (op ⦋0⦌) (trivialTorsor k k) = (animatedAlgebras.ofAlgebraFunctor k).app
        (op ⦋0⦌) (ComposableArrows.mk₀ (CommAlgCat.of k k)) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η₀) (op ⦋0⦌)) _).trans
        (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
    have e' : (animatedPointsMap (ofTrivial (affineGroupFunctor k H))).left.app (op ⦋0⦌)
        (trivialTorsor k k) = trivialTorsor k H := ComposableArrows.ext₀ rfl
    refine (congrArg (AreNaturallyEquivalentOver BH.obj.hom _) ?_).mp
      (CatTransfer.areNaturallyEquivalentOver_rfl _)
    refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    exact congrArg SSet.const ((congrArg (σ.app (op ⦋0⦌)) e).trans
      (hσa.trans (congrArg (η.left.app (op ⦋0⦌)) e'.symm)))

variable {C : Type u} [CommRing C] [HopfAlgebra k C] {BGm BM : Prestack k}
  {ηG : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BGm.obj} {ηM : classifyingPoints k C ⟶ BM.obj}

/-- Pairs with the trivial torsor of the multiplicative group. -/
theorem isExtension_withTrivial {η₀ : classifyingPoints k k ⟶ (point k).obj} {o : point k ⟶ BGm}
    (ho : IsExtension η₀ ηG (ofTrivial (affineGroupFunctor k (AddMonoidAlgebra k ℤ))) o) :
    IsExtension ηM (pairPoints ηG ηM
        (withFactorFst (ActedFunctor.point _) (affineGroupFunctor k C))
        (withFactorSnd (ActedFunctor.point _) (affineGroupFunctor k C)))
      (withTrivial k C) (prod.lift (toPoint BM ≫ o) (𝟙 BM)) := by
  have e₁ : (withTrivial k C).comp (withFactorFst (ActedFunctor.point _) (affineGroupFunctor k C)) =
      (toTrivial (affineGroupFunctor k C)).comp (ofTrivial _) := rfl
  have e₂ : (withTrivial k C).comp (withFactorSnd (ActedFunctor.point _) (affineGroupFunctor k C)) =
      BasedFunctor.id _ := rfl
  refine IsExtension.lift ?_ ?_
  · rw [e₁]
    exact isExtension_toPoint.comp ho
  · rw [e₂]
    exact isExtension_id

/-- The twist by the trivial torsor is the identity. -/
theorem withTrivial_comp {z : C →ₐc[k] AddMonoidAlgebra k ℤ} (hz : IsCentralCocharacter z) :
    (withTrivial k C).comp (centralTwistFunctor hz) = BasedFunctor.id _ :=
  basedFunctor_ext (CategoryTheory.Functor.hext (fun _ => rfl) fun _ b f => heq_of_eq
    (ActedFunctor.QuotientPoint.Hom.ext rfl
      ((congrArg (· * f.elem) (map_one (pointsPrecomp z b.base))).trans (one_mul f.elem))))

/-- **The twist of torsors by a central one-parameter group.**  It is the identity at the trivial
torsor. -/
theorem exists_centralTwist {k : Type u} [Field k] [CharZero k] {C : Type u} [CommRing C]
    [HopfAlgebra k C] {BGm BM : Prestack k}
    {ηG : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BGm.obj}
    {ηM : classifyingPoints k C ⟶ BM.obj} (hG : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ηG)
    (hM : IsClassifyingStack k C ηM) {z : C →ₐc[k] AddMonoidAlgebra k ℤ}
    (hz : IsCentralCocharacter z) :
    ∃ (o : point k ⟶ BGm) (a : prod BGm BM ⟶ BM),
      (Hom.points o).app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (nerveEquiv.symm (CommAlgCat.of k k))) = ηG.left.app (op ⦋0⦌) (trivialTorsor k _) ∧
      AreNaturallyEquivalentOver BM.proj (Hom.points (prod.lift (toPoint BM ≫ o) (𝟙 BM) ≫ a))
        (Hom.points (𝟙 BM)) ∧
      ∀ (w : ℤ) (V : FDComod.{u, u} k C), _root_.MainEquivalence.HasWeight z w V →
        ∀ c : SheafClasses BM, IsRepresentationClass ηM (degreeZero V) c → ∀ l : SheafClasses BGm,
          (∀ M : ComoduleComplex k (AddMonoidAlgebra k ℤ), M.IsWeightLine w →
            IsRepresentationClass ηG M l) →
              pullbackClass a c =
                pullbackClass (prod.fst BGm BM) l * pullbackClass (prod.snd BGm BM) c := by
  obtain ⟨η₀, -⟩ := exists_isClassifyingStack_trivial k
  obtain ⟨o, ho, ho'⟩ := exists_trivialPoint ηG η₀
  obtain ⟨a, ha⟩ := exists_isExtension (isLocalAlong_pairPoints hG hM
    (isPullback_withFactor (ActedFunctor.point _) (affineGroupFunctor k C)) hM.2.1) ηM
      (centralTwistFunctor hz)
  refine ⟨o, a, ho, IsExtension.areNaturallyEquivalentOver (hM.2.2 _ hM.1 hM.2.1)
    ((isExtension_withTrivial ho').comp ha) ?_,
      fun w V hV c hc l hl => pullbackClass_centralTwist hG hM ha hV hc hl⟩
  rw [withTrivial_comp]
  exact isExtension_id

end SatakeTheory.MainEquivalence
