import Canon.Lemmas.MainEquivalence.Deformations.LieValues
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ProductOperators
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ThickenedOperators
import Canon.Lemmas.SatakeTheory.Existence.Duals.ChevalleyDual
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.DeterminedPowers

/-!
# Deformation classes of products

Over a split first-order thickening, the class of a product of crystals and representations is given
by the operator of a derivation of the representations, as soon as this derivation reaches the Lie
algebra.  So the boundary of each map from a product to a direct image factors through the operator.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_givesClassOver`: the classes of the representations.
* `SatakeTheory.MainEquivalence.ColourProduct.givesClassOver`: the classes of the products.
* `SatakeTheory.MainEquivalence.IsProductOperator.exists_comp_map_boundary`: the boundary factors.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat
open AlgebraicGeometry LanglandsSpectral LanglandsSpectral.RankOne LanglandsStatement
open SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A natural derivation that reaches the Lie algebra gives all others by contraction. -/
theorem NaturalDerivation.ReachesLieAlgebra.exists_eq_comp_contract {k A : Type u} [Field k]
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    [TensorCat.IsSemisimple (FDComod.{u, u} k A)] {Q : FDComod.{u, u} k A}
    {w : NaturalDerivation (𝟭 (FDComod.{u, u} k A)) Q} (hw : w.ReachesLieAlgebra) :
    ∃ (V₀ V₀' : FDComod.{u, u} k A) (_ : ExactPairing V₀ V₀') (j : Q ⟶ V₀' ⊗ V₀),
      ∀ (S : FDComod.{u, u} k A) (θ : NaturalDerivation (𝟭 (FDComod.{u, u} k A)) S)
        (V : FDComod.{u, u} k A),
          θ.app V = w.app V ≫ V ◁ (j ≫ (tensorLeftHomEquiv V₀ V₀ V₀' S).symm (θ.app V₀)) := by
  obtain ⟨V₀, hV₀⟩ := HopfAlgebra.exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := A)
  obtain ⟨V₀', _, -⟩ := exists_exactPairing_dual V₀
  obtain ⟨j, hj⟩ := w.exists_eq_comp_contract (FDComod.lieAction_injective hV₀) (V₀' := V₀')
    fun ξ => (hw ξ).imp fun φ h => h V₀
  exact ⟨V₀, V₀', _, j, hj⟩

theorem withCoefficients_comp_right {A C : Type*} [Category* A] [Category* C] [MonoidalCategory A]
    [MonoidalCategory C] (W : A ⥤ C) [W.Monoidal] {V M E : A} {L L' : C} (h : V ⟶ M ⊗ E)
    (a : W.obj E ⟶ L) (b : L ⟶ L') :
    withCoefficients W h a ≫ W.obj M ◁ b = withCoefficients W h (a ≫ b) := by
  simp [withCoefficients]

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {O : Prestack k}

theorem additiveColours_eq (Y : Prestack k) : additiveColours Y = preadditiveColours hm Y :=
  have : Limits.HasBinaryBiproducts (ColoursQCoh hm Y) := inferInstance
  Subsingleton.elim (α := Preadditive (ColoursQCoh hm Y)) _ _

/-- **The class of a product** over a thickening: the Leibniz rule. -/
theorem ColourProduct.givesClassOver {A : Type*} [Category* A] {ι : Type u} {V : A ⥤ sheafColours W}
    {T : sheafColours (localSystems X W)}
    {θ : ∀ U : A, (pointValues X V).obj U ⟶ (pointValues X V).obj U ⊗
      (LanglandsSpectral.colourPullback (forgetTuple X W PUnit)).obj T}
    (D : SplitThickening hm O) (f : O ⟶ localSystems X W)
    (κ : (pullbackColourMap hm f ⋙ pullbackColourMap hm D.incl).obj T ⟶ D.triangle.degree)
    (hθ : ∀ U, D.GivesClassOver f κ (tuplesDeRham X PUnit) (θ U)) (M : ColourProduct A X ι) :
    D.GivesClassOver f κ (tuplesDeRham X ι) (M.operator θ) := by
  induction M with
  | crystal P =>
    have h (p : Preadditive (ColoursQCoh hm (prod (localSystems X W) (tuplesDeRham X ι))))
        (hp : p = preadditiveColours hm _) : D.GivesClassOver f κ (tuplesDeRham X ι)
          (p.homGroup ((pullbackColourMap hm (prod.snd _ (tuplesDeRham X ι))).obj P) _).zero := by
      subst hp
      exact D.givesClassOver_zero f κ P
    exact h _ (additiveColours_eq _)
  | value i U =>
    have h : tupleChange X W (fun _ : PUnit => i) =
        prod.map (𝟙 (localSystems X W)) (tuplesDiagonal X fun _ => i) :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.hom_ext
        ((Limits.pullback.lift_fst _ _ _).trans
          ((Category.comp_id _).symm.trans (Limits.pullback.lift_fst _ _ _).symm))
        ((Limits.pullback.lift_snd _ _ _).trans (Limits.pullback.lift_snd _ _ _).symm)))
    exact (hθ U).map h _
  | tensor M N hM hN =>
    have h (p : Preadditive (ColoursQCoh hm (prod (localSystems X W) (tuplesDeRham X ι))))
        (hp : p = preadditiveColours hm _) : D.GivesClassOver f κ (tuplesDeRham X ι)
          (leibniz (𝟙 _) (operator θ M) (𝟙 _) (operator θ N)) := by
      subst hp
      exact hM.tensor hN
    exact h _ (additiveColours_eq _)

variable [IsProper X.hom]

/-- **The boundary of a map from a product to a direct image** factors through the operator. -/
theorem IsProductOperator.exists_comp_map_boundary {A : Type*} [Category* A]
    {V : A ⥤ sheafColours W} {T : sheafColours (localSystems X W)}
    {θ : ∀ U : A, (ColourProduct.pointValues X V).obj U ⟶ (ColourProduct.pointValues X V).obj U ⊗
      (LanglandsSpectral.colourPullback (forgetTuple X W PUnit)).obj T}
    {N N' : StableHomotopy (isStableCategory_qcoh (localSystems X W))} {g : N ⟶ N'}
    (hg : IsProductOperator θ g) {D : SplitThickening hm O} {f : O ⟶ localSystems X W}
    {κ : (pullbackColourMap hm f ⋙ pullbackColourMap hm D.incl).obj T ⟶ D.triangle.degree}
    (hθ : ∀ U, D.GivesClassOver f κ (tuplesDeRham X PUnit) (θ U))
    {G : ColoursQCoh hm O ⥤ ColoursQCoh hm (localSystems X W)} (adj : pullbackColourMap hm f ⊣ G)
    (b : (toColours _).obj N ⟶ G.obj (D.push.obj (𝟙_ _))) :
    ∃ ψ : (toColours _).obj N' ⟶ G.obj (D.push.obj D.triangle.degree),
      b ≫ G.map D.triangle.boundary = (toColours _).map g ≫ ψ := by
  obtain ⟨m, M, η, j, hη, h⟩ := hg
  rw [withCoefficients, MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
  obtain ⟨ψ, hψ⟩ := ((M.givesClassOver D f κ hθ).of_universal
    (isUniversallyLeftAdjointable_prodFst_tuplesDeRham X _) hη
      (θ := (toColours _).map g ≫ j.hom) h).exists_comp_map_boundary adj b
  exact ⟨j.hom ≫ ψ, by rw [hψ, Category.assoc]⟩

/-- **The classes of the representations** over a thickening come from one map on the coefficients
of a derivation that reaches the Lie algebra. -/
theorem exists_forall_givesClassOver [IsAlgClosed k] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    [Algebra.FiniteType k Hd] [TensorCat.IsSemisimple (FDComod.{u, u} k Hd)]
    (V : FDComod.{u, u} k Hd ⥤ ColoursQCoh hm W) [V.Braided] [V.Additive]
    {Q : FDComod.{u, u} k Hd} {w : NaturalDerivation (𝟭 (FDComod.{u, u} k Hd)) Q}
    (hw : w.ReachesLieAlgebra) {T : sheafColours (localSystems X W)}
    {t : (ColourProduct.pointValues X V).obj Q ⟶
      (LanglandsSpectral.colourPullback (forgetTuple X W PUnit)).obj T}
    (ht : Functor.IsUniversalArrowTo _ t) (D : SplitThickening hm O) (f : O ⟶ localSystems X W) :
    ∃ κ : (pullbackColourMap hm f ⋙ pullbackColourMap hm D.incl).obj T ⟶ D.triangle.degree,
      ∀ {T' : sheafColours (localSystems X W)} {r : T ⟶ T'} {κ'},
        (pullbackColourMap hm f ⋙ pullbackColourMap hm D.incl).map r ≫ κ' = κ →
          ∀ U, D.GivesClassOver f κ' (tuplesDeRham X PUnit) (withCoefficients
            (ColourProduct.pointValues X V) (w.app U)
              (t ≫ (LanglandsSpectral.colourPullback _).map r)) := by
  obtain ⟨V₀, V₀', _, j, hj⟩ := hw.exists_eq_comp_contract
  have : (V ⋙ pullbackColourMap hm
      (restrictToTuple X W PUnit ≫ entryValue X W PUnit.unit)).Additive := inferInstance
  have (M N : FDComod.{u, u} k Hd) : Module.Finite k (M ⟶ N) :=
    inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
  obtain ⟨κ, hκ⟩ := D.exists_givesClassOver f (Y := tuplesDeRham X PUnit)
    (W := V ⋙ pullbackColourMap hm (restrictToTuple X W PUnit ≫ entryValue X W PUnit.unit))
    (w := w.app) (j := j) (t := T) (τ := t) (isUniversallyLeftAdjointable_prodFst_tuplesDeRham X _)
    (fun M => (exists_exactPairing_dual (k := k) (H := Hd) M).imp fun _ h => ⟨h.choose⟩) hj ht
  refine ⟨κ, ?_⟩
  rintro T' r κ' rfl U
  have h := (D.givesClassOver_comp_whiskerLeft (f := f) r _).2 (hκ U)
  exact (withCoefficients_comp_right (V ⋙ pullbackColourMap hm _) (w.app U) t
    ((pullbackColourMap hm (prod.fst _ _)).map r)) ▸ h

end SatakeTheory.MainEquivalence

end
