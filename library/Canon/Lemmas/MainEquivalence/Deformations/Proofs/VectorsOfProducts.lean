import Canon.Lemmas.LanglandsSpectral.LS.ConstantVertex
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.ReachedFamilies
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.OperatorsOnProducts
import Canon.Lemmas.MainEquivalence.Deformations.VectorsByAdjunction
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.KeptImages
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.UnitBijective
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TupleStrata
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafPullback
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorArrows

/-!
# Vectors from products

On a family of local systems over a field the maps from the value of a sheaf are seen on the
vectors that come from integrals of products, as the direct image of the structure sheaf is reached
from these.

## Main results

* `SatakeTheory.MainEquivalence.hasVectorsFrom_isOperatorOn`
* `SatakeTheory.MainEquivalence.HasVectorsFrom.restrict`: the same on an equivalent family.
-/

noncomputable section

universe u

open CategoryTheory Category MonoidalCategory Limits Pretriangulated DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsSpectral LanglandsSpectral.RankOne SSet Simplicial
  LanglandsStatement AlgebraicGeometry CommDGAlgCat SatakeTheory.Tori Opposite
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.MainEquivalence

section Sheaves

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- **Over a field** maps of modules are seen on the shifts of the algebra. -/
theorem eq_zero_of_forall_freeModule (hA : IsField (zeroHomology R.1))
    (hR : ∀ n : ℤ, n ≠ 0 → ∀ f : (freeModule R)⟦n⟧ ⟶ freeModule R, f = 0)
    {V V' : StableHomotopy (isStableCategory_moduleCategory R)} {f : V ⟶ V'}
    (h : ∀ (n : ℤ) (x : (freeModule R)⟦n⟧ ⟶ V), x ≫ f = 0) : f = 0 := by
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_moduleCategory R)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
      (fun K hK p => moduleCategory_exists_isColimitCocone R K hK p)
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_moduleCategory R)) := by
    obtain ⟨_, hp⟩ := exists_isPresentable_moduleCategory R
    exact locallySmall_hoFunctor hp.2.1
  let := hA.toField
  have hρ : Function.Bijective (algebraMap (zeroHomology R.1) (End (freeModule R))) := by
    refine (congrArg Function.Bijective (funext fun r => ?_)).mp
      (bijective_smul_id_freeModule (R := R))
    exact (Algebra.algebraMap_eq_smul_one r).symm
  have hc : factorsFiniteSums.{u} (StableHomotopy (isStableCategory_moduleCategory R))
      (freeModule R) := by
    let := hoPreadditive (isStableCategory_moduleCategory R)
    have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
      inferInstanceAs (HasBinaryBiproducts (StableHomotopy (isStableCategory_moduleCategory R)))
    obtain ⟨i⟩ := nonempty_shift_freeModule_iso R 0
    exact (factorsFiniteSums.{u} (StableHomotopy (isStableCategory_moduleCategory R))).prop_of_iso
      (i.symm ≪≫ (shiftFunctorZero _ ℤ).app _) (factorsFiniteSums_shift_unit R 0)
  have hs (a b : ℤ) (hab : a ≠ b) (g : (freeModule R)⟦a⟧ ⟶ (freeModule R)⟦b⟧) : g = 0 := by
    refine (shiftFunctor _ (-b)).map_injective ?_
    rw [Functor.map_zero]
    refine (cancel_epi ((shiftFunctorAdd _ a (-b)).hom.app _)).1 ((cancel_mono
      ((shiftFunctorCompIsoId _ b (-b) (add_neg_cancel b)).hom.app _)).1 ?_)
    exact (hR (a + -b) (by omega) _).trans (by simp)
  obtain ⟨J, n, i, ⟨hi⟩⟩ :=
    exists_isColimit_shifts hρ hc (fun X hX => isZero_of_forall_hom_eq_zero hX) hs V
  exact Cofan.IsColimit.hom_ext hi _ _ fun j => (h (n j) (i j)).trans comp_zero.symm


attribute [local instance] additiveColours

variable {S Y : Prestack k} {x : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
  {B : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- On an affine family over a field maps of sheaves are seen on the inverse images of the shifts of
the unit. -/
theorem eq_zero_of_forall_unit (σ : S ⟶ Y) (hx : IsStronglyInitial x)
    (hxB : (dgPoints.algebra S).app _ x = algebraVertex B) (hB : IsField (zeroHomology B.1))
    (hB' : ∀ n : ℤ, n ≠ 0 → ∀ f : (freeModule B)⟦n⟧ ⟶ freeModule B, f = 0) {V V' : sheafColours S}
    {f : V ⟶ V'} (h : ∀ (n : ℤ) (y : (colourPullback σ).obj ((toColours Y).obj
      ((hoObj (structureSheaf Y))⟦n⟧)) ⟶ V), y ≫ f = 0) : f = 0 := by
  have hσ : (dgPoints.algebra Y).app _ ((dgPointsMap σ).app _ x) = algebraVertex B := by
    rw [← hxB, ← dgPointsMap_algebra σ]
    rfl
  have : (toColours S).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours (sheafTensor _)
  have : (pointValueFunctor hxB).IsEquivalence := StableHomotopy.isEquivalence_map
    (isEquivalence_pointValue (isCoCartesianFamily_moduleFamilyProj k).1 hxB hx)
  let Ψ := (toColours S).inv ⋙ pointValueFunctor hxB
  refine Ψ.map_injective ((eq_zero_of_forall_freeModule hB hB' fun n z => ?_).trans
    (Ψ.map_zero _ _).symm)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_moduleCategory B) (preservesSmallColimits_pointValue hσ)
  have h' : inverseImage σ ⋙ pointValueFunctor hxB = pointValueFunctor hσ :=
    (StableHomotopy.map_comp _ _).symm.trans
      (congrArg _ (underlyingPullback_comp_pointValue _ hxB rfl hσ))
  have h𝒪 : (pointValueFunctor hσ).obj (hoObj (structureSheaf Y)) = freeModule B :=
    congrArg hoObj (pointValue_structureSheaf hσ)
  let v : (freeModule B)⟦n⟧ ≅ Ψ.obj ((colourPullback σ).obj ((toColours Y).obj
      ((hoObj (structureSheaf Y))⟦n⟧))) :=
    (shiftFunctor _ n).mapIso (eqToIso h𝒪.symm) ≪≫
      ((pointValueFunctor hσ).commShiftIso n).symm.app (hoObj (structureSheaf Y)) ≪≫
        (eqToIso h'.symm).app _ ≪≫ (pointValueFunctor hxB).mapIso
          ((toColours S).asEquivalence.unitIso.app _ ≪≫ (toColours S).inv.mapIso
            ((InfinityCat.Operators.underlyingToColoursIso
              (isSymmetricMonoidalFunctor_pullback σ)).app _).symm)
  obtain ⟨y, hy⟩ := Ψ.map_surjective (v.inv ≫ z)
  rw [(Iso.inv_comp_eq v).1 hy.symm, assoc, ← Ψ.map_comp, h n y, Ψ.map_zero, comp_zero]

variable {A : Type*} [Category* A] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {U : A ⥤ sheafColours W} {T : sheafColours (localSystems X W)}
  (θ : ∀ a : A, (ColourProduct.pointValues X U).obj a ⟶ (ColourProduct.pointValues X U).obj a ⊗
    (colourPullback (forgetTuple X W PUnit)).obj T)

/-- **Vectors come from products**: on a family of local systems over a field the maps from the
value of a sheaf are seen on the vectors that come from integrals of products, if the family is
reached from these. -/
theorem hasVectorsFrom_isOperatorOn (hY : IsPerfectArtinStack (localSystems X W))
    {w : S.points _⦋0⦌} (hw : IsStronglyInitial w) {K : CommAlgCat.{u} k} (hK : IsField K)
    (hwK : S.proj.app (op ⦋0⦌) w = constantVertex K) {σ : S ⟶ localSystems X W}
    (hσ : leftFibrations (Hom.points σ)) (M : sheafColours (localSystems X W))
    (h : ∀ {F : StableHomotopy (isStableCategory_qcoh (localSystems X W)) ⥤
        StableHomotopy (isStableCategory_qcoh (localSystems X W))} [F.CommShift ℤ]
        [F.IsTriangulated] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F] {P}
        (_ : factorsFiniteSums.{u} _ P) {Q} (_ : inverseImage σ ⊣ Q),
      reachedObjects (IsProductColour U) F P (Q.obj (hoObj (structureSheaf S)))) :
    HasVectorsFrom (Set.range fun i : ℤ => (toColours (localSystems X W)).obj
      ((hoObj (structureSheaf (localSystems X W)))⟦i⟧)) (fun _ g => IsOperatorOn θ g)
        (colourPullback σ) M := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have := animatedAlgebras.quasicategory k
  obtain ⟨j, hj⟩ := exists_iso_discreteVertex _ hwK
  obtain ⟨w', -, hw', hwK', -⟩ :=
    S.property.exists_isStronglyInitial_of_invertible hw rfl j hj.nonempty_invStruct
  obtain ⟨x, hx, hxK⟩ := Tori.exists_dgPoint_of_isStronglyInitial hw' hwK'
  obtain ⟨Γ, adj, hΓ⟩ :=
    exists_affineProjection hm σ hσ (isAffineMorphism_of_isArtinStack hY.1 σ hx)
  obtain ⟨Q, ⟨a⟩⟩ := exists_rightAdjoint_inverseImage hY σ hx hxK
  let q : (toColours _).obj (Q.obj (hoObj (structureSheaf S))) ≅ Γ.obj (𝟙_ _) :=
    (colourImageIso Q).symm ≪≫ ((colourAdjunction (hm := hm) a).rightAdjointUniq adj).app (𝟙_ _)
  have : IsIso (adj.projectionMapRight (𝟙_ (sheafColours S)) M) := by
    have := hΓ M (𝟙_ _)
    rw [Adjunction.projectionMapRight_eq]
    infer_instance
  obtain ⟨F, rfl, ⟨_, _⟩, _⟩ := exists_isTriangulated_tensorClass (toSkeleton M)
  obtain ⟨t⟩ := nonempty_toSheafColours_comp_tensorRight_iso M
  have : (toColours (localSystems X W)).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours (sheafTensor _)
  have : (toColours (localSystems X W)).Additive := Functor.additive_of_preserves_binary_products _
  have := additive_colourPullback σ
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (localSystems X W)) hY.2.1.2.1
  refine fun {_} => hasVectorsFrom_of_adjunction (M := M) adj (fun f hf => ?_) ?_
  · exact eq_zero_of_forall_unit σ hx hxK ((resolvedZeroHomologyEquiv K).toMulEquiv.isField hK)
      (fun _ hn => hom_shift_freeModule_eq_zero K hn) fun n y => hf _ ⟨n, rfl⟩ y
  · rintro _ ⟨i, rfl⟩ b
    exact mem_closure_of_reachedObjects (E := toColours (localSystems X W)) t
      (h ((factorsFiniteSums.{u} _).le_shift i _ (factorsFiniteSums_structureSheaf hY)) a) q
      (fun N hN => hN.exists_isOperatorOn θ) b

end Sheaves

open SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y O S S' : Prestack k}
  [Preadditive (ColoursQCoh hm S)] [Preadditive (ColoursQCoh hm S')] {T M : ColoursQCoh hm Y}
  {𝒰 : Set (ColoursQCoh hm Y)} {𝒩 : ∀ N : ColoursQCoh hm Y, (N ⟶ N ⊗ T) → Prop}

/-- Vectors are the same if the family is restricted to another one through an equivalence. -/
theorem HasVectorsFrom.restrict {σ : S ⟶ Y} (h : HasVectorsFrom 𝒰 𝒩 (pullbackColourMap hm σ) M)
    {u : S' ⟶ S} (hu : InfinityCat.IsEquivalence (Hom.points u)) {f : O ⟶ Y} {ι : S' ⟶ O}
    (w : ι ≫ f = u ≫ σ) :
    HasVectorsFrom 𝒰 𝒩 (pullbackColourMap hm f ⋙ pullbackColourMap hm ι) M :=
  have := isEquivalence_pullbackColourMap hm u hu
  let C := colourPullbacks hm
  let i : pullbackColourMap hm σ ⋙ pullbackColourMap hm u ≅
      pullbackColourMap hm f ⋙ pullbackColourMap hm ι := C.comp w.symm ≪≫ (C.comp rfl).symm
  have : NatTrans.IsMonoidal i.hom :=
    inferInstanceAs (NatTrans.IsMonoidal ((C.comp w.symm).hom ≫ (C.comp rfl).inv))
  h.of_iso i

end SatakeTheory.MainEquivalence

end
