import Canon.Lemmas.LanglandsSpectral.RK1.Component.Proofs.KernelRigidity
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SheafFunctor
import Canon.Lemmas.MainEquivalence.LeviWeights.WeightParts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.AddedLabel
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordSums
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.ColourPowers

/-!
# Words of labels are colours

A word of labels is a colour times a value at the fixed point.  So the words of irreducible
representations are colours of the sum of their weights, and an additive functor that is zero at the
colours of weights other than zero is zero at all words of pure labels of these weights.

## Main results

* `SatakeTheory.MainEquivalence.exists_isColour_labelWords`: words are colours.
* `SatakeTheory.MainEquivalence.isZero_obj_labelWords`: words of pure labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Opposite SSet Simplicial InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral MonoidalCategory
  SatakeTheory.CoarseFunctor SatakeTheory.Tori InfinityCat.Operators _root_.MainEquivalence

open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Words

variable {k : Type u} [Field k] [CharZero k]

/-- The sheaf of an object of the monoidal homotopy category. -/
theorem nonempty_ofSheafColours_iso {Y : Prestack k} {A : sheafColours Y}
    {a : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (h : toSkeleton A = sheafClass a) :
    Nonempty ((ofSheafColours Y).obj A ≅ hoObj a) := by
  have := quasicategory_qcoh Y
  have := isEquivalence_underlyingToColours (sheafTensor Y)
  have : (toSheafColours Y).IsEquivalence := this
  obtain ⟨i⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 h
  exact ⟨(toSheafColours Y).inv.mapIso i ≪≫
    ((toSheafColours Y).asEquivalence.unitIso.app (hoObj a)).symm⟩

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] (x : point k ⟶ schemeDeRham X)

/-- **Words are colours** times a value at the fixed point. -/
theorem exists_isColour_labelWords {B : Prestack k} {𝒱 𝒲 : Type*} [Category* 𝒱] [Category* 𝒲]
    (V : 𝒱 ⥤ sheafColours B) (F : 𝒲 ⥤ 𝒱) {n : ℕ} (L : 𝒱 × (Fin n → 𝒲))
    (P : sheafColours (pointTuples X n)) :
    ∃ N E, IsColour (universalMap X B)
      (fun j : ULift.{u} (Fin n) => toSkeleton (V.obj (F.obj (L.2 j.down)))) N E ∧
        Nonempty ((ofSheafColours _).obj ((labelWords x V F n).obj (L, P)) ≅
          (tensorClass (pullbackClass (evaluationAt x B) (toSkeleton (V.obj L.1)))).obj E) := by
  have := quasicategory_dgAlgebra k
  let c := pullbackClass (evaluationAt x B) (toSkeleton (V.obj L.1))
  let v (j : ULift.{u} (Fin n)) := toSkeleton (V.obj (F.obj (L.2 j.down)))
  have hp := isUniversallyLeftAdjointable_prodFst_tuplesDeRham (S := localSystems X B) X
    (ULift.{u} (Fin n))
  obtain ⟨m, hm⟩ := exists_sheafClass_eq (toSkeleton P)
  obtain ⟨e, he⟩ := exists_isPushedClass hp (valuesClass (universalMap X B) v *
    pullbackClass (prod.snd _ _) (toSkeleton P))
  obtain ⟨a, rfl⟩ := exists_sheafClass_eq e
  refine ⟨hoObj m, hoObj a, isColour_hoObj_iff.2 (hm ▸ he), ?_⟩
  obtain ⟨b, hb⟩ := exists_sheafClass_eq (sheafClass a * c)
  obtain ⟨i⟩ := Tori.nonempty_tensorClass_obj_iso hb
  have h₁ := he.mul_pullback (q := 𝟙 _) (r := 𝟙 _) hp (leftFibrations_points_prodFst _ _)
    IsPullback.of_id_fst c
  rw [RankOne.DerivedPoint.pullbackClass_id_apply, RankOne.DerivedPoint.pullbackClass_id_apply,
    ← hb] at h₁
  let W := (wordValues x V F n).obj L ⊗
    (LanglandsSpectral.colourPullback (prod.snd _ _)).obj P
  have hW : toSkeleton W = valuesClass (universalMap X B) v *
      pullbackClass (prod.snd _ _) (toSkeleton P) * pullbackClass (prod.fst _ _) c := by
    have h₂ : toSkeleton ((tensorTuples _ n).obj fun j =>
        (F ⋙ V ⋙ LanglandsSpectral.colourPullback (universalValue X B j)).obj (L.2 j)) =
          valuesClass (universalMap X B) v :=
      (toSkeleton_tensorTuple _).trans (Fintype.prod_equiv Equiv.ulift.symm _ _ fun j =>
        toSkeleton_colourPullback _ _)
    have h₃ : toSkeleton ((V ⋙ LanglandsSpectral.colourPullback (prod.fst _ (pointTuples X n) ≫
        evaluationAt x B)).obj L.1) = pullbackClass (prod.fst _ _) c :=
      (toSkeleton_colourPullback _ _).trans (pullbackClass_pullbackClass _ _ _).symm
    refine (Skeleton.toSkeleton_tensorObj _ _).trans (congrArg₂ (· * ·)
      ((Skeleton.toSkeleton_tensorObj _ _).trans (congrArg₂ (· * ·) h₃ h₂))
        (toSkeleton_colourPullback _ _)) |>.trans ?_
    rw [mul_assoc, mul_comm]
  rw [← hW] at h₁
  obtain ⟨η, hη⟩ := h₁.exists_isUniversalArrowTo
  obtain ⟨j⟩ := nonempty_iso_of_isUniversalArrowTo (Iso.refl W)
    ((integrateAdjunction X (localSystems X B) _).isUniversalArrowTo_unit W) hη
  obtain ⟨j'⟩ := nonempty_ofSheafColours_iso (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨j⟩)
  exact ⟨j' ≪≫ i.symm⟩

end Words

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {B : Type u} [CommRing B] [HopfAlgebra k B] {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} {BM : Prestack k}
  {ηM : classifyingPoints k B ⟶ BM.obj} {n : ℕ} {a : Fin n → ℤ} {b : ℤ}

/-- The product of a colour of irreducible representations with the value of one more representation
at a fixed point has the sum of the weights. -/
theorem IsColour.isWeightColour_tensor_value {V : Fin n → FDComod.{u, u} k B}
    {U : FDComod.{u, u} k B} {v : Fin n → SheafClasses BM} {c : SheafClasses BM}
    (hV : ∀ i, Simple (V i) ∧ HasWeight ζ (a i) (V i) ∧
      IsRepresentationClass ηM (degreeZero (V i)) (v i))
    (hU : Simple U ∧ HasWeight ζ b U ∧ IsRepresentationClass ηM (degreeZero U) c)
    {N : qcohHo.obj (op (tuplesDeRham X (ULift.{u} (Fin n))))}
    {E : StableHomotopy (isStableCategory_qcoh (localSystems X BM))}
    (h : IsColour (universalMap X BM) (fun i : ULift.{u} (Fin n) => v i.down) N E)
    (x : point k ⟶ schemeDeRham X) :
    IsWeightColour X ηM ζ (b + ∑ i, a i)
      ((tensorClass (pullbackClass (evaluationAt x BM) c)).obj E) := by
  let e : Option (ULift.{u} (Fin n)) ≃ Labels.{u} n :=
    (Equiv.optionCongr Equiv.ulift).trans ((finSuccEquiv n).symm.trans Equiv.ulift.symm)
  obtain ⟨N', h'⟩ := h.exists_tensor_value (c := c) x e
  rw [lift_comp_universalMap] at h'
  have h₁ : ∀ o : Option (ULift.{u} (Fin n)), Simple (o.elim U fun i => V i.down) ∧
      HasWeight ζ (o.elim b fun i => a i.down) (o.elim U fun i => V i.down) ∧
        IsRepresentationClass ηM (degreeZero (o.elim U fun i => V i.down))
          (o.elim c fun i => v i.down) :=
    Option.forall.2 ⟨hU, fun i => hV i.down⟩
  refine ⟨n, fun i => (e.symm i).elim U fun i => V i.down,
    fun i => (e.symm i).elim b fun i => a i.down, _, N', fun i => h₁ (e.symm i), ?_, h'⟩
  rw [e.symm.sum_comp fun i => i.elim b fun i => a i.down, Fintype.sum_option]
  exact congrArg (b + ·) (Equiv.ulift.sum_comp a)

attribute [local instance] additiveColours

/-- The functor from the monoidal homotopy category is additive. -/
theorem additive_ofSheafColours (Y : Prestack k) : (ofSheafColours Y).Additive := by
  have := quasicategory_dgAlgebra k
  have := isEquivalence_underlyingToColours (sheafTensor Y)
  let F : StableHomotopy (isStableCategory_qcoh Y) ⥤ sheafColours Y := toSheafColours Y
  have : F.IsEquivalence := this
  have : F.asEquivalence.functor.Additive :=
    LanglandsTheory.Hecke.additive_sheafToColours (isCoCartesianFamily_moduleFamilyProj k) Y
  exact Equivalence.inverse_additive F.asEquivalence

/-- **Words of pure labels**: an additive functor is zero at those of weights other than zero if it
is so at the colours of these weights. -/
theorem isZero_obj_labelWords [IsAlgClosed k] [Algebra.FiniteType k B]
    [ConnectedSpace (PrimeSpectrum B)] (hB : HopfAlgebra.IsReductive k B) {G : _}
    (hG : IsRealisation ηM G) {𝒰 : Type*} [Category* 𝒰] [Preadditive 𝒰]
    (F : sheafColours (localSystems X BM) ⥤ 𝒰) [F.Additive]
    (h : ∀ A, (∃ d ≠ 0, IsWeightColour X ηM ζ d ((ofSheafColours _).obj A)) → IsZero (F.obj A))
    {U : FDComod.{u, u} k B} {W : Fin n → FDComod.{u, u} k B} (hU : HasWeight ζ b U)
    (hW : ∀ j, HasWeight ζ (a j) (W j)) (h₀ : b + ∑ j, a j ≠ 0) (x : point k ⟶ schemeDeRham X)
    (P : sheafColours (pointTuples X n)) :
    IsZero (F.obj ((labelWords x hG.sheaves (𝟭 _) n).obj ((U, W), P))) := by
  have := hG.additive_sheaves
  obtain ⟨m, U', i, r, hU', hr⟩ := hU.exists_simpleParts hB
  choose J W' i' r' hW' hr' using fun j => (hW j).exists_simpleParts hB
  refine (isSumFor_labelWords F hr hr' P).isZero fun t => h _ ⟨_, h₀, ?_⟩
  obtain ⟨N, E, hE, ⟨j⟩⟩ := exists_isColour_labelWords x hG.sheaves (𝟭 _)
    (U' t.1, fun j => W' j (t.2 j)) P
  obtain ⟨m, V, w, v, N', hV, hw, hc⟩ := hE.isWeightColour_tensor_value (fun j =>
    ⟨(hW' j (t.2 j)).1, (hW' j (t.2 j)).2, hG.isRepresentationClass_sheaves _⟩)
      ⟨(hU' t.1).1, (hU' t.1).2, hG.isRepresentationClass_sheaves _⟩ x
  exact ⟨m, V, w, v, N', hV, hw, (exists_isUniversalArrowTo_iff (Iso.refl _) j.symm).1 hc⟩

end SatakeTheory.MainEquivalence

end
