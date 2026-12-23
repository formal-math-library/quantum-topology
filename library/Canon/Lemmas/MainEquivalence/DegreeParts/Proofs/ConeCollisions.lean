import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.WeightFunctions
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.CollidingFunctions
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.FunctionsNearTuples

/-!
# Functions of a degree where points coincide

Let the functions of an affine family over `V × T` near finite subsets of a curve have degrees.  At
a point of `T`, the functions of a degree near tuples of points restrict to the tuples in which
points coincide.  There they are the products of the functions whose weights are the multiplicities
of the points.  On the cone of highest weight vectors of a group these are the duals of the
representations of multiples of the highest weight.

See more: Beilinson and Drinfeld, *Chiral algebras*, Section 3.4.

## Main results

* `MainEquivalence.FunctionDegrees.pullbackClass_nearPoint`: these products.
* `MainEquivalence.FunctionDegrees.pullbackClass_nearPoint_cone`: the cone.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsStatement SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.Tori
  SatakeTheory.DerivedFoundations SatakeTheory.MainEquivalence HopfAlgebra SatakeTheory.Parabolic
  AlgebraicGeometry ClassicalLanglands
open scoped TensorProduct

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {κ : Type u} [Fintype κ] {m : ℕ} {q : ULift.{u} (Fin (m + 1)) → κ} (hq : Function.Surjective q)

section Degrees

variable [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {W' V T : Prestack k}
  {f : W' ⟶ prod V T} {G H : Type u} [CommRing G] [HopfAlgebra k G]
  [ConnectedSpace (PrimeSpectrum G)] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k G ⟶ (prod V T).obj}
  (hη : IsClassifyingStack k G η) (hG : IsReductive k G)
  (hW : IsPerfectArtinStack (localSystems X (prod V T))) {η' : classifyingPoints k H ⟶ V.obj}
  (hη' : IsClassifyingStack k H η') (hH : IsReductive k H)
  (hV : IsPerfectArtinStack (localSystems X V)) (hW' : IsDerivedStack W'.obj)
  (hT : IsDerivedStack T.obj) (hT' : IsPerfectArtinStack T)
  (hf : SSet.leftFibrations (Hom.points f)) (ha : IsAffineMorphism (Hom.points f))
  {c : (SheafClasses T)ˣ}
  (hc : HasWeights T fun n : ℤ => ((c ^ n : (SheafClasses T)ˣ) : SheafClasses T))
  {b : qcohHo.obj (op (ranSpread X (prod V T)))}
  {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X W')}

include hη hG hW hη' hH hV hW' hT hT' hf ha hc hq in
/-- **The functions of a degree near tuples of points**, where points coincide, are products of the
functions of the weights that are the multiplicities. -/
theorem FunctionDegrees.pullbackClass_nearPoint (d : FunctionDegrees c β) (π : point k ⟶ T)
    {A : κ → qcohHo.obj (op (prod V T))}
    (hA : ∀ j, toSkeleton ((toSheafColours _).obj (A j)) ∈ dualisableClasses (prod V T))
    {w : ∀ j, (sheafPullback f).obj (A j) ⟶ Tori.unitSheaf W'}
    (hw : ∀ j, IsDegreePart f (prod.fst V T) (pullbackClass (prod.snd V T)
      ((c ^ Nat.card {i // q i = j} : (SheafClasses T)ˣ) : SheafClasses T)) (w j)) :
    pullbackClass (distinctSpreadInclusion X V κ ≫ spreadDiagonal X V q)
        (toSkeleton (d.nearPoint π m).obj) =
      ∏ j, pullbackClass (distinctSpreadInclusion X V κ ≫ entryValue X V j)
        (pullbackClass (prod.lift (𝟙 V) (toPoint V ≫ π))
          (toSkeleton ((toSheafColours _).obj (A j)))) := by
  have h₀ := congrArg (FunctionClass.object _)
    (d.familyClass_stratum hη hG hW hη' hH hV hW' hT hT' hf ha hc m hq hA hw)
  rw [← pullFamilyClass_familyClass, object_pullFamilyClass, map_prod] at h₀
  have h := congrArg (pullbackClass (distinctSpreadMap X (prod.lift (𝟙 V) (toPoint V ≫ π)) κ)) h₀
  rw [map_prod, pullbackClass_pullbackClass] at h
  have h' : toSkeleton (d.nearPoint π m).obj =
      pullbackClass (spreadMap X (prod.lift (𝟙 V) (toPoint V ≫ π)) _)
        (toSkeleton ((toSheafColours _).obj (d.sheaf m).obj)) := toSkeleton_colourPullback _ _
  rw [h', pullbackClass_pullbackClass, stratum_spreadMap]
  refine h.trans (Finset.prod_congr rfl fun j _ => ?_)
  rw [object_pullFamilyClass, pullbackClass_pullbackClass, pullbackClass_pullbackClass,
    distinctSpreadMap_value]
  rfl

end Degrees

variable [IsSmoothProjectiveCurve X.hom] {BG BL Z : Prestack k} {H Λ : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {η : classifyingPoints k H ⟶ BG.obj}
  {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj} {T : BorelTorus k H Λ} {l : Λ →+ ℤ}
  {g : GroupLike k (ParabolicFunctions T.torus l)} {c : (SheafClasses BL)ˣ}
  {ζ' : (ClassicalPrestack.quotient (affineAction (invariantCoaction
    (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction T.torus) l)) g)))).animatedPoints ⟶ Z.obj}
  {f : Z ⟶ prod BG BL} {b : qcohHo.obj (op (ranSpread X (prod BG BL)))}
  {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X Z)}

include hq in
/-- **The functions of a degree on the cone** near tuples of points, where points coincide, are
products of duals of representations of multiples of the highest weight. -/
theorem FunctionDegrees.pullbackClass_nearPoint_cone (hH : IsReductive k H)
    (hη : IsClassifyingStack k H η) (hηL : IsClassifyingStack k _ ηL) (hl : T.IsDominant l)
    (hf : IsAffineQuotient (productClassifyingMap η ηL) _ ζ' f)
    (hc : IsRepresentationClass ηL (degreeZero (characterComodule
      (AddMonoidAlgebra.single (-1 : ℤ) (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _)))
        (c : SheafClasses BL)) (D : FunctionDegrees c β) (π : point k ⟶ BL)
    {V : κ → FDComod.{u, u} k H} [∀ j, Simple (V j)] {v : ∀ j, V j} (hv₀ : ∀ j, v j ≠ 0)
    (hv : ∀ j, (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction T.torus) l)).toLinearMap.lTensor
      (V j) ((V j).coact (v j)) = v j ⊗ₜ[k]
        ((g ^ Nat.card {i // q i = j} : GroupLike k _) : ParabolicFunctions T.torus l))
    {𝒱 𝒱' : κ → sheafColours BG} [∀ j, ExactPairing (𝒱 j) (𝒱' j)]
    (h𝒱 : ∀ j, IsRepresentationClass η (degreeZero (V j)) (toSkeleton (𝒱 j))) :
    pullbackClass (distinctSpreadInclusion X BG κ ≫ spreadDiagonal X BG q)
        (toSkeleton (D.nearPoint π m).obj) =
      ∏ j, pullbackClass (distinctSpreadInclusion X BG κ ≫ entryValue X BG j)
        (toSkeleton (𝒱' j)) := by
  obtain ⟨hΓ, _⟩ := isReductive_tensorProduct hH (isReductive_addMonoidAlgebra k ℤ)
  have := hH.1
  have := hΓ.1
  have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) := .trans (S := H) ‹_› inferInstance
  have hη₂ := isClassifyingStack_productClassifyingMap hη hηL
  choose A w hw hA using fun j =>
    exists_isDegreePart_of_semiInvariant hηL hc hH hη hl hf (hv₀ j) (hv j) (𝒱' := 𝒱' j) (h𝒱 j)
  rw [D.pullbackClass_nearPoint hq hη₂ hΓ (isPerfectArtinStack_localSystems hΓ hη₂) hη hH
    (isPerfectArtinStack_localSystems hH hη) hf.isUniversalMapTo.2.1 hηL.2.1
    (isPerfectArtinStack_of_isClassifyingStack hηL) hf.leftFibrations_points
    (hf.isAffineMorphism hη₂) (hasWeights_of_isRepresentationClass hηL hc) π
    (fun j => hA j ▸ mul_mem (pullbackClass_mem_dualisableClasses _
      ⟨𝒱' j, 𝒱 j, ⟨BraidedCategory.exactPairing_swap (𝒱 j) (𝒱' j)⟩, rfl⟩)
        (pullbackClass_mem_dualisableClasses _ (unit_mem_dualisableClasses _))) hw]
  refine Finset.prod_congr rfl fun j _ => congrArg _ ?_
  have h : pullbackClass π ((c ^ Nat.card {i // q i = j} : (SheafClasses BL)ˣ) : SheafClasses BL) =
      1 := by
    rw [Units.val_pow_eq_pow_val, map_pow, pullbackClass_character hηL hc, one_pow]
  rw [hA, map_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass, prod.lift_fst,
    prod.lift_snd, ← pullbackClass_pullbackClass, h, map_one, mul_one,
    LanglandsSpectral.RankOne.DerivedPoint.pullbackClass_id_apply]

end MainEquivalence

end
