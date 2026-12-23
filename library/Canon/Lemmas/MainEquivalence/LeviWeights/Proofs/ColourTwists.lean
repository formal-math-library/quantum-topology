import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.FamilyMaps
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.TwistClasses
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.Edges
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.RepresentedMaps

/-!
# Weights of colours

A central one-parameter group of an affine group `M` twists local systems with values in the
classifying stack of `M` by constant torsors of the multiplicative group.  The colour of
representations on which it acts with the weights `w i` becomes its product with the sheaf of the
character `∑ i, w i`.

## Main results

* `SatakeTheory.MainEquivalence.IsColour.nonempty_pullback_iso`: colours along maps of values.
* `SatakeTheory.MainEquivalence.IsWeightColour.nonempty_centralTwist_iso`: colours along the twist.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.ClassicalPrestack DerivedGeometry.ComoduleComplex LanglandsStatement
  LanglandsSpectral SatakeTheory.CoarseFunctor SatakeTheory.Tori
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {T B B' D : Prestack k} {ι : Type u} [Fintype ι]

/-- If the values are multiplied by an invertible sheaf on the base, so is the colour. -/
theorem IsColour.tensorClass_obj {σ : prod T (schemeDeRham X) ⟶ B} {v : ι → SheafClasses B}
    {σ' : prod T (schemeDeRham X) ⟶ B'} {v' : ι → SheafClasses B'} {L : (SheafClasses T)ˣ}
    (h : valuesClass σ' v' = valuesClass σ v * pullbackClass (prod.fst _ _) L.val)
    {N : qcohHo.obj (op (tuplesDeRham X ι))} {E : qcohHo.obj (op T)} (hE : IsColour σ v N E) :
    IsColour σ' v' N ((tensorClass L.val).obj E) := by
  obtain ⟨η, hη⟩ := hE
  let p := prod.fst T (tuplesDeRham X ι)
  obtain ⟨e⟩ := nonempty_tensorClass_comp_sheafPullback_iso p L.val
  have : (tensorClass (pullbackClass p L.val)).IsEquivalence :=
    isEquivalence_tensorClass (Units.map (pullbackClass p) L)
  obtain ⟨i⟩ := nonempty_tensorClass_mul_iso (valuesClass σ v) (pullbackClass p L.val)
  rw [← h] at i
  exact ⟨i.inv.app _ ≫ _, (Functor.IsUniversalArrowTo.precomp_iff _ _).2
    ((Functor.IsUniversalArrowTo.map_equivalence_iff e.symm η).2 hη)⟩

/-- Colours of the same sheaves are isomorphic. -/
theorem IsColour.nonempty_iso {σ : prod T (schemeDeRham X) ⟶ B} {v : ι → SheafClasses B}
    {N : qcohHo.obj (op (tuplesDeRham X ι))} {E E' : qcohHo.obj (op T)} (h : IsColour σ v N E)
    (h' : IsColour σ v N E') : Nonempty (E ≅ E') :=
  nonempty_iso_of_isUniversalArrowTo (Iso.refl _) h.choose_spec h'.choose_spec

/-- **Colours along a map of values with parameters.** If the map multiplies the sheaves by
invertible sheaves on the parameters, it multiplies the colour by their product. -/
theorem IsColour.nonempty_pullback_iso [IsProper X.hom] {a : prod D B ⟶ B'}
    {A : prod D (localSystems X B) ⟶ localSystems X B'} (hA : IsPointwiseMap a A)
    {v : ι → SheafClasses B} {v' : ι → SheafClasses B'} {l : ι → (SheafClasses D)ˣ}
    (h : ∀ i, pullbackClass a (v' i) =
      pullbackClass (prod.fst D B) (l i).val * pullbackClass (prod.snd D B) (v i))
    {N : qcohHo.obj (op (tuplesDeRham X ι))} {E E'} (hE : IsColour (universalMap X B) v N E)
    (hE' : IsColour (universalMap X B') v' N E') :
    Nonempty ((sheafPullback A).obj E' ≅
      (tensorClass (pullbackClass (prod.fst D (localSystems X B)) (∏ i, l i).val)).obj
        ((sheafPullback (prod.snd D (localSystems X B))).obj E)) := by
  have h₁ := hE'.pullback A
  have h₂ := hE.pullback (prod.snd D (localSystems X B))
  refine h₁.nonempty_iso (IsColour.tensorClass_obj
    (L := Units.map (pullbackClass (prod.fst D _)) (∏ i, l i)) ?_ h₂)
  let b : prod (prod D (localSystems X B)) (schemeDeRham X) ⟶ prod D B :=
    prod.lift (prod.fst _ _ ≫ prod.fst _ _) (familyOfMap (prod.snd _ _))
  let m (i : ι) := prod.map (𝟙 (prod D (localSystems X B))) (entryPoint X i)
  have hm (i : ι) : (m i ≫ b) ≫ prod.fst D B = prod.fst _ _ ≫ prod.fst D _ := by
    rw [Category.assoc, prod.lift_fst, ← Category.assoc, prod.map_fst, Category.comp_id]
  have key (i : ι) : pullbackClass (m i ≫ familyOfMap A) (v' i) =
      pullbackClass (prod.fst _ _) (pullbackClass (prod.fst D _) (l i).val) *
        pullbackClass (m i ≫ familyOfMap (prod.snd _ _)) (v i) := by
    rw [hA, ← Category.assoc, ← pullbackClass_pullbackClass, h, map_mul,
      pullbackClass_pullbackClass, pullbackClass_pullbackClass, pullbackClass_pullbackClass, hm,
      Category.assoc, prod.lift_snd]
  refine (Finset.prod_congr rfl fun i _ => key i).trans ?_
  rw [Finset.prod_mul_distrib, mul_comm, Units.coe_map, Units.coe_prod, map_prod, map_prod]
  rfl

variable {C : Type u} [CommRing C] [HopfAlgebra k C] {z : C →ₐc[k] AddMonoidAlgebra k ℤ}
  {BGm BM : Prestack k} {ηG : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BGm.obj}
  {ηM : classifyingPoints k C ⟶ BM.obj}

/-- **The weight of a colour**: the twist of a colour by a central one-parameter group is its
product with the character of the sum of the weights of the representations. -/
theorem IsColour.nonempty_centralTwist_iso [IsProper X.hom]
    (hG : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ηG) (hM : IsClassifyingStack k C ηM)
    {hz : IsCentralCocharacter z} {a : prod BGm BM ⟶ BM}
    (ha : IsExtension (pairPoints ηG ηM
        (withFactorFst (ActedFunctor.point _) (affineGroupFunctor k C))
        (withFactorSnd (ActedFunctor.point _) (affineGroupFunctor k C)))
      ηM (centralTwistFunctor hz) a)
    {A : prod BGm (localSystems X BM) ⟶ localSystems X BM} (hA : IsPointwiseMap a A)
    {χ : Multiplicative ℤ →* SheafClasses BGm}
    (hχ : ∀ (n : ℤ) (M : ComoduleComplex k (AddMonoidAlgebra k ℤ)), M.IsWeightLine n →
      IsRepresentationClass ηG M (χ (.ofAdd n)))
    {V : ι → FDComod.{u, u} k C} {w : ι → ℤ}
    (hV : ∀ i (x : V i), (z : C →ₗ[k] AddMonoidAlgebra k ℤ).lTensor (V i) ((V i).coact x) =
      x ⊗ₜ[k] AddMonoidAlgebra.single (w i) 1)
    {v : ι → SheafClasses BM} (hv : ∀ i, IsRepresentationClass ηM (degreeZero (V i)) (v i))
    {N : qcohHo.obj (op (tuplesDeRham X ι))} {E} (hE : IsColour (universalMap X BM) v N E) :
    Nonempty ((sheafPullback A).obj E ≅
      (tensorClass (pullbackClass (prod.fst BGm (localSystems X BM)) (χ (.ofAdd (∑ i, w i))))).obj
        ((sheafPullback (prod.snd BGm (localSystems X BM))).obj E)) := by
  have h := hE.nonempty_pullback_iso hA (l := fun i => χ.toHomUnits (.ofAdd (w i))) (fun i =>
    pullbackClass_centralTwist hG hM ha (hV i) (hv i) (hχ (w i))) hE
  rwa [← map_prod, ← ofAdd_sum] at h

/-- The twist of a colour of weight `d` is its product with the character `d`. -/
theorem IsWeightColour.nonempty_centralTwist_iso [IsProper X.hom]
    (hG : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ηG) (hM : IsClassifyingStack k C ηM)
    {hz : IsCentralCocharacter z} {a : prod BGm BM ⟶ BM}
    (ha : IsExtension (pairPoints ηG ηM
        (withFactorFst (ActedFunctor.point _) (affineGroupFunctor k C))
        (withFactorSnd (ActedFunctor.point _) (affineGroupFunctor k C)))
      ηM (centralTwistFunctor hz) a)
    {A : prod BGm (localSystems X BM) ⟶ localSystems X BM} (hA : IsPointwiseMap a A)
    {χ : Multiplicative ℤ →* SheafClasses BGm}
    (hχ : ∀ (n : ℤ) (M : ComoduleComplex k (AddMonoidAlgebra k ℤ)), M.IsWeightLine n →
      IsRepresentationClass ηG M (χ (.ofAdd n)))
    {d : ℤ} {E : _} (hE : IsWeightColour X ηM z d E) :
    Nonempty ((inverseImage A).obj E ≅
      (tensorClass (pullbackClass (prod.fst BGm (localSystems X BM)) (χ (.ofAdd d)))).obj
        ((inverseImage (prod.snd BGm (localSystems X BM))).obj E)) := by
  obtain ⟨m, V, w, v, N, h, rfl, hE⟩ := hE
  exact hE.nonempty_centralTwist_iso hG hM ha hA hχ (fun i => (h i).2.1) fun i => (h i).2.2

end SatakeTheory.MainEquivalence

end
