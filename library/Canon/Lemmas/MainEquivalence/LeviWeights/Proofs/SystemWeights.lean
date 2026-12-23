import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.ActionWeights
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.ColourTwists
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.LineStack

/-!
# Weights of sheaves on the local systems of a Levi subgroup

Let an affine group `P` contract onto a subgroup `M` by a central one-parameter group `ζ` of `M`.
Sheaves on the local systems of `M` may have weights under `ζ`, as the colours do, and maps between
their inverse images on the local systems of `P` do not raise weights.

## Main results

* `SatakeTheory.MainEquivalence.IsPointwiseMap.comp_evaluationAt`: values of pointwise maps.
* `SatakeTheory.MainEquivalence.exists_systemWeights`: the weights.
-/

noncomputable section

universe u

open CategoryTheory Triangulated AlgebraicGeometry HopfAlgebra DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack InfinityCat LanglandsStatement
  SatakeTheory.Tori SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {T W Z Z' : Prestack k}
  (x : point k ⟶ schemeDeRham X)

/-- The value of a family of local systems at a point. -/
theorem lift_familyOfMap (f : W ⟶ localSystems X Z) :
    prod.lift (𝟙 W) (toPoint W ≫ x) ≫ familyOfMap f = f ≫ CoarseFunctor.evaluationAt x Z := by
  have e : CoarseFunctor.evaluationAt x Z = prod.lift (𝟙 _) (toPoint _ ≫ x) ≫ universalMap X Z := by
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
    refine congrArg (· ≫ (universalLocalSystem X Z).left) (Limits.pullback.hom_ext ?_ ?_)
    · exact (Limits.pullback.lift_fst _ _ _).trans (Limits.pullback.lift_fst _ _ _).symm
    · exact (Limits.pullback.lift_snd _ _ _).trans (Limits.pullback.lift_snd _ _ _).symm
  rw [e, familyOfMap, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ universalMap X Z) (prod.hom_ext ?_ ?_)
  · rw [Category.assoc, prod.map_fst, ← Category.assoc, prod.lift_fst, Category.id_comp,
      Category.assoc, prod.lift_fst, Category.comp_id]
  · rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.lift_snd, Category.comp_id,
      Category.assoc, prod.lift_snd, ← Category.assoc]
    exact congrArg (· ≫ x) (toPoint_ext _ _)

/-- The value at a point of a map that is given pointwise. -/
theorem IsPointwiseMap.comp_evaluationAt {g : prod T Z ⟶ Z'}
    {a : prod T (localSystems X Z) ⟶ localSystems X Z'} (ha : IsPointwiseMap g a) :
    a ≫ CoarseFunctor.evaluationAt x Z' = prod.map (𝟙 T) (CoarseFunctor.evaluationAt x Z) ≫ g := by
  rw [← lift_familyOfMap, ha, ← Category.assoc]
  refine congrArg (· ≫ g) (prod.hom_ext ?_ ?_)
  · rw [Category.assoc, prod.lift_fst, ← Category.assoc, prod.lift_fst, Category.id_comp,
      prod.map_fst, Category.comp_id]
  · rw [Category.assoc, prod.lift_snd, lift_familyOfMap, prod.map_snd]

end

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] {H A B : Type u} [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] {π : H →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A}
  {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} {BG BM : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {ηM : classifyingPoints k B ⟶ BM.obj}

/-- **Weights of sheaves on the local systems of a Levi subgroup**: colours have weights, products
with representations at a point move them, and maps between the inverse images on the local systems
of the parabolic subgroup do not raise weights and are determined by their restrictions to those of
the Levi subgroup if the weights are equal. -/
theorem exists_systemWeights (hηM : IsClassifyingStack k B ηM) (c : GroupContraction ι ρ ζ)
    (D : _root_.MainEquivalence.ParabolicStack π ι ρ η ηM) (x : point k ⟶ schemeDeRham X) :
    let p := inverseImage (localSystemsMap X D.toLevi)
    ∃ W : ℤ → ObjectProperty (StableHomotopy (isStableCategory_qcoh (localSystems X BM))),
      (∀ d E, IsWeightColour X ηM ζ d E → W d E) ∧
        (∀ d w V v E, _root_.MainEquivalence.HasWeight ζ w V →
          IsRepresentationClass ηM (degreeZero V) v → W d E →
            W (d + w) ((productWith (pullbackClass (CoarseFunctor.evaluationAt x BM) v)).obj E)) ∧
        (∀ (J : Type u) (E' : J → _) (w : J → ℤ) d E N, (∀ j, w j < d ∧ W (w j) (E' j)) → W d E →
          localizing (fun j => p.obj (E' j)) N → ∀ (n : ℤ) (f : (p.obj E)⟦n⟧ ⟶ N), f = 0) ∧
        ∀ d E E', W d E → W d E' → ∀ (n : ℤ) (f : (p.obj E)⟦n⟧ ⟶ p.obj E'),
          (inverseImage (localSystemsMap X D.ofLevi)).map f = 0 → f = 0 := by
  obtain ⟨W₀, ηG, hG⟩ := exists_isUniversalMapTo_isDerivedStack
    (classifyingPoints k (AddMonoidAlgebra k ℤ))
  let V : Prestack k := ⟨W₀, hG.1⟩
  have hG : IsClassifyingStack k (AddMonoidAlgebra k ℤ) (Z := V) ηG := hG
  obtain ⟨χ, hχ⟩ := exists_weightClass hG
  obtain ⟨η₀, h₀⟩ := exists_isClassifyingStack_trivial k
  obtain ⟨L, ηL, δ, one, zero, hL, hδ, h₁, h₂, h⟩ := exists_scaledLineStack hG hχ h₀
  obtain ⟨a, ha⟩ := exists_isExtension (isLocalAlong_pairPoints hG hηM
    (isPullback_withFactor (ActedFunctor.point _) (affineGroupFunctor k B)) hηM.2.1) ηM
      (centralTwistFunctor c.central)
  obtain ⟨g, hg₁, hg₀, hg⟩ := exists_contraction hL hδ h₁ h₂ D.isClassifyingStack hηM c
    D.isInduced_toLevi D.isInduced_ofLevi ha
  obtain ⟨A', hA⟩ := exists_isPointwiseMap X a
  obtain ⟨G, hG'⟩ := exists_isPointwiseMap X g
  have e₁ := hG'.areNaturallyEquivalentOver_lift hg₁
  have e₀ := hG'.areNaturallyEquivalentOver_lift hg₀
  have e := hG'.areNaturallyEquivalentOver_square hA hg
  rw [localSystemsMap_id] at e₁
  rw [localSystemsMap_comp] at e₀
  obtain ⟨R, ⟨adj⟩, hR, hF, hR₀⟩ := h (localSystems X D.stack)
  refine ⟨HasActionWeight A' χ, fun d E hE => hE.nonempty_centralTwist_iso hG hηM ha hA hχ,
    fun d w V v E hV hv hE => hE.tensorClass_obj ?_, fun J E' w d E N hE' hE hN n f =>
      eq_zero_of_weight_lt e₁ e adj hR hR₀ hE' hE hN f, fun d E E' hE hE' n f hf =>
        eq_zero_of_weight_eq e₁ e hF e₀ hE hE' f hf⟩
  rw [pullbackClass_pullbackClass, hA.comp_evaluationAt, ← pullbackClass_pullbackClass,
    pullbackClass_centralTwist hG hηM ha hV hv (hχ w), map_mul, pullbackClass_pullbackClass,
    pullbackClass_pullbackClass, Prestack.prod.map_fst, Category.comp_id, Prestack.prod.map_snd,
    ← pullbackClass_pullbackClass]

end SatakeTheory.MainEquivalence

end
