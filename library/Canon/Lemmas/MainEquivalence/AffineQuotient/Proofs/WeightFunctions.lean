import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.ConeDegrees

/-!
# The functions on the cone by highest weights

Over the classifying stack of `G × 𝔾ₘ`, let `Z` be the cone of highest weight vectors of `G`.  An
irreducible representation of `G` with a vector that the parabolic subgroup multiplies by the `n`th
power of the character is dual to the functions of weight `n` on `Z`.

See more: Timashev, Homogeneous spaces and equivariant embeddings, arXiv:math/0602228, Corollary
2.1 and Proposition 11.1; Perrin, Introduction to Kac-Moody groups and Lie algebras, Corollary
10.3.3.

## Main results

* `MainEquivalence.exists_isDegreePart_of_semiInvariant`: these functions.
* `MainEquivalence.pullbackClass_character`: characters of `𝔾ₘ` at points.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.DerivedFoundations HopfAlgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

/-- An object with a section has functions on its dual. -/
theorem exists_ne_zero_of_exactPairing {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] {O O' : C} [ExactPairing O O'] {s : 𝟙_ C ⟶ O}
    (hs : s ≠ 0) : ∃ w : O' ⟶ 𝟙_ C, w ≠ 0 := by
  refine ⟨(ρ_ O').inv ≫ (tensorLeftHomEquiv _ O O' _).symm (s ≫ (ρ_ O).inv), fun h => hs ?_⟩
  have h₁ : (tensorLeftHomEquiv _ O O' _).symm (s ≫ (ρ_ O).inv) = 0 := by
    rw [← cancel_epi (ρ_ O').inv, h, Limits.comp_zero]
  rw [← cancel_mono (ρ_ O).inv, Limits.zero_comp,
    ← (tensorLeftHomEquiv _ O O' _).apply_symm_apply (s ≫ (ρ_ O).inv), h₁]
  simp [tensorLeftHomEquiv]

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {BG BL Z : Prestack k}
  {H Λ : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {η : classifyingPoints k H ⟶ BG.obj} {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}
  (hηL : IsClassifyingStack k _ ηL) {c : (SheafClasses BL)ˣ}
  (hc : IsRepresentationClass ηL (degreeZero (characterComodule
    (AddMonoidAlgebra.single (-1 : ℤ) (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _)))
      (c : SheafClasses BL))

include hηL hc

/-- The class of a character is trivial at all points. -/
theorem pullbackClass_character (π : point k ⟶ BL) :
    pullbackClass π (c : SheafClasses BL) = 1 := by
  obtain ⟨L, hL, hL'⟩ := Tori.exists_standardLine hηL
  have h := (isRepresentationClass_zpow hηL hc (-1)).unique hηL
    (hL' _ (isWeightLine_characterComodule _))
  have h' := congrArg (pullbackClass π) (Units.mul_inv c)
  rwa [map_mul, map_one, ← zpow_neg_one, h, RK1.pullbackClass_point_eq_one hL.1, mul_one] at h'

attribute [local instance] preadditiveColours monoidalPreadditiveColours

/-- **The functions of weight `n` on the cone** are dual to the representation of the `n`th multiple
of the highest weight. -/
theorem exists_isDegreePart_of_semiInvariant (hH : IsReductive k H) (hη : IsClassifyingStack k H η)
    {T : BorelTorus k H Λ} {l : Λ →+ ℤ} (hl : T.IsDominant l)
    {g : GroupLike k (ParabolicFunctions T.torus l)} {ζ' : (ClassicalPrestack.quotient (affineAction
      (invariantCoaction (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
        (attractorIdeal (innerAction T.torus) l)) g)))).animatedPoints ⟶ Z.obj}
    {f : Z ⟶ prod BG BL} (hf : IsAffineQuotient (productClassifyingMap η ηL) _ ζ' f) {n : ℕ}
    {V : FDComod.{u, u} k H} [Simple V] {v : V} (hv₀ : v ≠ 0)
    (hv : (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction T.torus) l)).toLinearMap.lTensor V
      (V.coact v) = v ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions T.torus l))
    {𝒱 𝒱' : sheafColours BG} [ExactPairing 𝒱 𝒱']
    (h𝒱 : IsRepresentationClass η (degreeZero V) (toSkeleton 𝒱)) :
    ∃ (A : qcohHo.obj (Opposite.op (prod BG BL)))
      (w : (sheafPullback f).obj A ⟶ Tori.unitSheaf Z), IsDegreePart f (prod.fst BG BL)
        (pullbackClass (prod.snd BG BL) ((c ^ n : (SheafClasses BL)ˣ) : SheafClasses BL)) w ∧
      toSkeleton ((toSheafColours _).obj A) = pullbackClass (prod.fst BG BL) (toSkeleton 𝒱') *
        pullbackClass (prod.snd BG BL) ((c ^ n : (SheafClasses BL)ˣ) : SheafClasses BL) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨χ', hχ'⟩ : ∃ χ' : ColoursQCoh hm BL, toSkeleton χ' =
      ((c ^ (n : ℤ) : (SheafClasses BL)ˣ) : SheafClasses BL) := Quotient.exists_rep _
  obtain ⟨χ, ⟨_⟩, hχ⟩ := exists_exactPairing_character hηL hc hχ'
  let F := pullbackColourMap hm (prod.fst BG BL)
  let G := pullbackColourMap hm (prod.snd BG BL)
  let P := pullbackColourMap hm f
  obtain ⟨s, hs⟩ := hf.exists_section_of_graphHom hη hηL hv₀ hv
    (isRepresentationClass_tensorObj (hm := hm) hη hηL (E := 𝒱) h𝒱 hχ)
  let _ := Functor.Monoidal.mapExactPairing F 𝒱 𝒱'
  let _ := Functor.Monoidal.mapExactPairing G χ χ'
  let _ : ExactPairing (G.obj χ ⊗ F.obj 𝒱) (F.obj 𝒱' ⊗ G.obj χ') := ExactPairing.tensor
  let _ := Functor.Monoidal.mapExactPairing P (G.obj χ ⊗ F.obj 𝒱) (F.obj 𝒱' ⊗ G.obj χ')
  obtain ⟨w, hw⟩ := exists_ne_zero_of_exactPairing (O' := P.obj (F.obj 𝒱' ⊗ G.obj χ')) hs
  obtain ⟨A, j, w₀, hw₀, -⟩ := exists_isDegreePart_cone (hm := hm) hH hη hηL hl hf hc hχ' h𝒱 hw
  refine ⟨A, w₀, by simpa using hw₀, ?_⟩
  have h : toSkeleton ((toSheafColours _).obj A) = toSkeleton (F.obj 𝒱' ⊗ G.obj χ') :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨j⟩
  rw [h, Skeleton.toSkeleton_tensorObj, RK1.toSkeleton_pullbackColourMap,
    RK1.toSkeleton_pullbackColourMap, hχ', zpow_natCast]

end MainEquivalence

end
