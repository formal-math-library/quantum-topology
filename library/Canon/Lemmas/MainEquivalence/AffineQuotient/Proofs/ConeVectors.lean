import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.ConeDegrees
import Canon.Lemmas.MainEquivalence.Reducible.MateVectors
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PerfectImages

/-!
# Vectors on the cone of highest weight vectors

On the cone, let a vector be given with values in the product of a character and an irreducible
representation.  It is the mate of functions on the cone, with values in the dual, and if it is not
zero, they are all the functions of their weight.

## Main results

* `MainEquivalence.exists_map_mateVector_comp`: vectors are mates of functions.
* `MainEquivalence.exists_isDegreePart_mateVector`: vectors on the cone.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.DerivedFoundations HopfAlgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

section Mates

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C C₁ D T : Type*} [Category* C] [MonoidalCategory C] [Category* C₁] [MonoidalCategory C₁]
  [Category* D] [MonoidalCategory D] [Category* T] [MonoidalCategory T] (F : D ⥤ C) [F.Monoidal]
  (G : T ⥤ C) [G.Monoidal] (P : C ⥤ C₁) [P.Monoidal]

/-- **Vectors are mates of functions.** -/
theorem exists_map_mateVector_comp {R V : D} [ExactPairing R V] {K' K : T} [ExactPairing K' K]
    [IsIso (η_ K' K)] (κ : 𝟙_ C₁ ⟶ P.obj (G.obj K ⊗ F.obj V)) :
    ∃ w : P.obj (F.obj R ⊗ G.obj K') ⟶ 𝟙_ C₁, ∀ {A : C} (j : A ≅ F.obj R ⊗ G.obj K'),
      ∃ ψ : F.obj R ≅ A ⊗ G.obj K, P.map (mateVector F (η_ R V) ψ.hom) ≫
        δ P _ _ ≫ (P.map j.hom ≫ w) ▷ _ ≫ (λ_ _).hom = η P ≫ κ := by
  let _ := Functor.Monoidal.mapExactPairing F R V
  let _ := Functor.Monoidal.mapExactPairing G K' K
  let _ := Functor.Monoidal.mapExactPairing P (F.obj R ⊗ G.obj K') (G.obj K ⊗ F.obj V)
  have : IsIso (η_ (G.obj K') (G.obj K)) :=
    inferInstanceAs (IsIso (ε G ≫ G.map (η_ K' K) ≫ δ G K' K))
  refine ⟨(λ_ _).inv ≫ κ ▷ _ ≫ ε_ _ _, fun {A} j => ⟨(ρ_ _).symm ≪≫ whiskerLeftIso (F.obj R)
    (asIso (η_ (G.obj K') (G.obj K))) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso j.symm (G.obj K), ?_⟩⟩
  have h₁ : mateVector F (η_ R V) ((ρ_ _).inv ≫ F.obj R ◁ η_ (G.obj K') (G.obj K) ≫
      (α_ _ _ _).inv ≫ j.inv ▷ G.obj K) =
        η_ (F.obj R ⊗ G.obj K') (G.obj K ⊗ F.obj V) ≫ j.inv ▷ _ := by
    change _ = ((ε F ≫ F.map (η_ R V) ≫ δ F R V) ⊗≫
      (F.obj R ◁ η_ (G.obj K') (G.obj K)) ▷ F.obj V ⊗≫ 𝟙 _) ≫ _
    rw [mateVector]
    monoidal
  have h₂ {Y Y' : C₁} [ExactPairing Y Y'] (κ : 𝟙_ C₁ ⟶ Y') :
      η_ Y Y' ≫ ((λ_ _).inv ≫ κ ▷ _ ≫ ε_ _ _) ▷ Y' ≫ (λ_ _).hom = κ := calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C₁ ◁ η_ Y Y' ≫ κ ▷ (Y ⊗ Y')) ⊗≫ ε_ Y Y' ▷ Y' ⊗≫ 𝟙 _ := by monoidal
    _ = κ ⊗≫ (Y' ◁ η_ Y Y' ⊗≫ ε_ Y Y' ▷ Y') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = κ := by
      rw [ExactPairing.coevaluation_evaluation'']
      monoidal
  refine (congrArg (P.map · ≫ _) h₁).trans
    (Eq.trans ?_ (congrArg (η P ≫ ·) (h₂ (Y := P.obj (F.obj R ⊗ G.obj K')) κ)))
  change _ = η P ≫ (ε P ≫ P.map (η_ _ _) ≫ δ P _ _) ≫ _
  rw [P.map_comp, Category.assoc, ← δ_natural_left_assoc, ← comp_whiskerRight_assoc,
    ← Category.assoc (P.map j.inv), ← P.map_comp, Iso.inv_hom_id, P.map_id, Category.id_comp,
    Category.assoc, Category.assoc, Functor.Monoidal.η_ε_assoc]

end Mates

attribute [local instance] preadditiveColours monoidalPreadditiveColours

variable {k : Type u} [Field k] [CharZero k] {BL : Prestack k}
  {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  [IsAlgClosed k] {c : (SheafClasses BL)ˣ} {BG Z : Prestack k} {H Λ : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ} {l : Λ →+ ℤ}
  {g : GroupLike k (ParabolicFunctions T.torus l)} {η : classifyingPoints k H ⟶ BG.obj}
  (hH : IsReductive k H) (hη : IsClassifyingStack k H η) (hηL : IsClassifyingStack k _ ηL)
  (hl : T.IsDominant l)
  {ζ' : (ClassicalPrestack.quotient (affineAction (invariantCoaction
    (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction T.torus) l)) g)))).animatedPoints ⟶ Z.obj}
  {f : Z ⟶ prod BG BL} (hf : IsAffineQuotient (productClassifyingMap η ηL) _ ζ' f)
  (hc : IsRepresentationClass ηL (degreeZero (characterComodule
    (AddMonoidAlgebra.single (-1 : ℤ) (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _)))
      (c : SheafClasses BL)) {n : ℤ}

include hH hη hηL hl hf hc

/-- **A vector on the cone** with values in the product of a character and an irreducible
representation is the mate of a part of the functions. -/
theorem exists_isDegreePart_mateVector {V : FDComod.{u, u} k H} [Simple V]
    {𝒱 𝒱' : ColoursQCoh hm BG} [ExactPairing 𝒱' 𝒱]
    (h𝒱 : IsRepresentationClass η (degreeZero V) (toSkeleton 𝒱)) {χ : ColoursQCoh hm BL}
    (hχ : toSkeleton χ * ((c ^ n : (SheafClasses BL)ˣ) : SheafClasses BL) = 1)
    {κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj ((pullbackColourMap hm (prod.snd BG BL)).obj χ ⊗
      (pullbackColourMap hm (prod.fst BG BL)).obj 𝒱)} (hκ : κ ≠ 0) :
    ∃ (A : qcohHo.obj (Opposite.op (prod BG BL)))
      (ψ : (pullbackColourMap hm (prod.fst BG BL)).obj 𝒱' ≅
        (toColours hm _).obj A ⊗ (pullbackColourMap hm (prod.snd BG BL)).obj χ)
      (w : (sheafPullback f).obj A ⟶ Tori.unitSheaf Z),
      IsDegreePart f (prod.fst BG BL)
        (pullbackClass (prod.snd BG BL) ((c ^ n : (SheafClasses BL)ˣ) : SheafClasses BL)) w ∧
      (pullbackColourMap hm f).map (mateVector (pullbackColourMap hm (prod.fst BG BL))
          (η_ 𝒱' 𝒱) ψ.hom) ≫
        functionsMap ((toColoursPull hm f).inv.app A ≫ (toColours hm Z).map w ≫
          (unitColour hm Z).hom) _ = Functor.OplaxMonoidal.η (pullbackColourMap hm f) ≫ κ := by
  let P := pullbackColourMap hm f
  let F := pullbackColourMap hm (prod.fst BG BL)
  let G := pullbackColourMap hm (prod.snd BG BL)
  obtain ⟨χ', hχ'⟩ : ∃ χ' : ColoursQCoh hm BL, toSkeleton χ' =
      ((c ^ n : (SheafClasses BL)ˣ) : SheafClasses BL) := Quotient.exists_rep _
  obtain ⟨i⟩ : Nonempty (𝟙_ _ ≅ χ' ⊗ χ) := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (by
    rw [Skeleton.toSkeleton_tensorObj, hχ', mul_comm, hχ]
    rfl)
  obtain ⟨p, hp, -⟩ := ExactPairing.exists_of_tensorIso i (β_ _ _ ≪≫ i.symm)
  have : IsIso (η_ χ' χ) := (congrArg (fun a => IsIso a) hp).mpr inferInstance
  obtain ⟨w, hw⟩ := exists_map_mateVector_comp F G P (R := 𝒱') (K' := χ') κ
  have hw₀ : w ≠ 0 := by
    rintro rfl
    obtain ⟨ψ, hψ⟩ := hw (.refl _)
    rw [Limits.comp_zero, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero,
      Limits.comp_zero] at hψ
    exact hκ ((cancel_epi (Functor.OplaxMonoidal.η P)).1 (hψ.symm.trans Limits.comp_zero.symm))
  let _ : ExactPairing 𝒱 𝒱' := BraidedCategory.exactPairing_swap 𝒱' 𝒱
  obtain ⟨A, j, w₀, h, hj⟩ := exists_isDegreePart_cone hH hη hηL hl hf hc hχ' h𝒱 hw₀
  obtain ⟨ψ, hψ⟩ := hw j
  exact ⟨A, ψ, w₀, h, (congrArg (fun a => _ ≫ functionsMap a _)
    ((Iso.inv_comp_eq ((toColoursPull hm f).app A)).2 hj)).trans hψ⟩

end MainEquivalence

end
