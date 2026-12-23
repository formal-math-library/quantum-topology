import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.CharacterWeights
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.ConeParts
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.FixedSections
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.ColourParts
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Proofs.NegativeWeights

/-!
# The functions on the cone of highest weight vectors by weights

Over the classifying stack of `G × 𝔾ₘ`, let `Z` be the affine quotient for the graph of a character
of a parabolic subgroup, the cone of highest weight vectors.  Let `c` be the class of the character
of `𝔾ₘ` of weight `-1`.  The functions on `Z` of negative weight are zero and those of weight zero
are constant.  Those of positive weight are the dual of an irreducible representation.

Original citation: Jantzen, Representations of Algebraic Groups.
See more: Timashev, Homogeneous spaces and equivariant embeddings, arXiv:math/0602228, Proposition
11.1 and Borel–Weil theorem in §2; Tevelev, Projectively Dual Varieties, arXiv:math/0112028.

## Main results

* `MainEquivalence.subsingleton_cone_functions`: negative weights.
* `MainEquivalence.bijective_cone_constants`: weight zero.
* `MainEquivalence.exists_isDegreePart_cone`: positive weights.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.DerivedFoundations HopfAlgebra SatakeTheory.Parabolic
open SatakeTheory.MainEquivalence (isLeftAdjoint_pullbackColourMap)
open FDComod (unitObj_coact_apply simple_of_finrank_eq_one)
open scoped TensorProduct

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {BL : Prestack k}
  {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap commShiftRightColours

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  [IsAlgClosed k] {c : (SheafClasses BL)ˣ} {BG Z : Prestack k} {H Λ : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ} {l : Λ →+ ℤ} {d : H}
  {g : GroupLike k (ParabolicFunctions T.torus l)} {η : classifyingPoints k H ⟶ BG.obj}
  (hH : IsReductive k H) (hη : IsClassifyingStack k H η) (hηL : IsClassifyingStack k _ ηL)
  (hl : T.IsDominant l) (hl₀ : ∃ α ∈ T.roots, l α ≠ 0) (hd : IsCellFunction T.torus l d g) {μ : Λ}
  (hμ : T.torus d = AddMonoidAlgebra.single μ 1)
  (hlμ : ∀ α ∈ T.positiveRoots, ∀ c, T.IsCoroot α c → (l α = 0 ↔ c μ = 0))
  {ζ' : (ClassicalPrestack.quotient (affineAction (invariantCoaction
    (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction T.torus) l)) g)))).animatedPoints ⟶ Z.obj}
  {f : Z ⟶ prod BG BL} (hf : IsAffineQuotient (productClassifyingMap η ηL) _ ζ' f)
  (hc : IsRepresentationClass ηL (degreeZero (characterComodule
    (AddMonoidAlgebra.single (-1 : ℤ) (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _)))
      (c : SheafClasses BL))
  {n : ℤ} (hn : n < 0) {χ' : ColoursQCoh hm BL}
  (hχ : toSkeleton χ' = ((c ^ n : (SheafClasses BL)ˣ) : SheafClasses BL))

include hH hη hηL hl hl₀ hd hμ hlμ hf hc hn hχ

/-- There are no maps of negative weight from the sheaf of a representation. -/
theorem eq_zero_of_cone_neg {V : FDComod.{u, u} k H} {x : ColoursQCoh hm BG}
    (hx : IsRepresentationClass η (degreeZero V) (toSkeleton x))
    (w : (pullbackColourMap hm f).obj ((pullbackColourMap hm (prod.fst BG BL)).obj x ⊗
      (pullbackColourMap hm (prod.snd BG BL)).obj χ') ⟶ 𝟙_ _) : w = 0 := by
  let F := pullbackColourMap hm (prod.fst BG BL)
  let G := pullbackColourMap hm (prod.snd BG BL)
  let P := pullbackColourMap hm f
  have hΘ := isClassifyingStack_productClassifyingMap hη hηL
  have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) := .trans (S := H) ‹_› inferInstance
  obtain ⟨χ, ⟨_⟩, h⟩ := exists_exactPairing_character hηL hc hχ
  obtain ⟨y, ⟨_⟩⟩ := exists_exactPairing_sheaf hη hx
  obtain ⟨U, -, hy⟩ := exists_dual_representationClass (O' := y) hη hx
  let _ : ExactPairing y x := BraidedCategory.exactPairing_swap x y
  let _ := Functor.Monoidal.mapExactPairing F y x
  let _ := Functor.Monoidal.mapExactPairing G χ χ'
  let _ : ExactPairing (G.obj χ ⊗ F.obj y) (F.obj x ⊗ G.obj χ') := ExactPairing.tensor
  let _ : ExactPairing (𝟙_ (ColoursQCoh hm (prod BG BL))) (𝟙_ _) := exactPairingUnit
  by_contra hw
  obtain ⟨i, hi⟩ := hf.exists_map_comp_eq hΘ
    (fun v _ hv₀ hv _ => (hv₀ (hd.eq_zero_of_graphHom hH T hl hμ hlμ hl₀ hn _ hv)).elim)
    (isRepresentationClass_tensorObj hη hηL hy h) (E := 𝟙_ _) (E' := 𝟙_ _)
    (isRepresentationClass_one hΘ) hw (Functor.Monoidal.εIso P).inv
  have := subsingleton_hom_zpow hηL hc hn.ne' (χ := 𝟙_ _) (by rw [zpow_zero]; rfl) hχ (𝟙_ _) x
  have hi₀ : i = 0 := (cancel_epi ((F.obj (𝟙_ _) ◁ (Functor.Monoidal.εIso G).inv) ≫ (ρ_ _).hom ≫
    (Functor.Monoidal.εIso F).inv)).1 (this.elim _ _)
  have h₀ : (Functor.Monoidal.εIso P).inv = 0 := by
    rw [← hi, hi₀, Functor.map_zero, Limits.zero_comp]
  rw [← Category.comp_id w, ← (Functor.Monoidal.εIso P).hom_inv_id, h₀, Limits.comp_zero,
    Limits.comp_zero] at hw
  exact hw rfl

/-- **The cone has no functions of negative weight**. -/
theorem subsingleton_cone_neg (N : ColoursQCoh hm BG) :
    Subsingleton ((pullbackColourMap hm f).obj ((pullbackColourMap hm (prod.fst BG BL)).obj N ⊗
      (pullbackColourMap hm (prod.snd BG BL)).obj χ') ⟶ 𝟙_ _) := by
  let F := pullbackColourMap hm (prod.fst BG BL)
  let G := pullbackColourMap hm (prod.snd BG BL)
  let P := pullbackColourMap hm f
  have hΘ := isClassifyingStack_productClassifyingMap hη hηL
  have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) := .trans (S := H) ‹_› inferInstance
  obtain ⟨χ, ⟨_⟩, h⟩ := exists_exactPairing_character hηL hc hχ
  have := isEquivalence_tensorRight_character hηL (prod.snd BG BL) (χ' := χ') h
  have : P.IsLeftAdjoint := isLeftAdjoint_pullbackColourMap (hf.isAffineMorphism hΘ)
  have : F.IsLeftAdjoint :=
    isLeftAdjoint_pullback_prodFst (isPerfectArtinStack_of_isClassifyingStack hηL) BG
  let Ψ := F ⋙ tensorRight (G.obj χ') ⋙ P
  let adj := Adjunction.ofIsLeftAdjoint Ψ
  have hC : Limits.IsZero (Ψ.rightAdjoint.obj (𝟙_ _)) :=
    isZero_of_forall_simple hH hη fun U _ x hx m => by
      have h₁ : Subsingleton (Ψ.obj (x⟦m⟧) ⟶ 𝟙_ _) := by
        by_cases hm' : m = 0
        · subst hm'
          exact ((Ψ.mapIso ((shiftFunctorZero _ ℤ).app x)).homFromEquiv.subsingleton_congr).2
            ⟨fun a b => (eq_zero_of_cone_neg hH hη hηL hl hl₀ hd hμ hlμ hf hc hn hχ hx a).trans
              (eq_zero_of_cone_neg hH hη hηL hl hl₀ hd hμ hlμ hf hc hn hχ hx b).symm⟩
        · obtain ⟨_, -, hχ'⟩ := exists_dual_representationClass (O' := χ') hηL h
          exact subsingleton_cone_shift hH hη hηL hf
            (mem_bundleClasses_of_isRepresentationClass hηL hχ')
            (mem_bundleClasses_of_isRepresentationClass hη hx) hm'
      exact fun a => ((adj.homEquiv _ _).subsingleton_congr.1 h₁).elim _ _
  exact (adj.homEquiv N (𝟙_ _)).subsingleton_congr.2 ⟨fun a b => hC.eq_of_tgt a b⟩

omit hl₀ hd hμ hlμ hc hn hχ in
/-- **The functions of weight zero on the cone** are constant. -/
theorem bijective_cone_zero (N : ColoursQCoh hm BG) : Function.Bijective fun i : N ⟶ 𝟙_ _ =>
    (pullbackColourMap hm (prod.fst BG BL) ⋙ pullbackColourMap hm f).map i := by
  let F := pullbackColourMap hm (prod.fst BG BL)
  let G := pullbackColourMap hm (prod.snd BG BL)
  let P := pullbackColourMap hm f
  have hΘ := isClassifyingStack_productClassifyingMap hη hηL
  have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) := .trans (S := H) ‹_› inferInstance
  -- the structure sheaf is not zero
  obtain ⟨κ, hκ⟩ := hf.exists_section_of_fixedVector hΘ (V := 𝟙_ _) (v := (1 : k)) one_ne_zero
    ((congrArg _ (unitObj_coact_apply 1)).trans ((LinearMap.lTensor_tmul _ _ _ _).trans
      (by rw [AlgHom.toLinearMap_apply, map_one]))) (O := 𝟙_ _) (isRepresentationClass_one hΘ)
  let a (M : ColoursQCoh hm BG) : F.obj M ⊗ G.obj (𝟙_ _) ≅ F.obj M :=
    whiskerLeftIso (F.obj M) (Functor.Monoidal.εIso G).symm ≪≫ ρ_ _
  let u : P.obj (F.obj (𝟙_ _) ⊗ G.obj (𝟙_ _)) ≅ 𝟙_ _ := P.mapIso (a _) ≪≫
    P.mapIso (Functor.Monoidal.εIso F).symm ≪≫ (Functor.Monoidal.εIso P).symm
  have hu : u.hom ≠ 0 := fun h => hκ (by
    rw [← Category.id_comp κ, ← u.inv_hom_id, h, Limits.comp_zero, Limits.zero_comp])
  have : Simple (𝟙_ (FDComod.{u, u} k H)) := simple_of_finrank_eq_one _ (Module.finrank_self k)
  let _ : ExactPairing (𝟙_ (ColoursQCoh hm BG)) (𝟙_ _) := exactPairingUnit
  let _ : ExactPairing (𝟙_ (ColoursQCoh hm BL)) (𝟙_ _) := exactPairingUnit
  have h₀ := bijective_cone_map_comp hH hη hηL hl hf (V := 𝟙_ _) (𝒱 := 𝟙_ _) (𝒱' := 𝟙_ _)
    (isRepresentationClass_one hη) (n := 0) (χ := 𝟙_ _) (χ' := 𝟙_ _) (by
      obtain ⟨E, hE⟩ := exists_weightClass hηL
      have h := hE 0 _ (isWeightLine_characterComodule
        (AddMonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) (0 : ℤ)))
      rwa [ofAdd_zero, map_one] at h) hu N
  refine (((P.mapIso (a N)).symm.homCongr (P.mapIso (Functor.Monoidal.εIso F).symm ≪≫
    (Functor.Monoidal.εIso P).symm)).comp_bijective _).1 ((congrArg Function.Bijective
      (funext fun i => ?_)).mp h₀)
  have h₁ : F.map i ▷ G.obj (𝟙_ _) ≫ (a (𝟙_ _)).hom = (a N).hom ≫ F.map i := by
    simp only [a, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, ← whisker_exchange_assoc,
      MonoidalCategory.rightUnitor_naturality]
  exact (P.map_comp_assoc _ _ _).symm.trans
    ((congrArg (fun x => P.map x ≫ _) h₁).trans (P.map_comp_assoc _ _ _))

omit hl₀ hd hμ hlμ hc hn hχ [Quasicategory (DGAlgebra k)] in
/-- The functions of weight zero on the cone are constant. -/
theorem bijective_cone_constants (N : qcohHo.obj (Opposite.op BG)) :
    Function.Bijective fun x : N ⟶ Tori.unitSheaf BG =>
      (sheafPullback (f ≫ prod.fst BG BL)).map x ≫ eqToHom (Tori.sheafPullback_unitSheaf _) := by
  have := quasicategory_dgAlgebra k
  refine bijective_map_comp_unitSheaf (hm := isCoCartesianFamily_moduleFamilyProj k) (fun N => ?_) N
  exact bijective_map_comp_of_natIso (pullbackColourMapOfEq _ rfl)
    (Functor.Monoidal.εIso (pullbackColourMap _ (f ≫ prod.fst BG BL))).symm
      (bijective_cone_zero hH hη hηL hl hf N)

omit hχ [Quasicategory (DGAlgebra k)] in
/-- The cone has no functions of negative weight. -/
theorem subsingleton_cone_functions (N : qcohHo.obj (Opposite.op BG)) :
    Subsingleton ((sheafPullback f).obj ((sheafPullback (prod.fst BG BL) ⋙
      Tori.tensorClass (pullbackClass (prod.snd BG BL)
        ((c ^ n : (SheafClasses BL)ˣ) : SheafClasses BL))).obj N) ⟶ Tori.unitSheaf Z) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨χ, hχ⟩ : ∃ χ : ColoursQCoh hm BL, toSkeleton χ =
      ((c ^ n : (SheafClasses BL)ˣ) : SheafClasses BL) := Quotient.exists_rep _
  rw [← hχ, ← RK1.toSkeleton_pullbackColourMap hm]
  exact subsingleton_of_colours
    (fun N => subsingleton_cone_neg hH hη hηL hl hl₀ hd hμ hlμ hf hc hn hχ N) N

omit hl₀ hd hμ hlμ hn in
/-- **The functions of a weight on the cone** are the dual of an irreducible representation. -/
theorem exists_isDegreePart_cone {V : FDComod.{u, u} k H} [Simple V] {𝒱 𝒱' : ColoursQCoh hm BG}
    [ExactPairing 𝒱 𝒱'] (h𝒱 : IsRepresentationClass η (degreeZero V) (toSkeleton 𝒱))
    {w : (pullbackColourMap hm f).obj ((pullbackColourMap hm (prod.fst BG BL)).obj 𝒱' ⊗
      (pullbackColourMap hm (prod.snd BG BL)).obj χ') ⟶ 𝟙_ _} (hw : w ≠ 0) :
    ∃ (A : qcohHo.obj (Opposite.op (prod BG BL))) (j : (toColours hm _).obj A ≅
      (pullbackColourMap hm (prod.fst BG BL)).obj 𝒱' ⊗
        (pullbackColourMap hm (prod.snd BG BL)).obj χ')
      (w₀ : (sheafPullback f).obj A ⟶ Tori.unitSheaf Z), IsDegreePart f (prod.fst BG BL)
        (pullbackClass (prod.snd BG BL) ((c ^ n : (SheafClasses BL)ˣ) : SheafClasses BL)) w₀ ∧
      (toColours hm Z).map w₀ ≫ (unitColour hm Z).hom =
        (toColoursPull hm f).hom.app A ≫ (pullbackColourMap hm f).map j.hom ≫ w := by
  obtain ⟨χ, ⟨_⟩, h⟩ := exists_exactPairing_character hηL hc hχ
  rw [← hχ, ← RK1.toSkeleton_pullbackColourMap hm]
  exact exists_isDegreePart_of_bijective
    (bijective_cone_map_comp hH hη hηL hl hf h𝒱 h hw)

end MainEquivalence

end
