import Canon.Lemmas.MainEquivalence.AffineQuotient.DetectedArrows
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.InvertiblePart
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.SectionFactors
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.SimpleDetection
import Canon.Lemmas.MainEquivalence.CoherentDuality.Proofs.DualisingSheaf
import Canon.Lemmas.MainEquivalence.Groups.Product
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Proofs.GraphVectors
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExteriorClasses
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.MultiplicativeProducts
import Canon.Lemmas.MainEquivalence.Torus.Reductive

/-!
# Parts of the functions on the cone of highest weight vectors

Over the classifying stack of `G × 𝔾ₘ`, let `f : Z ⟶ B (G × 𝔾ₘ)` be the affine quotient for the
graph of a character of a parabolic subgroup.  The functions on `Z` on which `𝔾ₘ` acts by a given
character are an irreducible representation of `G`, or zero: each map from the product of the sheaf
of an irreducible representation with the character to the structure sheaf of `Z` that is not zero
is universal.

Original citation: Jantzen, Representations of Algebraic Groups.
See more: Timashev, Homogeneous spaces and equivariant embeddings, arXiv:math/0602228, Proposition
11.1 and Borel–Weil theorem in §2.

## Main results

* `MainEquivalence.isLeftAdjoint_pullback_prodFst`: direct images from a product.
* `MainEquivalence.subsingleton_cone_shift`: the functions are in degree zero.
* `MainEquivalence.bijective_cone_map_comp`: the parts of the functions.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.DerivedFoundations HopfAlgebra SatakeTheory.Parabolic FDComod
open SatakeTheory.MainEquivalence (isLeftAdjoint_pullbackColourMap)
open scoped TensorProduct

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {BG BL Z : Prestack k}
  {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj} {n : ℤ} {χ χ' : ColoursQCoh hm BL}

/-- Pullback to the product with a perfect stack has a right adjoint. -/
theorem isLeftAdjoint_pullback_prodFst {W : Prestack k} (hW : IsPerfectArtinStack W)
    (D : Prestack k) : (pullbackColourMap hm (prod.fst D W)).IsLeftAdjoint := by
  have := isLeftAdjoint_pullback_prodSnd (hq := hm) hW D
  have : (pullbackColourMap hm (prodSwap D W).hom).IsEquivalence :=
    Tori.isEquivalence_colourPullback (isPointwiseEquivalence_of_isIso _)
  have h : (prodSwap D W).hom ≫ prod.snd W D = prod.fst D W := prod.lift_snd _ _
  exact Functor.isLeftAdjoint_of_iso (pullbackColourMapOfEq hm h).symm

/-- Products with the dual of a character are an equivalence. -/
theorem isEquivalence_tensorRight_character (hηL : IsClassifyingStack k _ ηL) (p : Z ⟶ BL)
    [ExactPairing χ χ'] (hχ : IsRepresentationClass ηL
      (degreeZero (characterComodule (AddMonoidAlgebra.single n (1 : k))
        (AddMonoidAlgebra.isGroupLikeElem_single_one _))) (toSkeleton χ)) :
    (tensorRight ((pullbackColourMap hm p).obj χ')).IsEquivalence := by
  let G := pullbackColourMap hm p
  have h := (isUnit_of_isRepresentationClass hηL hχ).map (pullbackClass p)
  rw [← RK1.toSkeleton_pullbackColourMap hm] at h
  obtain ⟨_, ⟨e₁⟩, ⟨e₂⟩⟩ := (isUnit_toSkeleton_iff _).1 h
  have := isEquivalence_tensorLeft_of_tensorIso e₁ e₂
  have : (tensorRight (G.obj χ)).IsEquivalence :=
    Functor.isEquivalence_of_iso (BraidedCategory.tensorLeftIsoTensorRight (G.obj χ))
  let _ := Functor.Monoidal.mapExactPairing G χ χ'
  exact (tensorRightAdjunction (G.obj χ) (G.obj χ')).isEquivalence_right_of_isEquivalence_left

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap commShiftRightColours

variable [IsAlgClosed k] {H Λ : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : BorelTorus k H Λ} {l : Λ →+ ℤ} {g : GroupLike k (ParabolicFunctions T.torus l)}
  {η : classifyingPoints k H ⟶ BG.obj} (hH : IsReductive k H) (hη : IsClassifyingStack k H η)
  (hηL : IsClassifyingStack k _ ηL) (hl : T.IsDominant l)
  {ζ' : (ClassicalPrestack.quotient (affineAction (invariantCoaction
    (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction T.torus) l)) g)))).animatedPoints ⟶ Z.obj}
  {f : Z ⟶ prod BG BL} (hf : IsAffineQuotient (productClassifyingMap η ηL) _ ζ' f)
  {V : FDComod.{u, u} k H} [Simple V] {𝒱 𝒱' : ColoursQCoh hm BG} [ExactPairing 𝒱 𝒱']
  (h𝒱 : IsRepresentationClass η (degreeZero V) (toSkeleton 𝒱)) [ExactPairing χ χ']
  (hχ : IsRepresentationClass ηL (degreeZero (characterComodule (AddMonoidAlgebra.single n (1 : k))
    (AddMonoidAlgebra.isGroupLikeElem_single_one _))) (toSkeleton χ))

include hH hη hηL hl hf h𝒱 hχ

/-- Maps from the sheaf of a representation factor through each map that is not zero. -/
theorem exists_cone_map_comp_eq :
    let F := pullbackColourMap hm (prod.fst BG BL)
    let G := pullbackColourMap hm (prod.snd BG BL)
    let P := pullbackColourMap hm f
    ∀ {w : P.obj (F.obj 𝒱' ⊗ G.obj χ') ⟶ 𝟙_ _}, w ≠ 0 → ∀ {U : FDComod.{u, u} k H}
      {x : ColoursQCoh hm BG}, IsRepresentationClass η (degreeZero U) (toSkeleton x) →
        ∀ s : P.obj (F.obj x ⊗ G.obj χ') ⟶ 𝟙_ _,
          ∃ i : x ⟶ 𝒱', P.map (F.map i ▷ G.obj χ') ≫ w = s := by
  intro F G P w hw U x hx s
  have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) := .trans (S := H) ‹_› inferInstance
  obtain ⟨y, ⟨_⟩⟩ := exists_exactPairing_sheaf hη hx
  obtain ⟨U₁, -, hy⟩ := exists_dual_representationClass (O' := y) hη hx
  let _ : ExactPairing y x := BraidedCategory.exactPairing_swap x y
  let _ := Functor.Monoidal.mapExactPairing F 𝒱 𝒱'
  let _ := Functor.Monoidal.mapExactPairing F y x
  let _ := Functor.Monoidal.mapExactPairing G χ χ'
  let _ : ExactPairing (G.obj χ ⊗ F.obj 𝒱) (F.obj 𝒱' ⊗ G.obj χ') := ExactPairing.tensor
  let _ : ExactPairing (G.obj χ ⊗ F.obj y) (F.obj x ⊗ G.obj χ') := ExactPairing.tensor
  obtain ⟨i, rfl⟩ := hf.exists_map_comp_eq (isClassifyingStack_productClassifyingMap hη hηL)
    (fun v w hv₀ hv hw => exists_hom_apply_eq_of_graphHom hH hl _ hv₀ hv hw)
    (isRepresentationClass_tensorObj hη hηL h𝒱 hχ) (isRepresentationClass_tensorObj hη hηL hy hχ)
    hw s
  obtain ⟨_, _⟩ := full_faithful_pullbackColourMap_fst (hm := hm) hηL BG
  have := isEquivalence_tensorRight_character hηL (prod.snd BG BL) (χ' := χ') hχ
  obtain ⟨i, rfl⟩ := (F ⋙ tensorRight (G.obj χ')).map_surjective i
  exact ⟨i, rfl⟩

omit hl h𝒱 hχ [ExactPairing 𝒱 𝒱'] [ExactPairing χ χ'] [Simple V] in
/-- Maps from the shifts of the sheaf of a representation are zero. -/
theorem subsingleton_cone_shift (hχ' : toSkeleton χ' ∈ bundleClasses BL) {x : ColoursQCoh hm BG}
    (hx : toSkeleton x ∈ bundleClasses BG) {m : ℤ} (hm' : m ≠ 0) :
    Subsingleton ((pullbackColourMap hm f).obj ((pullbackColourMap hm (prod.fst BG BL)).obj (x⟦m⟧) ⊗
      (pullbackColourMap hm (prod.snd BG BL)).obj χ') ⟶ 𝟙_ _) := by
  let F := pullbackColourMap hm (prod.fst BG BL)
  let G := pullbackColourMap hm (prod.snd BG BL)
  let Ψ := F ⋙ tensorRight (G.obj χ') ⋙ pullbackColourMap hm f
  obtain ⟨hB, _⟩ := isReductive_tensorProduct hH (isReductive_addMonoidAlgebra k ℤ)
  have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) := .trans (S := H) ‹_› inferInstance
  have hE : toSkeleton (F.obj x ⊗ G.obj χ') ∈ bundleClasses (prod BG BL) := by
    rw [Skeleton.toSkeleton_tensorObj]
    exact mul_mem (toSkeleton_pullback_mem_bundleClasses _ hx)
      (toSkeleton_pullback_mem_bundleClasses _ hχ')
  exact ((Ψ.commShiftIso m).app x).homFromEquiv.subsingleton_congr.2
    (hf.subsingleton_shift_hom_unit hB (isClassifyingStack_productClassifyingMap hη hηL)
      (E := Ψ.obj x) (toSkeleton_pullback_mem_bundleClasses f hE) hm')

/-- **Parts of the functions on the cone**: maps from the product of the sheaf of an irreducible
representation with a character to the structure sheaf are universal or zero. -/
theorem bijective_cone_map_comp :
    let F := pullbackColourMap hm (prod.fst BG BL)
    let G := pullbackColourMap hm (prod.snd BG BL)
    let P := pullbackColourMap hm f
    ∀ {w : P.obj (F.obj 𝒱' ⊗ G.obj χ') ⟶ 𝟙_ _}, w ≠ 0 → ∀ N : ColoursQCoh hm BG,
      Function.Bijective fun i : N ⟶ 𝒱' => P.map (F.map i ▷ G.obj χ') ≫ w := by
  intro F G P w hw
  have hΘ := isClassifyingStack_productClassifyingMap hη hηL
  have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) := .trans (S := H) ‹_› inferInstance
  have := isEquivalence_tensorRight_character hηL (prod.snd BG BL) (χ' := χ') hχ
  have : P.IsLeftAdjoint := isLeftAdjoint_pullbackColourMap (hf.isAffineMorphism hΘ)
  have : F.IsLeftAdjoint :=
    isLeftAdjoint_pullback_prodFst (isPerfectArtinStack_of_isClassifyingStack hηL) BG
  let Ψ := F ⋙ tensorRight (G.obj χ') ⋙ P
  obtain ⟨V', ⟨p⟩, h𝒱'⟩ := exists_dual_representationClass (O' := 𝒱') hη h𝒱
  obtain ⟨_, -, hχ'⟩ := exists_dual_representationClass (O' := χ') hηL hχ
  have : Simple V' :=
    let _ : HasRightDual V := { rightDual := V', exact := p }
    simple_rightDual hH.isSemisimple_comod (V := V)
  let J := {p : ColoursQCoh hm BG × ℤ // ∃ U : FDComod.{u, u} k H, Simple U ∧
    IsRepresentationClass η (degreeZero U) (toSkeleton p.1)}
  refine bijective_map_comp_of_detects (F := Ψ) (fun j : J => j.1.1⟦j.1.2⟧) (fun j n =>
    ⟨⟨(j.1.1, j.1.2 + n), j.2⟩, ⟨(shiftFunctorAdd _ j.1.2 n).app _⟩⟩) (fun C hC =>
      isZero_of_forall_simple hH hη fun U _ x hx n => hC ⟨(x, n), U, ‹_›, hx⟩) ?_
  rintro ⟨⟨x, m⟩, U, _, hx⟩
  by_cases hm' : m = 0
  · subst hm'
    have h₀ : Function.Bijective fun i : x ⟶ 𝒱' => Ψ.map i ≫ w := by
      refine ⟨fun i j hij => sub_eq_zero.1 ?_,
        exists_cone_map_comp_eq hH hη hηL hl hf h𝒱 hχ hw hx⟩
      by_contra hd
      have := isIso_of_simple hη hx h𝒱' hd
      refine hw ((cancel_epi (Ψ.map (i - j))).1 ?_)
      rw [Limits.comp_zero, Functor.map_sub, Preadditive.sub_comp, sub_eq_zero]
      exact hij
    have h₁ : (fun i : x⟦(0 : ℤ)⟧ ⟶ 𝒱' => Ψ.map i ≫ w) =
        (Ψ.mapIso ((shiftFunctorZero _ ℤ).app x)).homFromEquiv.symm ∘ (fun i => Ψ.map i ≫ w) ∘
          ((shiftFunctorZero _ ℤ).app x).homFromEquiv := funext fun i => by simp
    exact (congrArg Function.Bijective h₁).mpr ((Equiv.bijective _).comp (h₀.comp
      (Equiv.bijective _)))
  · have h₁ := subsingleton_shift_hom_of_isReductive hH hη (O' := 𝒱')
      (mem_bundleClasses_of_isRepresentationClass hη hx)
      (mem_bundleClasses_of_isRepresentationClass hη h𝒱) hm'
    have h₂ := subsingleton_cone_shift hH hη hηL hf
      (mem_bundleClasses_of_isRepresentationClass hηL hχ')
      (mem_bundleClasses_of_isRepresentationClass hη hx) hm'
    exact ⟨fun _ _ _ => h₁.elim _ _, fun _ => ⟨0, h₂.elim _ _⟩⟩

end MainEquivalence

end
