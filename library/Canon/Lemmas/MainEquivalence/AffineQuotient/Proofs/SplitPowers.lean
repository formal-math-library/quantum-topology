import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.SimpleTargets
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.SplitForms
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.WeightFunctions
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.FamilyClasses
import Canon.Lemmas.MainEquivalence.LinearFunctions.SplitClasses

/-!
# Powers of the functions of weight one on the cone

Over the classifying stack of `G × 𝔾ₘ`, let `Z` be the cone of highest weight vectors of `G`.  The
functions of weight `n` on `Z` are an irreducible representation of `G`.  As `Z` is integral, the
product of `n` functions of weight one is not zero.  So the `n`th power of the functions of weight
one maps onto the functions of weight `n`, and the map splits.

Original citation: Jantzen, Representations of Algebraic Groups.
See more: Timashev, Homogeneous spaces and equivariant embeddings, arXiv:math/0602228, Lemma 2.2.

## Main results

* `MainEquivalence.ne_zero_of_functionClass_eq_pow`: powers of functions.
* `MainEquivalence.splitsOnto_of_ne_zero`: functions of one weight.
* `MainEquivalence.splitsOnto_cone`: powers of the functions of weight one.
-/

noncomputable section

universe v v' u₁ u₂ u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.DerivedFoundations HopfAlgebra SatakeTheory.Parabolic
open Limits (IsZero HasZeroMorphisms)
open Opposite (op)
open scoped TensorProduct

namespace MainEquivalence

/-- **Powers of functions** are not zero if products are not. -/
theorem ne_zero_of_functionClass_eq_pow {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {D : Type u₂} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
    [HasZeroMorphisms D] {F : C ⥤ D} [F.Braided] {S : Submonoid (Skeleton C)}
    (h : ∀ {X Y : C}, toSkeleton X ∈ S → toSkeleton Y ∈ S → ∀ {a : F.obj X ⟶ 𝟙_ D}
      {b : F.obj Y ⟶ 𝟙_ D}, a ≠ 0 → b ≠ 0 → a ⊗ₘ b ≠ 0) {X Y : C} (hX : toSkeleton X ∈ S)
    {a : F.obj X ⟶ 𝟙_ D} (ha : a ≠ 0) {b : F.obj Y ⟶ 𝟙_ D} {n : ℕ}
    (hb : functionClass F b = functionClass F a ^ n) : b ≠ 0 := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨i, rfl⟩ := functionClass_eq_iff.1 (hb.trans (pow_zero _))
    intro h₀
    have h₁ : Functor.OplaxMonoidal.η F = 0 := by
      rw [← cancel_epi (F.map i.hom), h₀, Limits.comp_zero]
    exact ha (by rw [← Category.comp_id a, ← Functor.Monoidal.ε_η F, h₁, Limits.comp_zero,
      Limits.comp_zero])
  | succ n ih =>
    obtain ⟨⟨Z, c⟩, hc⟩ := Quotient.exists_rep (functionClass F a ^ n)
    have hZ : toSkeleton Z = toSkeleton X ^ n :=
      (congrArg (FunctionClass.object F) hc).trans (map_pow _ _ n)
    rw [pow_succ, ← hc] at hb
    obtain ⟨i, rfl⟩ := functionClass_eq_iff.1 hb
    intro h₀
    refine h (hZ ▸ pow_mem hX n) hX (ih hc) ha ?_
    rw [← cancel_mono (λ_ _).hom, ← cancel_epi (Functor.OplaxMonoidal.δ F Z X),
      ← cancel_epi (F.map i.hom)]
    simpa [functionMul] using h₀

/-- An object is zero if its endomorphisms are determined by an arrow that is zero. -/
theorem isZero_of_injective {𝓐 𝓑 𝓒 𝓐' 𝓒' : Type*} [Category* 𝓐] [Category* 𝓑] [Category* 𝓒]
    [Category* 𝓐'] [Category* 𝓒'] [HasZeroMorphisms 𝓐'] [HasZeroMorphisms 𝓒'] {Q : 𝓐 ⥤ 𝓑}
    {G : 𝓑 ⥤ 𝓒} (s : 𝓐 ⥤ 𝓐') [s.Full] (r : 𝓒 ⥤ 𝓒') [r.Faithful] {M : 𝓐} {b : 𝓑}
    {j : Q.obj M ⟶ b} {v : 𝓒} {w : G.obj b ⟶ v}
    (h : Function.Injective fun x : M ⟶ M => G.map (Q.map x ≫ j) ≫ w) (hw : r.map w = 0) :
    IsZero (s.obj M) := by
  obtain ⟨z, hz⟩ := s.map_surjective (0 : s.obj M ⟶ s.obj M)
  rw [IsZero.iff_id_eq_zero, ← hz, ← s.map_id]
  exact congrArg s.map (h (r.map_injective (by simp [hw])))

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap commShiftRightColours

/-- **Parts of the functions** are not zero if their sheaves are not. -/
theorem IsDegreePart.ne_zero {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y' Y D : Prestack k} {f : Y' ⟶ Y} {p : Y ⟶ D}
    {χ : ColoursQCoh hm Y} [(pullbackColourMap hm p ⋙ tensorRight χ).Faithful]
    {c : qcohHo.obj (op Y)} {w : (sheafPullback f).obj c ⟶ Tori.unitSheaf Y'}
    (hw : IsDegreePart f p (toSkeleton χ) w) {N : ColoursQCoh hm D} (hN : 𝟙 N ≠ 0)
    (i : (toColours hm Y).obj c ≅ (pullbackColourMap hm p).obj N ⊗ χ) :
    (toColours hm Y').map w ≠ 0 := by
  obtain ⟨M, j, hM⟩ := hw
  obtain ⟨e⟩ := nonempty_tensorClass_toSheafColours_iso p χ
  let Ψ := pullbackColourMap hm p ⋙ tensorRight χ
  intro h
  have h₁ : IsZero (Ψ.obj N) :=
    ((Ψ.map_isZero (isZero_of_injective (toColours hm D) (toColours hm Y') (hM M).1 h)).of_iso
      ((toColours hm Y).mapIso j.symm ≪≫ e.app M)).of_iso i.symm
  exact hN (Ψ.map_injective (h₁.eq_of_src _ _))

section Cone

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {BG BL Z : Prestack k}
  {H Λ : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {η : classifyingPoints k H ⟶ BG.obj} {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}
  (hηL : IsClassifyingStack k _ ηL) {c : (SheafClasses BL)ˣ}
  (hc : IsRepresentationClass ηL (degreeZero (characterComodule
    (AddMonoidAlgebra.single (-1 : ℤ) (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _)))
      (c : SheafClasses BL)) (hH : IsReductive k H) (hη : IsClassifyingStack k H η)
  {T : BorelTorus k H Λ} {l : Λ →+ ℤ} (hl : T.IsDominant l)
  {g : GroupLike k (ParabolicFunctions T.torus l)} {ζ' : (ClassicalPrestack.quotient (affineAction
    (invariantCoaction (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction T.torus) l)) g)))).animatedPoints ⟶ Z.obj}
  {f : Z ⟶ prod BG BL} (hf : IsAffineQuotient (productClassifyingMap η ηL) _ ζ' f)

section Colours

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {V : FDComod.{u, u} k H} [Simple V] {𝒱 𝒱' : ColoursQCoh hm BG} [ExactPairing 𝒱 𝒱']
  (hV : IsRepresentationClass η (degreeZero V) (toSkeleton 𝒱)) {n : ℤ} {χ' : ColoursQCoh hm BL}
  (hχ' : toSkeleton χ' = ((c ^ n : (SheafClasses BL)ˣ) : SheafClasses BL))

include hηL hc hH hη hV hχ'

/-- The functions of a weight on the cone in the monoidal homotopy category. -/
theorem exists_function_of_isDegreePart {A : qcohHo.obj (op (prod BG BL))}
    {w : (sheafPullback f).obj A ⟶ Tori.unitSheaf Z}
    (hw : IsDegreePart f (prod.fst BG BL) (pullbackClass (prod.snd BG BL) (toSkeleton χ')) w)
    (hA : toSkeleton ((toSheafColours _).obj A) = pullbackClass (prod.fst BG BL) (toSkeleton 𝒱') *
      pullbackClass (prod.snd BG BL) (toSkeleton χ')) :
    ∃ w' : (pullbackColourMap hm f).obj ((pullbackColourMap hm (prod.fst BG BL)).obj 𝒱' ⊗
      (pullbackColourMap hm (prod.snd BG BL)).obj χ') ⟶ 𝟙_ _,
        w' ≠ 0 ∧ functionClass (pullbackColourMap hm f) w' = familyClass w := by
  let F := pullbackColourMap hm (prod.fst BG BL)
  let G := pullbackColourMap hm (prod.snd BG BL)
  let P := pullbackColourMap hm f
  obtain ⟨χ, ⟨_⟩, hχ⟩ := exists_exactPairing_character hηL hc hχ'
  obtain ⟨V', _, hV'⟩ := exists_simple_dual hH hη (F := 𝒱') hV
  obtain ⟨_, _⟩ := full_faithful_pullbackColourMap_fst (hm := hm) hηL BG
  have := isEquivalence_tensorRight_character hηL (prod.snd BG BL) (χ' := χ') hχ
  rw [← RK1.toSkeleton_pullbackColourMap hm] at hw
  rw [← RK1.toSkeleton_pullbackColourMap hm, ← RK1.toSkeleton_pullbackColourMap hm,
    ← Skeleton.toSkeleton_tensorObj] at hA
  obtain ⟨i⟩ : Nonempty ((toColours hm _).obj A ≅ F.obj 𝒱' ⊗ G.obj χ') :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hA
  let e : P.obj ((toColours hm _).obj A) ≅ (toColours hm Z).obj ((sheafPullback f).obj A) :=
    eqToIso (colourPullback_toSheafColours_obj f A)
  let v : (toColours hm Z).obj (Tori.unitSheaf Z) ≅ 𝟙_ (ColoursQCoh hm Z) := sheafUnitIso Z
  refine ⟨P.map i.inv ≫ e.hom ≫ (toColours hm Z).map w ≫ v.hom, fun h =>
    hw.ne_zero (id_ne_zero_of_simple hη hV') i ?_, functionClass_eq_iff.2 ⟨i.symm, rfl⟩⟩
  exact (cancel_mono v.hom).1 ((cancel_epi (P.map i.inv ≫ e.hom)).1 (((Category.assoc _ _ _).trans
    h).trans (by rw [Limits.zero_comp, Limits.comp_zero])))

include hl hf in
/-- **Functions of one weight** on the cone, not zero, split onto all functions of the weight. -/
theorem splitsOnto_of_ne_zero {W : FDComod.{u, u} k H} {N : ColoursQCoh hm BG}
    (hN : IsRepresentationClass η (degreeZero W) (toSkeleton N)) :
    let F := pullbackColourMap hm (prod.fst BG BL)
    let G := pullbackColourMap hm (prod.snd BG BL)
    let P := pullbackColourMap hm f
    ∀ {b : P.obj (F.obj N ⊗ G.obj χ') ⟶ 𝟙_ _} {w : P.obj (F.obj 𝒱' ⊗ G.obj χ') ⟶ 𝟙_ _}, b ≠ 0 →
      w ≠ 0 → (functionClass P b).SplitsOnto (functionClass P w) := by
  intro F G P b w hb hw
  obtain ⟨χ, ⟨_⟩, hχ⟩ := exists_exactPairing_character hηL hc hχ'
  obtain ⟨V', _, hV'⟩ := exists_simple_dual hH hη (F := 𝒱') hV
  obtain ⟨i, rfl⟩ := exists_cone_map_comp_eq hH hη hηL hl hf hV hχ hw hN b
  have := isSplitEpi_of_simple hH hη hN hV' (f := i) fun h => hb (by rw [h]; simp)
  exact splitsOnto_functionClass_iff.2 ⟨(F ⋙ tensorRight (G.obj χ')).map i, inferInstance, rfl⟩

end Colours

include hηL hc hH hη hl hf in
/-- **Powers of the functions of weight one** on the cone split onto the functions of a weight. -/
theorem splitsOnto_cone {V U : FDComod.{u, u} k H} [Simple V] [Simple U]
    {𝒱 𝒱' 𝒰 𝒰' : sheafColours BG} [ExactPairing 𝒱 𝒱'] [ExactPairing 𝒰 𝒰']
    (hV : IsRepresentationClass η (degreeZero V) (toSkeleton 𝒱))
    (hU : IsRepresentationClass η (degreeZero U) (toSkeleton 𝒰)) {n : ℕ}
    {A B : qcohHo.obj (op (prod BG BL))} {w : (sheafPullback f).obj A ⟶ Tori.unitSheaf Z}
    (hw : IsDegreePart f (prod.fst BG BL) (pullbackClass (prod.snd BG BL) (c : SheafClasses BL)) w)
    (hA : toSkeleton ((toSheafColours _).obj A) = pullbackClass (prod.fst BG BL) (toSkeleton 𝒱') *
      pullbackClass (prod.snd BG BL) (c : SheafClasses BL))
    {u : (sheafPullback f).obj B ⟶ Tori.unitSheaf Z}
    (hu : IsDegreePart f (prod.fst BG BL)
      (pullbackClass (prod.snd BG BL) ((c ^ n : (SheafClasses BL)ˣ) : SheafClasses BL)) u)
    (hB : toSkeleton ((toSheafColours _).obj B) = pullbackClass (prod.fst BG BL) (toSkeleton 𝒰') *
      pullbackClass (prod.snd BG BL) ((c ^ n : (SheafClasses BL)ˣ) : SheafClasses BL)) :
    (familyClass w ^ n).SplitsOnto (familyClass u) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨hG, _⟩ := isReductive_tensorProduct hH (isReductive_addMonoidAlgebra k ℤ)
  have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) := .trans (S := H) ‹_› inferInstance
  have := isDomain_of_connectedSpace k (H ⊗[k] AddMonoidAlgebra k ℤ)
  let F := pullbackColourMap hm (prod.fst BG BL)
  let G := pullbackColourMap hm (prod.snd BG BL)
  let P := pullbackColourMap hm f
  obtain ⟨χ₁, h₁⟩ : ∃ χ' : ColoursQCoh hm BL, toSkeleton χ' =
      ((c ^ (1 : ℤ) : (SheafClasses BL)ˣ) : SheafClasses BL) := Quotient.exists_rep _
  obtain ⟨χ', hχ'⟩ : ∃ χ' : ColoursQCoh hm BL, toSkeleton χ' =
      ((c ^ (n : ℤ) : (SheafClasses BL)ˣ) : SheafClasses BL) := Quotient.exists_rep _
  obtain ⟨w', hw₀, hw'⟩ := exists_function_of_isDegreePart (hm := hm) hηL hc hH hη hV h₁ (w := w)
    (by rwa [h₁, zpow_one]) (by rwa [h₁, zpow_one])
  obtain ⟨u', hu₀, hu'⟩ := exists_function_of_isDegreePart (hm := hm) hηL hc hH hη hU hχ' (w := u)
    (by rwa [hχ', zpow_natCast]) (by rwa [hχ', zpow_natCast])
  rw [← hw', ← hu']
  obtain ⟨V', _, hV'⟩ := exists_simple_dual (hm := hm) hH hη (F := 𝒱') hV
  have hP {X Y : Prestack k} {q : X ⟶ Y} {K : ColoursQCoh hm Y}
      (hK : toSkeleton K ∈ Tori.connectiveClasses Y) :
      toSkeleton ((pullbackColourMap hm q).obj K) ∈ Tori.connectiveClasses X := by
    rw [RK1.toSkeleton_pullbackColourMap]
    exact Tori.pullbackClass_mem_connectiveClasses q hK
  have hS : toSkeleton (F.obj 𝒱' ⊗ G.obj χ₁) ∈ Tori.connectiveClasses (prod BG BL) := by
    rw [Skeleton.toSkeleton_tensorObj]
    exact mul_mem (hP (mem_connectiveClasses_of_isRepresentationClass hη hV'))
      (hP (mem_connectiveClasses_of_isRepresentationClass hηL
        (h₁ ▸ isRepresentationClass_zpow hηL hc 1)))
  obtain ⟨N, hN⟩ : ∃ N : ColoursQCoh hm BG, toSkeleton N = toSkeleton 𝒱' ^ n :=
    Quotient.exists_rep _
  obtain ⟨⟨E, b⟩, hb⟩ := Quotient.exists_rep (functionClass P w' ^ n)
  have hE : toSkeleton (F.obj N ⊗ G.obj χ') = toSkeleton E := by
    rw [show toSkeleton E = toSkeleton (F.obj 𝒱' ⊗ G.obj χ₁) ^ n from
      (congrArg (FunctionClass.object P) hb).trans (map_pow _ _ n), Skeleton.toSkeleton_tensorObj,
      Skeleton.toSkeleton_tensorObj, mul_pow, RK1.toSkeleton_pullbackColourMap,
      RK1.toSkeleton_pullbackColourMap, RK1.toSkeleton_pullbackColourMap,
      RK1.toSkeleton_pullbackColourMap, hN, h₁, hχ', zpow_one, zpow_natCast,
      Units.val_pow_eq_pow_val, map_pow, map_pow]
  obtain ⟨j⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hE
  have hb' : functionClass P (P.map j.hom ≫ b) = functionClass P w' ^ n :=
    (functionClass_eq_iff.2 ⟨j, rfl⟩).trans hb
  rw [← hb']
  exact splitsOnto_of_ne_zero hηL hc hH hη hl hf hU hχ'
    (hN ▸ isRepresentationClass_tensorPow hη hV' n) (ne_zero_of_functionClass_eq_pow
      (fun hX hY _ _ => hf.tensorHom_ne_zero (isClassifyingStack_productClassifyingMap hη hηL) hG
        (hP hX) (hP hY)) hS hw₀ hb') hu₀

end Cone

end MainEquivalence

end
