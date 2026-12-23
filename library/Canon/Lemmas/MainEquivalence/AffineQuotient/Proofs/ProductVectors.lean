import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.NonzeroSteps
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.SectionFactors
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.SectionProducts
import Canon.Lemmas.MainEquivalence.Groups.Product
import Canon.Lemmas.MainEquivalence.ParabolicComodules.FixedVectors
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Proofs.GraphVectors
import Canon.Lemmas.MainEquivalence.Torus.Reductive
import Canon.Lemmas.SatakeTheory.Unique.Proofs.CentralPullback

/-!
# Powers of a highest weight vector

Over the classifying stack of `G × 𝔾ₘ`, let `f : Z ⟶ B (G × 𝔾ₘ)` be the affine quotient for the
graph of a character `g` of a parabolic subgroup.  A vector on which the subgroup acts by `gⁿ` gives
a section of the sheaf of `Vₙ ⊠ χⁿ` on `Z`.  The section for `n + 1` is a product of those for `1`
and for `n`.

## Main results

* `MainEquivalence.nonempty_externalTensor_tensor_iso`: products of exterior products with
  characters.
* `MainEquivalence.isRepresentationClass_tensor`: products of sheaves of representations.
* `MainEquivalence.exists_productVectors`: the products of the sections.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral.RankOne SatakeTheory SatakeTheory.DerivedFoundations HopfAlgebra
  SatakeTheory.Parabolic FDComod
open Functor.LaxMonoidal (μ)
open scoped TensorProduct

namespace MainEquivalence

/-- Products of exterior products with characters. -/
theorem nonempty_externalTensor_tensor_iso {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing B] [HopfAlgebra k B] (V W : FDComod.{u, u} k H) {g g' g'' : B}
    (hg : IsGroupLikeElem k g) (hg' : IsGroupLikeElem k g') (hg'' : IsGroupLikeElem k g'')
    (h : g * g' = g'') :
    Nonempty (externalTensor V (characterComodule g hg) ⊗
      externalTensor W (characterComodule g' hg') ≅
        externalTensor (V ⊗ W) (characterComodule g'' hg'')) := by
  subst h
  let F : FDComod.{u, u} k H ⥤ FDComod.{u, u} k (H ⊗[k] B) :=
    corestrict (includeLeftBialgHom k H B).toCoalgHom
  let R : FDComod.{u, u} k B ⥤ FDComod.{u, u} k (H ⊗[k] B) :=
    corestrict (includeRightBialgHom k H B).toCoalgHom
  exact ⟨⟨tensorμ (F.obj V) (R.obj (characterComodule g hg)) (F.obj W)
      (R.obj (characterComodule g' hg')), tensorδ _ _ _ _, tensorμ_tensorδ _ _ _ _,
      tensorδ_tensorμ _ _ _ _⟩ ≪≫ (Functor.Monoidal.μIso F V W ⊗ᵢ (Functor.Monoidal.μIso R _ _ ≪≫
        R.mapIso (characterProduct hg hg')))⟩

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {H : Type u} [CommRing H] [HopfAlgebra k H]

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap

/-- Products of sheaves of representations are the sheaves of their products. -/
theorem isRepresentationClass_tensor {Y : Prestack k} {η : classifyingPoints k H ⟶ Y.obj}
    (hη : IsClassifyingStack k H η) {V U : FDComod.{u, u} k H} {O E : ColoursQCoh hm Y}
    (hO : IsRepresentationClass η (degreeZero V) (toSkeleton O))
    (hE : IsRepresentationClass η (degreeZero U) (toSkeleton E)) :
    IsRepresentationClass η (degreeZero (V ⊗ U)) (toSkeleton (O ⊗ E)) := by
  obtain ⟨c, hc, -, hmul⟩ := exists_isRepresentationClass hη
  rw [Skeleton.toSkeleton_tensorObj, hO.unique hη (hc _), hE.unique hη (hc _),
    ← hmul _ _ (degreeZero (V ⊗ U))
      (nonempty_tensorPoint_iso rfl rfl rfl (LinearEquiv.refl k _) fun x y => rfl)]
  exact hc _

variable [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ} {l : Λ →+ ℤ}
  {g : GroupLike k (ParabolicFunctions T.torus l)} {BG BL Z : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj}
  {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}

/-- **Powers of the section `κ` on the cone**: `κ' (n + 1)` is the product of `κ` and `κ' n`. -/
theorem exists_productVectors (hH : IsReductive k H)
    (hη : IsClassifyingStack k H η) (hηL : IsClassifyingStack k _ ηL) (hl : T.IsDominant l)
    {ζ' : (ClassicalPrestack.quotient (affineAction (invariantCoaction
      (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
        (attractorIdeal (innerAction T.torus) l)) g)))).animatedPoints ⟶ Z.obj}
    {f : Z ⟶ prod BG BL} (hf : IsAffineQuotient (productClassifyingMap η ηL) _ ζ' f)
    {V : ℕ → FDComod.{u, u} k H} [∀ n, Simple (V n)] {v : ∀ n, V n} (hv : ∀ n, v n ≠ 0)
    (hvg : ∀ n, (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction T.torus) l)).toLinearMap.lTensor
      (V n) ((V n).coact (v n)) =
        v n ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions T.torus l))
    {O : ℕ → ColoursQCoh hm (prod BG BL)} (hO : ∀ n, IsRepresentationClass
      (productClassifyingMap η ηL) (degreeZero (externalTensor (V n)
        (characterComodule (AddMonoidAlgebra.single (n : ℤ) (1 : k))
          (AddMonoidAlgebra.isGroupLikeElem_single_one _)))) (toSkeleton (O n)))
    {κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj (O 1)} (hκ : κ ≠ 0) :
    ∃ (κ' : ∀ n, 𝟙_ _ ⟶ (pullbackColourMap hm f).obj (O n)) (i : ∀ n, O (n + 1) ⟶ O 1 ⊗ O n)
      (p : ∀ n, O 1 ⊗ O n ⟶ O (n + 1)), κ' 1 = κ ∧ (∀ n, κ' n ≠ 0) ∧ (∀ n, i n ≫ p n = 𝟙 _) ∧
        (∀ n, p n ≠ 0) ∧ ∀ n, κ' (n + 1) ≫ (pullbackColourMap hm f).map (i n) =
          (λ_ _).inv ≫ (κ ⊗ₘ κ' n) ≫ μ (pullbackColourMap hm f) _ _ := by
  obtain ⟨hB, _⟩ := isReductive_tensorProduct hH (isReductive_addMonoidAlgebra k ℤ)
  have hΘ := isClassifyingStack_productClassifyingMap hη hηL
  have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) := .trans (S := H) ‹_› inferInstance
  have := isDomain_of_connectedSpace k (H ⊗[k] AddMonoidAlgebra k ℤ)
  have (n : ℕ) : Simple (externalTensor (V n) (characterComodule
      (AddMonoidAlgebra.single (n : ℤ) (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _))) :=
    have := simple_characterComodule (k := k) (g := AddMonoidAlgebra.single (n : ℤ) (1 : k))
      (AddMonoidAlgebra.isGroupLikeElem_single_one _)
    simple_externalTensor _ _
  obtain ⟨c, hc, -⟩ := exists_isRepresentationClass hΘ
  let π := Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction T.torus) l)
  obtain ⟨F, hF⟩ := exists_sheafClass_eq
    (c (inDegreeZero (functionComodule (invariantCoaction (graphHom π g)))))
  have h₀ (n : ℕ) : ∃ κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj (O n), κ ≠ 0 := by
    obtain ⟨D, q, ψ, hψ⟩ := exists_hom_functionComodule (π := graphHom π g)
      (V := externalTensor (V n) (characterComodule (AddMonoidAlgebra.single (n : ℤ) (1 : k))
        (AddMonoidAlgebra.isGroupLikeElem_single_one _))) (v := v n ⊗ₜ[k] (1 : k))
      (fun h => hv n (by simpa using congrArg (TensorProduct.rid k (V n)) h))
      (lTensor_graphHom_coact _ (by rw [zpow_natCast]; exact hvg n))
    exact exists_section_ne_zero hΘ (hF ▸ hc _) (hf.exists_functions hΘ (hF ▸ hc _)) q hψ (hO n)
  choose κ₀ hκ₀ using h₀
  have h₁ (n : ℕ) : Function.update κ₀ 1 κ n ≠ 0 := by
    by_cases h : n = 1
    · subst h
      simpa using hκ
    · simpa [h] using hκ₀ n
  generalize hκ' : Function.update κ₀ 1 κ = κ' at h₁
  have hP (n : ℕ) : IsRepresentationClass (productClassifyingMap η ηL) (degreeZero
      (externalTensor (V 1 ⊗ V n) (characterComodule
        (AddMonoidAlgebra.single ((n + 1 : ℕ) : ℤ) (1 : k))
          (AddMonoidAlgebra.isGroupLikeElem_single_one _)))) (toSkeleton (O 1 ⊗ O n)) := by
    have h : AddMonoidAlgebra.single ((1 : ℕ) : ℤ) (1 : k) * AddMonoidAlgebra.single (n : ℤ) 1 =
        AddMonoidAlgebra.single ((n + 1 : ℕ) : ℤ) 1 := by
      rw [AddMonoidAlgebra.single_mul_single, mul_one, ← Nat.cast_add, add_comm]
    obtain ⟨i⟩ := nonempty_externalTensor_tensor_iso (V 1) (V n)
      (AddMonoidAlgebra.isGroupLikeElem_single_one _)
      (AddMonoidAlgebra.isGroupLikeElem_single_one _)
      (AddMonoidAlgebra.isGroupLikeElem_single_one _) h
    exact isRepresentationClass_of_iso hΘ ((toComod k _).mapIso i)
      (isRepresentationClass_tensor hΘ (hO 1) (hO n))
  have h₂ (n : ℕ) := hf.exists_comp_map_eq hΘ (fun v w hv₀ hv hw =>
    exists_hom_apply_eq_of_graphHom hH hl _ hv₀ hv hw) (hO (n + 1)) (hP n) (h₁ (n + 1))
      ((λ_ _).inv ≫ (κ ⊗ₘ κ' n) ≫ μ (pullbackColourMap hm f) (O 1) (O n))
  choose i hi using h₂
  have h₃ (n : ℕ) : i n ≠ 0 := fun h =>
    hf.product_ne_zero hB hΘ (hO 1) (hO n) hκ (h₁ n) (by rw [← hi, h]; simp)
  have (n : ℕ) := isSplitMono_of_simple hB hΘ (hO (n + 1)) (hP n) (h₃ n)
  refine ⟨κ', i, fun n => retraction (i n), by rw [← hκ', Function.update_self], h₁,
    fun n => IsSplitMono.id _, fun n h => h₁ (n + 1) ?_, hi⟩
  have h₄ := (IsSplitMono.id (i n)).symm.trans ((congrArg (i n ≫ ·) h).trans Limits.comp_zero)
  rw [← Category.comp_id (κ' (n + 1)), ← (pullbackColourMap hm f).map_id, h₄]
  simp

end MainEquivalence

end
