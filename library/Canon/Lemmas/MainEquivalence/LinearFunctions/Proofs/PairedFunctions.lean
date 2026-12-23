import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.DenseOrbits
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SheafFunctor
import Canon.Lemmas.MainEquivalence.LinearFunctions.NonzeroFunctions
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.PairedSheaves
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExteriorClasses
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.BaseChangedCounits

/-!
# Linear functions on pairs of representations

Two maps to the classifying stack that agree on a part pull back pairs of sheaves of
representations.  Linear functions on them there are the pairings of representations.

## Main results

* `MainEquivalence.exists_pairValue_eq`: linear functions are pairings.
* `MainEquivalence.isRepresentationClass_tensor_sheaves`: the sheaf of a pair.
* `MainEquivalence.injective_map_linearFunctions`: they are determined on a part where sections are.
* `MainEquivalence.id_unit_trivialTorsor_ne_zero`: the structure sheaf of the trivial torsor.
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack FDComod HopfAlgebra Functor.LaxMonoidal Functor.OplaxMonoidal
open LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.DerivedFoundations SatakeTheory.MainEquivalence

noncomputable section

namespace MainEquivalence

section Pairings

variable {k : Type u} [Field k] [CharZero k] {B S T : Prestack k} {𝒱 : Type*} [Category* 𝒱]
  [MonoidalCategory 𝒱] (V : 𝒱 ⥤ sheafColours B) [V.Monoidal] {τ τ' : T ⟶ B} {U U' : 𝒱}

/-- A map of labels moves out of a pairing. -/
theorem pairValue_whiskerRight_comp {g : S ⟶ T} {σ : S ⟶ B} (h : g ≫ τ = σ) (h' : g ≫ τ' = σ)
    {U₁ : 𝒱} (s : U₁ ⟶ U) (q : U ⊗ U' ⟶ 𝟙_ 𝒱) : pairValue V h h' (s ▷ U' ≫ q) =
      (colourPullback g).map ((colourPullback τ).map (V.map s) ▷ _) ≫ pairValue V h h' q := by
  have e : colourPullback τ ⋙ colourPullback g = colourPullback σ :=
    (SatakeTheory.MainEquivalence.colourPullback_eq_comp h).symm
  have h₁ := (eqToHom e).naturality (V.map s)
  rw [eqToHom_app, eqToHom_app] at h₁
  unfold pairValue
  rw [Functor.map_comp, Category.assoc, ← μ_natural_left_assoc, ← δ_natural_left_assoc]
  refine congrArg (δ (LanglandsSpectral.colourPullback g) _ _ ≫ ·) ?_
  exact (tensorHom_comp_whiskerRight_assoc _ _ _ _).trans (.trans
    (congrArg (fun t => (t ⊗ₘ _) ≫ _) h₁.symm) (whiskerRight_comp_tensorHom_assoc _ _ _ _).symm)

/-- **Linear functions on pairs of labels** are pairings of the labels, if the functor is full. -/
theorem exists_pairValue_eq [V.Full] {g : B ⟶ T} (h : g ≫ τ = 𝟙 B) (h' : g ≫ τ' = 𝟙 B)
    (ψ : (colourPullback g).obj
      ((colourPullback τ).obj (V.obj U) ⊗ (colourPullback τ').obj (V.obj U')) ⟶ 𝟙_ _) :
    ∃ q : U ⊗ U' ⟶ 𝟙_ 𝒱, pairValue V h h' q = ψ := by
  obtain ⟨e, -⟩ := exists_colourPullback_id (Category.comp_id (𝟙 B))
  have : (colourPullback (𝟙 B)).Faithful := Functor.Faithful.of_comp_iso e
  have : (colourPullback (𝟙 B)).Full := Functor.Full.of_comp_faithful_iso e
  obtain ⟨q, hq⟩ := (V ⋙ colourPullback (𝟙 B)).map_surjective (δ (V ⋙ colourPullback (𝟙 B)) U U' ≫
    (eqToHom (colourPullback_obj_of_comp h (V.obj U)) ⊗ₘ
      eqToHom (colourPullback_obj_of_comp h' (V.obj U'))) ≫ μ (colourPullback g) _ _ ≫ ψ ≫
        ε (V ⋙ colourPullback (𝟙 B)))
  refine ⟨q, ?_⟩
  rw [pairValue, hq]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.ε_η, Category.comp_id]
  have h₁ {A A' A₁ A₁' : sheafColours B} (a : A = A₁) (a' : A' = A₁') {P} (t : A ⊗ A' ⟶ P) :
      (eqToHom a ⊗ₘ eqToHom a') ≫ (eqToHom a.symm ⊗ₘ eqToHom a'.symm) ≫ t = t := by
    subst a a'
    simp
  exact (congrArg (δ (colourPullback g) _ _ ≫ ·) (h₁ _ _ _)).trans
    (Functor.Monoidal.δ_μ_assoc _ _ _ _)

end Pairings

variable {k : Type u} [Field k] [CharZero k] {B Y Z : Prestack k} {H : Type u} [CommRing H]
  [HopfAlgebra k H]

section Sheaves

variable {η₀ : classifyingPoints k H ⟶ Y.obj}

/-- Linear functions on sheaves of representations are determined on a part where sections are. -/
theorem injective_map_linearFunctions (hη : IsClassifyingStack k H η₀) {f : Z ⟶ Y} {g : B ⟶ Z}
    (hg : ∀ {V : FDComod.{u, u} k H} {E : sheafColours Y},
      IsRepresentationClass η₀ (degreeZero V) (toSkeleton E) →
        ∀ κ κ' : 𝟙_ _ ⟶ (colourPullback f).obj E,
          (colourPullback g).map κ = (colourPullback g).map κ' → κ = κ') {V : FDComod.{u, u} k H}
    {N : sheafColours Y} (hN : IsRepresentationClass η₀ (degreeZero V) (toSkeleton N)) :
    Function.Injective
      ((colourPullback g).map : ((colourPullback f).obj N ⟶ 𝟙_ (sheafColours Z)) → _) := by
  obtain ⟨V', -, h⟩ := exists_exactPairing_of_isRepresentationClass hη V
  obtain ⟨c, hc, -⟩ := exists_isRepresentationClass hη
  obtain ⟨N', hN'⟩ : ∃ N' : sheafColours Y, toSkeleton N' = c (degreeZero V') :=
    Quotient.exists_rep _
  obtain ⟨_⟩ := h hN (hN' ▸ hc (degreeZero V'))
  have := Functor.Monoidal.mapExactPairing (colourPullback f) N N'
  exact injective_map_of_sections (X' := (colourPullback f).obj N')
    fun κ κ' => hg (hN' ▸ hc (degreeZero V')) κ κ'

/-- The structure sheaf of the trivial torsor is not zero. -/
theorem id_unit_trivialTorsor_ne_zero [I : HasZeroMorphisms (sheafColours (pointSlice Y
    (η₀.left.app _ (trivialTorsor k H))))] : 𝟙 (𝟙_ (sheafColours (pointSlice Y
      (η₀.left.app _ (trivialTorsor k H))))) ≠ 0 := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain rfl : I = @Preadditive.preadditiveHasZeroMorphisms _ _ (preadditiveColours hm _) :=
    Subsingleton.elim _ _
  refine id_unit_ne_zero (hm := hm) (A := CommAlgCat.of k k) (y := pointSlice.identityPoint Y _)
    (HomInitial.isStronglyInitial_identity _) ?_
  rw [← Hom.points_proj (pointSlice.toBase Y _)]
  refine (congrArg (Y.proj.app _) (pointSlice.toBase_identityPoint Y _)).trans
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η₀) (op ⦋0⦌)) _).trans ?_)
  exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl)

end Sheaves

/-- The sheaf of linear functions on matrices. -/
theorem isRepresentationClass_tensor_sheaves {η₀ : classifyingPoints k H ⟶ B.obj}
    (hη : IsClassifyingStack k H η₀) {G : _}
    (hG : IsRealisation η₀ G) (W W' : FDComod.{u, u} k H) :
    IsRepresentationClass (productClassifyingMap η₀ η₀) (degreeZero (FDComod.externalTensor W W'))
      (toSkeleton ((colourPullback (prod.fst B B)).obj (hG.sheaves.obj W) ⊗
        (colourPullback (prod.snd B B)).obj (hG.sheaves.obj W'))) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  rw [Skeleton.toSkeleton_tensorObj]
  have h := isRepresentationClass_externalTensor hη hη (hG.isRepresentationClass_sheaves W)
    (hG.isRepresentationClass_sheaves W')
  rwa [← RK1.toSkeleton_pullbackColourMap (hq := hm), ← RK1.toSkeleton_pullbackColourMap (hq := hm)]
    at h

end MainEquivalence

end
