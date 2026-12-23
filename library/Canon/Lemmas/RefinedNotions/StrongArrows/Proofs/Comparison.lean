import Canon.Lemmas.HigherCat.AlgDeltaUnique
import Canon.Lemmas.RefinedNotions.StrongArrows.Natural
import Canon.Lemmas.RefinedNotions.StrongArrows.Proofs.Cores
import Canon.Lemmas.RefinedNotions.StrongArrows.Proofs.Square
import Canon.TensorCat.TC.Presentation.MoritaTC

/-!
# Two models of the algebras in the rows

Algebras of strong arrows and chains of maps between the algebras of the rows form `Γ`-objects in
uple simplicial spaces. There is a map from the first to the second that is a weak equivalence at
every level.

## Main results

* `RefinedNotions.exists_isWeakEquivalence_of_isAlgArrowsEmbedding`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat HigherCat.Bridge InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.StrongArrows FieldTheoryResults.DefectTriple

namespace RefinedNotions

section Factor

variable {J D : Type*} [Category J] [Category D]

/-- A natural map factors through a levelwise injective one if its levels do. -/
theorem exists_hom_comp_eq {Z Y Q : J ⥤ D ⥤ SSet.{u}} (ψ : Z ⟶ Q) (ι : Y ⟶ Q)
    (hι : ∀ a K, Mono ((ι.app a).app K))
    (h : ∀ a K, Subcomplex.range ((ψ.app a).app K) ≤ Subcomplex.range ((ι.app a).app K)) :
    ∃ φ : Z ⟶ Y, φ ≫ ι = ψ := by
  choose φ hφ using fun a K => exists_fac_mono ((ι.app a).app K) ((ψ.app a).app K) (h a K)
  let Φ (a) : Z.obj a ⟶ Y.obj a :=
    { app := φ a
      naturality := fun K K' f => (cancel_mono ((ι.app a).app K')).1 (by
        rw [Category.assoc, hφ, Category.assoc, (ι.app a).naturality, reassoc_of% hφ]
        exact (ψ.app a).naturality f) }
  have hΦ (a) : Φ a ≫ ι.app a = ψ.app a := NatTrans.ext (funext (hφ a))
  have hm (a) : Mono (ι.app a) := NatTrans.mono_of_mono_app _
  refine ⟨{ app := Φ, naturality := fun a a' f => (cancel_mono (ι.app a')).1 ?_ },
    NatTrans.ext (funext hΦ)⟩
  rw [Category.assoc, hΦ, Category.assoc, ι.naturality, reassoc_of% hΦ, ψ.naturality]

/-- Whether a map between simplicial subsets is a weak equivalence depends on the simplicial subsets
alone. -/
theorem isWeakEquivalence_of_range_eq {P Q Z Y Z' Y' : SSet.{u}} {χ : P ⟶ Q} {φ : Z ⟶ Y}
    {κ : Z ⟶ P} {ι : Y ⟶ Q} {φ' : Z' ⟶ Y'} {κ' : Z' ⟶ P} {ι' : Y' ⟶ Q} [Mono κ] [Mono ι] [Mono κ']
    [Mono ι'] (w : φ ≫ ι = κ ≫ χ) (w' : φ' ≫ ι' = κ' ≫ χ)
    (hκ : Subcomplex.range κ = Subcomplex.range κ') (hι : Subcomplex.range ι = Subcomplex.range ι')
    (h : HigherCat.IsWeakEquivalence φ') : HigherCat.IsWeakEquivalence φ := by
  obtain ⟨i, hi⟩ := InfinityCat.exists_iso_comp_eq_of_range_eq κ κ' hκ
  obtain ⟨j, hj⟩ := InfinityCat.exists_iso_comp_eq_of_range_eq ι ι' hι
  refine (HigherCat.isWeakEquivalence_of_isIso j.hom).of_comp_right ?_
  have e : φ ≫ j.hom = i.hom ≫ φ' := by
    rw [← cancel_mono ι', Category.assoc, hj, w, Category.assoc, w', ← Category.assoc, hi]
  exact e ▸ (HigherCat.isWeakEquivalence_of_isIso i.hom).comp h

end Factor

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {k : SegalGamma} {I : Fin n → SimplexCategory}
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l : 𝒱.obj l ⟶ NFin.{u}))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))
  (hc : IsCompatibleRows (nerve (DeltaCat.{u} 1)ᵒᵖ) π)
  (hn : 1 ≤ n)
  (hmono : ∀ (l : Fin m → SimplexCategory) (c : NFin.{u} _⦋0⦌) (j : ℕ),
    IsHomotopyPullback (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map (𝟙 _)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map (𝟙 _)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map (toZero l).op) (imageRow_map_proj π (toZero l)) c)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map (toZero l).op) (imageRow_map_proj π (toZero l)) c))))

include hπ hdeg hc hn hmono

/-- The two models are equivalent at every level. -/
theorem exists_levels
    (hI : ∀ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I, IsCompatibleRows (nerve (DeltaN.ActCell ξ)ᵒᵖ) π)
    (l : Fin m → SimplexCategory) {K : SSet.{u}} (v₀ : K _⦋0⦌) :
    ∃ (Z Y : SSet.{u}) (φ : Z ⟶ Y)
      (κ : Z ⟶ (ihom (NDelta.over.{u} I)).obj ((ihom (gammaUnder.{u}.obj (op k))).obj
        (strongArrows π K l : SSet.{u}) ⊗ NDelta.{u} n))
      (ι : Y ⟶ (ihom K).obj ((ihom (NDelta.over.{u} I)).obj ((ihom (gammaUnder.{u}.obj (op k))).obj
        (𝒱.obj (op l)) ⊗ NDelta.{u} n))),
      Mono κ ∧ Mono ι ∧ φ ≫ ι = κ ≫ MonoidalClosed.curry (exchanged
        ((ihom _).map ((ihom _).map (strongArrows π K l).ι ▷ NDelta.{u} n))) ∧
      Subcomplex.range κ = algebraSpace (strongProj π K l v₀) n k I ∧
      Subcomplex.range ι = (Subcomplex.range ((InfinityCat.core ((ihom K).obj
        (rowAlg π n k I l : SSet.{u}))).ι ≫ (ihom K).map (rowAlg π n k I l).ι)).image
          ((ihom K).map ((ihom _).map (deltaPower (π.app (op l)) n k).ι)) ∧
      HigherCat.IsWeakEquivalence φ := by
  obtain ⟨a, b, hb, sq⟩ := exists_isPullback_compositeAlg (k := k) (l := l) hπ hdeg hc hI hn v₀
  have : Mono (algMaps (strongProj π K l v₀) n k I) := mono_comp _ _
  have : Mono (rowMaps π n k I l) := mono_comp _ _
  have := quasicategory_rowAlg (n := n) hπ k I l
  have : Quasicategory (compositeAlg (deltaPower.proj (strongProj π K l v₀) n k) I : SSet.{u}) :=
    rowAlg_zeroIndex (constRows 0 (strongProj π K l v₀)) n k I ▸
      quasicategory_rowAlg (fun _ => isSymmetricMonoidal_strongProj hπ hdeg v₀) k I (zeroIndex 0)
  refine ⟨_, _, SSet.coreMap b, (SSet.core _).ι ≫ algMaps (strongProj π K l v₀) n k I,
    (SSet.core _).ι ≫ (ihom K).map (rowMaps π n k I l), mono_comp _ _, mono_comp _ _, ?_, ?_, ?_,
    isWeakEquivalence_coreMap_of_vertices k I hπ hdeg hmono sq⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans
      ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
    refine congrArg (_ ≫ ·) (MonoidalClosed.uncurry_injective ?_)
    rw [MonoidalClosed.uncurry_natural_right, hb, exchanged_comp,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  · rw [algebraSpace, InfinityCat.core_eq_core]
  · rw [← Subcomplex.range_comp, InfinityCat.core_eq_core, Category.assoc,
      ← CategoryTheory.Functor.map_comp]

variable {Z Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} {κ : Z ⟶ arrowsAmbient π n}
  {ι : Y ⟶ rowsAmbient 𝒱 n}

/-- **Algebras of strong arrows and chains of maps between algebras are equivalent.** -/
theorem exists_isWeakEquivalence_of_isAlgArrowsEmbedding
    (hI : ∀ (I : Fin n → SimplexCategory) (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I),
      IsCompatibleRows (nerve (DeltaN.ActCell ξ)ᵒᵖ) π)
    (hκ : IsAlgArrowsEmbedding π κ) (hι : IsAlgRowsEmbedding π ι) :
    ∃ φ : Z ⟶ Y, ∀ a K, HigherCat.IsWeakEquivalence ((φ.app a).app K) := by
  obtain ⟨χ, hχ⟩ := exists_exchange π n
  have key (a : SegalGamma) (K : Fin (n + 1 + m) → SimplexCategory) :
      ∃ (Z' Y' : SSet.{u}) (φ' : Z' ⟶ Y') (κ' : Z' ⟶ ((arrowsAmbient π n).obj a).obj (op K))
        (ι' : Y' ⟶ ((rowsAmbient 𝒱 n).obj a).obj (op K)), Mono κ' ∧ Mono ι' ∧
        φ' ≫ ι' = κ' ≫ (χ.app a).app (op K) ∧
        Subcomplex.range ((κ.app a).app (op K)) = Subcomplex.range κ' ∧
        Subcomplex.range ((ι.app a).app (op K)) = Subcomplex.range ι' ∧
        HigherCat.IsWeakEquivalence φ' := by
    obtain ⟨Z', Y', φ', κ', ι', h₁, h₂, w, h₃, h₄, h⟩ := exists_levels (k := a)
      (I := (initFunctor n).obj ((takeFunctor (n + 1) m).obj K)) hπ hdeg hc hn hmono (hI _)
      ((dropFunctor (n + 1) m).obj K)
        (K := SSet.stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n)))
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
    exact ⟨Z', Y', φ', κ', ι', h₁, h₂, w.trans (congrArg (κ' ≫ ·) (hχ a K).symm),
      (hκ a K).2.trans h₃.symm, (hι a K).2.trans h₄.symm, h⟩
  have hr (a : SegalGamma) (K : (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ) :
      Subcomplex.range (((κ ≫ χ).app a).app K) ≤ Subcomplex.range ((ι.app a).app K) := by
    obtain ⟨Z', Y', φ', κ', ι', -, -, w, h₁, h₂, -⟩ := key a K.unop
    refine (Subcomplex.range_comp ((κ.app a).app K) ((χ.app a).app K)).trans_le ?_
    rw [h₁, h₂, ← Subcomplex.range_comp, ← w, Subcomplex.range_comp]
    exact Subcomplex.image_le_range _ _
  obtain ⟨φ, hφ⟩ := exists_hom_comp_eq (κ ≫ χ) ι (fun a K => (hι a K.unop).1) hr
  refine ⟨φ, fun a K => ?_⟩
  obtain ⟨Z', Y', φ', κ', ι', _, _, w, h₁, h₂, h⟩ := key a K.unop
  have := (hκ a K.unop).1
  have := (hι a K.unop).1
  exact isWeakEquivalence_of_range_eq (congrArg (fun ψ => (ψ.app a).app K) hφ) w h₁ h₂ h

end RefinedNotions
