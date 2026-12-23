import Canon.Lemmas.CategoryTheory.Triangulated.FullUpTo
import Canon.Lemmas.ClassicalLanglands.RightDerivedDegreeZero
import Canon.Lemmas.GeometricCanonicalBasis.RightDerivedSingle
import Canon.Lemmas.MicrolocalSheaf.Derived.DirectImage

/-!
# Objects without higher direct images in low degrees

Let `G` be an exact functor with a right adjoint `F`, such as the inverse and the direct image for a
map of spaces. If the direct image of `G V` is `V` and the higher direct images vanish up to degree
`n`, then the maps to `V` in the derived category are those to `G V` up to degree `n`.

## Main result

* `WebsterWilliamson.isFullUpTo_singleFunctor`
-/

open CategoryTheory DerivedCategory Limits Pretriangulated ComparisonTheorems.GeometricCanonicalBasis

namespace WebsterWilliamson

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] [EnoughInjectives B] {G : A ⥤ B} [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] {F : B ⥤ A} [F.Additive] (adj : G ⊣ F)

omit [HasDerivedCategory B] [EnoughInjectives B] [F.Additive] in
/-- The cone of a map lies in high degrees, if the map is an isomorphism on the cohomology in low
degrees. -/
theorem isGE_of_distTriang {K L Z : Plus A} {u : K ⟶ L} {p : L ⟶ Z} {δ : Z ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u p δ ∈ distTriang _) {m : ℤ}
    (h₁ : ∀ j ≤ m, Epi ((Plus.homologyFunctor A j).map u))
    (h₂ : ∀ j ≤ m + 1, Mono ((Plus.homologyFunctor A j).map u)) : Z.IsGE (m + 1) := by
  have hT' := Plus.ι.map_distinguished _ hT
  rw [← Plus.isGE_ι_obj_iff, isGE_iff]
  intro j hj
  exact (HomologySequence.exact₃ _ hT' j (j + 1)).isZero_of_both_zeros
    ((HomologySequence.epi_homologyMap_mor₁_iff _ hT' j).1 (h₁ j (by lia)))
    ((HomologySequence.mono_homologyMap_mor₁_iff _ hT' j (j + 1)).1 (h₂ (j + 1) (by lia)))

/-- Let `F` be right adjoint to an exact functor `G`. If the unit is an isomorphism at `V` and the
higher derived functors of `F` up to degree `n` vanish at `G V`, then `G` is fully faithful for maps
to `V` up to degree `n`. -/
theorem isFullUpTo_singleFunctor {V : A} (hV : IsIso (adj.unit.app V)) {n : ℕ}
    (h : ∀ j : ℤ, 0 < j → j ≤ n → IsZero ((Plus.homologyFunctor A j).obj
      (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor B 0).obj (G.obj V))))) :
    Plus.TStructure.t.IsFullUpTo G.mapDerivedPlus n ((Plus.singleFunctor A 0).obj V) := by
  have := adj.rightAdjoint_preservesLimits
  have : PreservesFiniteLimits F := inferInstance
  let i : V ⟶ F.obj (G.obj V) := adj.unit.app V
  let S := Plus.singleFunctor A 0
  have h₁ : (Plus.singleFunctor B 0).map ((adj.homEquiv V (G.obj V)).symm i) = 𝟙 _ :=
    (congrArg _ ((adj.homEquiv _ _).symm_apply_eq.2 (adj.homEquiv_id V).symm)).trans
      ((Plus.singleFunctor B 0).map_id _)
  have h₂ : (mapDerivedPlusSingleIso G 0).hom.app V = (adj.derivedPlus.homEquiv _ _).symm
      (S.map i ≫ F.toRightDerivedPlusSingle.app (G.obj V)) := by
    refine (mapDerivedPlusSingleIso_hom_app G V).trans (Eq.trans ?_
      (derivedPlus_homEquiv_symm_toRightDerivedPlusSingle adj i).symm)
    exact congrArg (_ ≫ ·) ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) h₁.symm))
  have h₃ : adj.derivedPlus.unit.app (S.obj V) ≫
      F.rightDerivedFunctorPlus.map ((mapDerivedPlusSingleIso G 0).hom.app V) =
        S.map i ≫ F.toRightDerivedPlusSingle.app (G.obj V) :=
    (adj.derivedPlus.homEquiv_unit _ _ _).symm.trans
      ((adj.derivedPlus.homEquiv _ _).eq_symm_apply.1 h₂)
  have h₄ (j : ℤ) (hj : j ≤ n) (hj' : j ≠ 0) : IsZero ((Plus.homologyFunctor A j).obj
      (F.rightDerivedFunctorPlus.obj (G.mapDerivedPlus.obj (S.obj V)))) := by
    refine IsZero.of_iso ?_ ((Plus.homologyFunctor A j).mapIso
      (F.rightDerivedFunctorPlus.mapIso ((mapDerivedPlusSingleIso G 0).app V)))
    obtain hj₀ | hj₀ := lt_or_gt_of_ne hj'
    · exact F.isZero_homology_rightDerivedFunctorPlus_single _ j hj₀
    · exact h j hj₀ hj
  have h₅ : IsIso ((Plus.homologyFunctor A 0).map (adj.derivedPlus.unit.app (S.obj V))) := by
    have h := congr((Plus.homologyFunctor A 0).map $h₃)
    rw [Functor.map_comp, Functor.map_comp] at h
    have := F.isIso_homology_map_toRightDerivedPlusSingle (G.obj V)
    have : IsIso i := hV
    exact IsIso.of_isIso_fac_right h
  obtain ⟨Z, p, δ, hT⟩ := distinguished_cocone_triangle (adj.derivedPlus.unit.app (S.obj V))
  refine Triangulated.TStructure.isFullUpTo_of_adjunction adj.derivedPlus hT
    (isGE_of_distTriang hT (fun j hj ↦ ?_) fun j hj ↦ ?_)
  · obtain rfl | hj' := eq_or_ne j 0
    · infer_instance
    · exact ⟨fun _ _ _ ↦ (h₄ j hj hj').eq_of_src _ _⟩
  · obtain rfl | hj' := eq_or_ne j 0
    · infer_instance
    · refine ⟨fun _ _ _ ↦ IsZero.eq_of_tgt ?_ _ _⟩
      obtain hj₀ | hj₀ := lt_or_gt_of_ne hj'
      · exact Plus.isZero_homology_of_isGE ((Plus.singleFunctor A 0).obj V) 0 j hj₀
      · exact Plus.isZero_homology_of_isLE ((Plus.singleFunctor A 0).obj V) 0 j hj₀

end WebsterWilliamson
