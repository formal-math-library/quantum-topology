import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Resolutions adapted to a functor

An object has a resolution adapted to an additive functor `G` if `G` keeps one of its injective
resolutions exact in positive degrees.

## Main results

* `LanglandsSatake.HasAdaptedResolution`
* `LanglandsSatake.HasAdaptedResolution.exists_cochainComplex`
* `LanglandsSatake.hasAdaptedResolution_obj`
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace SatakePackage.LanglandsSatake

variable {A A' B : Type*} [Category* A] [Category* A'] [Category* B] [Abelian A] [Abelian A']
  [Abelian B] (G : B ⥤ A) [G.Additive]

/-- Some injective resolution of the object stays exact in positive degrees under the functor. -/
def HasAdaptedResolution (M : B) : Prop :=
  ∃ R : InjectiveResolution M, ∀ n,
    ((G.mapHomologicalComplex (.up ℕ)).obj R.cocomplex).ExactAt (n + 1)

variable {G} {M : B}

/-- Adapted resolutions pass to isomorphic objects. -/
theorem HasAdaptedResolution.of_iso {M' : B} (h : HasAdaptedResolution G M') (e : M ≅ M') :
    HasAdaptedResolution G M := by
  obtain ⟨R, hR⟩ := h
  exact ⟨{ cocomplex := R.cocomplex
           injective := R.injective
           ι := (CochainComplex.single₀ _).map e.hom ≫ R.ι
           quasiIso := inferInstance }, hR⟩

/-- An adapted resolution stays exact in positive degrees when indexed by the integers. -/
theorem HasAdaptedResolution.exists_cochainComplex (h : HasAdaptedResolution G M) :
    ∃ R : InjectiveResolution M, ∀ n : ℤ, 0 < n →
      ((G.mapHomologicalComplex (.up ℤ)).obj R.cochainComplex).ExactAt n := by
  obtain ⟨R, hR⟩ := h
  refine ⟨R, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨(n - 1).toNat, by omega⟩
  have h := hR m
  rw [exactAt_iff' _ m (m + 1) (m + 2) (by simp) (by simp)] at h
  rw [exactAt_iff' _ (m : ℤ) (m + 1) (m + 2) (by simp) (by simp; omega)]
  refine ShortComplex.exact_of_iso (ShortComplex.isoMk
    (G.mapIso (R.cochainComplexXIso _ m rfl)).symm
    (G.mapIso (R.cochainComplexXIso _ (m + 1) (by simp))).symm
    (G.mapIso (R.cochainComplexXIso _ (m + 2) (by simp))).symm ?_ ?_) h
  · change G.map _ ≫ G.map (R.cochainComplex.d _ _) = G.map (R.cocomplex.d _ _) ≫ G.map _
    rw [← G.map_comp, ← G.map_comp]
    congr 1
    rw [R.cochainComplex_d (m : ℤ) (m + 1) m (m + 1) rfl (by simp), Iso.inv_hom_id_assoc]
  · change G.map _ ≫ G.map (R.cochainComplex.d _ _) = G.map (R.cocomplex.d _ _) ≫ G.map _
    rw [← G.map_comp, ← G.map_comp]
    congr 1
    rw [R.cochainComplex_d ((m : ℤ) + 1) (m + 2) (m + 1) (m + 2) (by simp) (by simp),
      Iso.inv_hom_id_assoc]

/-- If an additive functor `E` keeps the terms of an injective resolution injective, the
augmentation a monomorphism and the sequence exact, and `G` keeps the image exact in positive
degrees, then the image of the object has a resolution adapted to `G`. -/
theorem hasAdaptedResolution_obj (G : A ⥤ A') [G.Additive] (E : B ⥤ A) [E.Additive]
    (R : InjectiveResolution M) (hR : ∀ n, Injective (E.obj (R.cocomplex.X n)))
    {ε : M ⟶ R.cocomplex.X 0} (w : ε ≫ R.cocomplex.d 0 1 = 0) (hε : Mono (E.map ε))
    (h₀ : ((ShortComplex.mk ε _ w).map E).Exact)
    (h : ∀ n, ((R.cocomplex.sc' n (n + 1) (n + 1 + 1)).map E).Exact)
    (hG : ∀ n, (((R.cocomplex.sc' n (n + 1) (n + 1 + 1)).map E).map G).Exact) :
    HasAdaptedResolution G (E.obj M) := by
  let K := (E.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex
  refine ⟨{ cocomplex := K
            injective := hR
            ι := (CochainComplex.fromSingle₀Equiv K (E.obj M)).symm
              ⟨E.map ε, ((ShortComplex.mk ε _ w).map E).zero⟩
            quasiIso := ⟨fun n => ?_⟩ }, fun n => ?_⟩
  · cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      rotate_left
      · rfl
      · rfl
      · exact K.shape 0 0 (by simp)
      refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).1
        (show ((ShortComplex.mk ε _ w).map E).Exact ∧ Mono (E.map ε) from ⟨h₀, hε⟩)
      refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_
        (.trans (Category.id_comp _) (Category.comp_id _).symm)
      exact (Category.id_comp _).trans ((CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
        (C := K) _ _).trans (Category.comp_id (E.map ε)).symm)
    | succ n =>
      rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _),
        exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
      exact h n
  · rw [exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
    exact hG n

end SatakePackage.LanglandsSatake

end
