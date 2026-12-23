/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FusionTheory.Nondegenerate
import Canon.Lemmas.FusionTheory.SimpleObjects
import Canon.TensorCat.NondegenerateBraiding

/-!
# Nondegenerate braidings in coordinates and in categories

A braided fusion theory is a unitary braided fusion category in coordinates, with the category
`FusionTheory.Obj`.  Its braiding is nondegenerate, `FusionTheory.Braiding.IsNondegenerate`, exactly
when the braiding of the category is, `TensorCat.IsNondegenerateBraiding`.

## Main results

* `SharedLemmasB.NondegenerateBraidings.centralize_simpleObj_iff`: the double braiding of two labels.
* `SharedLemmasB.NondegenerateBraidings.isNondegenerate_iff`: the two conditions agree.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u v w

namespace SharedLemmasB.NondegenerateBraidings

/-- Isomorphic objects have the same double braidings. -/
theorem centralize_iff_of_iso {C : Type w} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {X X' Y Y' : C} (e : X ≅ X') (e' : Y ≅ Y') :
    TensorCat.Centralize X Y ↔ TensorCat.Centralize X' Y' := by
  have h {X X' Y Y' : C} (e : X ≅ X') (e' : Y ≅ Y') (h : TensorCat.Centralize X Y) :
      TensorCat.Centralize X' Y' := by
    rw [TensorCat.Centralize, ← cancel_epi (e.hom ⊗ₘ e'.hom),
      BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality, reassoc_of% h,
      Category.comp_id]
  exact ⟨h e e', h e.symm e'.symm⟩

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The double braiding of the simple objects of two labels is the identity exactly when their
monodromy is, on all splitting spaces. -/
theorem centralize_simpleObj_iff (B : T.Braiding) (a b : M) :
    letI := B.braidedCategory
    TensorCat.Centralize (simpleObj T a) (simpleObj T b) ↔ ∀ c, B.R a b c * B.R b a c = 1 := by
  have key (c : M) (i i' : T.V a b c) :
      (exchange B.R (simpleObj T a) (simpleObj T b) ≫ exchange B.R (simpleObj T b) (simpleObj T a))
        c ⟨(a, b), (gen T a, gen T b), i⟩ ⟨(a, b), (gen T a, gen T b), i'⟩ =
          (B.R a b c * B.R b a c) i i' := by
    refine (exchange_comp_apply B.R _ _ _ i _).trans (Eq.trans ?_ Matrix.mul_apply.symm)
    refine Finset.sum_congr rfl fun k _ => congrArg (_ * ·) ?_
    exact (exchange_apply B.R _ _ k _ _ i').trans
      ((Matrix.spread_apply_self _ _ _ _ _ _).trans (if_pos rfl))
  have hone (c : M) (i i' : T.V a b c) :
      (𝟙 (tensor (simpleObj T a) (simpleObj T b)) : _ ⟶ _) c ⟨(a, b), (gen T a, gen T b), i⟩
        ⟨(a, b), (gen T a, gen T b), i'⟩ = (1 : Matrix (T.V a b c) (T.V a b c) ℂ) i i' :=
    (Matrix.one_apply ..).trans ((if_congr (by simp) rfl rfl).trans (Matrix.one_apply ..).symm)
  refine ⟨fun h c => Matrix.ext fun i i' => ?_, fun h => ?_⟩
  · rw [← key, ← hone]
    exact congrFun (congrFun (congrFun h c) _) _
  · refine Obj.hom_ext fun c => Matrix.ext fun p q => ?_
    obtain ⟨i, rfl⟩ := (splittingEquiv a b c).symm.surjective p
    obtain ⟨i', rfl⟩ := (splittingEquiv a b c).symm.surjective q
    exact (key c i i').trans ((congrFun (congrFun (h c) i) i').trans (hone c i i').symm)

/-- **The two conditions agree**: a braiding of a fusion theory is nondegenerate exactly when the
braiding of its category is. -/
theorem isNondegenerate_iff (B : T.Braiding) :
    letI := B.braidedCategory
    B.IsNondegenerate ↔ TensorCat.IsNondegenerateBraiding T.Obj := by
  let := B.braidedCategory
  refine ⟨fun h X hX hone => ?_, fun h x hx => ?_⟩
  · obtain ⟨x, ⟨e⟩⟩ := exists_iso_simpleObj X hX
    obtain ⟨a, c, hac⟩ := h x fun hx => hone.false (e.trans (eqToIso (congrArg (simpleObj T) hx)))
    exact ⟨simpleObj T a, simple_simpleObj a, fun h' => hac <| (centralize_simpleObj_iff B x a).1
      ((centralize_iff_of_iso e (Iso.refl _)).1 h') c⟩
  · obtain ⟨A, hA, h'⟩ := h (simpleObj T x) (simple_simpleObj x)
      ⟨fun e => id_simpleObj_ne_zero x (by
        rw [← e.hom_inv_id, simpleObj_hom_eq_zero hx e.hom, Limits.zero_comp])⟩
    obtain ⟨a, ⟨e⟩⟩ := exists_iso_simpleObj A hA
    rw [centralize_iff_of_iso (Iso.refl _) e, centralize_simpleObj_iff] at h'
    exact ⟨a, not_forall.1 h'⟩

end SharedLemmasB.NondegenerateBraidings
