import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Objects with the maps of a shift of a simple generator

In a triangulated category that is linear over a field, let an object generate and have only scalar
endomorphisms and no other maps to its shifts, and let all non-zero maps out of it split.  The
sheaves on a point and their unit are an example.  An object whose spaces of maps are isomorphic to
those of a shift of this generator is this shift, although the isomorphisms need not be natural.

## Main results

* `CategoryTheory.Pretriangulated.nonempty_iso_shift_of_homs`: objects with the maps of a shift.
* `CategoryTheory.Pretriangulated.bijective_map_of_orthogonal`: maps out of objects that are
  orthogonal to the kernel of a functor.
-/

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **An object with the maps of a shift of a simple generator** is this shift. The generator has
only scalar endomorphisms, no other maps to its shifts, and all non-zero maps out of it split. -/
theorem nonempty_iso_shift_of_homs {k : Type*} [Field k] [Linear k C] {O : C} (h₀ : 𝟙 O ≠ 0)
    (h₁ : ∀ f : O ⟶ O, ∃ c : k, f = c • 𝟙 O) (h₂ : ∀ i : ℤ, i ≠ 0 → ∀ f : O ⟶ O⟦i⟧, f = 0)
    (h₃ : ∀ {V : C} {f : O ⟶ V}, f ≠ 0 → IsSplitMono f)
    (h₄ : ∀ V : C, (∀ (n : ℤ) (f : O⟦n⟧ ⟶ V), f = 0) → IsZero V) {U : C} {n : ℤ}
    (hU : ∀ V : C, Nonempty ((U ⟶ V) ≃ₗ[k] (O ⟶ V⟦n⟧))) : Nonempty (O⟦-n⟧ ≅ U) := by
  have hs {m : ℤ} {V : C} {f : O⟦m⟧ ⟶ V} (hf : f ≠ 0) : IsSplitMono f := by
    have : IsSplitMono ((shiftShiftNeg O m).inv ≫ f⟦-m⟧' ) := h₃ fun h => hf
      ((shiftFunctor C (-m)).map_injective ((cancel_epi (shiftShiftNeg O m).inv).1
        (h.trans (by rw [Functor.map_zero, comp_zero]))))
    refine ((shiftFunctor C (-m)).isSplitMono_iff f).1 ?_
    rw [← Iso.hom_inv_id_assoc (shiftShiftNeg O m) (f⟦-m⟧' )]
    infer_instance
  let e := shiftNegShift O n
  obtain ⟨g, hg⟩ : ∃ g : O⟦-n⟧ ⟶ U, g ≠ 0 := by
    obtain ⟨L⟩ := hU U
    obtain ⟨L'⟩ := hU (O⟦-n⟧)
    refine ⟨(L (𝟙 U))⟦-n⟧' ≫ (shiftShiftNeg U n).hom, fun h => h₀ ?_⟩
    have h' : L (𝟙 U) = 0 := (shiftFunctor C (-n)).map_injective
      ((cancel_mono (shiftShiftNeg U n).hom).1 (h.trans (by rw [Functor.map_zero, zero_comp])))
    have hz : IsZero U := (IsZero.iff_id_eq_zero U).2 ((map_eq_zero_iff L L.injective).1 h')
    rw [← e.inv_hom_id, ← L'.apply_symm_apply e.inv, hz.eq_of_src (L'.symm e.inv) 0, map_zero,
      zero_comp]
  have := hs hg
  obtain ⟨Z, p, δ, hT⟩ := distinguished_cocone_triangle g
  suffices h : IsZero Z from
    have : IsIso g := (Triangle.isZero₃_iff_isIso₁ _ hT).1 h
    ⟨asIso g⟩
  by_contra hZ
  obtain ⟨m, x, hx⟩ : ∃ (m : ℤ) (x : O⟦m⟧ ⟶ Z), x ≠ 0 := by
    by_contra! h
    exact hZ (h₄ Z h)
  have := hs hx
  suffices h : p ≫ retraction x = 0 by
    have : Epi p := Triangle.epi₂ _ hT ((Triangle.mor₃_eq_zero_iff_mono₁ _ hT).2
      (inferInstance : Mono g))
    refine hx ?_
    rw [← Category.id_comp x, ← IsSplitMono.id x, (cancel_epi p).1 (h.trans comp_zero.symm),
      comp_zero, zero_comp]
  obtain ⟨L⟩ := hU (O⟦m⟧)
  by_cases hm : m = -n
  · subst hm
    have h₅ (f : U ⟶ O⟦-n⟧) : ∃ c : k, L f = c • e.inv := by
      obtain ⟨c, hc⟩ := h₁ (L f ≫ e.hom)
      exact ⟨c, (cancel_mono e.hom).1 (hc.trans (by simp))⟩
    obtain ⟨c, hc⟩ := h₅ (p ≫ retraction x)
    obtain ⟨c', hc'⟩ := h₅ (retraction g)
    have h₆ : c' • (p ≫ retraction x) = c • retraction g :=
      L.injective (by rw [map_smul, map_smul, hc, hc', smul_comm])
    have h₇ : c • 𝟙 (O⟦-n⟧) = 0 := by
      rw [← IsSplitMono.id g, ← Linear.comp_smul, ← h₆, Linear.comp_smul, ← Category.assoc,
        show g ≫ p = 0 from comp_distTriang_mor_zero₁₂ _ hT, zero_comp, smul_zero]
    refine (map_eq_zero_iff L L.injective).1 (hc.trans ?_)
    rw [(smul_eq_zero.1 h₇).resolve_right fun h => hg (by rw [← Category.id_comp g, h, zero_comp]),
      zero_smul]
  · refine (map_eq_zero_iff L L.injective).1 ((cancel_mono
      ((shiftFunctorAdd' C m n (m + n) rfl).inv.app O)).1 ((h₂ _ ?_ _).trans zero_comp.symm))
    omega

variable {A B : Type*} [Category* A] [HasZeroObject A] [HasShift A ℤ] [Preadditive A]
  [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A] [Category* B] [HasZeroObject B]
  [HasShift B ℤ] [Preadditive B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]

/-- **Maps out of an object that is orthogonal to the kernel** of a triangulated functor are maps of
the values, if this holds for an object with the same value. -/
theorem bijective_map_of_orthogonal (G : A ⥤ B) [G.CommShift ℤ] [G.IsTriangulated] {W M : A}
    (i : G.obj M ≅ G.obj W) (hM : ∀ N, Function.Bijective fun f : M ⟶ N => G.map f)
    (hW : ∀ N, IsZero (G.obj N) → ∀ f : W ⟶ N, f = 0) (N : A) :
    Function.Bijective fun f : W ⟶ N => G.map f := by
  obtain ⟨t, ht : G.map t = i.hom⟩ := (hM W).2 i.hom
  obtain ⟨K, f, h, hT⟩ := distinguished_cocone_triangle₁ t
  have hGt : IsIso (G.map t) := ht ▸ inferInstance
  have hK : IsZero (G.obj K) := (Triangle.isZero₁_iff_isIso₂ _ (G.map_distinguished _ hT)).2 hGt
  have : Mono f := Triangle.mono₁ _ hT (hW _ (((shiftFunctor B (1 : ℤ)).map_isZero hK).of_iso
    ((G.commShiftIso (1 : ℤ)).app K)) h)
  have : IsSplitMono f := isSplitMono_of_mono f
  have hf : retraction f = 0 := (hM K).1 (hK.eq_of_tgt _ _)
  have : IsIso t := (Triangle.isZero₁_iff_isIso₂ _ hT).1 ((IsZero.iff_id_eq_zero K).2 (by
    rw [← IsSplitMono.id f, hf, comp_zero]))
  refine ⟨fun x y hxy => (cancel_epi t).1 ((hM N).1 ?_), fun x => ?_⟩
  · simpa using G.map t ≫= hxy
  · obtain ⟨y, hy⟩ := (hM N).2 (G.map t ≫ x)
    exact ⟨inv t ≫ y, (G.map_comp _ _).trans (by simp [show G.map y = _ from hy])⟩

end CategoryTheory.Pretriangulated
