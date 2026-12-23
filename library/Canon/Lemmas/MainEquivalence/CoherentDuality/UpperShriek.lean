import Canon.Lemmas.MainEquivalence.CoherentDuality.SectionDual
import Canon.Lemmas.MainEquivalence.TStructure.CommonBounds
import Canon.Lemmas.MainEquivalence.TStructure.ExactUpToKernel

/-!
# Embeddings in values of the right adjoint of a direct image

Let `g` be pullback of sheaves along an affine map, `g'` the direct image and `h` the right adjoint
of `g'`.  If the dualising object `h 𝟙` has a dual, then maps out of `h P`, for `P` with a dual, are
maps out of `P`.  So objects `M` of degrees at least zero embed in `h (g' M)`, which has no maps to
objects of low degrees if `g' M` has a dual and no such maps.

## Main results

* `SatakeTheory.MainEquivalence.rightAdjointHomEquiv`: maps out of `h P`.
* `SatakeTheory.MainEquivalence.exists_embedding_rightAdjoint`: the embeddings.
-/

open CategoryTheory Limits MonoidalCategory Pretriangulated Triangulated ZeroObject

namespace SatakeTheory.MainEquivalence

variable {A C : Type*} [Category* A] [Category* C]

section Duals

variable [MonoidalCategory A] [MonoidalCategory C] [BraidedCategory A] [BraidedCategory C]
  {g : A ⥤ C} [g.Monoidal] {g' : C ⥤ A} (adj : g ⊣ g') {h : A ⥤ C} (adj' : g' ⊣ h)

/-- Maps out of values of the right adjoint of the direct image at objects with duals. -/
noncomputable def rightAdjointHomEquiv (P d : A) [ExactPairing P d] (w : C)
    [ExactPairing (h.obj (𝟙_ A)) w] (Q : C) : (h.obj P ⟶ Q) ≃ (P ⟶ g'.obj (Q ⊗ w)) :=
  ((h.mapIso (ρ_ P).symm ≪≫ (rightAdjointTensorIso adj adj' P d).app (𝟙_ A)).homFromEquiv).trans
    (((tensorRightAdjunction (h.obj (𝟙_ A)) w).homEquiv (g.obj P) Q).trans (adj.homEquiv P _))

end Duals

variable [Preadditive A] [Preadditive C] [HasZeroObject A] [HasZeroObject C] [HasShift A ℤ]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor A n).Additive] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated A] [Pretriangulated C] {g' : C ⥤ A} [g'.CommShift ℤ] [g'.IsTriangulated]
  {s : TStructure C} {t : TStructure A}

/-- Exact functors that detect isomorphisms detect lower bounds. -/
theorem IsTExact.isGE_of_obj (hg : IsTExact s t g') [g'.ReflectsIsomorphisms] {X : C} {n : ℤ}
    (hX : t.IsGE (g'.obj X) n) : s.IsGE X n := by
  have h₀ := hg.isZero_obj_truncLT X n hX
  have : IsIso (g'.map (0 : (s.truncLT n).obj X ⟶ 0)) :=
    ⟨0, h₀.eq_of_src _ _, (g'.map_isZero (isZero_zero _)).eq_of_src _ _⟩
  have := isIso_of_reflects_iso (0 : (s.truncLT n).obj X ⟶ 0) g'
  exact (s.isGE_iff_isZero_truncLT_obj n X).2
    ((isZero_zero _).of_iso (asIso (0 : (s.truncLT n).obj X ⟶ 0)))

/-- **Embeddings in values of the right adjoint of the direct image.** -/
theorem exists_embedding_rightAdjoint [MonoidalCategory A] [MonoidalCategory C]
    [BraidedCategory A] [BraidedCategory C] {g : A ⥤ C} [g.Monoidal] (adj : g ⊣ g') {h : A ⥤ C}
    (adj' : g' ⊣ h) (hg : IsTExact s t g') [g'.ReflectsIsomorphisms] (w : C)
    [ExactPairing (h.obj (𝟙_ A)) w] {c d : ℤ} (hw : ∀ m Q, s.le m Q → s.le (m + c) (Q ⊗ w))
    {M : C} (hM : s.ge 0 M) (P : A) [ExactPairing (g'.obj M) P]
    (hd : ∀ Q m, t.le m Q → m < -d → ∀ φ : g'.obj M ⟶ Q, φ = 0) :
    ∃ (Z : C) (f : h.obj (g'.obj M) ⟶ Z) (δ : Z ⟶ M⟦(1 : ℤ)⟧),
      Triangle.mk (adj'.unit.app M) f δ ∈ distTriang C ∧ s.ge 0 Z ∧
        ∀ Q m, s.le m Q → m < -(d + c) → ∀ φ : h.obj (g'.obj M) ⟶ Q, φ = 0 := by
  obtain ⟨Z, f, δ, hT, hZ⟩ := exists_distTriang_unit adj' (t := s) (T := t)
    (fun X => ⟨fun hX => (hg.isGE_of_obj ⟨hX⟩).ge, fun hX => (hg.isGE X ⟨hX⟩).ge⟩)
    (fun Y hY => by
      simpa using s.ge_rightAdjoint t adj' (n := 0) (fun m X hX => by
        have : s.IsLE X m := ⟨hX⟩
        simpa using (hg.isLE_obj X m).le) hY) hM
  refine ⟨Z, f, δ, hT, hZ, fun Q m hQ hm φ => ?_⟩
  have : s.IsLE (Q ⊗ w) (m + c) := ⟨hw m Q hQ⟩
  have h₀ (φ : g'.obj M ⟶ g'.obj (Q ⊗ w)) : φ = 0 :=
    hd _ _ (hg.isLE_obj (Q ⊗ w) (m + c)).le (by lia) φ
  exact (rightAdjointHomEquiv adj adj' (g'.obj M) P w Q).injective ((h₀ _).trans (h₀ _).symm)

end SatakeTheory.MainEquivalence
