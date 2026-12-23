import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Orthogonal
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic

/-!
# Stable truncations

A t-structure whose objects of degrees at least `n` do not depend on `n` is a semiorthogonal
decomposition: the class `P` of these objects is stable under shifts, and every object is an
extension of an object of `P` by one that has no maps to `P`.

## Main results

* `exists_tStructure_of_forall_triangle`: such triangles give a t-structure.
* `leftOrthogonal_map`: a localisation with a fully faithful right adjoint keeps orthogonality.
* `exists_tStructure_inverseImage`: truncations on the source of a localisation are composed of
  truncations on its target and the truncation that belongs to its kernel.
* `bijective_map_of_leftOrthogonal`: maps out of an object without maps to the kernel of a
  localisation are those between the values.
-/

open CategoryTheory Limits Pretriangulated Triangulated

namespace SatakeTheory.MainEquivalence

variable {C D : Type*} [Category* C] [Category* D]

/-- A functor with a fully faithful right adjoint sends objects without maps to the inverse image of
`P` to objects without maps to `P`. -/
theorem leftOrthogonal_map [HasZeroMorphisms C] [HasZeroMorphisms D] {F : C ⥤ D} {R : D ⥤ C}
    (adj : F ⊣ R) [R.Full] [R.Faithful] {P : ObjectProperty D} [P.IsClosedUnderIsomorphisms] {A : C}
    (hA : (P.inverseImage F).leftOrthogonal A) : P.leftOrthogonal (F.obj A) := by
  intro G f hG
  have := adj.isLeftAdjoint
  have h : adj.homEquiv A G f = 0 := hA _ (P.prop_of_iso (asIso (adj.counit.app G)).symm hG)
  rw [← (adj.homEquiv A G).symm_apply_apply f, h, adj.homEquiv_counit, F.map_zero, zero_comp]

variable [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- If every object is an extension of an object of a class `P` stable under shifts by one without
maps to `P`, these are the objects of degrees `≥ n` and `≤ n` of a t-structure, for all `n`. -/
theorem exists_tStructure_of_forall_triangle (P : ObjectProperty C) [P.IsStableUnderShift ℤ]
    [P.IsClosedUnderIsomorphisms]
    (h : ∀ F : C, ∃ (A Z : C) (f : A ⟶ F) (g : F ⟶ Z) (δ : Z ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk f g δ ∈ distTriang C ∧ P.leftOrthogonal A ∧ P Z) :
    ∃ t : TStructure C, ∀ n, t.le n = P.leftOrthogonal ∧ t.ge n = P :=
  ⟨{  le _ := P.leftOrthogonal
      ge _ := P
      le_shift _ a _ _ _ hX := P.leftOrthogonal.le_shift a _ hX
      ge_shift _ a _ _ _ hX := P.le_shift a _ hX
      zero' _ _ f hX hY := hX f hY
      le_zero_le := le_rfl
      ge_one_le := le_rfl
      exists_triangle_zero_one F := by
        obtain ⟨A, Z, f, g, δ, hT, hA, hZ⟩ := h F
        exact ⟨A, Z, hA, hZ, f, g, δ, hT⟩ }, fun _ => ⟨rfl, rfl⟩⟩

/-- **Composition of truncations.**  If the kernel of a localisation and a class `P` on its target
belong to t-structures, then so does the inverse image of `P`. -/
theorem exists_tStructure_inverseImage [IsTriangulated C] {F : C ⥤ D} {R : D ⥤ C} (adj : F ⊣ R)
    [R.Full] [R.Faithful] [F.CommShift ℤ] [F.IsTriangulated] {t : TStructure C}
    (ht : ∀ n, t.ge n = F.kernel) {s : TStructure D} {P : ObjectProperty D}
    (hs : ∀ n, s.ge n = P) : ∃ T : TStructure C, ∀ n, T.ge n = P.inverseImage F := by
  have hiso : P.IsClosedUnderIsomorphisms := hs 0 ▸ inferInstance
  have hshift : P.IsStableUnderShift ℤ := ⟨fun a => ⟨fun X hX => by
    have h := s.ge_shift a a 0 (add_zero a) X
    rw [hs, hs] at h
    exact h hX⟩⟩
  suffices h : ∀ M : C, ∃ (A Z : C) (f : A ⟶ M) (g : M ⟶ Z) (δ : Z ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk f g δ ∈ distTriang C ∧ (P.inverseImage F).leftOrthogonal A ∧ P (F.obj Z) by
    obtain ⟨T, hT⟩ := exists_tStructure_of_forall_triangle (P.inverseImage F) h
    exact ⟨T, fun n => (hT n).2⟩
  intro M
  obtain ⟨B, W, hB, hW, u, w, c, hBW⟩ := s.exists_triangle (F.obj M) 0 1 (by lia)
  rw [hs] at hW
  obtain ⟨φ, hφ⟩ : ∃ φ : M ⟶ R.obj W, F.map φ ≫ adj.counit.app W = w :=
    ⟨adj.homEquiv M W w, (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ w)⟩
  obtain ⟨M', i, d, hM⟩ := distinguished_cocone_triangle₁ φ
  obtain ⟨A, Z, hA, hZ, j, q, e, hM'⟩ := t.exists_triangle M' 0 1 (by lia)
  rw [ht] at hZ
  obtain ⟨Y, g, δ, hY⟩ := distinguished_cocone_triangle (j ≫ i)
  refine ⟨A, Y, j ≫ i, g, δ, hY, fun G f hG => ?_, ?_⟩
  · let T := F.mapTriangle.obj (Triangle.mk i φ d)
    have hT : T ∈ distTriang D := F.map_distinguished _ hM
    have hw : T.mor₂ ≫ adj.counit.app W = 𝟙 (F.obj M) ≫ w := hφ.trans (Category.id_comp w).symm
    obtain ⟨a, ha, ha'⟩ := complete_distinguished_triangle_morphism₁ T _ hT hBW (𝟙 _) _ hw
    have : IsIso (X := F.obj M') (Y := B) a := isIso₁_of_isIso₂₃ (T := T) (T' := Triangle.mk u w c)
      ⟨a, 𝟙 (F.obj M), adj.counit.app W, ha, hw, ha'⟩ hT hBW
      (inferInstanceAs (IsIso (𝟙 (F.obj M)))) (inferInstanceAs (IsIso (adj.counit.app W)))
    have : IsIso (F.map j) := (Triangle.isZero₃_iff_isIso₁ _ (F.map_distinguished _ hM')).1 hZ
    have hf : F.map f = 0 := by
      let b : F.obj A ⟶ B := F.map j ≫ a
      have : IsIso b := IsIso.comp_isIso
      rw [← IsIso.hom_inv_id_assoc b (F.map f), s.zero' (inv b ≫ F.map f) hB (hs 1 ▸ hG),
        comp_zero]
    obtain ⟨K, v, r, hK⟩ := distinguished_cocone_triangle₁ (adj.unit.app G)
    obtain ⟨f', rfl⟩ : ∃ f' : A ⟶ K, f = f' ≫ v := Triangle.coyoneda_exact₂ _ hK f (by
      have := adj.isRightAdjoint
      have h : R.map (F.map f) = 0 := by rw [hf, R.map_zero]
      exact (adj.unit.naturality f).trans ((congrArg (adj.unit.app A ≫ ·) h).trans comp_zero))
    rw [t.zero' f' hA (ht 1 ▸ ?_), zero_comp]
    exact (Triangle.isZero₁_iff_isIso₂ _ (F.map_distinguished _ hK)).2
      (inferInstanceAs (IsIso (F.map (adj.unit.app G))))
  · let o := someOctahedron rfl hM' hM hY
    have h : IsIso (F.map o.m₃) :=
      (Triangle.isZero₁_iff_isIso₂ _ (F.map_distinguished _ o.mem)).1 hZ
    exact P.prop_of_iso (asIso (F.map o.m₃) ≪≫ asIso (adj.counit.app W)).symm hW

/-- **Maps out of an object without maps to the kernel** of a localisation are those between the
values. -/
theorem bijective_map_of_leftOrthogonal {F : C ⥤ D} {R : D ⥤ C} (adj : F ⊣ R) [R.Full] [R.Faithful]
    [F.CommShift ℤ] [F.IsTriangulated] {M : C} (hM : F.kernel.leftOrthogonal M) (N : C) :
    Function.Bijective (F.map : (M ⟶ N) → _) := by
  obtain ⟨K, v, r, hK⟩ := distinguished_cocone_triangle₁ (adj.unit.app N)
  have hFK : F.kernel K := (Triangle.isZero₁_iff_isIso₂ _ (F.map_distinguished _ hK)).2
    (inferInstanceAs (IsIso (F.map (adj.unit.app N))))
  have hFK' : F.kernel (K⟦(1 : ℤ)⟧) :=
    ((shiftFunctor D (1 : ℤ)).map_isZero hFK).of_iso ((F.commShiftIso (1 : ℤ)).app K)
  have h (f : M ⟶ N) : adj.homEquiv M (F.obj N) (F.map f) = f ≫ adj.unit.app N := by
    rw [adj.homEquiv_unit]
    exact (adj.unit.naturality f).symm
  refine ⟨fun f g hfg => sub_eq_zero.1 ?_, fun g => ?_⟩
  · obtain ⟨f', hf'⟩ := Triangle.coyoneda_exact₂ _ hK (f - g) (by
      change (f - g) ≫ adj.unit.app N = 0
      rw [Preadditive.sub_comp, ← h, ← h, hfg, sub_self])
    exact hf'.trans ((congrArg (· ≫ v) (hM f' hFK)).trans zero_comp)
  · obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₃ _ hK (adj.homEquiv M (F.obj N) g) (hM _ hFK')
    exact ⟨f, (adj.homEquiv _ _).injective ((h f).trans hf.symm)⟩

end SatakeTheory.MainEquivalence
