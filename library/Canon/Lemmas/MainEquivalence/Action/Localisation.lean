import Canon.Lemmas.CategoryTheory.Triangulated.LocalReflector
import Mathlib.CategoryTheory.Localization.Bousfield
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Localisations of a triangulated category

Let every object of a triangulated category be an extension of an object orthogonal to a
triangulated subcategory `T` by an object of `T`. The orthogonal parts form an exact functor, with a
transformation from the identity. A transformation whose cones lie in `T` and whose target is
orthogonal to `T` identifies its target with the orthogonal part of its source.

## Main definitions and results

* `CategoryTheory.Triangulated.IsLocalisation`: the functor of orthogonal parts.
* `CategoryTheory.Triangulated.HasLocalTriangles.exists_isLocalisation`: it exists.
* `CategoryTheory.Triangulated.IsLocalisation.nonempty_comp_iso`: the orthogonal parts of a functor.
-/

universe w

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated

variable {D : Type*} [Category* D] [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **The functor of orthogonal parts**, with a transformation from the identity. -/
structure IsLocalisation (T : ObjectProperty D) {ℓ : D ⥤ D} (u : 𝟭 D ⟶ ℓ) : Prop where
  /-- The values are orthogonal to `T`. -/
  rightOrthogonal_obj : ∀ X, T.rightOrthogonal (ℓ.obj X)
  /-- The cones of the transformation lie in `T`. -/
  trW_app : ∀ X, T.trW (u.app X)

variable {T : ObjectProperty D} [T.IsTriangulated]

/-- Objects orthogonal to `T` do not see maps with cones in `T`. -/
theorem trW_le_isLocal : T.trW ≤ T.rightOrthogonal.isLocal :=
  (ObjectProperty.le_isLocal_iff _ _).2 (ObjectProperty.isLocal_trW T).ge

/-- **Orthogonal parts form an exact functor**, which preserves coproducts if the objects orthogonal
to `T` are closed under coproducts. -/
theorem HasLocalTriangles.exists_isLocalisation [T.IsClosedUnderIsomorphisms]
    [∀ J : Type w, HasColimitsOfShape (Discrete J) D] (hT : HasLocalTriangles T)
    [∀ J : Type w, T.rightOrthogonal.IsClosedUnderColimitsOfShape (Discrete J)] :
    ∃ (ℓ : D ⥤ D) (u : 𝟭 D ⟶ ℓ) (_ : ℓ.CommShift ℤ), ℓ.IsTriangulated ∧
      (∀ J : Type w, PreservesColimitsOfShape (Discrete J) ℓ) ∧ IsLocalisation T u := by
  obtain ⟨L, adj, -⟩ := hT.exists_reflector
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have (J : Type w) : PreservesColimitsOfShape (Discrete J) L :=
    adj.leftAdjoint_preservesColimits.preservesColimitsOfShape
  refine ⟨L ⋙ T.rightOrthogonal.ι, adj.unit, inferInstance, inferInstance,
    fun J => inferInstance, fun X => (L.obj X).property, fun X => ?_⟩
  obtain ⟨k, n, f, g, h, hd, hk, hn⟩ := hT X
  have hg : T.trW g := ObjectProperty.trW.mk' _ hd hk
  have hu : T.rightOrthogonal.isLocal (adj.unit.app X) := fun Z hZ =>
    ObjectProperty.isLocal_adj_unit_app adj X _ ⟨⟨Z, hZ⟩, rfl⟩
  obtain ⟨v, hv : g ≫ v = _⟩ := (trW_le_isLocal _ hg _ (L.obj X).property).2 (adj.unit.app X)
  have : IsIso v := (ObjectProperty.isLocal_iff_isIso _ v hn (L.obj X).property).1
    (MorphismProperty.of_precomp _ g v (trW_le_isLocal _ hg) (hv ▸ hu))
  exact hv ▸ MorphismProperty.RespectsIso.postcomp _ v g hg

namespace IsLocalisation

variable {ℓ : D ⥤ D} {u : 𝟭 D ⟶ ℓ} (hu : IsLocalisation T u)

include hu

/-- The transformation is invertible at orthogonal objects. -/
theorem isIso_app {X : D} (hX : T.rightOrthogonal X) : IsIso (u.app X) :=
  (ObjectProperty.isLocal_iff_isIso _ _ hX (hu.rightOrthogonal_obj X)).1
    (trW_le_isLocal _ (hu.trW_app X))

/-- The functor inverts maps with cones in `T`. -/
theorem isIso_map {X Y : D} {f : X ⟶ Y} (hf : T.trW f) : IsIso (ℓ.map f) := by
  refine (ObjectProperty.isLocal_iff_isIso _ _ (hu.rightOrthogonal_obj X)
    (hu.rightOrthogonal_obj Y)).1 (MorphismProperty.of_precomp _ (u.app X) _
      (trW_le_isLocal _ (hu.trW_app X)) ?_)
  rw [← u.naturality f]
  exact MorphismProperty.comp_mem _ _ _ (trW_le_isLocal _ hf) (trW_le_isLocal _ (hu.trW_app Y))

/-- **The orthogonal parts of a functor**: a transformation with cones in `T` to a functor with
values orthogonal to `T` identifies them. -/
theorem nonempty_comp_iso {C : Type*} [Category* C] {P P' : C ⥤ D} (t : P ⟶ P')
    (ht : ∀ X, T.trW (t.app X)) (hP' : ∀ X, T.rightOrthogonal (P'.obj X)) :
    Nonempty (P ⋙ ℓ ≅ P') := by
  have h₁ (X : C) : IsIso ((Functor.whiskerRight t ℓ).app X) := hu.isIso_map (ht X)
  have h₂ (X : C) : IsIso ((Functor.whiskerLeft P' u).app X) := hu.isIso_app (hP' X)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight t ℓ)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft P' u)
  exact ⟨asIso (Functor.whiskerRight t ℓ) ≪≫ (asIso (Functor.whiskerLeft P' u)).symm ≪≫
    P'.rightUnitor⟩

end IsLocalisation

end CategoryTheory.Triangulated
