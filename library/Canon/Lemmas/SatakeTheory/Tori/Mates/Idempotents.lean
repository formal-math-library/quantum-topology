import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Idempotent functors that are equivalences

An exact functor `E` between triangulated categories takes parallel arrows to the same arrow only if
they become equal after an arrow whose image has a retraction.  If such a functor reflects
isomorphisms, takes some object to each object up to isomorphism, and is associatively isomorphic to
its square, then it is an equivalence.

See more: Lurie, *Higher algebra*, Section 4.8.2.

## Main definitions and results

* `SatakeTheory.SplitsEqualImages`: the property of exact functors.
* `SatakeTheory.isEquivalence_of_idempotent`: idempotent functors are equivalences.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Functor Category Limits Pretriangulated

namespace SatakeTheory

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Arrows with the same image become equal after an arrow whose image has a retraction. -/
def SplitsEqualImages (F : C ⥤ D) : Prop :=
  ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), F.map f = F.map g →
    ∃ (Z : C) (j : Y ⟶ Z), f ≫ j = g ≫ j ∧ IsSplitMono (F.map j)

/-- Exact functors have the property. -/
theorem splitsEqualImages_of_isTriangulated [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F : C ⥤ D)
    [F.CommShift ℤ] [F.IsTriangulated] : SplitsEqualImages F := fun X Y f g h => by
  obtain ⟨Z, j, k, hT⟩ := distinguished_cocone_triangle (f - g)
  have h₀ : F.map (f - g) = 0 := by rw [F.map_sub, h, sub_self]
  have : Mono (F.map j) := Triangle.mono₂ _ (F.map_distinguished _ hT) h₀
  refine ⟨Z, j, ?_, isSplitMono_of_mono _⟩
  rw [← sub_eq_zero, ← Preadditive.sub_comp]
  exact comp_distTriang_mor_zero₁₂ _ hT

variable {C' : Type u₃} [Category.{v₃} C']

/-- The property for a functor between equivalent categories. -/
theorem SplitsEqualImages.of_comp {F : C ⥤ D} {L : C' ⥤ C} [L.IsEquivalence]
    (h : SplitsEqualImages (L ⋙ F)) : SplitsEqualImages F := fun X Y f g e => by
  let a := L.objObjPreimageIso X
  let b := L.objObjPreimageIso Y
  obtain ⟨Z, j, hj, hj'⟩ := h (L.preimage (a.hom ≫ f ≫ b.inv)) (L.preimage (a.hom ≫ g ≫ b.inv))
    (by simp [e])
  refine ⟨L.obj Z, b.inv ≫ L.map j, ?_, ?_⟩
  · have := congrArg L.map hj
    rw [← cancel_epi a.hom]
    simpa using this
  · rw [F.map_comp]
    have : IsSplitMono (F.map (L.map j)) := hj'
    infer_instance

/-- The property for an isomorphic functor. -/
theorem SplitsEqualImages.of_iso {F F' : C ⥤ D} (h : SplitsEqualImages F) (i : F ≅ F') :
    SplitsEqualImages F' := fun X Y f g e => by
  obtain ⟨Z, j, hj, hj'⟩ := h f g (by
    rw [← cancel_mono (i.hom.app Y), i.hom.naturality, i.hom.naturality, e])
  refine ⟨Z, j, hj, ?_⟩
  rw [← NatIso.naturality_1 i]
  infer_instance

/-- The property for a functor followed by a faithful one. -/
theorem SplitsEqualImages.comp {F : C ⥤ D} (h : SplitsEqualImages F) (G : D ⥤ C') [G.Faithful] :
    SplitsEqualImages (F ⋙ G) := fun X Y f g e => by
  obtain ⟨Z, j, hj, hj'⟩ := h f g (G.map_injective e)
  exact ⟨Z, j, hj, inferInstanceAs (IsSplitMono (G.map (F.map j)))⟩

/-- **Idempotent functors that are equivalences.** -/
theorem isEquivalence_of_idempotent {E : C ⥤ C} [E.EssSurj] [E.ReflectsIsomorphisms]
    (hE : SplitsEqualImages E) (μ : E ⋙ E ≅ E)
    (hμ : ∀ X, E.map (μ.hom.app X) = μ.hom.app (E.obj X)) : E.IsEquivalence := by
  have hc (X : C) : ∃ c : E.obj X ≅ X, E.map c.hom = μ.hom.app X := by
    let a := E.objObjPreimageIso X
    refine ⟨E.mapIso a.symm ≪≫ μ.app _ ≪≫ a, ?_⟩
    have h : E.map (E.map a.inv) ≫ μ.hom.app (E.obj (E.objPreimage X)) =
        μ.hom.app X ≫ E.map a.inv := μ.hom.naturality a.inv
    have h' : E.map a.inv ≫ E.map a.hom = 𝟙 _ := by rw [← E.map_comp, a.inv_hom_id, E.map_id]
    simp [hμ, reassoc_of% h, h']
  choose c hc using hc
  have hc' (X : C) : E.map (c X).inv = μ.inv.app X := by
    rw [← cancel_epi (μ.hom.app X), μ.hom_inv_id_app, ← hc, ← E.map_comp, (c X).hom_inv_id,
      E.map_id]
    rfl
  have hμ' {X Y : C} (f : X ⟶ Y) : E.map f ≫ μ.inv.app Y = μ.inv.app X ≫ E.map (E.map f) :=
    μ.inv.naturality f
  have hf : E.Faithful := ⟨fun {X Y} f g e => by
    obtain ⟨Z, j, hj, hj'⟩ := hE f g e
    let r : Z ⟶ Y := (c Z).inv ≫ retraction (E.map j) ≫ (c Y).hom
    have hr : E.map (j ≫ r) = 𝟙 _ := by
      have h : E.map (E.map j) ≫ E.map (retraction (E.map j)) = 𝟙 _ := by
        rw [← E.map_comp, IsSplitMono.id, E.map_id]
      simp only [r, E.map_comp, hc, hc', reassoc_of% hμ' j, reassoc_of% h]
      exact μ.inv_hom_id_app Y
    have : IsIso (E.map (j ≫ r)) := hr ▸ inferInstance
    have : IsIso (j ≫ r) := isIso_of_reflects_iso _ E
    rw [← cancel_mono (j ≫ r), reassoc_of% hj]⟩
  have hF : E.Full := ⟨fun {X Y} g => by
    refine ⟨(c X).inv ≫ g ≫ (c Y).hom, ?_⟩
    have h : E.map g = μ.hom.app X ≫ g ≫ μ.inv.app Y := E.map_injective (by
      have h : μ.inv.app Y ≫ μ.hom.app Y = 𝟙 _ := μ.inv_hom_id_app Y
      rw [← cancel_mono (E.map (μ.hom.app Y)), ← E.map_comp (_ ≫ _), assoc, assoc, h, comp_id, hμ,
        E.map_comp, hμ]
      exact μ.hom.naturality g)
    simp [hc, hc', h]⟩
  exact { }

end SatakeTheory
