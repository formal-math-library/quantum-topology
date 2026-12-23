import Canon.Lemmas.MainEquivalence.Kernels.ValueTensors
import Canon.TensorCat.Basic

/-!
# Maps between values that are determined by a restriction

Let `G` be an additive monoidal functor on a semisimple category with duals, and let `Z` be an ideal
of maps that is stable under products with objects, like the maps that become zero under a monoidal
functor.  If there are no maps from the unit to the values of the simple objects other than the
unit, and only the zero endomorphism of the unit lies in `Z`, then only the zero map between two
values of `G` lies in `Z`.

## Main results

* `CategoryTheory.Functor.eq_zero_of_unit`
* `CategoryTheory.ValueTensor.eq_of_map_eq`: maps from a value to an object that factor through
  another value are determined by a functor.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal TensorCat

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [IsSemisimple C] {𝒜 : Type u₂}
  [Category.{v₂} 𝒜] [Preadditive 𝒜] (G : C ⥤ 𝒜) [G.Additive]

/-- A map to the value at a semisimple object is zero if its composites with the maps to simple
objects are. -/
theorem Functor.eq_zero_of_forall_simple {Y : 𝒜} {X : C} {g : Y ⟶ G.obj X}
    (h : ∀ (S : C) [Simple S] (p : X ⟶ S), g ≫ G.map p = 0) : g = 0 := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject X
  have h₁ : ∑ j, (e.hom ≫ b.π j) ≫ b.ι j ≫ e.inv = 𝟙 X := by
    simp only [Category.assoc, ← Preadditive.comp_sum]
    rw [Finset.sum_congr rfl fun j _ => (Category.assoc (b.π j) (b.ι j) e.inv).symm,
      ← Preadditive.sum_comp, Limits.IsBilimit.total hb, Category.id_comp, e.hom_inv_id]
  rw [← Category.comp_id g, ← G.map_id, ← h₁, G.map_sum, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := hS j
  rw [G.map_comp, ← Category.assoc, h, Limits.zero_comp]

/-- **Maps between values in an ideal are zero** if this holds for the endomorphisms of the unit,
and the unit has no maps to the values of the other simple objects. -/
theorem Functor.eq_zero_of_unit [MonoidalCategory C] [MonoidalCategory 𝒜] [MonoidalPreadditive 𝒜]
    [G.Monoidal] (h : ∀ (V : C) [Simple V], IsEmpty (V ≅ 𝟙_ C) → ∀ g : 𝟙_ 𝒜 ⟶ G.obj V, g = 0)
    {Z : ∀ ⦃X Y : 𝒜⦄, (X ⟶ Y) → Prop}
    (hZ₁ : ∀ {X Y Y' : 𝒜} {f : X ⟶ Y} (g : Y ⟶ Y'), Z f → Z (f ≫ g))
    (hZ₂ : ∀ {X X' Y : 𝒜} (g : X ⟶ X') {f : X' ⟶ Y}, Z f → Z (g ≫ f))
    (hZ₃ : ∀ {X Y : 𝒜} {f : X ⟶ Y} (W : 𝒜), Z f → Z (f ▷ W))
    (hZ : ∀ r : 𝟙_ 𝒜 ⟶ 𝟙_ 𝒜, Z r → r = 0) {A A' B : C} [ExactPairing A A']
    {f : G.obj A ⟶ G.obj B} (hf : Z f) : f = 0 := by
  have h₁ {X : C} {g : 𝟙_ 𝒜 ⟶ G.obj X} (hg : Z g) : g = 0 :=
    G.eq_zero_of_forall_simple fun S _ p => by
      by_cases hS : Nonempty (S ≅ 𝟙_ C)
      · obtain ⟨i⟩ := hS
        rw [← cancel_mono (G.map i.hom ≫ η G), hZ _ (hZ₁ _ (hZ₁ _ hg)), Limits.zero_comp]
      · exact h S (not_nonempty_iff.1 hS) _
  let _ := Functor.Monoidal.mapExactPairing G A A'
  let e := tensorRightHomEquiv (𝟙_ 𝒜) (G.obj A) (G.obj A') (G.obj B)
  have h₂ : Z (e ((λ_ _).hom ≫ f)) := hZ₂ _ (hZ₂ _ (hZ₂ _ (hZ₃ _ (hZ₂ _ hf))))
  have h₃ : e ((λ_ _).hom ≫ f) = 0 := by
    rw [← cancel_mono (μ G B A'), h₁ (hZ₁ _ h₂), Limits.zero_comp]
  rw [← cancel_epi (λ_ (G.obj A)).hom, Limits.comp_zero]
  exact e.injective (h₃.trans (by simp [e, tensorRightHomEquiv]))

namespace ValueTensor

variable [MonoidalCategory C] {D : Type*} [Category* D] [Preadditive D] {K : C ⥤ D} [K.Additive]
  (m : ValueTensor K) [MonoidalPreadditive m.Values]
  (h : ∀ (V : C) [Simple V], IsEmpty (V ≅ 𝟙_ C) → ∀ g : K.obj (𝟙_ C) ⟶ K.obj V, g = 0)
  {D' : Type*} [Category* D'] [Preadditive D'] {R : D ⥤ D'}
  (hR : ∀ {A B : C} (f : K.obj A ⟶ K.obj B) (E : C), R.map f = 0 →
    R.map (m.tensor f (𝟙 (K.obj E))) = 0)
  (hR' : ∀ r : K.obj (𝟙_ C) ⟶ K.obj (𝟙_ C), R.map r = 0 → r = 0) {A : C} [HasRightDual A]

include h hR hR'

/-- Maps between values that become zero under a functor are zero. -/
theorem eq_zero_of_map_eq_zero {B : C} {f : K.obj A ⟶ K.obj B} (hf : R.map f = 0) : f = 0 := by
  have : m.toValues.Additive := ⟨fun {_ _ f g} => K.map_add (f := f) (g := g)⟩
  refine m.toValues.eq_zero_of_unit (A := A) (A' := Aᘁ) (B := B) h
    (Z := fun X Y (f : K.obj X.of ⟶ K.obj Y.of) => R.map f = 0) (fun g hf => ?_) (fun g f hf => ?_)
    (fun W hf => hR _ _ hf) hR' hf
  · exact (R.map_comp _ _).trans (by rw [hf, Limits.zero_comp])
  · exact (R.map_comp _ _).trans (by rw [hf, Limits.comp_zero])

/-- **Maps from a value that agree under a functor are equal** if they factor through a map from
another value, which stays a monomorphism for the maps from the first one. -/
theorem eq_of_map_eq [R.Additive] {B : C} {T : D} {t : K.obj B ⟶ T}
    (ht : ∀ c : K.obj A ⟶ T, ∃ x, x ≫ t = c)
    (ht' : ∀ x : K.obj A ⟶ K.obj B, R.map (x ≫ t) = 0 → R.map x = 0) {c c' : K.obj A ⟶ T}
    (hc : R.map c = R.map c') : c = c' := by
  obtain ⟨x, hx⟩ := ht (c - c')
  rw [← sub_eq_zero, ← hx, m.eq_zero_of_map_eq_zero h hR hR' (ht' x ?_), Limits.zero_comp]
  rw [hx, R.map_sub, hc, sub_self]

end ValueTensor

end CategoryTheory
