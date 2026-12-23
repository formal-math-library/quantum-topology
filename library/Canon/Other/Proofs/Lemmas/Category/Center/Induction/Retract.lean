import Canon.Other.Proofs.Lemmas.Category.Center.Induction.UnitSwap
import Canon.Other.Proofs.Category.Center.Rigid
import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Induction is left adjoint to forgetting the half-braiding

An object `Y` of the centre with maps `X ⟶ Y` and `Y ⟶ X` of underlying objects is induced from
`X` when seen from `X` its half-braiding crosses through the unit, and the average of the round
trip on `Y` is the identity. Such objects exist for every `X` and corepresent
`Z ↦ Hom(X, Z)` on the centre.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits Module

namespace Canon.DrinfeldCenter

universe w v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  {ι : Type w} [Fintype ι] {s : ι → C} (h : IsSplittingFamily k s) {u : ι}
  (e : s u ≅ 𝟙_ C) (ψ : ∀ i, s i ≅ (((s i)ᘁ)ᘁ : C)) (δ : ι → k) (X : C)

/-- The maps `i` and `p` exhibit `Y` as the object of the centre induced from `X`. -/
structure IsInduced (Y : DrinfeldCenter C) (i : X ⟶ Y.1) (p : Y.1 ⟶ X) : Prop where
  incl_proj : i ≫ p = 𝟙 X
  braiding : ∀ U, i ▷ U ≫ (Y.2.β U).hom ≫ U ◁ p = unitSwap h e X U
  average_eq_id : average s ψ δ (p ≫ i) = 𝟙 Y.1

variable {ψ δ X}

/-- Averaging is inverse to restriction along an embedding of `X` whose crossings pass through
the unit. -/
theorem incl_comp_average (hu : δ u • leftQuantumTrace (ψ u).hom = 𝟙 (𝟙_ C))
    {Y Z : DrinfeldCenter C} {i : X ⟶ Y.1} {p : Y.1 ⟶ X}
    (hb : ∀ U, i ▷ U ≫ (Y.2.β U).hom ≫ U ◁ p = unitSwap h e X U) (g : X ⟶ Z.1) :
    i ≫ average s ψ δ (p ≫ g) = g := by
  have hterm : ∀ j, i ▷ s j ≫ conjBraiding (p ≫ g) (s j) =
      unitSwap h e X (s j) ≫ s j ◁ g ≫ (Z.2.β (s j)).inv := fun j => by
    rw [← hb (s j)]
    simp [conjBraiding]
  have hptr : ∀ j, i ≫ loopVia (ψ j) (conjBraiding (p ≫ g) (s j)) =
      loopVia (ψ j) (unitSwap h e X (s j) ≫ s j ◁ g ≫ (Z.2.β (s j)).inv) := fun j => by
    rw [← hterm, ← Category.comp_id (loopVia (ψ j) (conjBraiding (p ≫ g) (s j))),
      ← loopVia_naturality]
    simp
  simp only [average, Preadditive.comp_sum, Linear.comp_smul, hptr]
  rw [Finset.sum_eq_single u]
  · have hγ : (Z.2.β (𝟙_ C)).inv = (λ_ Z.1).hom ≫ (ρ_ Z.1).inv := by
      rw [← cancel_epi (Z.2.β (𝟙_ C)).hom, Iso.hom_inv_id, halfBraiding_unit]
      simp
    have hn : e.inv ▷ Z.1 ≫ (Z.2.β (s u)).inv =
        (λ_ Z.1).hom ≫ (ρ_ Z.1).inv ≫ Z.1 ◁ e.inv := by
      rw [Iso.comp_inv_eq]
      simp only [Category.assoc, Z.2.naturality, halfBraiding_unit]
      simp
    have hg : unitSwap h e X (s u) ≫ s u ◁ g ≫ (Z.2.β (s u)).inv = g ▷ s u := by
      rw [unitSwap_self, crossUnit]
      simp only [Category.assoc]
      rw [← whisker_exchange_assoc, hn]
      calc
        _ = 𝟙 _ ⊗≫ (X ◁ e.hom ≫ g ▷ 𝟙_ C) ⊗≫ Z.1 ◁ e.inv ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ g ▷ s u ⊗≫ Z.1 ◁ (e.hom ≫ e.inv) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
        _ = _ := by rw [e.hom_inv_id]; monoidal
    rw [hg, loopVia_whiskerRight, ← Linear.comp_smul, ← Linear.comp_smul, ← Linear.smul_comp,
      ← MonoidalLinear.whiskerLeft_smul, hu]
    simp
  · intro j _ hj
    simp [unitSwap_of_ne h e X hj, loopVia]
  · simp

/-- The average of the round trip through `X` is idempotent. -/
theorem averageHom_proj_comp_incl_idem (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (hδ : ∀ j, rightQuantumTrace (ψ j).inv = δ j • 𝟙 (𝟙_ C))
      (hu : δ u • leftQuantumTrace (ψ u).hom = 𝟙 (𝟙_ C))
    {W : DrinfeldCenter C} {i : X ⟶ W.1} {p : W.1 ⟶ X}
    (hb : ∀ U, i ▷ U ≫ (W.2.β U).hom ≫ U ◁ p = unitSwap h e X U) :
    (averageHom h h1 hδ (p ≫ i) : W ⟶ W) ≫ averageHom h h1 hδ (p ≫ i) =
      averageHom h h1 hδ (p ≫ i) :=
  hom_ext (by
    have := average_comp s ψ δ (𝟙 W) (p ≫ i) (averageHom h h1 hδ (p ≫ i) : W ⟶ W)
    simp only [id_f, Category.id_comp, Category.assoc] at this
    rw [show i ≫ (averageHom h h1 hδ (p ≫ i) : W ⟶ W).f = i from
      incl_comp_average h e hu hb i] at this
    exact this.symm)

/-- A retract of an averaged round trip is induced. -/
theorem IsInduced.of_retract (hu : δ u • leftQuantumTrace (ψ u).hom = 𝟙 (𝟙_ C))
    {W Y : DrinfeldCenter C} {i : X ⟶ W.1} {p : W.1 ⟶ X}
    (hip : i ≫ p = 𝟙 X) (hb : ∀ U, i ▷ U ≫ (W.2.β U).hom ≫ U ◁ p = unitSwap h e X U) (a : Y ⟶ W)
    (r : W ⟶ Y) (har : a ≫ r = 𝟙 Y) (hra : r.f ≫ a.f = average s ψ δ (p ≫ i)) :
    IsInduced h e ψ δ X Y (i ≫ r.f) (a.f ≫ p) where
  incl_proj := by
    rw [Category.assoc, reassoc_of% hra, reassoc_of% (incl_comp_average h e hu hb i), hip]
  braiding U := by
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← reassoc_of% (a.comm U), ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      Category.assoc, hra, incl_comp_average h e hu hb i, hb U]
  average_eq_id := by
    have := average_comp s ψ δ a (p ≫ i) r
    simp only [Category.assoc] at this ⊢
    rw [this, ← hra, Category.assoc, show a.f ≫ r.f = 𝟙 Y.1 from congrArg (·.f) har,
      Category.comp_id]
    exact congrArg (·.f) har

namespace IsInduced

variable {h e} {Y : DrinfeldCenter C} {i : X ⟶ Y.1} {p : Y.1 ⟶ X}
  (H : IsInduced h e ψ δ X Y i p)
include H

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A morphism out of an induced object is the average of its restriction. -/
theorem average_incl_comp {Z : DrinfeldCenter C} (f : Y ⟶ Z) :
    average s ψ δ (p ≫ i ≫ f.f) = f.f := by
  have := average_comp s ψ δ (𝟙 Y) (p ≫ i) f
  simpa [H.average_eq_id] using this

/-- Restriction to `X` identifies the morphisms out of an induced object. -/
noncomputable def homEquiv (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (hδ : ∀ j, rightQuantumTrace (ψ j).inv = δ j • 𝟙 (𝟙_ C))
      (hu : δ u • leftQuantumTrace (ψ u).hom = 𝟙 (𝟙_ C)) (Z : DrinfeldCenter C) :
    (Y ⟶ Z) ≃ₗ[k] (X ⟶ Z.1) where
  toFun f := i ≫ f.f
  map_add' f f' := by simp
  map_smul' c f := by simp
  invFun g := averageHom h h1 hδ (p ≫ g)
  left_inv f := hom_ext (H.average_incl_comp f)
  right_inv g := incl_comp_average h e hu H.braiding g

end IsInduced

/-- Every object has an induced object in the centre. -/
theorem exists_isInduced [HasFiniteBiproducts C] [IsIdempotentComplete (DrinfeldCenter C)]
    (h1 : 𝟙 (𝟙_ C) ≠ 0) (hδ : ∀ j, rightQuantumTrace (ψ j).inv = δ j • 𝟙 (𝟙_ C))
    (hδ0 : ∀ j, δ j ≠ 0) (hu : δ u • leftQuantumTrace (ψ u).hom = 𝟙 (𝟙_ C)) (X : C) :
    ∃ Y i p, IsInduced h e ψ δ X Y i p := by
  have hb := unitIncl_braiding_unitProj h e X ψ h1 hδ hδ0
  obtain ⟨Y, a, r, har, hra⟩ := IsIdempotentComplete.idempotents_split _ _
    (averageHom_proj_comp_incl_idem h e h1 hδ hu (W := inductionObj h ψ δ X h1 hδ hδ0) hb)
  exact ⟨Y, _, _, .of_retract h e hu (W := inductionObj h ψ δ X h1 hδ hδ0) (unitIncl_unitProj e X)
    hb a r har (congrArg (·.f) hra)⟩

end Canon.DrinfeldCenter
