/-
Fermions in completely anisotropic non-degenerate braided fusion categories.
-/
import Canon.Lemmas.TensorCat.CentralizerModular
import Canon.Lemmas.TensorCat.CentralizerNondegenerate
import Canon.Lemmas.TensorCat.LocalModule.BosonAlgebra
import Canon.Lemmas.TensorCat.SimpleClassSubcategory
import Canon.Lemmas.TensorCat.SlightlyDegenerate
import Canon.Lemmas.TensorCat.PointedBraided.SelfBraiding
import Canon.Lemmas.TensorCat.RevBraided
import Canon.Lemmas.TensorCat.WittGroup.CenterCancellation
import Canon.Lemmas.TensorCat.WittGroup.FermionEmbedding
import Canon.Lemmas.TensorCat.WittGroup.FermionHalf
import Canon.TensorCat.CompletelyAnisotropic
import Canon.TensorCat.SlightlyDegenerate
import Canon.TensorCat.SuperWittGroup

/-!
# Fermions in completely anisotropic categories

A fermion is an object `f` with `f ⊗ f ≅ 𝟙` and self-braiding `-1`.  Let `D` be a completely
anisotropic braided fusion category over an algebraically closed field of characteristic zero.

* `TensorCat.IsCompletelyAnisotropic.fermion_tensor`: two different fermions have double
  braiding `-1` and their product is a third one.
* `TensorCat.IsCompletelyAnisotropic.exists_fixed_fermion`: if `D` has a fermion and is braided
  equivalent to its reverse, such an equivalence fixes some fermion.
* `TensorCat.IsCompletelyAnisotropic.exists_superBraided_centralizer`: if moreover `D` is
  non-degenerate, the centralizer of that fermion is slightly degenerate, completely anisotropic,
  equivalent to its reverse and of half the dimension.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

open scoped CategoryTheory.Obj

universe w v u

noncomputable section

namespace TensorCat

section Basic

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {D : Type u} [Category.{v} D]
  [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D] [IsFusion k D]

/-- A completely anisotropic category has no boson of order two. -/
theorem IsCompletelyAnisotropic.iso_unit_of_boson (hA : IsCompletelyAnisotropic k D)
    {g : D} (e : g ⊗ g ≅ 𝟙_ D) (hβ : (β_ g g).hom = 𝟙 (g ⊗ g)) : Nonempty (g ≅ 𝟙_ D) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  have := IsLocallyFinite.hasFiniteBiproducts k D
  have := IsLocallyFinite.hasKernels k D
  have h1 : Simple (𝟙_ D) := IsFusion.simple_unit k D
  have hg : Simple g := simple_of_tensorIso_unit e e
  by_cases hX : ∀ f : 𝟙_ D ⟶ g, f = 0
  · obtain ⟨A, hMon, hComm, hA', b, i, ⟨hb⟩, -, -⟩ := exists_isCondensable_of_boson k two_ne_zero
      g e hβ (IsLocallyFinite.exists_eq_smul_id_of_simple k _ h1) (id_nonzero _) hX
    obtain ⟨u, -⟩ := hA A hA'
    exfalso
    let p : 𝟙_ D ⟶ g := u.inv ≫ i.hom ≫ b.snd
    have hp : p = 0 := hX p
    apply id_nonzero g
    rw [← b.inr_snd]
    have h2 : b.snd = 0 := by
      calc b.snd = i.inv ≫ u.hom ≫ p := by simp [p]
        _ = 0 := by rw [hp, comp_zero, comp_zero]
    rw [h2, comp_zero]
  · push Not at hX
    obtain ⟨f, hf⟩ := hX
    have := isIso_of_hom_simple hf
    exact ⟨(asIso f).symm⟩

omit [CharZero k] in
/-- The double braiding of two objects of order two is a sign. -/
theorem exists_doubleBraiding_of_sq_iso_unit {X Y : D} (eX : X ⊗ X ≅ 𝟙_ D)
    (eY : Y ⊗ Y ≅ 𝟙_ D) : ∃ c : k, (c = 1 ∨ c = -1) ∧
      (β_ X Y).hom ≫ (β_ Y X).hom = c • 𝟙 (X ⊗ Y) ∧ Simple (X ⊗ Y) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  have : Simple (𝟙_ D) := IsFusion.simple_unit k D
  have hX : Simple X := simple_of_tensorIso_unit eX eX
  have hY : Simple Y := simple_of_tensorIso_unit eY eY
  have : (tensorLeft X).IsEquivalence := isEquivalence_tensorLeft_of_tensorIso eX eX
  have hXY : Simple (X ⊗ Y) := (simple_obj_iff (tensorLeft X) Y).2 hY
  obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k _ hXY
    ((β_ X Y).hom ≫ (β_ Y X).hom)
  refine ⟨c, ?_, hc, hXY⟩
  have h2 := doubleBraiding_tensor_right_of_smul hc hc
  have h3 : (β_ X (Y ⊗ Y)).hom ≫ (β_ (Y ⊗ Y) X).hom = 𝟙 _ :=
    (centralize_unit_right X).of_iso_right eY.symm
  rw [h3] at h2
  have : Simple (X ⊗ (Y ⊗ Y)) := Simple.of_iso (whiskerLeftIso X eY ≪≫ ρ_ X)
  have h4 : c * c = 1 := smul_id_injective_of_simple (k := k) (X ⊗ (Y ⊗ Y))
    (h2.symm.trans (one_smul k _).symm)
  exact mul_self_eq_one_iff.1 h4

omit [IsAlgClosed k] in
/-- A fermion is not the unit object. -/
theorem isEmpty_iso_unit_of_braiding_eq_neg {f : D}
    (hβ : (β_ f f).hom = (-1 : k) • 𝟙 (f ⊗ f)) : IsEmpty (f ≅ 𝟙_ D) := by
  refine ⟨fun i => ?_⟩
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have h := braiding_self_eq_smul_of_iso i hβ
  rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id] at h
  have : Simple (𝟙_ D ⊗ 𝟙_ D) :=
    have : Simple (𝟙_ D) := IsFusion.simple_unit k D
    Simple.of_iso (λ_ (𝟙_ D))
  have h1 : (1 : k) = -1 := smul_id_injective_of_simple (k := k) (𝟙_ D ⊗ 𝟙_ D)
    ((one_smul k _).trans h)
  exact two_ne_zero (α := k) (by linear_combination h1)

/-- **Two different fermions of a completely anisotropic category** have double braiding `-1`,
and their product is a fermion. -/
theorem IsCompletelyAnisotropic.fermion_tensor (hA : IsCompletelyAnisotropic k D) {f g : D}
    (hf : Nonempty (f ⊗ f ≅ 𝟙_ D)) (hfβ : (β_ f f).hom = (-1 : k) • 𝟙 (f ⊗ f))
    (hg : Nonempty (g ⊗ g ≅ 𝟙_ D)) (hgβ : (β_ g g).hom = (-1 : k) • 𝟙 (g ⊗ g))
    (hne : IsEmpty (f ≅ g)) :
    (β_ f g).hom ≫ (β_ g f).hom = (-1 : k) • 𝟙 (f ⊗ g) ∧
      Nonempty ((f ⊗ g) ⊗ (f ⊗ g) ≅ 𝟙_ D) ∧
      (β_ (f ⊗ g) (f ⊗ g)).hom = (-1 : k) • 𝟙 ((f ⊗ g) ⊗ (f ⊗ g)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  obtain ⟨ef⟩ := hf
  obtain ⟨eg⟩ := hg
  let e : (f ⊗ g) ⊗ (f ⊗ g) ≅ 𝟙_ D :=
    whiskerLeftIso (f ⊗ g) (β_ f g) ≪≫ α_ f g (g ⊗ f) ≪≫
      whiskerLeftIso f ((α_ g g f).symm ≪≫ whiskerRightIso eg f ≪≫ λ_ f) ≪≫ ef
  obtain ⟨c, hc, hgf, -⟩ := exists_doubleBraiding_of_sq_iso_unit (k := k) eg ef
  obtain ⟨c', -, hfg, hs⟩ := exists_doubleBraiding_of_sq_iso_unit (k := k) ef eg
  have hcc : c' = c := by
    have h : (β_ f g).hom ≫ (β_ g f).hom = c • 𝟙 (f ⊗ g) := by
      rw [← cancel_mono (β_ f g).hom, Category.assoc, hgf, Linear.comp_smul, Category.comp_id,
        Linear.smul_comp, Category.id_comp]
    exact smul_id_injective_of_simple (k := k) (f ⊗ g) (hfg.symm.trans h)
  have hw := braiding_tensor_self_of_smul hfβ hgβ hgf
  rcases hc with rfl | rfl
  · exfalso
    obtain ⟨i⟩ := hA.iso_unit_of_boson e (by rw [hw]; norm_num)
    exact hne.false ((ρ_ f).symm ≪≫ whiskerLeftIso f eg.symm ≪≫ (α_ f g g).symm ≪≫
      whiskerRightIso i g ≪≫ λ_ g)
  · exact ⟨hcc ▸ hfg, ⟨e⟩, by rw [hw]; norm_num⟩

omit [IsAlgClosed k] [CharZero k] in
/-- A braided functor to the reverse carries fermions to fermions. -/
theorem fermion_map_reverse (F : D ⥤ RevBraided D) [F.Braided] [F.Additive] {f : D}
    (hf : Nonempty (f ⊗ f ≅ 𝟙_ D)) (hfβ : (β_ f f).hom = (-1 : k) • 𝟙 (f ⊗ f)) :
    let f₁ : D := F.obj f
    Nonempty (f₁ ⊗ f₁ ≅ 𝟙_ D) ∧ (β_ f₁ f₁).hom = (-1 : k) • 𝟙 (f₁ ⊗ f₁) := by
  intro f₁
  obtain ⟨e⟩ := hf
  refine ⟨⟨Functor.Monoidal.μIso F f f ≪≫ F.mapIso e ≪≫ (Functor.Monoidal.εIso F).symm⟩, ?_⟩
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  rw [neg_one_smul] at hfβ ⊢
  have h : (β_ f₁ f₁).inv = -𝟙 _ := braiding_self_eq_neg_id_of_braided F f hfβ
  rw [← cancel_mono (β_ f₁ f₁).inv, Iso.hom_inv_id, h,
    Preadditive.neg_comp, Preadditive.comp_neg, Category.comp_id, neg_neg]

/-- **An equivalence with the reverse fixes some fermion.** -/
theorem IsCompletelyAnisotropic.exists_fixed_fermion (hA : IsCompletelyAnisotropic k D)
    (h : IsBraidedEquivalent k D (RevBraided D)) {f : D} (hf : Nonempty (f ⊗ f ≅ 𝟙_ D))
    (hfβ : (β_ f f).hom = (-1 : k) • 𝟙 (f ⊗ f)) :
    ∃ (f' : D) (G : D ⥤ RevBraided D) (_ : G.Braided),
      Nonempty (f' ⊗ f' ≅ 𝟙_ D) ∧ (β_ f' f').hom = (-1 : k) • 𝟙 (f' ⊗ f') ∧
        G.Additive ∧ G.Linear k ∧ G.IsEquivalence ∧ Nonempty ((G.obj f' : D) ≅ f') := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  obtain ⟨F, hFb, hF, hFe⟩ := h
  have := hF.additive
  have := hF.linear
  have hmap : ∀ {x y : D}, ((x : D) ≅ y) → ((F.obj x : D) ≅ F.obj y) := fun i => F.mapIso i
  have hten : ∀ x y : D, (F.obj (x ⊗ y) : D) ≅ (F.obj x : D) ⊗ (F.obj y : D) :=
    fun x y => (Functor.Monoidal.μIso F x y).symm
  let f₁ : D := F.obj f
  obtain ⟨hf₁, hfβ₁⟩ := fermion_map_reverse (k := k) F hf hfβ
  by_cases h0 : Nonempty (f₁ ≅ f)
  · exact ⟨f, F, hFb, hf, hfβ, inferInstance, inferInstance, inferInstance, h0⟩
  let f₂ : D := F.obj f₁
  obtain ⟨hf₂, hfβ₂⟩ := fermion_map_reverse (k := k) F hf₁ hfβ₁
  let sw : f₁ ⊗ f ≅ f ⊗ f₁ := β_ f₁ f
  let red : f₁ ⊗ (f ⊗ f₁) ≅ f :=
    whiskerLeftIso f₁ (β_ f f₁) ≪≫ (α_ f₁ f₁ f).symm ≪≫ whiskerRightIso hf₁.some f ≪≫ λ_ f
  obtain ⟨-, hg, hgβ⟩ := hA.fermion_tensor hf hfβ hf₁ hfβ₁ ⟨fun i => h0 ⟨i.symm⟩⟩
  by_cases h1 : Nonempty (f₂ ≅ f)
  · exact ⟨f ⊗ f₁, F, hFb, hg, hgβ, inferInstance, inferInstance, inferInstance,
      ⟨hten f f₁ ≪≫ whiskerLeftIso f₁ h1.some ≪≫ sw⟩⟩
  have h2 : Nonempty (f₂ ≅ f ⊗ f₁) := by
    by_contra h2
    have h21 : IsEmpty (f₂ ≅ f₁) := ⟨fun i => h0 ⟨F.preimageIso i⟩⟩
    obtain ⟨m₀, -⟩ := hA.fermion_tensor hf₂ hfβ₂ hf hfβ ⟨fun i => h1 ⟨i⟩⟩
    obtain ⟨m₁, -⟩ := hA.fermion_tensor hf₂ hfβ₂ hf₁ hfβ₁ h21
    obtain ⟨m₂, -⟩ := hA.fermion_tensor hf₂ hfβ₂ hg hgβ ⟨fun i => h2 ⟨i⟩⟩
    obtain ⟨-, -, -, hs⟩ := exists_doubleBraiding_of_sq_iso_unit (k := k) hf₂.some hg.some
    have : Simple (f₂ ⊗ (f ⊗ f₁)) := hs
    have h3 := smul_id_injective_of_simple (k := k) (f₂ ⊗ (f ⊗ f₁))
      ((doubleBraiding_tensor_right_of_smul m₀ m₁).symm.trans m₂)
    exact two_ne_zero (α := k) (by linear_combination h3)
  let F' : RevBraided (RevBraided D) ⥤ RevBraided D := F
  let _ : F'.Braided := hFb
  let H : D ⥤ RevBraided D := F ⋙ RevBraided.map F ⋙ F'
  let _ : H.Braided := inferInstanceAs (F ⋙ RevBraided.map F ⋙ F').Braided
  have : F'.Additive := hF.additive
  have : F'.Linear k := hF.linear
  have : F'.IsEquivalence := hFe
  obtain ⟨i₂⟩ := h2
  exact ⟨f, H, inferInstance, hf, hfβ, inferInstanceAs (F ⋙ RevBraided.map F ⋙ F').Additive,
    inferInstanceAs (Functor.Linear k (F ⋙ RevBraided.map F ⋙ F')),
    inferInstanceAs (F ⋙ RevBraided.map F ⋙ F').IsEquivalence,
    ⟨hmap i₂ ≪≫ hten f f₁ ≪≫ whiskerLeftIso f₁ i₂ ≪≫ red⟩⟩

end Basic

section Centralizer

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {D : Type (v + 1)}
  [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D]
  [IsFusion k D]

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.isFusion

/-- The simple transparent objects of the centralizer of a fermion are the unit and it. -/
theorem iso_or_iso_of_mugerCenter_centralizer (k : Type v) [Field k] [IsAlgClosed k] [CharZero k]
    [Linear k D] [IsFusion k D] (hC : HasTrivialMugerCenter D) {f : D}
    (e : f ⊗ f ≅ 𝟙_ D) (P : ObjectProperty D) [IsThickMonoidal P]
    (hP : ∀ X : D, P X ↔ Centralize X f) {Y : P.FullSubcategory} (hYs : Simple Y.obj)
    (hY : mugerCenter P.FullSubcategory Y) :
    Nonempty (Y.obj ≅ 𝟙_ D) ∨ Nonempty (Y.obj ≅ f) := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsLocallyFinite.hasKernels k D
  have h1 : Simple (𝟙_ D) := IsFusion.simple_unit k D
  have hfs : Simple f := simple_of_tensorIso_unit e e
  let a₁ : SimpleClass D := SimpleClass.unit k D
  let a₂ : SimpleClass D := SimpleClass.mk f
  obtain ⟨u₁⟩ := SimpleClass.nonempty_unit_out_iso k (C := D)
  obtain ⟨u₂⟩ : Nonempty (a₂.out ≅ f) := SimpleClass.nonempty_out_mk_iso f
  have hcl : ∀ (l : SimpleClass D) (Z : D) (g : l.out ⟶ Z), g ≠ 0 → (Z ≅ 𝟙_ D) ⊕ (Z ≅ f) →
      l ∈ ({a₁, a₂} : Set (SimpleClass D)) := by
    intro l Z g hg hZ
    rcases hZ with i | i
    · have hg' : g ≫ i.hom ≠ 0 := fun h0 => hg ((cancel_mono i.hom).1 (h0.trans zero_comp.symm))
      have := isIso_of_hom_simple hg'
      exact Or.inl (SimpleClass.eq_of_nonempty_out_iso ⟨asIso (g ≫ i.hom) ≪≫ u₁.symm⟩)
    · have hg' : g ≫ i.hom ≠ 0 := fun h0 => hg ((cancel_mono i.hom).1 (h0.trans zero_comp.symm))
      have := isIso_of_hom_simple hg'
      exact Or.inr (SimpleClass.eq_of_nonempty_out_iso ⟨asIso (g ≫ i.hom) ≪≫ u₂.symm⟩)
  let L : ObjectProperty D := ofSimpleClasses {a₁, a₂}
  have : IsThickMonoidal L := isThickMonoidal_ofSimpleClasses k _ (Or.inl rfl) fun i j l hi hj hl =>
    by
    have := fun X Y : D => IsLocallyFinite.finite_hom (k := k) X Y
    obtain ⟨g, hg⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero hl)
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact hcl l _ g hg (Sum.inl ((u₁ ⊗ᵢ u₁) ≪≫ λ_ _))
    · exact hcl l _ g hg (Sum.inr ((u₁ ⊗ᵢ u₂) ≪≫ λ_ _))
    · exact hcl l _ g hg (Sum.inr ((u₂ ⊗ᵢ u₁) ≪≫ ρ_ _))
    · exact hcl l _ g hg (Sum.inl ((u₂ ⊗ᵢ u₂) ≪≫ e))
  have hPL : centralizer L = P := by
    ext X
    rw [centralizer_iff_forall_simpleClass k L X, hP]
    refine ⟨fun h => (h a₂ ((ofSimpleClasses_out_iff k _ _).2 (Or.inr rfl))).of_iso_right u₂,
      fun h a ha => ?_⟩
    rcases (ofSimpleClasses_out_iff k _ _).1 ha with rfl | rfl
    · exact (centralize_unit_right X).of_iso_right u₁.symm
    · exact h.of_iso_right u₂.symm
  have hL : L Y.obj := by
    have hY' : centralizer P Y.obj := fun Z hZ =>
      Centralize.map P.ι (hY ⟨Z, hZ⟩ trivial)
    have h' : centralizer (centralizer L) Y.obj := fun Z hZ => hY' Z (hPL ▸ hZ)
    rw [centralizer_centralizer_eq_of_mugerCenter_simple_iso_unit k
      ((hasTrivialMugerCenter_iff_forall_simple k).1 hC) L] at h'
    exact h'
  obtain ⟨l, ⟨i⟩⟩ := SimpleClass.exists_nonempty_iso_out Y.obj hYs
  have hl : l ∈ ({a₁, a₂} : Set (SimpleClass D)) := hL l ⟨i.inv, fun h0 => id_nonzero l.out (by
    rw [← i.inv_hom_id, h0, zero_comp])⟩
  rcases hl with rfl | rfl
  · exact Or.inl ⟨i ≪≫ u₁⟩
  · exact Or.inr ⟨i ≪≫ u₂⟩

/-- **The centralizer of a fixed fermion.** -/
theorem IsCompletelyAnisotropic.exists_superBraided_centralizer (hC : HasTrivialMugerCenter D)
    (hA : IsCompletelyAnisotropic k D) {f : D} (hf : Nonempty (f ⊗ f ≅ 𝟙_ D))
    (hfβ : (β_ f f).hom = (-1 : k) • 𝟙 (f ⊗ f)) (G : D ⥤ RevBraided D) [G.Braided] [G.Additive]
    [G.Linear k] [G.IsEquivalence] (hG : Nonempty ((G.obj f : D) ≅ f)) :
    ∃ D₀ : SuperBraidedFusionCat.{v, v} k, IsSlightlyDegenerate k D₀.Obj ∧
      IsCompletelyAnisotropic k D₀.Obj ∧
      IsBraidedEquivalent k D₀.Obj (RevBraided D₀.Obj) ∧
      FPdimCat k D = 2 * FPdimCat k D₀.Obj := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  obtain ⟨e⟩ := hf
  obtain ⟨i⟩ := hG
  have hf1 := isEmpty_iso_unit_of_braiding_eq_neg (k := k) hfβ
  have h1 : Simple (𝟙_ D) := IsFusion.simple_unit k D
  have hfs : Simple f := simple_of_tensorIso_unit e e
  let P : ObjectProperty D := centralizer fun X => Nonempty (X ≅ f)
  have hP : ∀ X : D, P X ↔ Centralize X f := fun X =>
    ⟨fun h => h f ⟨Iso.refl f⟩, fun h Y ⟨j⟩ => h.of_iso_right j.symm⟩
  have hPF : IsFusion k P.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k P
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := P.FullSubcategory)
  have hfP : P f := (hP f).2 (by
    rw [centralize_iff, hfβ, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul]
    norm_num)
  let M : ObjectProperty P.FullSubcategory := mugerCenter P.FullSubcategory
  have hMF : IsFusion k M.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k M
  have hfM : M ⟨f, hfP⟩ := fun Z _ =>
    Centralize.of_map P.ι ((hP Z.obj).1 Z.property).symm
  let ψ : M.FullSubcategory := ⟨⟨f, hfP⟩, hfM⟩
  have hψ : Simple ψ := (SemisimpleAbelian.simple_fullSubcategory_iff (k := k) M ψ).2
    ((SemisimpleAbelian.simple_fullSubcategory_iff (k := k) P ⟨f, hfP⟩).2 hfs)
  obtain ⟨s, _, hsa, hsl, hsf, hsi, hs⟩ := exists_superVec_embedding k hψ
    ⟨fun j => hf1.false (P.ι.mapIso (M.ι.mapIso j))⟩ ⟨M.isoMk (P.isoMk e)⟩
    (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ hfβ))
    (fun Y hY _ => by
      have hY₁ : Simple Y.obj := (SemisimpleAbelian.simple_fullSubcategory_iff (k := k) M Y).1 hY
      have hY₂ := (SemisimpleAbelian.simple_fullSubcategory_iff (k := k) P Y.obj).1 hY₁
      rcases iso_or_iso_of_mugerCenter_centralizer k hC e P hP hY₂ Y.property with ⟨⟨j⟩⟩ | ⟨⟨j⟩⟩
      · exact Or.inl ⟨M.isoMk (P.isoMk j)⟩
      · exact Or.inr ⟨M.isoMk (P.isoMk j)⟩)
  have hall : ∀ X : M.FullSubcategory, s.essImage X := fun X => hs X fun Y _ =>
    Centralize.of_map M.ι (X.property Y.obj trivial)
  let emb : (SuperVec k).1 ⥤ P.FullSubcategory := s ⋙ M.ι
  have hemb : emb.essImage = mugerCenter P.FullSubcategory := by
    ext X
    constructor
    · rintro ⟨V, ⟨j⟩⟩
      exact centralizer_of_iso j (s.obj V).property
    · intro hX
      obtain ⟨V, ⟨j⟩⟩ := hall ⟨X, hX⟩
      exact ⟨V, ⟨M.ι.mapIso j⟩⟩
  have hPA : IsCompletelyAnisotropic k P.FullSubcategory := fun A _ hAc => by
    obtain ⟨u, hu⟩ := hA (P.ι.obj A) (isCondensable_map A k P.ι hAc)
    refine ⟨P.isoMk u, ⟨ObjectProperty.hom_ext _ ?_, ObjectProperty.hom_ext _ ?_⟩⟩
    · have h := @IsMonHom.one_hom _ _ _ _ _ _ _ _ hu
      rw [Functor.obj.η_def] at h
      erw [← cancel_epi (Functor.LaxMonoidal.ε P.ι)] at h
      simpa using h
    · have h := @IsMonHom.mul_hom _ _ _ _ _ _ _ _ hu
      rw [Functor.obj.μ_def] at h
      erw [← cancel_epi (Functor.LaxMonoidal.μ P.ι A A)] at h
      simpa using h
  refine ⟨⟨P.FullSubcategory, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, emb, inferInstance, hPF, inferInstance, inferInstance, inferInstance,
    inferInstance, hemb⟩, ?_, ?_, ?_, ?_⟩
  · exact (isBraidedEquivalent_mugerCenter_of_essImage k emb hemb).symm
  · exact hPA
  · let G' : D ⥤ D := G
    let _ : G'.Monoidal := (inferInstance : G.Monoidal)
    have : G'.Additive := (inferInstance : G.Additive)
    have : G'.Linear k := (inferInstance : G.Linear k)
    let F : P.FullSubcategory ⥤ D := P.ι ⋙ G'
    have hF : ∀ X, P (F.obj X) := fun X =>
      (hP _).2 ((RevBraided.centralize_iff _ _).1
        (Centralize.of_iso_right (C := RevBraided D) i
          (Centralize.map G ((hP X.obj).1 X.property))))
    let Φ : P.FullSubcategory ⥤ RevBraided P.FullSubcategory := P.lift F hF
    let _ : Φ.Monoidal := SubcategoryLift.monoidal P F hF
    let _ : Φ.Braided :=
      { braided := fun X Y => P.ι.map_injective (by
          change Functor.LaxMonoidal.μ F X Y ≫ F.map (β_ X Y).hom =
            (β_ (F.obj Y) (F.obj X)).inv ≫ Functor.LaxMonoidal.μ F Y X
          rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
          simp [F, P]
          exact Functor.LaxBraided.braided (F := G) X.obj Y.obj) }
    have : Φ.Full := ⟨fun {X Y} g => ⟨P.homMk (G.preimage g.hom), P.ι.map_injective (by
      exact G.map_preimage g.hom)⟩⟩
    have : Φ.Faithful := ⟨fun {X Y} g g' hgg => P.ι.map_injective
      (G.map_injective (congrArg (fun m => m.hom) hgg))⟩
    have : Φ.EssSurj := ⟨fun Z => by
      refine ⟨⟨G.objPreimage Z.obj, (hP _).2 (Centralize.of_map G ?_)⟩,
        ⟨P.isoMk (G.objObjPreimageIso Z.obj)⟩⟩
      exact (((RevBraided.centralize_iff _ _).2 ((hP Z.obj).1 Z.property)).of_iso_left
        (G.objObjPreimageIso Z.obj).symm).of_iso_right i.symm⟩
    have : Φ.IsEquivalence := { }
    have : Φ.Additive :=
      ⟨fun {X Y g g'} => P.ι.map_injective (G.map_add (f := g.hom) (g := g'.hom))⟩
    have : Φ.Linear k := ⟨fun {X Y} g r => P.ι.map_injective (Functor.map_smul G r g.hom)⟩
    exact ⟨Φ, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩
  · exact FPdimCat_eq_two_mul_of_centralizes k hC e hf1 P fun X _ => hP X

end Centralizer

end TensorCat
