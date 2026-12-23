/-
Braided functors out of non-degenerate braided fusion categories are fully faithful.
-/
import Canon.Lemmas.TensorCat.FullOfUnit
import Canon.Lemmas.TensorCat.DoubleCentralizerBraided

/-!
# Braided functors out of non-degenerate braided fusion categories

Let `F : C ⥤ E` be a monoidal linear functor between fusion categories over a field.

* `TensorCat.faithful_of_monoidal`: `F` is faithful: it kills no simple object, because the
  unit object is a retract of the product of a simple object and its dual.
* `TensorCat.eq_zero_of_braided_unit_hom`: if `F` is braided and `C` has trivial Müger centre,
  then no simple object other than the unit is carried to an object with a morphism from the
  unit.  A non-zero `g : 𝟙 ⟶ F a` absorbs every loop around `a`, so the row of `a` in the
  matrix of normalised loops equals the row of the unit.
* `TensorCat.full_of_hasTrivialMugerCenter`: hence `F` is full (Drinfeld, Gelaki, Nikshych and
  Ostrik, Corollary 3.26).
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

universe w v v₂ u u₂

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {E : Type u₂} [Category.{v₂} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] (F : C ⥤ E)

include k in
omit [Linear k E] in
/-- A monoidal additive functor out of a fusion category to a category in which the unit object
is not zero is faithful. -/
theorem faithful_of_monoidal [F.Monoidal] [F.Additive] [IsAlgClosed k] [IsFusion k C] [MonoidalPreadditive E]
    (hE : 𝟙 (𝟙_ E) ≠ 0) : F.Faithful := by
  classical
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have hsimple1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  have hF : ∀ (a : C) [Simple a], 𝟙 (F.obj a) ≠ 0 := by
    intro a _ h0
    have hη : η_ a (aᘁ : C) ≠ 0 := by
      intro h
      have h2 := ExactPairing.evaluation_coevaluation a (aᘁ : C)
      have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
      rw [h] at h2
      simp only [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at h2
      refine Simple.not_isZero a (Limits.IsZero.iff_id_eq_zero a |>.mpr ?_)
      calc 𝟙 a = (λ_ a).inv ≫ ((λ_ a).hom ≫ (ρ_ a).inv) ≫ (ρ_ a).hom := by simp
        _ = 0 := by rw [← h2]; simp
    obtain ⟨D⟩ := nonempty_decomposition_out k (a ⊗ (aᘁ : C))
    obtain ⟨j, hj⟩ : ∃ j, η_ a (aᘁ : C) ≫ D.π j ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hη
      rw [← Category.comp_id (η_ a (aᘁ : C)), ← D.total, Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [← Category.assoc, hno, Limits.zero_comp]
    have : IsIso (η_ a (aᘁ : C) ≫ D.π j) := isIso_of_hom_simple hj
    have hz : F.map (𝟙 (a ⊗ (aᘁ : C))) = 0 := by
      rw [F.map_id, ← Functor.Monoidal.δ_μ F a (aᘁ : C)]
      have : 𝟙 (F.obj a ⊗ F.obj (aᘁ : C)) = 0 := by
        rw [← id_whiskerRight, h0, MonoidalPreadditive.zero_whiskerRight]
      rw [← Category.id_comp (μ F a (aᘁ : C)), this, Limits.zero_comp, Limits.comp_zero]
    have h1 : F.map (𝟙 (𝟙_ C)) = 0 := by
      have : 𝟙 (𝟙_ C) = η_ a (aᘁ : C) ≫ 𝟙 _ ≫ D.π j ≫ inv (η_ a (aᘁ : C) ≫ D.π j) := by
        rw [Category.id_comp, ← Category.assoc, IsIso.hom_inv_id]
      rw [this, F.map_comp, F.map_comp, hz, Limits.zero_comp, Limits.comp_zero]
    apply hE
    rw [← Functor.Monoidal.ε_η F, ← Category.id_comp (Functor.OplaxMonoidal.η F),
      ← F.map_id, h1, Limits.zero_comp, Limits.comp_zero]
  refine ⟨fun {X Y} f g hfg => ?_⟩
  rw [← sub_eq_zero]
  by_contra hne
  obtain ⟨DX⟩ := nonempty_decomposition_out k X
  obtain ⟨DY⟩ := nonempty_decomposition_out k Y
  obtain ⟨i, hi⟩ : ∃ i, DX.ι i ≫ (f - g) ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hne
    rw [← Category.id_comp (f - g), ← DX.total, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun i _ => by rw [Category.assoc, hno, Limits.comp_zero]
  obtain ⟨j, hj⟩ : ∃ j, (DX.ι i ≫ (f - g)) ≫ DY.π j ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hi
    rw [← Category.comp_id (DX.ι i ≫ (f - g)), ← DY.total, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [← Category.assoc, hno, Limits.zero_comp]
  have : IsIso ((DX.ι i ≫ (f - g)) ≫ DY.π j) := isIso_of_hom_simple hj
  refine hF (DX.idx i).out ?_
  rw [← F.map_id, ← IsIso.hom_inv_id ((DX.ι i ≫ (f - g)) ≫ DY.π j)]
  simp only [F.map_comp, F.map_sub, hfg, sub_self, Limits.zero_comp, Limits.comp_zero]

section Braided

variable [BraidedCategory C] [BraidedCategory E] [F.Braided]

omit [Preadditive C] [Linear k C] [Preadditive E] [Linear k E] in
/-- A morphism `g : 𝟙 ⟶ F a` absorbs a loop around `a`: after the image of `g` the image of the
encircling operator is the image of the trace of the colour of the loop. -/
theorem comp_map_encircle {a : C} (g : 𝟙_ E ⟶ F.obj a) (b b' : C)
    [ExactPairing b b'] [ExactPairing b' b] :
    g ≫ F.map (Pivotal.encircle b b' a) =
      ε F ≫ F.map (Pivotal.rightTrace b b' (𝟙 b)) ≫ Functor.OplaxMonoidal.η F ≫ g := by
  let τ : ∀ Z : C, F.obj Z ⟶ F.obj (a ⊗ Z) := fun Z =>
    (λ_ (F.obj Z)).inv ≫ g ▷ F.obj Z ≫ μ F a Z
  have hnat : ∀ {Z Z' : C} (f : Z ⟶ Z'), τ Z ≫ F.map (a ◁ f) = F.map f ≫ τ Z' := by
    intro Z Z' f
    simp only [τ, Category.assoc]
    rw [← μ_natural_right, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  have hone : τ (𝟙_ C) ≫ F.map (ρ_ a).hom = Functor.OplaxMonoidal.η F ≫ g := by
    simp only [τ, Category.assoc]
    simp only [Functor.Monoidal.map_rightUnitor, Functor.Monoidal.μ_δ_assoc]
    rw [← whisker_exchange_assoc,
      ← leftUnitor_inv_naturality_assoc, rightUnitor_naturality, ← unitors_equal,
      Iso.inv_hom_id_assoc]
  have hmon : τ b ≫ F.map (Pivotal.monodromy a b) = τ b := by
    have h : μ F a b ≫ F.map (Pivotal.monodromy a b) =
        Pivotal.monodromy (F.obj a) (F.obj b) ≫ μ F a b := by
      simp only [Pivotal.monodromy, F.map_comp, Category.assoc]
      rw [Functor.LaxBraided.braided_assoc, Functor.LaxBraided.braided]
    simp only [τ, Category.assoc, h]
    rw [← Category.assoc (g ▷ F.obj b), Pivotal.monodromy_naturality_left]
    rw [show Pivotal.monodromy (𝟙_ E) (F.obj b) = 𝟙 _ from
      Pivotal.monodromy_eq_id_symm _ _ (Pivotal.monodromy_unit_right _), Category.id_comp]
  have hassoc : τ (b ⊗ b') ≫ F.map (α_ a b b').inv =
      δ F b b' ≫ τ b ▷ F.obj b' ≫ μ F (a ⊗ b) b' := by
    simp only [τ, Category.assoc, comp_whiskerRight]
    simp only [Functor.Monoidal.map_associator_inv, Functor.Monoidal.μ_δ_assoc]
    rw [← whisker_exchange_assoc,
      ← leftUnitor_inv_naturality_assoc, associator_inv_naturality_left_assoc,
      leftUnitor_inv_whiskerRight, Category.assoc]
  have hstart : g ≫ F.map (ρ_ a).inv = ε F ≫ τ (𝟙_ C) := by
    rw [← cancel_mono (F.map (ρ_ a).hom)]
    simp only [Category.assoc, hone, Functor.Monoidal.ε_η_assoc, ← F.map_comp, Iso.inv_hom_id,
      F.map_id, Category.comp_id]
  have hmid : τ (b ⊗ b') ≫ F.map (α_ a b b').inv ≫ F.map (Pivotal.monodromy a b ▷ b') ≫
      F.map (α_ a b b').hom = τ (b ⊗ b') := by
    rw [reassoc_of% hassoc, ← μ_natural_left_assoc, ← comp_whiskerRight_assoc, hmon,
      ← reassoc_of% hassoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id]
  rw [Pivotal.encircle, Pivotal.rightPartialTrace, Pivotal.rightTrace, id_whiskerRight,
    Category.id_comp]
  simp only [F.map_comp]
  rw [reassoc_of% hstart, reassoc_of% (hnat (η_ b b')), reassoc_of% hmid,
    reassoc_of% (hnat (ε_ b' b)), hone]
  simp only [Category.assoc]

variable [F.Additive] [F.Linear k] [IsAlgClosed k] [CharZero k] [IsFusion k C]

include k in
omit [F.Additive] in
/-- A braided linear functor out of a non-degenerate braided fusion category carries no simple
object other than the unit to an object with a non-zero morphism from the unit. -/
theorem eq_zero_of_braided_unit_hom (hC : HasTrivialMugerCenter C) {a : C} [Simple a]
    (ha : IsEmpty (a ≅ 𝟙_ C)) (g : 𝟙_ E ⟶ F.obj a) : g = 0 := by
  classical
  by_contra hg
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X :=
    IsLocallyFinite.exists_eq_smul_id_of_simple k
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hsimple1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  let X' : SimpleClass C → C := fun a => (a.out)ᘁ
  let _ : ∀ a : SimpleClass C, ExactPairing (X' a) a.out := fun a =>
    Pivotal.twistedSwap a.out (a.out)ᘁ (Iso.refl _)
  choose m hm using fun v i : SimpleClass C =>
    hsplit v.out inferInstance (Pivotal.encircle i.out (X' i) v.out)
  choose dR hdR using fun i : SimpleClass C =>
    hsplit (𝟙_ C) hsimple1 (Pivotal.rightTrace i.out (X' i) (𝟙 i.out))
  have hdet := (isNondegenerate_iff_isUnit_det k X' m hm dR hdR).mp
    ((isNondegenerate_iff_hasTrivialMugerCenter k).mpr hC)
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso a
  obtain ⟨e1⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  have hne : SimpleClass.mk a ≠ SimpleClass.mk (𝟙_ C) := fun h =>
    ha.false ((SimpleClass.mk_eq_mk_iff _ _).mp h).some
  refine hdet.ne_zero (Matrix.det_zero_of_row_eq hne ?_)
  have h1 : ∀ i, m (SimpleClass.mk (𝟙_ C)) i = dR i := by
    intro i
    have h := Pivotal.encircle_eq_smul_of_iso i.out (X' i) e1.symm
      (Pivotal.encircle_eq_smul_of_monodromy_eq_id_of_rightTrace i.out (X' i)
        (Pivotal.monodromy_eq_id_symm _ _ (Pivotal.monodromy_unit_right _)) (hdR i))
    rw [hm] at h
    exact smul_left_injective k (SimpleClass.id_out_ne_zero _) h
  have h2 : ∀ i, m (SimpleClass.mk a) i = dR i := by
    intro i
    let g' : 𝟙_ E ⟶ F.obj (SimpleClass.mk a).out := g ≫ F.map e.inv
    have hg' : g' ≠ 0 := fun h => hg (by
      rw [← Category.comp_id g, ← F.map_id, ← e.inv_hom_id, F.map_comp, ← Category.assoc]
      change g' ≫ _ = 0
      rw [h, Limits.zero_comp])
    have h := comp_map_encircle F g' i.out (X' i)
    rw [hm, hdR, F.map_smul, F.map_smul, F.map_id, F.map_id, Linear.comp_smul, Category.comp_id,
      Linear.smul_comp, Category.id_comp, Linear.comp_smul, Functor.Monoidal.ε_η_assoc] at h
    exact smul_left_injective k hg' h
  funext i
  simp only [Matrix.of_apply]
  rw [h1, h2]

include k in
/-- **A braided linear functor from a non-degenerate braided fusion category is full**
(Drinfeld, Gelaki, Nikshych and Ostrik, Corollary 3.26), when the endomorphisms of the unit
object of the target are the scalars. -/
theorem full_of_hasTrivialMugerCenter (hC : HasTrivialMugerCenter C)
    (hE : Function.Surjective (algebraMap k (End (𝟙_ E)))) : F.Full := by
  classical
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  refine full_of_full_unit F (fun X => ⟨(Xᘁ : C), ⟨inferInstance⟩⟩) fun Z g => ?_
  obtain ⟨D⟩ := nonempty_decomposition_out k Z
  have hj : ∀ j, ∃ h : 𝟙_ C ⟶ (D.idx j).out, F.map h = g ≫ F.map (D.π j) := by
    intro j
    by_cases ha : Nonempty ((D.idx j).out ≅ 𝟙_ C)
    · obtain ⟨e⟩ := ha
      obtain ⟨c, hc⟩ := hE (ε F ≫ g ≫ F.map (D.π j ≫ e.hom) ≫ Functor.OplaxMonoidal.η F)
      refine ⟨c • e.inv, ?_⟩
      have hc' : c • 𝟙 (𝟙_ E) = ε F ≫ g ≫ F.map (D.π j ≫ e.hom) ≫ Functor.OplaxMonoidal.η F := by
        rw [← hc, Algebra.algebraMap_eq_smul_one]
        rfl
      have h : c • 𝟙 (F.obj (𝟙_ C)) = g ≫ F.map (D.π j ≫ e.hom) := by
        calc c • 𝟙 (F.obj (𝟙_ C))
            = Functor.OplaxMonoidal.η F ≫ (c • 𝟙 (𝟙_ E)) ≫ ε F := by
              simp [Linear.smul_comp, Linear.comp_smul]
          _ = _ := by
              rw [hc']
              simp
      rw [F.map_smul]
      calc c • F.map e.inv = (c • 𝟙 (F.obj (𝟙_ C))) ≫ F.map e.inv := by
            rw [Linear.smul_comp, Category.id_comp]
        _ = _ := by
            rw [h, Category.assoc, ← F.map_comp, Category.assoc, e.hom_inv_id, Category.comp_id]
    · refine ⟨0, ?_⟩
      have h := eq_zero_of_braided_unit_hom k F hC (not_nonempty_iff.mp ha)
        (ε F ≫ g ≫ F.map (D.π j))
      rw [F.map_zero, ← Functor.Monoidal.η_ε_assoc F (g ≫ F.map (D.π j)), h, Limits.comp_zero]
  choose h hh using hj
  refine ⟨∑ j, h j ≫ D.ι j, ?_⟩
  simp only [F.map_sum, F.map_comp, hh, Category.assoc, ← Preadditive.comp_sum]
  rw [← Finset.sum_congr rfl fun j _ => F.map_comp (D.π j) (D.ι j), ← F.map_sum, D.total,
    F.map_id, Category.comp_id]


end Braided

end TensorCat
