import Canon.Other.Proofs.Lemmas.Category.ModularExtension.GluingSectors
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Parts
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre.Image

/-!
# The odd part of an object of an odd ambient

The odd objects are closed under direct summands, products with objects coming from `B` and duals;
the fermion has monodromy `-1` with them, so none of their constituents comes from `B`. An object
lies in the extension when its odd projection splits through an odd object.

## Main results

* `Canon.OddAmbient.IsOdd.monodromy`
* `Canon.OddAmbient.inExtension_iff`
-/

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace Canon

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

namespace OddAmbient

variable {A : OddAmbient B}

/-- A morphism to a product is seen on a simple constituent of its second factor. -/
theorem exists_component_tensor {S Z X : A.carrier} {f : S ⟶ Z ⊗ X} (hf : f ≠ 0) :
    ∃ (N : A.carrier) (_ : Simple N) (r : Retract N X), f ≫ Z ◁ r.r ≠ 0 := by
  obtain ⟨n, N, p, s, hN, hsp, htot⟩ :=
    (IsSemisimpleCategory.isSemisimpleObject X).exists_total
  obtain ⟨i, hi⟩ : ∃ i, f ≫ Z ◁ p i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    refine hf ?_
    rw [← Category.comp_id f, ← whiskerLeft_id, ← htot, whiskerLeft_sum, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% h i, zero_comp]
  exact ⟨N i, hN i, ⟨s i, p i, hsp i⟩, hi⟩

/-- A morphism to a dual is seen on the dual of a simple constituent. -/
theorem exists_component_rightDual {S X : A.carrier} {f : S ⟶ (Xᘁ : A.carrier)} (hf : f ≠ 0) :
    ∃ (N : A.carrier) (_ : Simple N) (r : Retract N X), f ≫ (r.i)ᘁ ≠ 0 := by
  obtain ⟨n, N, p, s, hN, hsp, htot⟩ :=
    (IsSemisimpleCategory.isSemisimpleObject X).exists_total
  have hdual : ∑ j, (s j)ᘁ ≫ (p j)ᘁ = 𝟙 (Xᘁ : A.carrier) := by
    simp only [← comp_rightAdjointMate]
    rw [← rightAdjointMate_id, ← htot]
    simp [rightAdjointMate, whiskerLeft_sum, sum_whiskerRight, Preadditive.sum_comp,
      Preadditive.comp_sum]
  obtain ⟨i, hi⟩ : ∃ i, f ≫ (s i)ᘁ ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    refine hf ?_
    rw [← Category.comp_id f, ← hdual, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [reassoc_of% h i, zero_comp]
  exact ⟨N i, hN i, ⟨s i, p i, hsp i⟩, hi⟩

theorem IsOdd.of_retract {X Y : A.carrier} (r : Retract X Y) (hY : A.IsOdd Y) : A.IsOdd X :=
  fun S _ f hf => hY S (f ≫ r.i) fun h => hf (by
    rw [← Category.comp_id f, ← r.retract, reassoc_of% h, zero_comp])

theorem IsOdd.of_iso {X Y : A.carrier} (e : X ≅ Y) (hX : A.IsOdd X) : A.IsOdd Y :=
  hX.of_retract (.ofIso e.symm)

theorem IsOdd.of_hom {S X : A.carrier} [Simple S] {f : S ⟶ X} (hf : f ≠ 0) (hX : A.IsOdd X) :
    A.IsOdd S :=
  hX.of_retract (SimpleDuals.nonempty_retract_of_ne_zero hf).some

/-- The odd object is odd. -/
theorem isOdd_odd : A.IsOdd A.odd := fun S _ f hf =>
  ⟨𝟙_ B, f ≫ (λ_ A.odd).inv ≫ (Functor.Monoidal.εIso A.incl).hom ▷ A.odd, fun h => hf (by
    rw [← cancel_mono (λ_ A.odd).inv,
      ← cancel_mono ((Functor.Monoidal.εIso A.incl).hom ▷ A.odd)]
    simpa using h)⟩

/-- A simple odd object is a direct summand of the product of an object of `B` with the odd
object. -/
theorem exists_retract_of_isOdd {S : A.carrier} [Simple S] (hS : A.IsOdd S) :
    ∃ b : B, Nonempty (Retract S (A.incl.obj b ⊗ A.odd)) := by
  obtain ⟨b, g, hg⟩ := hS S (𝟙 S) (id_nonzero S)
  exact ⟨b, SimpleDuals.nonempty_retract_of_ne_zero hg⟩

variable [RigidCategory B]

instance : A.inExtension.IsStableUnderRetracts where
  of_retract r h S _ f hf := h S (f ≫ r.i) fun e => hf (by
    rw [← Category.comp_id f, ← r.retract, reassoc_of% e, zero_comp])

instance : A.inExtension.IsClosedUnderIsomorphisms where
  of_iso e h := A.inExtension.prop_of_retract (.ofIso e.symm) h

instance : A.inExtension.IsClosedUnderSubobjects where
  prop_of_mono i _ h S _ f hf := h S (f ≫ i) fun e => hf (by
    rwa [← cancel_mono i, zero_comp])

instance : A.inExtension.IsClosedUnderFiniteProducts :=
  ⟨fun _ _ => ⟨fun _ ⟨p, hp⟩ S _ f hf => by
    obtain ⟨j, hj⟩ : ∃ j, f ≫ p.π.app j ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hf (p.isLimit.hom_ext fun j => by rw [h j, zero_comp])
    exact hp j S _ hj⟩⟩

/-- An odd object lies in the extension. -/
theorem IsOdd.inExtension {X : A.carrier} (hX : A.IsOdd X) : A.inExtension X :=
  fun _ _ _ hf => Or.inr (hX.of_hom hf)

/-- An object coming from `B` lies in the extension. -/
theorem inExtension_of_even {X : A.carrier} (hX : A.even.prop X) : A.inExtension X :=
  fun _ _ f hf => Or.inl (by
    have := mono_of_nonzero_from_simple hf
    exact A.even.prop.prop_of_mono f hX)

/-- The unit lies in the extension. -/
theorem inExtension_unit : A.inExtension (𝟙_ A.carrier) :=
  inExtension_of_even A.even.prop_unit

/-- A product of an object coming from `B` with an odd object is odd. -/
theorem IsOdd.tensor_left {Z N : A.carrier} (hZ : A.even.prop Z) (hN : A.IsOdd N) :
    A.IsOdd (Z ⊗ N) := fun S _ f hf => by
  obtain ⟨M, _, r, hr⟩ := exists_component_tensor hf
  obtain ⟨b, ⟨t⟩⟩ := exists_retract_of_isOdd (hN.of_retract r)
  obtain ⟨c, ⟨e⟩⟩ := (A.even_prop_iff Z).1 hZ
  refine ⟨c ⊗ b, (f ≫ Z ◁ r.r) ≫ Z ◁ t.i ≫ (α_ Z (A.incl.obj b) A.odd).inv ≫
    (e.inv ▷ A.incl.obj b ≫ (Functor.Monoidal.μIso A.incl c b).hom) ▷ A.odd, fun h => hr ?_⟩
  let i := whiskerRightIso (whiskerRightIso e.symm (A.incl.obj b) ≪≫
    Functor.Monoidal.μIso A.incl c b) A.odd
  have h' : ((f ≫ Z ◁ r.r) ≫ Z ◁ t.i) ≫ ((α_ Z (A.incl.obj b) A.odd).inv ≫ i.hom) = 0 := by
    simpa [i] using h
  rw [← zero_comp (f := (α_ Z (A.incl.obj b) A.odd).inv ≫ i.hom), cancel_mono] at h'
  rw [← Category.comp_id (f ≫ Z ◁ r.r), ← whiskerLeft_id, ← t.retract,
    MonoidalCategory.whiskerLeft_comp, ← Category.assoc, h', zero_comp]

/-- A product of an odd object with an object coming from `B` is odd. -/
theorem IsOdd.tensor_right {Z N : A.carrier} (hZ : A.even.prop Z) (hN : A.IsOdd N) :
    A.IsOdd (N ⊗ Z) :=
  (hN.tensor_left hZ).of_iso (β_ Z N)

/-- The dual of an odd object is odd. -/
theorem IsOdd.rightDual {N : A.carrier} (hN : A.IsOdd N) : A.IsOdd (Nᘁ : A.carrier) := by
  intro S _ f hf
  obtain ⟨M, _, r, hr⟩ := exists_component_rightDual hf
  obtain ⟨b, ⟨t⟩⟩ := exists_retract_of_isOdd (hN.of_retract r)
  have hd : A.IsOdd (A.oddᘁ : A.carrier) := by
    rcases A.dual_odd with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact isOdd_odd.of_iso e.symm
    · exact (isOdd_odd.tensor_right (A.even_prop_obj _)).of_iso e.symm
  have hM : A.IsOdd (Mᘁ : A.carrier) := ((hd.tensor_right
    (A.even.prop_rightDual _ (A.even_prop_obj b))).of_iso
      (SimpleDuals.tensorIso _ _).symm).of_retract (SimpleDuals.retractRightDual t)
  exact hM S _ hr

omit [RigidCategory B] in
/-- The fermion has monodromy `-1` with odd objects. -/
theorem IsOdd.monodromy {N : A.carrier} (hN : A.IsOdd N) :
    (β_ N (A.incl.obj A.fermion)).hom ≫ (β_ (A.incl.obj A.fermion) N).hom = -𝟙 _ := by
  obtain ⟨n, M, p, s, hM, hsp, htot⟩ :=
    (IsSemisimpleCategory.isSemisimpleObject N).exists_total
  set g := A.incl.obj A.fermion
  have hnat : ∀ {X Y : A.carrier} (f : X ⟶ Y),
      f ▷ g ≫ (β_ Y g).hom ≫ (β_ g Y).hom = (β_ X g).hom ≫ (β_ g X).hom ≫ f ▷ g := by
    intro X Y f
    rw [BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_naturality_right]
  have hMi : ∀ i, (β_ (M i) g).hom ≫ (β_ g (M i)).hom = -𝟙 _ := fun i => by
    obtain ⟨b, ⟨t⟩⟩ := exists_retract_of_isOdd (hN.of_retract ⟨s i, p i, hsp i⟩)
    have hb : Centralizes (A.incl.obj b) g :=
      ((muegerCentre_iff.1 A.muegerCentre_fermion b).symm).map A.incl
    have h := hnat t.i
    rw [monodromy_tensor_eq_neg hb A.monodromy_odd, Preadditive.comp_neg, Category.comp_id] at h
    calc (β_ (M i) g).hom ≫ (β_ g (M i)).hom
        = ((β_ (M i) g).hom ≫ (β_ g (M i)).hom ≫ t.i ▷ g) ≫ t.r ▷ g := by
          simp [← comp_whiskerRight]
      _ = -𝟙 _ := by rw [← h, Preadditive.neg_comp, ← comp_whiskerRight, t.retract, id_whiskerRight]
  calc (β_ N g).hom ≫ (β_ g N).hom
      = ((∑ i, p i ≫ s i) ▷ g) ≫ (β_ N g).hom ≫ (β_ g N).hom := by
        rw [htot, id_whiskerRight, Category.id_comp]
    _ = ∑ i, -((p i ≫ s i) ▷ g) := by
        rw [sum_whiskerRight, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [comp_whiskerRight, Category.assoc, hnat, reassoc_of% hMi i]
        simp
    _ = -𝟙 _ := by
        rw [Finset.sum_neg_distrib, ← sum_whiskerRight, htot, id_whiskerRight]

/-- No simple object is both odd and coming from `B`. -/
theorem not_isOdd_of_even {S : A.carrier} [Simple S] (hS : A.even.prop S) : ¬ A.IsOdd S := by
  intro h
  obtain ⟨b, ⟨e⟩⟩ := (A.even_prop_iff S).1 hS
  have hc : Centralizes S (A.incl.obj A.fermion) :=
    ((((muegerCentre_iff.1 A.muegerCentre_fermion b).symm).map A.incl).symm.of_iso_right e).symm
  have h1 := h.monodromy
  rw [show (β_ S (A.incl.obj A.fermion)).hom ≫ (β_ (A.incl.obj A.fermion) S).hom = 𝟙 _ from hc]
    at h1
  have h2 : (2 : ℂ) • 𝟙 (S ⊗ A.incl.obj A.fermion) = 0 := by
    rw [two_smul]; nth_rw 1 [h1]; exact neg_add_cancel _
  have := simple_unit ℂ (C := A.carrier)
  obtain ⟨r⟩ := SimpleDuals.nonempty_retract_unit' S
  have h3 : 𝟙 (S ⊗ A.incl.obj A.fermion) = 0 := by simpa using h2
  have := A.isFermion_fermion.simple
  refine id_nonzero A.fermion (A.incl.map_injective ?_)
  rw [A.incl.map_id, A.incl.map_zero]
  have h4 : (r.i ≫ r.r) ▷ A.incl.obj A.fermion = 0 := by
    rw [comp_whiskerRight]
    have : 𝟙 (((Sᘁ : A.carrier) ⊗ S) ⊗ A.incl.obj A.fermion) = 0 := by
      rw [← cancel_epi (α_ _ _ _).inv, Category.comp_id, comp_zero,
        ← Category.id_comp (α_ _ _ _).inv, ← whiskerLeft_id, h3,
        MonoidalPreadditive.whiskerLeft_zero, zero_comp]
    rw [← Category.comp_id (r.i ▷ _), this, comp_zero, zero_comp]
  rw [r.retract, id_whiskerRight] at h4
  rw [← cancel_epi (λ_ (A.incl.obj A.fermion)).hom, Category.comp_id, comp_zero,
    ← Category.id_comp (λ_ (A.incl.obj A.fermion)).hom, h4, zero_comp]

/-- An odd object has no part coming from `B`. -/
theorem IsOdd.evenProj_eq_zero {N : A.carrier} (hN : A.IsOdd N) : A.evenProj N = 0 := by
  refine hom_ext_simple fun S _ f => ?_
  rw [comp_zero]
  by_contra hf
  have h : f ≫ A.even.partπ N ≠ 0 := fun e => hf (by
    rw [evenProj, reassoc_of% e, zero_comp])
  have := mono_of_nonzero_from_simple h
  exact not_isOdd_of_even (A.even.prop.prop_of_mono (f ≫ A.even.partπ N) (A.even.part_prop N))
    (hN.of_hom (f := f) fun e => hf (by rw [e, zero_comp]))

/-- An object lies in the extension exactly if its odd projection splits through an odd object. -/
theorem inExtension_iff {X : A.carrier} :
    A.inExtension X ↔ ∃ (T : A.carrier) (i : T ⟶ X) (p : X ⟶ T), A.IsOdd T ∧ i ≫ p = 𝟙 T ∧
      p ≫ i = A.oddProj X := by
  refine ⟨fun h => ?_, fun ⟨T, i, p, hT, _, hpi⟩ S _ f hf => ?_⟩
  · have hidem : A.oddProj X ≫ A.oddProj X = A.oddProj X := by
      simp [oddProj]
    obtain ⟨T, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split X _ hidem
    refine ⟨T, i, p, fun S _ g hg => ?_, hip, hpi⟩
    have hgi : g ≫ i ≠ 0 := fun e => hg (by
      rw [← Category.comp_id g, ← hip, reassoc_of% e, zero_comp])
    rcases h S (g ≫ i) hgi with hS | hS
    · refine absurd ?_ hgi
      calc g ≫ i = (g ≫ i) ≫ A.oddProj X := by rw [← hpi, Category.assoc, reassoc_of% hip]
        _ = 0 := by
          rw [oddProj, Preadditive.comp_sub, Category.comp_id, A.comp_evenProj hS, sub_self]
    · exact hS S (𝟙 S) (id_nonzero S)
  · by_cases he : f ≫ A.evenProj X = 0
    · refine Or.inr (hT.of_hom (f := f ≫ p) fun e => hf ?_)
      calc f = f ≫ (A.evenProj X + A.oddProj X) := by simp [oddProj]
        _ = 0 := by rw [Preadditive.comp_add, he, zero_add, ← hpi, reassoc_of% e, zero_comp]
    · have h : f ≫ A.even.partπ X ≠ 0 := fun e => he (by
        rw [evenProj, reassoc_of% e, zero_comp])
      have := mono_of_nonzero_from_simple h
      exact Or.inl (A.even.prop.prop_of_mono (f ≫ A.even.partπ X) (A.even.part_prop X))

/-- The extension is closed under duals. -/
theorem inExtension_rightDual {X : A.carrier} (hX : A.inExtension X) :
    A.inExtension (Xᘁ : A.carrier) := fun S _ f hf => by
  obtain ⟨N, _, r, hr⟩ := exists_component_rightDual hf
  have := mono_of_nonzero_from_simple hr
  rcases hX N r.i (fun e => id_nonzero N (by rw [← r.retract, e, zero_comp])) with h | h
  · exact Or.inl (A.even.prop.prop_of_mono (f ≫ (r.i)ᘁ) (A.even.prop_rightDual _ h))
  · exact Or.inr (h.rightDual.of_hom hr)

end OddAmbient

end Canon

end
