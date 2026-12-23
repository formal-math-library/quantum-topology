/-
Linear functors of semisimple categories that are bijective on isomorphism classes.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Carrier
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Functors that are bijective on isomorphism classes

Over an algebraically closed field a linear functor between finite semisimple categories that is
bijective on isomorphism classes of objects is fully faithful: it takes simple objects to simple
objects, and between simple objects all morphisms are multiples of an isomorphism or zero.

* `CategoryTheory.Linear.IsFiniteSemisimple.simple_map`: simple objects go to simple objects.
* `CategoryTheory.Linear.IsFiniteSemisimple.faithful_of_isoClasses`,
  `CategoryTheory.Linear.IsFiniteSemisimple.full_of_isoClasses`: full faithfulness.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.Linear.IsFiniteSemisimple

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear k B]
  (hA : IsFiniteSemisimple k A) (hB : IsFiniteSemisimple k B) (F : A ⥤ B) [F.Additive]

omit [Linear k A] [Linear k B] in
/-- A functor that reflects isomorphism classes reflects zero objects. -/
theorem isZero_of_map [HasZeroObject A] (hF : ∀ X X' : A, Nonempty (F.obj X ≅ F.obj X') → Nonempty (X ≅ X'))
    {X : A} (h : IsZero (F.obj X)) : IsZero X := by
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := A)
  exact hZ.of_iso (hF X Z ⟨h.iso (F.map_isZero hZ)⟩).some

include hA

omit [Linear k B] in
/-- An additive functor that reflects zero objects is faithful. -/
theorem faithful_of_isZero (hF : ∀ X, IsZero (F.obj X) → IsZero X) : F.Faithful := by
  have := hA.1
  refine ⟨fun {X Y} f g hfg => sub_eq_zero.1 ?_⟩
  have h0 : F.map (f - g) = 0 := by rw [F.map_sub, hfg, sub_self]
  generalize f - g = φ at h0 ⊢
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
  obtain ⟨m, T, d, hT, ⟨hd⟩, ⟨u⟩⟩ := IsPresemisimple.isSemisimpleObject Y
  have key : ∀ (i : Fin n) (j : Fin m), b.ι i ≫ e.hom ≫ φ ≫ u.inv ≫ d.π j = 0 := fun i j => by
    by_contra hne
    have := hS i
    have := hT j
    have := hA.isIso_of_ne_zero hne
    have : F.map (b.ι i ≫ e.hom ≫ φ ≫ u.inv ≫ d.π j) = 0 := by simp [h0]
    refine Simple.not_isZero (S i) (hF _ ?_)
    generalize b.ι i ≫ e.hom ≫ φ ≫ u.inv ≫ d.π j = g at *
    rw [IsZero.iff_id_eq_zero, ← F.map_id, ← IsIso.hom_inv_id g, F.map_comp, this, zero_comp]
  calc φ = e.inv ≫ (∑ i, b.π i ≫ b.ι i) ≫ (e.hom ≫ φ ≫ u.inv) ≫ (∑ j, d.π j ≫ d.ι j) ≫ u.hom := by
        simp [IsBilimit.total hb, IsBilimit.total hd]
    _ = 0 := by simp [Preadditive.sum_comp, Preadditive.comp_sum, reassoc_of% key]

variable (hinj : ∀ X X' : A, Nonempty (F.obj X ≅ F.obj X') → Nonempty (X ≅ X'))

omit [Linear k B] in
include hinj in
/-- A functor that reflects isomorphism classes is faithful. -/
theorem faithful_of_isoClasses : F.Faithful :=
  have := hA.1
  faithful_of_isZero hA F fun _ => isZero_of_map F hinj

variable (hsurj : ∀ Y : B, ∃ X, Nonempty (F.obj X ≅ Y))

include hB hinj hsurj

/-- A functor that is bijective on isomorphism classes takes simple objects to simple objects. -/
theorem simple_map (S : A) [Simple S] : Simple (F.obj S) := by
  have := hA.1
  have := hB.1
  obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject (F.obj S)
  choose X hX using fun i => hsurj (T i)
  have hFX : ∀ i, ¬IsZero (X i) := fun i h =>
    have := hT i
    Simple.not_isZero (T i) ((F.map_isZero h).of_iso (hX i).some.symm)
  have : HasBiproduct T := HasBiproduct.mk ⟨b, hb⟩
  obtain ⟨u⟩ := hinj (⨁ X) S ⟨F.mapBiproduct X ≪≫ biproduct.mapIso (fun i => (hX i).some) ≪≫
    (biproduct.uniqueUpToIso T hb).symm ≪≫ e⟩
  have hne : ∀ i j : Fin n, i = j := fun i j => by
    by_contra hij
    have hm : SplitMono (biproduct.ι X i ≫ u.hom) := ⟨u.inv ≫ biproduct.π X i, by simp⟩
    have := hm.mono
    have : IsIso (biproduct.ι X i ≫ u.hom) := isIso_of_mono_of_nonzero fun h0 => hFX i <| by
      rw [IsZero.iff_id_eq_zero, show 𝟙 (X i) = (biproduct.ι X i ≫ u.hom) ≫ u.inv ≫ biproduct.π X i
          by simp, h0, zero_comp]
    refine hFX j ((IsZero.iff_id_eq_zero _).2 ?_)
    rw [← biproduct.ι_π_self X j, show biproduct.π X j = u.hom ≫ u.inv ≫ biproduct.π X j by simp,
      show u.inv ≫ biproduct.π X j = 0 from by
        rw [← cancel_epi (biproduct.ι X i ≫ u.hom)]
        simp [biproduct.ι_π_ne X hij]]
    simp
  rcases n with - | n
  · refine absurd (isZero_of_map F hinj (IsZero.of_iso ?_ e.symm)) (Simple.not_isZero S)
    rw [IsZero.iff_id_eq_zero, ← IsBilimit.total hb, Finset.univ_eq_empty, Finset.sum_empty]
  have : Subsingleton (Fin (n + 1)) := ⟨hne⟩
  have ht := IsBilimit.total hb
  rw [Fintype.sum_subsingleton _ 0] at ht
  have := hT 0
  exact Simple.of_iso (Y := T 0) ⟨e.inv ≫ b.π 0, b.ι 0 ≫ e.hom, by simp [reassoc_of% ht], by simp⟩

/-- A linear functor that is bijective on isomorphism classes is full. -/
theorem full_of_isoClasses [IsAlgClosed k] [F.Linear k] : F.Full := by
  have := hA.1
  refine ⟨fun {X Y} f => ?_⟩
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
  obtain ⟨m, T, d, hT, ⟨hd⟩, ⟨u⟩⟩ := IsPresemisimple.isSemisimpleObject Y
  have key : ∀ i j, ∃ t : S i ⟶ T j,
      F.map t = F.map (b.ι i ≫ e.hom) ≫ f ≫ F.map (u.inv ≫ d.π j) := fun i j => by
    have := hS i
    have := hT j
    generalize F.map (b.ι i ≫ e.hom) ≫ f ≫ F.map (u.inv ≫ d.π j) = g
    have := simple_map hA hB F hinj hsurj (S i)
    have := simple_map hA hB F hinj hsurj (T j)
    by_cases hg : g = 0
    · exact ⟨0, by rw [hg, F.map_zero]⟩
    have := hB.isIso_of_ne_zero hg
    obtain ⟨v⟩ := hinj _ _ ⟨asIso g⟩
    obtain ⟨r, hr⟩ := SemisimpleAbelian.exists_smul_id_of_division k
      (fun t => (eq_or_ne t 0).imp_right hB.isIso_of_ne_zero) (hB.2.1 _ _) (g ≫ F.map v.inv)
    refine ⟨r • v.hom, ?_⟩
    rw [F.map_smul, ← Category.id_comp (F.map v.hom), ← Linear.smul_comp, ← hr, Category.assoc,
      ← F.map_comp, v.inv_hom_id, F.map_id, Category.comp_id]
  choose t ht using key
  refine ⟨∑ i, ∑ j, e.inv ≫ b.π i ≫ t i j ≫ d.ι j ≫ u.hom, ?_⟩
  simp only [F.map_sum, F.map_comp, ht, Category.assoc]
  have hs : ∀ {C : A} {l : ℕ} {R : Fin l → A} (c : Bicone R) (_ : c.IsBilimit) (a : C ≅ c.pt),
      ∑ i, F.map a.hom ≫ F.map (c.π i) ≫ F.map (c.ι i) ≫ F.map a.inv = 𝟙 (F.obj C) :=
    fun c hc a => by
      simp only [← F.map_comp, ← F.map_sum]
      rw [← Preadditive.comp_sum]
      simp only [← Category.assoc (c.π _) (c.ι _), ← Preadditive.sum_comp, IsBilimit.total hc]
      simp
  calc _ = (∑ i, F.map e.inv ≫ F.map (b.π i) ≫ F.map (b.ι i) ≫ F.map e.hom) ≫ f ≫
        (∑ j, F.map u.inv ≫ F.map (d.π j) ≫ F.map (d.ι j) ≫ F.map u.hom) := by
        simp [Preadditive.sum_comp, Preadditive.comp_sum]
        rw [Finset.sum_comm]
    _ = f := by
      rw [show (∑ i, F.map e.inv ≫ F.map (b.π i) ≫ F.map (b.ι i) ≫ F.map e.hom) = 𝟙 _ from
        hs b hb e.symm, show (∑ j, F.map u.inv ≫ F.map (d.π j) ≫ F.map (d.ι j) ≫ F.map u.hom) = 𝟙 _
        from hs d hd u.symm, Category.id_comp, Category.comp_id]

end CategoryTheory.Linear.IsFiniteSemisimple

end
