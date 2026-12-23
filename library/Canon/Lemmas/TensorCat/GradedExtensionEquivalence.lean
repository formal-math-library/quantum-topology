/-
A tensor functor between extensions that is compatible with the degrees and with the
identifications of the trivial components is an equivalence.
-/
import Canon.Lemmas.Semisimple.Fusion
import Canon.Lemmas.TensorCat.FullOfUnit
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.GradedFamily
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.TensorCat.GradedExtension
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Tensor functors between graded extensions

Let `E`, `E'` be `G`-extensions of `C` and `F` a tensor functor of the extended categories which
carries each component into the one of the same degree and whose restriction to `C` is isomorphic
to the identification of `E'`. Then `F` is an equivalence.

* `TensorCat.GradedExtension.exists_map_eq_of_component_one`: `F` is full on the trivial
  component.
* `TensorCat.GradedExtension.isEquivalence_of_incl`: the statement.
-/

universe w t v₁ u₁ v₂ u₂

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

section Retract

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B]

/-- A fully faithful additive functor out of an idempotent complete category with finite sums has
in its essential image every object whose identity is a sum of morphisms through image
objects. -/
theorem essImage_of_sum_eq_id (F : A ⥤ B) [F.Additive] [F.Full] [F.Faithful]
    [IsIdempotentComplete A] [HasFiniteBiproducts A] {n : ℕ} (Z : Fin n → A) {Y : B}
    (a : ∀ i, Y ⟶ F.obj (Z i)) (b : ∀ i, F.obj (Z i) ⟶ Y) (h : ∑ i, a i ≫ b i = 𝟙 Y) :
    F.essImage Y := by
  let a' : Y ⟶ F.obj (⨁ Z) := ∑ i, a i ≫ F.map (biproduct.ι Z i)
  let b' : F.obj (⨁ Z) ⟶ Y := ∑ i, F.map (biproduct.π Z i) ≫ b i
  have hab : a' ≫ b' = 𝟙 Y := by
    rw [← h, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Category.assoc, Preadditive.comp_sum, Finset.sum_eq_single i]
    · rw [← F.map_comp_assoc, biproduct.ι_π_self, F.map_id, Category.id_comp]
    · intro j _ hj
      rw [← F.map_comp_assoc, biproduct.ι_π_ne _ (Ne.symm hj), F.map_zero, zero_comp]
    · simp
  let p : (⨁ Z) ⟶ ⨁ Z := F.preimage (b' ≫ a')
  have hp : p ≫ p = p := F.map_injective (by
    simp only [p, F.map_comp, F.map_preimage, Category.assoc, reassoc_of% hab])
  obtain ⟨X, i, e, hie, hei⟩ := IsIdempotentComplete.idempotents_split _ p hp
  have hFp : F.map e ≫ F.map i = b' ≫ a' := by rw [← F.map_comp, hei, F.map_preimage]
  refine ⟨X, ⟨{
    hom := F.map i ≫ b'
    inv := a' ≫ F.map e
    hom_inv_id := ?_
    inv_hom_id := ?_ }⟩⟩
  · rw [Category.assoc, ← reassoc_of% hFp, ← F.map_comp, hie, F.map_id, Category.comp_id,
      ← F.map_comp, hie, F.map_id]
  · rw [Category.assoc, reassoc_of% hFp, hab, Category.comp_id, hab]

omit [Preadditive B] in
/-- The identity of an object is the sum over a decomposition of it. -/
theorem sum_decomposition {n : ℕ} {Y : Fin n → A} {b : Bicone Y} (hb : b.IsBilimit) {Z : A}
    (e : Z ≅ b.pt) : ∑ i, (e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv = 𝟙 Z := by
  simp only [Category.assoc, ← Preadditive.comp_sum]
  simp only [← Category.assoc (b.π _) (b.ι _), ← Preadditive.sum_comp, IsBilimit.total hb,
    Category.id_comp, e.hom_inv_id]

end Retract

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  {E E' : GradedExtension C G} (F : E.total.carrier ⥤ E'.total.carrier)

/-- Objects of degree one are images of objects of `C`. -/
theorem nonempty_incl_iso (E : GradedExtension C G) {x : E.total.carrier}
    (hx : E.grading.component 1 x) : ∃ c, Nonempty (E.incl.obj c ≅ x) := by
  have := E.ι_isEquivalence
  exact ⟨E.ι.objPreimage ⟨x, hx⟩,
    ⟨(E.grading.component 1).ι.mapIso (E.ι.objObjPreimageIso ⟨x, hx⟩)⟩⟩

/-- A functor that restricts to the identifications is full on the trivial component. -/
theorem exists_map_eq_of_component_one (α : E.incl ⋙ F ≅ E'.incl) {x y : E.total.carrier}
    (hx : E.grading.component 1 x) (hy : E.grading.component 1 y) (g : F.obj x ⟶ F.obj y) :
    ∃ f : x ⟶ y, F.map f = g := by
  obtain ⟨c, ⟨u⟩⟩ := nonempty_incl_iso E hx
  obtain ⟨d, ⟨v⟩⟩ := nonempty_incl_iso E hy
  have := E'.ι_isEquivalence
  have hfull : (E.incl ⋙ F).Full := Functor.Full.of_iso α.symm
  obtain ⟨f, hf⟩ := hfull.map_surjective (F.map u.hom ≫ g ≫ F.map v.inv)
  refine ⟨u.inv ≫ E.incl.map f ≫ v.hom, ?_⟩
  rw [F.map_comp, F.map_comp, show F.map (E.incl.map f) = _ from hf]
  simp [← Functor.map_comp, ← Functor.map_comp_assoc]

/-- The unit of a fusion category is a retract of every object to which it has a nonzero
morphism. -/
theorem exists_retraction_of_unit {D : Type*} [Category D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [IsFusion k D] {W : D} (u : 𝟙_ D ⟶ W) (hu : u ≠ 0) :
    ∃ r : W ⟶ 𝟙_ D, u ≫ r = 𝟙 _ := by
  obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := D)
  have := IsFusion.simple_unit k D
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject W
  by_cases h : ∀ j, u ≫ e.hom ≫ b.π j = 0
  · refine absurd ?_ hu
    have h0 : u ≫ e.hom = 0 := by
      rw [← Category.comp_id (u ≫ e.hom), ← IsBilimit.total hb, Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [← Category.assoc, Category.assoc u, h, zero_comp]
    rw [← Category.comp_id u, ← e.hom_inv_id, reassoc_of% h0, zero_comp]
  · obtain ⟨j, hj⟩ := not_forall.1 h
    have := hS j
    have := isIso_of_hom_simple hj
    exact ⟨e.hom ≫ b.π j ≫ inv (u ≫ e.hom ≫ b.π j), by
      simpa only [Category.assoc] using IsIso.hom_inv_id (u ≫ e.hom ≫ b.π j)⟩

/-- **A compatible tensor functor of extensions is an equivalence.** -/
theorem isEquivalence_of_incl [F.Monoidal] (hF : IsTensorFunctor k F)
    (hdeg : ∀ (g : G) (X : E.total.carrier), E.grading.component g X →
      E'.grading.component g (F.obj X))
    (α : E.incl ⋙ F ≅ E'.incl) : F.IsEquivalence := by
  classical
  have := E.isFusion
  have := E'.isFusion
  obtain ⟨_⟩ := E.total.rigid
  have : F.Additive := hF.additive
  have : F.Faithful := hF.faithful
  have : F.Full := by
    refine full_of_full_unit F (fun X => ⟨Xᘁ, ⟨inferInstance⟩⟩) fun Z g => ?_
    obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := E.grading.exists_decomposition Z
    have hp : ∀ i, ∃ f : 𝟙_ _ ⟶ Y i, F.map f = g ≫ F.map (e.hom ≫ b.π i) := fun i => by
      by_cases hi : d i = 1
      · exact exists_map_eq_of_component_one F α E.grading.unit_mem (hi ▸ hY i) _
      · exact ⟨0, by rw [E'.grading.eq_zero_of_ne (Ne.symm hi) (hdeg 1 _ E.grading.unit_mem)
          (hdeg _ _ (hY i)) (g ≫ F.map (e.hom ≫ b.π i)), F.map_zero]⟩
    choose f hf using hp
    refine ⟨∑ i, f i ≫ b.ι i ≫ e.inv, ?_⟩
    have h1 := congrArg F.map (sum_decomposition hb e)
    simp only [F.map_sum, F.map_id, F.map_comp, Category.assoc] at h1 hf ⊢
    simp only [reassoc_of% hf, ← Preadditive.comp_sum, h1, Category.comp_id]
  obtain ⟨_, -⟩ := IsLocallyFinite.abelian (k := k) (C := E.total.carrier)
  have : HasFiniteBiproducts E.total.carrier := HasFiniteBiproducts.of_hasFiniteProducts
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E'.total.carrier)
  have hhom : ∀ (g : G) (Y : E'.total.carrier), E'.grading.component g Y → F.essImage Y := by
    intro g Y hY
    obtain ⟨X, hX, hX0⟩ := E.isFaithful g
    let X' : E.total.carrier := Xᘁ
    let _ : ExactPairing (F.obj X) (F.obj X') := Functor.Monoidal.mapExactPairing F X X'
    have hFX : 𝟙 (F.obj X) ≠ 0 := fun h => hX0 ((IsZero.iff_id_eq_zero X).2
      (F.map_injective (by rw [F.map_id, h, F.map_zero])))
    obtain ⟨r, hr⟩ := exists_retraction_of_unit (k := k) (η_ (F.obj X) (F.obj X'))
      (Semisimple.coevaluation_ne_zero (F.obj X) (F.obj X') hFX)
    obtain ⟨n, d, W, b, hW, ⟨hb⟩, ⟨e⟩⟩ :=
      E'.grading.exists_decomposition (F.obj X' ⊗ Y)
    let a : Y ⟶ F.obj X ⊗ b.pt := (λ_ Y).inv ≫ η_ (F.obj X) (F.obj X') ▷ Y ≫
      (α_ _ _ _).hom ≫ F.obj X ◁ e.hom
    let a' : F.obj X ⊗ b.pt ⟶ Y := F.obj X ◁ e.inv ≫ (α_ _ _ _).inv ≫ r ▷ Y ≫ (λ_ Y).hom
    have haa : a ≫ a' = 𝟙 Y := by
      simp only [a, a', Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        e.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
        ← comp_whiskerRight_assoc, hr, id_whiskerRight, Iso.inv_hom_id]
    clear_value a a'
    have hc : ∀ i, ∃ (Z : E.total.carrier) (p : Y ⟶ F.obj Z) (q : F.obj Z ⟶ Y),
        p ≫ q = a ≫ F.obj X ◁ (b.π i ≫ b.ι i) ≫ a' := fun i => by
      by_cases hi : d i = 1
      · obtain ⟨c, ⟨v⟩⟩ := nonempty_incl_iso E' (hi ▸ hW i)
        let w : F.obj X ⊗ W i ≅ F.obj (X ⊗ E.incl.obj c) :=
          whiskerLeftIso (F.obj X) (v.symm ≪≫ (α.app c).symm) ≪≫
            Functor.Monoidal.μIso F X (E.incl.obj c)
        exact ⟨_, a ≫ F.obj X ◁ b.π i ≫ w.hom, w.inv ≫ F.obj X ◁ b.ι i ≫ a', by simp⟩
      · refine ⟨X, 0, 0, ?_⟩
        have h0 : a ≫ F.obj X ◁ b.π i = 0 :=
          E'.grading.eq_zero_of_ne (fun h => hi (mul_left_cancel (h.symm.trans (mul_one g).symm)))
            hY (E'.grading.tensor_mem (hdeg g X hX) (hW i)) _
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% h0, zero_comp,
          zero_comp]
    choose Z p q hpq using hc
    refine essImage_of_sum_eq_id F Z p q ?_
    simp only [hpq, ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← whiskerLeft_sum,
      IsBilimit.total hb, MonoidalCategory.whiskerLeft_id, Category.id_comp, haa]
  have : F.EssSurj := ⟨fun Y => by
    obtain ⟨n, d, W, b, hW, ⟨hb⟩, ⟨e⟩⟩ := E'.grading.exists_decomposition Y
    choose Z hZ using fun i => hhom _ _ (hW i)
    refine essImage_of_sum_eq_id F Z (fun i => e.hom ≫ b.π i ≫ (hZ i).some.inv)
      (fun i => (hZ i).some.hom ≫ b.ι i ≫ e.inv) ?_
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using sum_decomposition hb e⟩
  exact { }

end GradedExtension

end TensorCat
