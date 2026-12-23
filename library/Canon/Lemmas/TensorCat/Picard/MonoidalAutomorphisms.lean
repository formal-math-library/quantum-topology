/-
Monoidal automorphisms of the identity of a non-degenerate braided fusion category.
-/
import Canon.Lemmas.DeligneProduct.Simples
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.WittRelation.CenterSquare
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal automorphisms of the identity and invertible objects

In a non-degenerate braided fusion category the monoidal automorphisms of the identity functor
are the inverse double braidings with invertible objects.

* `TensorCat.nonempty_iso_unit_of_invertible_transparent`: a transparent invertible object is
  the unit object.
* `TensorCat.exists_invertible_of_monoidalAut`: every monoidal automorphism of the identity is
  the inverse double braiding with an invertible object.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open Functor.LaxMonoidal

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [IsFusion k C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include k in
/-- A transparent invertible object of a non-degenerate category is the unit object. -/
theorem nonempty_iso_unit_of_invertible_transparent (hC : HasTrivialMugerCenter C) {g : C}
    (hg : IsInvertible g) (h : mugerCenter C g) : Nonempty (g ≅ 𝟙_ C) := by
  have : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  have hs : Simple g := by
    have := hg.simple_tensor_left k (𝟙_ C)
    exact Simple.of_iso (ρ_ g).symm
  obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := hC g h
  have : HasKernels C := IsLocallyFinite.hasKernels k C
  have hne : ∃ i, e.hom ≫ b.π i ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : e.hom = 0 := hb.isLimit.hom_ext fun ⟨i⟩ =>
      (hall i).trans zero_comp.symm
    exact id_nonzero g (by rw [← e.hom_inv_id, h0, zero_comp])
  obtain ⟨i, hi⟩ := hne
  have := isIso_of_hom_simple hi
  exact ⟨asIso (e.hom ≫ b.π i)⟩

variable {k}

/-- The unit object with the half-braiding of a monoidal automorphism of the identity. -/
def monoidalAutUnit (σ : 𝟭 C ≅ 𝟭 C) [NatTrans.IsMonoidal σ.hom] : DrinfeldCenter C :=
  DrinfeldCenter.mk (𝟙_ C)
    { β := fun U => λ_ U ≪≫ σ.app U ≪≫ (ρ_ U).symm
      monoidal := fun U U' => by
        have h := NatTrans.IsMonoidal.tensor (τ := σ.hom) U U'
        simp only [Functor.id_obj, id_μ, Category.id_comp, Category.comp_id] at h
        simp [h, MonoidalCategory.tensorHom_def]
      naturality := fun {U U'} f => by
        have h := σ.hom.naturality f
        simp only [Functor.id_map, Functor.id_obj] at h
        simp [reassoc_of% h] }

variable (k)

include k in
/-- **Every monoidal automorphism of the identity of a non-degenerate braided fusion category is
the inverse double braiding with an invertible object.** -/
theorem exists_invertible_of_monoidalAut [CharZero k] (hC : HasTrivialMugerCenter C)
    (σ : 𝟭 C ≅ 𝟭 C) [NatTrans.IsMonoidal σ.hom] :
    ∃ g : C, IsInvertible g ∧
      ∀ z : C, σ.hom.app z ▷ g = (β_ g z).inv ≫ (β_ z g).inv := by
  have hT := DrinfeldCenter.isDeligneProduct_ofBraided_ofReverseBraided_of_hasTrivialMugerCenter
    (k := k) hC
  let Z := monoidalAutUnit σ
  have h1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  have hZ : 𝟙 Z ≠ 0 := fun h =>
    id_nonzero (𝟙_ C) (((DrinfeldCenter.forget C).map_id Z).symm.trans
      (congrArg (DrinfeldCenter.forget C).map h))
  obtain ⟨X, Y, p, q, hX, hY, hpq⟩ := hT.exists_simple_retract hZ
  obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k (𝟙_ C) h1
    ((DrinfeldCenter.forget C).map (q ≫ p))
  let T := (((DrinfeldCenter.ofBraided C).prod (DrinfeldCenter.ofReverseBraided C)) ⋙
    tensor (DrinfeldCenter C)).obj (X, Y)
  have hT0 : 𝟙 T ≠ 0 := have := hT.simple_obj hX hY; id_nonzero T
  have hqp : q ≫ p = c • 𝟙 Z := DrinfeldCenter.hom_ext (by
    rw [DrinfeldCenter.forget_map_smul, CategoryTheory.Functor.map_id]; exact hc)
  have hc1 : c = 1 := by
    have h2 : (p ≫ q) ≫ p ≫ q = c • (p ≫ q) := by
      calc (p ≫ q) ≫ p ≫ q = p ≫ (q ≫ p) ≫ q := by simp
        _ = c • (p ≫ q) := by simp [hqp]
    rw [hpq] at h2
    simp only [Category.comp_id] at h2
    have h3 : (1 - c) • 𝟙 T = 0 := (sub_smul _ _ _).trans
      (by rw [one_smul]; exact sub_eq_zero.2 h2)
    rcases smul_eq_zero.1 h3 with h | h
    · exact (sub_eq_zero.1 h).symm
    · exact absurd h hT0
  have hqp1 : q ≫ p = 𝟙 Z := by rw [hqp, hc1, one_smul]
  let u : 𝟙_ C ≅ X ⊗ Y := (DrinfeldCenter.forget C).mapIso ⟨q, p, hqp1, hpq⟩
  have hinv : IsInvertible X ∧ IsInvertible Y :=
    ⟨.of_tensorIso u.symm (β_ Y X ≪≫ u.symm), .of_tensorIso (β_ Y X ≪≫ u.symm) u.symm⟩
  have : (tensorLeft X).Faithful := by
    let e : tensorLeft X ⋙ tensorLeft Y ≅ 𝟭 C :=
      NatIso.ofComponents (fun z => (α_ Y X z).symm ≪≫
        whiskerRightIso (β_ Y X ≪≫ u.symm) z ≪≫ λ_ z) fun f => by
        simp only [Functor.comp_map, curriedTensor_obj_map, Functor.id_map, Iso.trans_hom,
          Iso.symm_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc]
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc]
        simp
    exact Functor.Faithful.of_comp_iso e
  refine ⟨Y, hinv.2, fun z => ?_⟩
  have hu : u.hom ▷ z ≫ (α_ X Y z).hom ≫ X ◁ (β_ z Y).inv ≫ (α_ X z Y).inv ≫
        (β_ X z).hom ▷ Y ≫ (α_ z X Y).hom =
      ((λ_ z).hom ≫ σ.hom.app z ≫ (ρ_ z).inv) ≫ z ◁ u.hom :=
    DrinfeldCenter.halfBraiding_comm q z
  have hn := BraidedCategory.braiding_naturality_left u.hom z
  have key : (β_ z Y).inv ≫ (β_ Y z).inv = Y ◁ σ.hom.app z := by
    apply (tensorLeft X).map_injective
    rw [← cancel_epi (α_ X Y z).hom, ← cancel_epi (u.hom ▷ z),
      ← cancel_mono (α_ X Y z).inv, ← cancel_mono (β_ (X ⊗ Y) z).hom]
    dsimp
    simp only [BraidedCategory.braiding_tensor_left_hom, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, Iso.inv_hom_id_assoc,
      MonoidalCategory.whiskerLeft_inv_hom_assoc]
    rw [hu, ← associator_naturality_right_assoc, ← whisker_exchange_assoc]
    rw [BraidedCategory.braiding_tensor_left_hom] at hn
    simp only [hn]
    simp [id_whiskerLeft]
  calc σ.hom.app z ▷ Y = (β_ z Y).hom ≫ Y ◁ σ.hom.app z ≫ (β_ z Y).inv := by
        rw [← BraidedCategory.braiding_naturality_left_assoc]; simp
    _ = _ := by rw [← key]; simp

end TensorCat
