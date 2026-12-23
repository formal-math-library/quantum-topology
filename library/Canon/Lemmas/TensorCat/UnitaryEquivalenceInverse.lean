import Canon.TensorCat.UnitaryEquivalence
import Canon.Lemmas.TensorCat.Unitary
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Unitary monoidal equivalences: composites and inverses

Unitary monoidal equivalences of `D` with `E` and of `E` with `C` compose
(`TensorCat.IsUnitaryMonoidalEquivalence.comp`). A unitary monoidal equivalence `Ψ` of `D`
with `E` has an inverse that is again one (`TensorCat.IsUnitaryMonoidalEquivalence.
exists_inverse`): the inverse is built from chosen unitary isomorphisms `Ψ X ≅ Y`, so that it
commutes with the daggers and its structure isomorphisms are unitary; it carries the image under
`Ψ` of a monoid object back to that monoid object. The two combine to
`TensorCat.IsUnitaryMonoidalEquivalence.exists_inverse_comp`.
-/

universe v₁ u₁ v₂ u₂ v₃ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory DaggerCategory

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [DaggerCategory D]
  {E : Type u₂} [Category.{v₂} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [DaggerCategory E]
  {C : Type u₃} [Category.{v₃} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C]

namespace IsUnitaryMonoidalEquivalence

/-- A unitary monoidal equivalence of `D` with `E` followed by one of `E` with `C` is a unitary
monoidal equivalence of `D` with `C`. -/
theorem comp {F : D ⥤ E} [F.Monoidal] {G : E ⥤ C} [G.Monoidal]
    (hF : IsUnitaryMonoidalEquivalence F) (hG : IsUnitaryMonoidalEquivalence G) :
    IsUnitaryMonoidalEquivalence (F ⋙ G) := by
  obtain ⟨⟨hFa, hFl⟩, ⟨hFfull, hFf⟩, ⟨hFd, hFμ, hFε⟩, hFess⟩ := hF
  obtain ⟨⟨hGa, hGl⟩, ⟨hGfull, hGf⟩, ⟨hGd, hGμ, hGε⟩, hGess⟩ := hG
  refine ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩,
      ⟨fun X Y f => ?_, fun X Y => ?_, ?_⟩, fun Y => ?_⟩
  · rw [Functor.comp_map, Functor.comp_map, hFd, hGd]
  · rw [Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ, dagger_comp, hGμ, ← hGd, hFμ]
  · rw [Functor.LaxMonoidal.comp_ε, Functor.OplaxMonoidal.comp_η, dagger_comp, hGε, ← hGd, hFε]
  · obtain ⟨X', w, hw⟩ := hGess Y
    obtain ⟨X, v, hv⟩ := hFess X'
    refine ⟨X, G.mapIso v ≪≫ w, ?_⟩
    rw [Iso.trans_hom, Iso.trans_inv, dagger_comp, hw, Functor.mapIso_hom, Functor.mapIso_inv,
      ← hGd, hv]

variable {Ψ : D ⥤ E} [Ψ.Monoidal] (h : IsUnitaryMonoidalEquivalence Ψ)

include h in
/-- A unitary monoidal equivalence is faithful. -/
theorem faithful : Ψ.Faithful := h.2.1.2

include h in
/-- A unitary monoidal equivalence is full. -/
theorem full : Ψ.Full := h.2.1.1

/-- A chosen object of `D` whose image under the unitary monoidal equivalence `Ψ` is unitarily
isomorphic to `Y`. -/
noncomputable def invObj (Y : E) : D :=
  (h.2.2.2 Y).choose

/-- The chosen unitary isomorphism from the image of `invObj Y` to `Y`. -/
noncomputable def invIso (Y : E) : Ψ.obj (h.invObj Y) ≅ Y :=
  (h.2.2.2 Y).choose_spec.choose

/-- The inverse of a unitary monoidal equivalence `Ψ`, built from the chosen unitary
isomorphisms: a morphism `f : Y ⟶ Y'` goes to the morphism whose image under `Ψ` is `f`
conjugated by them. -/
noncomputable def inverse : E ⥤ D :=
  haveI := h.full
  haveI := h.faithful
  { obj := h.invObj
    map := fun {Y Y'} f => Ψ.preimage ((h.invIso Y).hom ≫ f ≫ (h.invIso Y').inv)
    map_id := fun Y => Ψ.map_injective (by simp)
    map_comp := fun f g => Ψ.map_injective (by simp) }

/-- The counit of the equivalence: the chosen unitary isomorphism. -/
noncomputable def counitIso (Y : E) : Ψ.obj (h.inverse.obj Y) ≅ Y :=
  h.invIso Y

/-- The counit of the equivalence is unitary: the dagger of its morphism is its inverse. -/
theorem dagger_counitIso_hom (Y : E) : dagger (h.counitIso Y).hom = (h.counitIso Y).inv :=
  (h.2.2.2 Y).choose_spec.choose_spec

/-- The dagger of the inverse of the counit of the equivalence is the counit. -/
theorem dagger_counitIso_inv (Y : E) : dagger (h.counitIso Y).inv = (h.counitIso Y).hom := by
  rw [← h.dagger_counitIso_hom, dagger_dagger]

/-- The image under `Ψ` of the inverse applied to a morphism `f` is `f` conjugated by the counit. -/
theorem map_inverse_map {Y Y' : E} (f : Y ⟶ Y') :
    Ψ.map (h.inverse.map f) = (h.counitIso Y).hom ≫ f ≫ (h.counitIso Y').inv :=
  haveI := h.full
  Ψ.map_preimage _

/-- The unit of the equivalence: the morphism whose image under `Ψ` is the inverse of the chosen
unitary isomorphism. -/
noncomputable def unitIso (X : D) : X ≅ h.inverse.obj (Ψ.obj X) :=
  haveI := h.full
  haveI := h.faithful
  Ψ.preimageIso (h.counitIso (Ψ.obj X)).symm

/-- The image under `Ψ` of the unit at `X` is the inverse of the counit at `Ψ.obj X`. -/
theorem map_unitIso_hom (X : D) : Ψ.map (h.unitIso X).hom = (h.counitIso (Ψ.obj X)).inv :=
  haveI := h.full
  Ψ.map_preimage _

/-- A unitary monoidal equivalence with its inverse, as an equivalence of categories: the counit
is made of the chosen unitary isomorphisms. -/
noncomputable def equivalence : D ≌ E :=
  haveI := h.faithful
  { functor := Ψ
    inverse := h.inverse
    unitIso := NatIso.ofComponents (fun X => h.unitIso X) (fun {X X'} f => Ψ.map_injective (by
      simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
        Functor.map_comp, map_unitIso_hom, map_inverse_map, Iso.inv_hom_id_assoc]))
    counitIso := NatIso.ofComponents (fun Y => h.counitIso Y) (fun {Y Y'} f => by
      simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
        map_inverse_map, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    functor_unitIso_comp := fun X => by
      simp only [Functor.id_obj, Functor.comp_obj, NatIso.ofComponents_hom_app, map_unitIso_hom,
        Iso.inv_hom_id] }

/-- The inverse commutes with the daggers. -/
theorem isDaggerFunctor_inverse : IsDaggerFunctor h.inverse := by
  intro Y Y' f
  have := h.faithful
  apply Ψ.map_injective
  rw [h.2.2.1.1 (h.inverse.map f), map_inverse_map, map_inverse_map, dagger_comp, dagger_comp,
    dagger_counitIso_inv, dagger_counitIso_hom, Category.assoc]

/-- The dagger of the unit at `X` followed by the unit at `X` is the identity. -/
theorem dagger_unitIso_hom_comp (X : D) :
    dagger (h.unitIso X).hom ≫ (h.unitIso X).hom = 𝟙 _ := by
  have := h.faithful
  apply Ψ.map_injective
  rw [Functor.map_comp, h.2.2.1.1, map_unitIso_hom, dagger_counitIso_inv, Iso.hom_inv_id,
    Ψ.map_id]

/-- The monoidal structure of the inverse of a unitary monoidal equivalence. -/
@[instance_reducible]
noncomputable def inverseMonoidal : h.inverse.Monoidal :=
  letI : h.equivalence.functor.Monoidal := inferInstanceAs Ψ.Monoidal
  h.equivalence.inverseMonoidal

/-- The unit comparison of the inverse is the unit of the equivalence at the unit object of `D`
followed by the image under the inverse of the unit comparison `η` of `Ψ`. -/
theorem inverse_ε :
    letI := h.inverseMonoidal
    Functor.LaxMonoidal.ε h.inverse =
      (h.unitIso (𝟙_ D)).hom ≫ h.inverse.map (Functor.OplaxMonoidal.η Ψ) :=
  rfl

/-- The tensor comparison of the inverse at `Y` and `Y'` is the unit of the equivalence followed by
the image under the inverse of the comparison `δ` of `Ψ` followed by the tensor product of the
counits at `Y` and `Y'`. -/
theorem inverse_μ (Y Y' : E) :
    letI := h.inverseMonoidal
    Functor.LaxMonoidal.μ h.inverse Y Y' =
      (h.unitIso _).hom ≫ h.inverse.map (Functor.OplaxMonoidal.δ Ψ _ _ ≫
        ((h.counitIso Y).hom ⊗ₘ (h.counitIso Y').hom)) :=
  rfl

omit [MonoidalCategory D] in
/-- A morphism with a two-sided inverse `g` and with `f† ≫ f = 𝟙` has `f† = g`. -/
theorem _root_.TensorCat.DaggerCategory.dagger_eq_of_dagger_comp_self {X Y : D} {f : X ⟶ Y}
    {g : Y ⟶ X} (hfg : f ≫ g = 𝟙 X) (hf : dagger f ≫ f = 𝟙 Y) : dagger f = g := by
  rw [← Category.comp_id (dagger f), ← hfg, ← Category.assoc, hf, Category.id_comp]

include h in
/-- **The inverse of a unitary monoidal equivalence.** A unitary monoidal equivalence `Ψ` of `D`
with `E`, where the dagger of `E` respects the tensor product of morphisms, has an inverse `G`
with a monoidal structure that is a unitary monoidal equivalence of `E` with `D`; the composite
`Ψ ⋙ G` is isomorphic to the identity by a monoidal natural isomorphism, and `G` carries the
image under `Ψ` of a monoid object of `D` to a monoid object isomorphic to it. -/
theorem exists_inverse
    (hE : ∀ {W X Y Z : E} (f : W ⟶ X) (g : Y ⟶ Z), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g) :
    ∃ (G : E ⥤ D) (_ : G.Monoidal), IsUnitaryMonoidalEquivalence G ∧
      (∃ η : 𝟭 D ≅ Ψ ⋙ G, NatTrans.IsMonoidal η.hom) ∧
      ∀ a : Mon D, Nonempty (G.mapMon.obj (Ψ.mapMon.obj a) ≅ a) := by
  let _ : h.equivalence.functor.Monoidal := inferInstanceAs Ψ.Monoidal
  let _ : h.inverse.Monoidal := h.inverseMonoidal
  let _ : h.equivalence.inverse.Monoidal := h.inverseMonoidal
  have hΨd : IsDaggerFunctor Ψ := h.2.2.1.1
  have hGd : IsDaggerFunctor h.inverse := h.isDaggerFunctor_inverse
  have hadj : h.equivalence.toAdjunction.IsMonoidal := ⟨rfl, fun _ _ => rfl⟩
  have hmon : NatTrans.IsMonoidal h.equivalence.unitIso.hom :=
    inferInstanceAs (NatTrans.IsMonoidal h.equivalence.toAdjunction.unit)
  refine ⟨h.inverse, h.inverseMonoidal, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨hGd, fun Y Y' => ?_, ?_⟩,
    fun X => ⟨Ψ.obj X, (h.unitIso X).symm, ?_⟩⟩,
    ⟨h.equivalence.unitIso, hmon⟩, fun a => ?_⟩
  · have : h.equivalence.functor.Additive := h.1.1
    exact inferInstanceAs h.equivalence.inverse.Additive
  · have : h.equivalence.functor.Additive := h.1.1
    have : h.equivalence.functor.Linear ℂ := h.1.2
    exact inferInstanceAs (h.equivalence.inverse.Linear ℂ)
  · exact inferInstanceAs h.equivalence.inverse.Full
  · exact inferInstanceAs h.equivalence.inverse.Faithful
  · -- the tensorator is a composite of unitary morphisms
    refine dagger_eq_of_dagger_comp_self (Functor.Monoidal.μ_δ h.inverse Y Y') ?_
    have h1 : dagger (Functor.OplaxMonoidal.δ Ψ (h.inverse.obj Y) (h.inverse.obj Y') ≫
        ((h.counitIso Y).hom ⊗ₘ (h.counitIso Y').hom)) ≫
          Functor.OplaxMonoidal.δ Ψ (h.inverse.obj Y) (h.inverse.obj Y') ≫
            ((h.counitIso Y).hom ⊗ₘ (h.counitIso Y').hom) = 𝟙 _ := by
      have hδ : dagger (Functor.OplaxMonoidal.δ Ψ (h.inverse.obj Y) (h.inverse.obj Y')) =
          Functor.LaxMonoidal.μ Ψ (h.inverse.obj Y) (h.inverse.obj Y') := by
        rw [← h.2.2.1.2.1, dagger_dagger]
      rw [dagger_comp, hE, dagger_counitIso_hom, dagger_counitIso_hom, hδ, Category.assoc,
        Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id,
        tensorHom_id, id_whiskerRight]
    rw [inverse_μ, dagger_comp, ← hGd, Category.assoc, reassoc_of% (h.dagger_unitIso_hom_comp _),
      ← Functor.map_comp, h1, h.inverse.map_id]
  · -- so is the unit
    refine dagger_eq_of_dagger_comp_self (Functor.Monoidal.ε_η h.inverse) ?_
    have hη : dagger (Functor.OplaxMonoidal.η Ψ) = Functor.LaxMonoidal.ε Ψ := by
      rw [← h.2.2.1.2.2, dagger_dagger]
    rw [inverse_ε, dagger_comp, ← hGd, Category.assoc, reassoc_of% (h.dagger_unitIso_hom_comp _),
      ← Functor.map_comp, hη, Functor.Monoidal.ε_η, h.inverse.map_id]
  · -- the unit is unitary
    rw [Iso.symm_hom, Iso.symm_inv]
    have h2 : dagger (h.unitIso X).hom = (h.unitIso X).inv :=
      dagger_eq_of_dagger_comp_self (h.unitIso X).hom_inv_id (h.dagger_unitIso_hom_comp X)
    rw [← h2, dagger_dagger]
  · exact ⟨(Functor.mapMonCompIso (F := Ψ) (G := h.inverse)).symm.app a ≪≫
      ((Functor.mapMonNatIso h.equivalence.unitIso).symm.app a) ≪≫ Functor.mapMonIdIso.app a⟩

include h in
/-- The inverse of a unitary monoidal equivalence `Ψ` of `D` with `E`, followed by a unitary
monoidal equivalence `K` of `D` with `C`: a unitary monoidal
equivalence of `E` with `C` that carries the image under `Ψ` of a monoid object `a` of `D` to a
monoid object isomorphic to the image of `a` under `K`. -/
theorem exists_inverse_comp
    (hE : ∀ {W X Y Z : E} (f : W ⟶ X) (g : Y ⟶ Z), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g)
    {K : D ⥤ C} [K.Monoidal]
    (hK : IsUnitaryMonoidalEquivalence K) :
    ∃ (F : E ⥤ C) (_ : F.Monoidal), IsUnitaryMonoidalEquivalence F ∧
      ∀ a : Mon D, Nonempty (F.mapMon.obj (Ψ.mapMon.obj a) ≅ K.mapMon.obj a) := by
  obtain ⟨G, hGm, hG, -, hGa⟩ := h.exists_inverse hE
  refine ⟨G ⋙ K, inferInstance, hG.comp hK, fun a => ?_⟩
  obtain ⟨i⟩ := hGa a
  exact ⟨(Functor.mapMonCompIso (F := G) (G := K)).app _ ≪≫ K.mapMon.mapIso i⟩

end IsUnitaryMonoidalEquivalence

end TensorCat
