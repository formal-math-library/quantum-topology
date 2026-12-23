/-
Graded vector spaces with the opposite tensor product.
-/
import Canon.Lemmas.CategoryTheory.MonoidalMopMap
import Canon.Lemmas.TensorCat.VecG.Cohomologous
import Canon.TensorCat.ModuleEnd

/-!
# `Vec_G^ω` with the opposite tensor product

For a commutative group `G` and 3-cocycles `ω`, `ω'` with `ω' (x, y, z) = ω (z, y, x)⁻¹`, the
category `Vec_G^ω'` is `Vec_G^ω` with the opposite tensor product: reading every graded basis in
the other category and exchanging the factors of a pair of basis vectors is monoidal.

* `TensorCat.VecG.reverse`: the functor `Vec_G^ω' ⥤ (Vec_G^ω)ᴹᵒᵖ`, with
  `TensorCat.VecG.reverseMonoidal`.
* `TensorCat.VecG.isTensorEquivalent_mop_moduleEnd_of_reverse`: if a dual category is tensor
  equivalent to `Vec_G^ω`, it is tensor equivalent, with the opposite tensor product, to
  `Vec_G^ω'`.
-/

universe w v u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory MonoidalOpposite

namespace TensorCat.VecG

section Reverse

variable {k : Type u} [CommRing k] {G : Type v} [CommGroup G]
  {ω ω' : groupCohomology.mulCocycles₃ G kˣ}

/-- Exchanging the two factors preserves degrees. -/
theorem degPreserving_swap (X Y : VecG k ω') :
    Obj.DegPreserving (relabelObj ω Y ⊗ relabelObj ω X) (relabelObj ω (X ⊗ Y))
      (Equiv.prodComm Y.ι X.ι) :=
  fun _ => mul_comm _ _

/-- The exchange of the two factors, as an isomorphism. -/
def reverseTensorator (X Y : VecG k ω') :
    relabelObj ω Y ⊗ relabelObj ω X ≅ relabelObj ω (X ⊗ Y) :=
  monoIso (Equiv.prodComm Y.ι X.ι) (degPreserving_swap X Y) fun _ => 1

/-- The exchange of the two factors is the monomial morphism of the exchange. -/
theorem reverseTensorator_hom (X Y : VecG k ω') :
    (reverseTensorator (ω := ω) X Y).hom =
      mono (X := relabelObj ω Y ⊗ relabelObj ω X) (Y := relabelObj ω (X ⊗ Y))
        (Equiv.prodComm Y.ι X.ι) (degPreserving_swap X Y) fun _ => ((1 : kˣ) : k) := rfl

variable (ω ω') in
/-- Reading every basis and every matrix in the category of `ω`, with the opposite tensor
product. -/
def reverse : VecG k ω' ⥤ (VecG k ω)ᴹᵒᵖ := relabel ω ⋙ mopFunctor _

/-- The exchange is natural in the first factor. -/
theorem reverseTensorator_natural_left {X Y : VecG k ω'} (f : X ⟶ Y) (Z : VecG k ω') :
    relabelObj ω Z ◁ relabelMap ω f ≫ (reverseTensorator Y Z).hom =
      (reverseTensorator X Z).hom ≫ relabelMap ω (f ▷ Z) := by
  apply hom_ext
  rintro ⟨l, i⟩ ⟨i', l'⟩
  rw [reverseTensorator_hom, reverseTensorator_hom, mat_comp_mono, mat_mono_comp,
    mat_whiskerLeft, mat_relabelMap, mat_relabelMap, mat_whiskerRight]
  change (if l = l' then mat f i i' else 0) * ((1 : kˣ) : k) =
    ((1 : kˣ) : k) * (if l = l' then mat f i i' else 0)
  rw [mul_comm]

/-- The exchange is natural in the second factor. -/
theorem reverseTensorator_natural_right (Z : VecG k ω') {X Y : VecG k ω'} (f : X ⟶ Y) :
    relabelMap ω f ▷ relabelObj ω Z ≫ (reverseTensorator Z Y).hom =
      (reverseTensorator Z X).hom ≫ relabelMap ω (Z ◁ f) := by
  apply hom_ext
  rintro ⟨i, l⟩ ⟨l', i'⟩
  rw [reverseTensorator_hom, reverseTensorator_hom, mat_comp_mono, mat_mono_comp,
    mat_whiskerRight, mat_relabelMap, mat_relabelMap, mat_whiskerLeft]
  change (if l = l' then mat f i i' else 0) * ((1 : kˣ) : k) =
    ((1 : kˣ) : k) * (if l = l' then mat f i i' else 0)
  rw [mul_comm]

variable (h : ∀ x y z, ω'.1 x y z = (ω.1 z y x)⁻¹)

include h

/-- The exchange carries the inverse associator of `ω` to the associator of `ω'`. -/
theorem reverseTensorator_associativity (X Y Z : VecG k ω') :
    relabelObj ω Z ◁ (reverseTensorator (ω := ω) X Y).hom ≫
        (reverseTensorator (X ⊗ Y) Z).hom ≫ relabelMap ω (α_ X Y Z).hom =
      (α_ (relabelObj ω Z) (relabelObj ω Y) (relabelObj ω X)).inv ≫
        (reverseTensorator Y Z).hom ▷ relabelObj ω X ≫ (reverseTensorator X (Y ⊗ Z)).hom := by
  rw [reverseTensorator_hom, reverseTensorator_hom, reverseTensorator_hom, reverseTensorator_hom,
    associator_hom_eq, associator_inv_eq, relabelMap_mono, mono_whiskerRight, whiskerLeft_mono,
    mono_comp_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨l, j, i⟩
  change ((1 : kˣ) : k) * (((1 : kˣ) : k) * (ω'.1 (X.deg i) (Y.deg j) (Z.deg l) : k)) =
    (((ω.1 (Z.deg l) (Y.deg j) (X.deg i))⁻¹ : kˣ) : k) * (((1 : kˣ) : k) * ((1 : kˣ) : k))
  rw [h]
  simp

/-- The exchange carries the right unitor of `ω` to the left unitor of `ω'`. -/
theorem reverseTensorator_left_unitality (X : VecG k ω') :
    (ρ_ (relabelObj ω X)).hom =
      (reverseTensorator (ω := ω) (𝟙_ (VecG k ω')) X).hom ≫ relabelMap ω (λ_ X).hom := by
  rw [reverseTensorator_hom, leftUnitor_hom_eq, rightUnitor_hom_eq, relabelMap_mono,
    mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨i, u⟩
  change (ω.1 (X.deg i) 1 1 : k) = ((1 : kˣ) : k) * (((ω'.1 1 1 (X.deg i))⁻¹ : kˣ) : k)
  rw [h]
  simp

/-- The exchange carries the left unitor of `ω` to the right unitor of `ω'`. -/
theorem reverseTensorator_right_unitality (X : VecG k ω') :
    (λ_ (relabelObj ω X)).hom =
      (reverseTensorator (ω := ω) X (𝟙_ (VecG k ω'))).hom ≫ relabelMap ω (ρ_ X).hom := by
  rw [reverseTensorator_hom, leftUnitor_hom_eq, rightUnitor_hom_eq, relabelMap_mono,
    mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨u, i⟩
  change (((ω.1 1 1 (X.deg i))⁻¹ : kˣ) : k) = ((1 : kˣ) : k) * (ω'.1 (X.deg i) 1 1 : k)
  rw [h]
  simp

/-- The monoidal structure of `TensorCat.VecG.reverse`: the exchange of the factors. -/
@[instance_reducible]
def reverseMonoidal : (reverse ω ω').Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun X Y => (reverseTensorator X Y).mop
      μIso_hom_natural_left := fun f Z =>
        Quiver.Hom.unmop_inj (reverseTensorator_natural_left f Z)
      μIso_hom_natural_right := fun Z f =>
        Quiver.Hom.unmop_inj (reverseTensorator_natural_right Z f)
      associativity := fun X Y Z =>
        Quiver.Hom.unmop_inj (reverseTensorator_associativity h X Y Z)
      left_unitality := fun X => Quiver.Hom.unmop_inj
        ((reverseTensorator_left_unitality h X).trans
          (((Category.id_comp _).symm.trans
            (congrArg (· ≫ _) (whiskerLeft_id _ _).symm))))
      right_unitality := fun X => Quiver.Hom.unmop_inj
        ((reverseTensorator_right_unitality h X).trans
          (((Category.id_comp _).symm.trans
            (congrArg (· ≫ _) (id_whiskerRight _ _).symm)))) }

end Reverse

/-- If the dual category of `C` with respect to `M` is tensor equivalent to `Vec_G^ω` and
`ω' (x, y, z) = ω (z, y, x)⁻¹`, then that category with the opposite tensor product is tensor
equivalent to `Vec_G^ω'`. -/
theorem isTensorEquivalent_mop_moduleEnd_of_reverse {k : Type u} [Field k] {G : Type v}
    [CommGroup G] {ω ω' : groupCohomology.mulCocycles₃ G kˣ}
    (h : ∀ x y z, ω'.1 x y z = (ω.1 z y x)⁻¹)
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [ActionLinear k C M] (hω : IsTensorEquivalent k (VecG k ω) (ModuleEnd k C M)) :
    IsTensorEquivalent k (VecG k ω') (ModuleEnd k C M)ᴹᵒᵖ := by
  obtain ⟨F, hM, hF, hE⟩ := hω
  let _ := reverseMonoidal h
  have : (mopFunctor (VecG k ω)).IsEquivalence := (mopEquiv (VecG k ω)).isEquivalence_functor
  have : (reverse ω ω').IsEquivalence := by
    unfold reverse
    infer_instance
  have hA : (reverse ω ω' ⋙ F.mopLift).Additive :=
    ⟨fun {X Y f g} => Quiver.Hom.unmop_inj (hF.map_add _ _)⟩
  have hL : (reverse ω ω' ⋙ F.mopLift).Linear k :=
    ⟨fun {X Y} f r => Quiver.Hom.unmop_inj (hF.map_smul r _)⟩
  exact ⟨reverse ω ω' ⋙ F.mopLift, inferInstance, IsTensorFunctor.of_isEquivalence _,
    inferInstance⟩

end TensorCat.VecG
