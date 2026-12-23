import Canon.Lemmas.TensorCat.CanonicalAlgebra.Monoid

/-!
# The unit of the coend `⨁ᵢ E (X'ᵢ, Xᵢ)` is a split monomorphism

In the setting of `Canon.Lemmas.TensorCat.CanonicalAlgebra.Monoid`, let
`L = ⨁ᵢ E (X' i, X i)` and let `u` be an index with an isomorphism `e : X u ≅ 𝟙`.  The unit
`𝟙 ⟶ L` of the algebra `L` is an isomorphism onto the summand of index `u`:

* `unitRetraction u e : L ⟶ 𝟙` is a retraction of the unit (`one_comp_unitRetraction`);
* `unitRetraction_comp_one`: the unit after the retraction is the projection onto the summand
  of index `u`;
* `comp_whiskerLeft_unitRetraction_comp_one`: a morphism `V ⟶ W ⊗ L` whose components at the
  summands of index `i ≠ u` vanish factors through the unit of the free module on `W`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal

universe w v₁ v₂ u₁ u₂ w'

namespace TensorCat

namespace CanonicalAlgebra

variable {k : Type w} [Semiring k]
  {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [Preadditive B]
  [MonoidalPreadditive B] [Linear k B] [MonoidalLinear k B]
  {P : Type u₂} [Category.{v₂} P] [MonoidalCategory P] [Preadditive P] [MonoidalPreadditive P]
  [Linear k P]
  {E : B × B ⥤ P} [E.Monoidal]
  {ι : Type w'} [Fintype ι] {X : ι → B} (X' : ι → B) [∀ i, ExactPairing (X i) (X' i)]
  [HasBiproduct (summand E X X')]

variable (E) in
/-- The retraction `L ⟶ 𝟙` of the unit of the coend given by an isomorphism `e : X u ≅ 𝟙` of a
member of the family with the unit object: the projection onto the summand `E (X' u, X u)`
followed by the image of `e` and of the mate of its inverse. -/
noncomputable def unitRetraction (u : ι) (e : X u ≅ 𝟙_ B) : coendObj E X X' ⟶ 𝟙_ P :=
  prj E X X' u ≫ emap E (rightMate (𝟙_ B) (𝟙_ B) (X u) (X' u) e.inv) e.hom ≫ η E

variable (hE : IsBilinear E k) (h : CenterInduction.IsSplitSemisimple k X)

omit [MonoidalPreadditive P] [Fintype ι] in
include hE in
/-- The unit of the coend is the inclusion of the summand of index `u`, up to the image of an
isomorphism `e : X u ≅ 𝟙`. -/
theorem one_eq_comp_inj (u : ι) (e : X u ≅ 𝟙_ B) :
    one E X' h = ε E ≫ emap E (rightMate (X u) (X' u) (𝟙_ B) (𝟙_ B) e.hom) e.inv ≫
      inj E X X' u := by
  have h1 := iota_dinatural X' hE h (X u) (X' u) (𝟙_ B) (𝟙_ B) e.hom
  have h2 : emap E (rightMate (X u) (X' u) (𝟙_ B) (𝟙_ B) e.hom) e.inv =
      emap E (𝟙 (𝟙_ B)) e.inv ≫ emap E (rightMate (X u) (X' u) (𝟙_ B) (𝟙_ B) e.hom)
        (𝟙 (X u)) := by
    rw [emap_comp, Category.id_comp, Category.comp_id]
  rw [one, h2, Category.assoc, ← iota_family X' hE h u, h1, emap_comp_assoc, Category.id_comp,
    Iso.inv_hom_id, emap_id, Category.id_comp]

omit [MonoidalPreadditive P] [Fintype ι] in
include hE in
/-- `unitRetraction` is a retraction of the unit of the coend. -/
theorem one_comp_unitRetraction (u : ι) (e : X u ≅ 𝟙_ B) :
    one E X' h ≫ unitRetraction E X' u e = 𝟙 (𝟙_ P) := by
  rw [one_eq_comp_inj X' hE h u e, unitRetraction]
  simp only [Category.assoc]
  rw [biproduct.ι_π_self_assoc, emap_comp_assoc, ← CenterInduction.rightMate_comp,
    Iso.inv_hom_id, CenterInduction.rightMate_id, emap_id, Category.id_comp,
    Functor.Monoidal.ε_η]

omit [MonoidalPreadditive P] [Fintype ι] in
include hE in
/-- The unit of the coend after `unitRetraction` is the projection onto the summand of index
`u`. -/
theorem unitRetraction_comp_one (u : ι) (e : X u ≅ 𝟙_ B) :
    unitRetraction E X' u e ≫ one E X' h = prj E X X' u ≫ inj E X X' u := by
  rw [one_eq_comp_inj X' hE h u e, unitRetraction]
  simp only [Category.assoc]
  rw [Functor.Monoidal.η_ε_assoc, emap_comp_assoc, ← CenterInduction.rightMate_comp,
    Iso.hom_inv_id, CenterInduction.rightMate_id, emap_id, Category.id_comp]

include hE in
/-- A morphism `V ⟶ W ⊗ L` whose components at the summands of index `i ≠ u` vanish is not
changed by `unitRetraction` followed by the unit of the coend. -/
theorem comp_whiskerLeft_unitRetraction_comp_one (u : ι) (e : X u ≅ 𝟙_ B) {V W : P}
    (φ : V ⟶ W ⊗ coendObj E X X') (hφ : ∀ i, i ≠ u → φ ≫ W ◁ prj E X X' i = 0) :
    φ ≫ W ◁ (unitRetraction E X' u e ≫ one E X' h) = φ := by
  classical
  rw [unitRetraction_comp_one X' hE h u e]
  have h1 : φ = ∑ i, φ ≫ W ◁ (prj E X X' i ≫ inj E X X' i) := by
    rw [← Preadditive.comp_sum, ← whiskerLeft_sum, prj_inj_total E X X',
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  conv_rhs => rw [h1]
  symm
  refine Finset.sum_eq_single u (fun i _ hi => ?_) (fun hu => absurd (Finset.mem_univ u) hu)
  rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% (hφ i hi), zero_comp]

end CanonicalAlgebra

end TensorCat
