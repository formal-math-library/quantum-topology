/-
Tensor products of 2-morphisms of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.MapTensorIso
import Canon.Lemmas.StatementNotions.Dicategory.TensorOne

/-!
# Tensor products of 2-morphisms

The tensor product of 2-morphisms is a 2-morphism between tensor products of 1-morphisms, unique up
to isomorphism and compatible with vertical composition. So equivalent 1-morphisms have equivalent
tensor products.

## Main definitions

* `StatementNotions.HomBicategory.IsTensorTwo h g x`: `x` is a tensor product of the 2-morphisms `h`
  and `g`.

## Main results

* `StatementNotions.HomBicategory.equivalent_tensorOne`: equivalent 1-morphisms have equivalent tensor
  products.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

open CellClasses Smc

attribute [local instance] monoidal symmetric braided

variable {C : Dicategory smc.{u, v}} {a a' b b' : C.C₀.carrier}

/-- The tensor product of two 1-morphisms is isomorphic to that of the 1-cells. The isomorphism is
an identity on sources and on targets, up to the comparisons of tensor products. -/
theorem exists_tensorOneIso (D : HomBicategory C a a') (E : HomBicategory C b b') :
    ∃ e : (tensorOne D E).1 ≅ D.1 ⊗ E.1,
      IsEqToHom (mapTensorIso C.s₀ e).hom ∧ IsEqToHom (mapTensorIso C.t₀ e).hom := by
  obtain ⟨e, hs, ht⟩ := hasSquare_tensorOne D E
  exact ⟨e, isEqToHom_comp_inv (f := C.s₀.toFunctor.mapIso e) (g := tensorator C.s₀ D.1 E.1) hs,
    isEqToHom_comp_inv (f := C.t₀.toFunctor.mapIso e) (g := tensorator C.t₀ D.1 E.1) ht⟩

/-- An isomorphism of the tensor product of two 1-morphisms with that of the 1-cells, over
identities of sources and targets. -/
def tensorOneIso (D : HomBicategory C a a') (E : HomBicategory C b b') :
    (tensorOne D E).1 ≅ D.1 ⊗ E.1 :=
  (exists_tensorOneIso D E).choose

/-- The source of a tensor product of 1-morphisms is the tensor product of the sources. -/
theorem isEqToHom_tensorOneIso_source (D : HomBicategory C a a') (E : HomBicategory C b b') :
    IsEqToHom (mapTensorIso C.s₀ (tensorOneIso D E)).hom :=
  (exists_tensorOneIso D E).choose_spec.1

/-- The target of a tensor product of 1-morphisms is the tensor product of the targets. -/
theorem isEqToHom_tensorOneIso_target (D : HomBicategory C a a') (E : HomBicategory C b b') :
    IsEqToHom (mapTensorIso C.t₀ (tensorOneIso D E)).hom :=
  (exists_tensorOneIso D E).choose_spec.2

/-- The source of the isomorphism is the comparison of tensor products. -/
theorem tensorOneIso_source (D : HomBicategory C a a') (E : HomBicategory C b b') :
    IsEqUpTo (C.s₀.toFunctor.map (tensorOneIso D E).hom) (tensorator C.s₀ D.1 E.1).hom :=
  isEqUpTo_tensorator_of_isEqToHom (isEqToHom_tensorOneIso_source D E)

/-- The target of the isomorphism is the comparison of tensor products. -/
theorem tensorOneIso_target (D : HomBicategory C a a') (E : HomBicategory C b b') :
    IsEqUpTo (C.t₀.toFunctor.map (tensorOneIso D E).hom) (tensorator C.t₀ D.1 E.1).hom :=
  isEqUpTo_tensorator_of_isEqToHom (isEqToHom_tensorOneIso_target D E)

/-- The isomorphism, between equal objects. -/
theorem exists_isEqUpTo_tensorOneIso (D : HomBicategory C a a') (E : HomBicategory C b b')
    {X Y : C.C₁.carrier} (hX : D.1 = X) (hY : E.1 = Y) :
    ∃ φ : (tensorOne D E).1 ⟶ X ⊗ Y, IsEqUpTo φ (tensorOneIso D E).hom := by
  subst hX hY
  exact ⟨_, isEqUpTo_refl _⟩

variable {D D' D'' : HomBicategory C a a'} {E E' E'' : HomBicategory C b b'}

/-- The 2-morphism `x` is a tensor product of `h` and `g`: it is isomorphic to that of the 2-cells,
over the isomorphisms of the tensor products of 1-morphisms with those of the 1-cells. -/
def IsTensorTwo (h : D ⟶ D') (g : E ⟶ E') (x : tensorOne D E ⟶ tensorOne D' E') : Prop :=
  ∃ i : x.1 ≅ h.1 ⊗ g.1, IsEqUpTo (mapTensorIso C.s₁ i).hom (tensorOneIso D E).hom ∧
    IsEqUpTo (mapTensorIso C.t₁ i).hom (tensorOneIso D' E').hom

/-- Tensor products of 2-morphisms, with the comparisons of tensor products of the source and the
target functor. -/
theorem isTensorTwo_iff {h : D ⟶ D'} {g : E ⟶ E'} {x : tensorOne D E ⟶ tensorOne D' E'} :
    IsTensorTwo h g x ↔ ∃ (φ : (tensorOne D E).1 ⟶ C.src₁ h.1 ⊗ C.src₁ g.1)
      (ψ : (tensorOne D' E').1 ⟶ C.tgt₁ h.1 ⊗ C.tgt₁ g.1),
      IsEqUpTo φ (tensorOneIso D E).hom ∧ IsEqUpTo ψ (tensorOneIso D' E').hom ∧
        IsomorphicOver C.s₁.toFunctor C.t₁.toFunctor (φ ≫ (tensorator C.s₁ h.1 g.1).hom)
          (ψ ≫ (tensorator C.t₁ h.1 g.1).hom) x.1 (h.1 ⊗ g.1) := by
  constructor
  · rintro ⟨i, is, it⟩
    refine ⟨eqToHom x.2.1.symm ≫ (mapTensorIso C.s₁ i).hom,
      eqToHom x.2.2.symm ≫ (mapTensorIso C.t₁ i).hom,
      IsEqUpTo.trans ⟨x.2.1.symm, rfl, by simp⟩ is, IsEqUpTo.trans ⟨x.2.2.symm, rfl, by simp⟩ it,
      i, ?_, ?_⟩
    · rw [Category.assoc, mapTensorIso_hom_tensorator]
      exact ⟨x.2.1, rfl, by simp⟩
    · rw [Category.assoc, mapTensorIso_hom_tensorator]
      exact ⟨x.2.2, rfl, by simp⟩
  · rintro ⟨φ, ψ, hφ, hψ, i, is, it⟩
    refine ⟨i, ?_, ?_⟩
    · refine ((isEqUpTo_comp is (isEqUpTo_refl _)).trans (isEqUpTo_of_eq ?_)).trans hφ
      rw [Category.assoc]
      exact (congrArg (φ ≫ ·) (tensorator C.s₁ h.1 g.1).hom_inv_id).trans (Category.comp_id φ)
    · refine ((isEqUpTo_comp it (isEqUpTo_refl _)).trans (isEqUpTo_of_eq ?_)).trans hψ
      rw [Category.assoc]
      exact (congrArg (ψ ≫ ·) (tensorator C.t₁ h.1 g.1).hom_inv_id).trans (Category.comp_id ψ)

/-- The source and the target of a 2-cell can be moved along isomorphisms. -/
theorem exists_isomorphicOver_two {D E : HomBicategory C a b} (h : C.C₂.carrier)
    (φ : C.src₁ h ≅ D.1) (ψ : C.tgt₁ h ≅ E.1)
    (hs : IsEqUpTo (C.s₀.toFunctor.map φ.hom) (C.s₀.toFunctor.map ψ.hom))
    (ht : IsEqUpTo (C.t₀.toFunctor.map φ.hom) (C.t₀.toFunctor.map ψ.hom)) :
    ∃ x : D ⟶ E, IsomorphicOver C.s₁.toFunctor C.t₁.toFunctor φ.hom ψ.hom h x.1 := by
  obtain ⟨x, e, hs, ht, es, et⟩ := C.fibration₂ h φ ψ hs ht
  refine ⟨⟨x, hs, ht⟩, e, ⟨rfl, hs.symm, ?_⟩, ⟨rfl, ht.symm, ?_⟩⟩
  · rw [← cancel_mono (eqToHom hs)]
    simpa using es
  · rw [← cancel_mono (eqToHom ht)]
    simpa using et

/-- Two 2-morphisms have a tensor product. -/
theorem exists_isTensorTwo (h : D ⟶ D') (g : E ⟶ E') : ∃ x, IsTensorTwo h g x := by
  obtain ⟨D, hD⟩ := D
  obtain ⟨D', hD'⟩ := D'
  obtain ⟨h, rfl : _ = D, rfl : _ = D'⟩ := h
  obtain ⟨E, hE⟩ := E
  obtain ⟨E', hE'⟩ := E'
  obtain ⟨g, rfl : _ = E, rfl : _ = E'⟩ := g
  let φ := tensorOneIso ⟨C.src₁ h, hD⟩ ⟨C.src₁ g, hE⟩ ≪≫ tensorator C.s₁ h g
  let ψ := tensorOneIso ⟨C.tgt₁ h, hD'⟩ ⟨C.tgt₁ g, hE'⟩ ≪≫ tensorator C.t₁ h g
  have hs : IsEqUpTo (C.s₀.toFunctor.map φ.hom) (C.s₀.toFunctor.map ψ.hom) := by
    have e := tensorOneIso_source ⟨C.src₁ h, hD⟩ ⟨C.src₁ g, hE⟩
    have e' := tensorOneIso_source ⟨C.tgt₁ h, hD'⟩ ⟨C.tgt₁ g, hE'⟩
    simp only [φ, ψ, Iso.trans_hom, Functor.map_comp]
    exact (isEqUpTo_comp e (isEqUpTo_refl _)).trans
      ((isEqUpTo_tensorator_comp C.target_source.symm h g).trans
        (isEqUpTo_comp e' (isEqUpTo_refl (C.s₀.toFunctor.map (tensorator C.t₁ h g).hom))).symm)
  have ht : IsEqUpTo (C.t₀.toFunctor.map φ.hom) (C.t₀.toFunctor.map ψ.hom) := by
    have e := tensorOneIso_target ⟨C.src₁ h, hD⟩ ⟨C.src₁ g, hE⟩
    have e' := tensorOneIso_target ⟨C.tgt₁ h, hD'⟩ ⟨C.tgt₁ g, hE'⟩
    simp only [φ, ψ, Iso.trans_hom, Functor.map_comp]
    exact (isEqUpTo_comp e (isEqUpTo_refl _)).trans
      ((isEqUpTo_tensorator_comp C.target_target.symm h g).trans
        (isEqUpTo_comp e' (isEqUpTo_refl (C.t₀.toFunctor.map (tensorator C.t₁ h g).hom))).symm)
  obtain ⟨x, hx⟩ := exists_isomorphicOver_two (D := tensorOne ⟨C.src₁ h, hD⟩ ⟨C.src₁ g, hE⟩)
    (E := tensorOne ⟨C.tgt₁ h, hD'⟩ ⟨C.tgt₁ g, hE'⟩) (h ⊗ g) φ.symm ψ.symm
    (IsEqUpTo.isoInv (i := C.s₀.toFunctor.mapIso φ) (j := C.s₀.toFunctor.mapIso ψ) hs)
    (IsEqUpTo.isoInv (i := C.t₀.toFunctor.mapIso φ) (j := C.t₀.toFunctor.mapIso ψ) ht)
  exact ⟨x, isTensorTwo_iff.2 ⟨_, _, isEqUpTo_refl _, isEqUpTo_refl _, hx.symm⟩⟩

/-- Tensor products of 2-morphisms compose. -/
theorem IsTensorTwo.comp {h : D ⟶ D'} {h' : D' ⟶ D''} {g : E ⟶ E'} {g' : E' ⟶ E''}
    {x : tensorOne D E ⟶ tensorOne D' E'} {x' : tensorOne D' E' ⟶ tensorOne D'' E''}
    (hx : IsTensorTwo h g x) (hx' : IsTensorTwo h' g' x') :
    IsTensorTwo (h ≫ h') (g ≫ g') (x ≫ x') := by
  obtain ⟨φ, ψ, hφ, hψ, hx⟩ := isTensorTwo_iff.1 hx
  obtain ⟨φ', ψ', hφ', hψ', hx'⟩ := isTensorTwo_iff.1 hx'
  obtain ⟨α, hα⟩ := exists_isEqUpTo_tensorOneIso D E (h ≫ h').2.1.symm (g ≫ g').2.1.symm
  obtain ⟨β, hβ⟩ := exists_isEqUpTo_tensorOneIso D'' E'' (h ≫ h').2.2.symm (g ≫ g').2.2.symm
  exact isTensorTwo_iff.2 ⟨α, β, hα, hβ, isomorphicOver_comp_tensor C.vcomp_source C.vcomp_target
    ⟨x.1, x'.1, x.2.2.trans x'.2.1.symm⟩ ⟨h.1, h'.1, h.2.2.trans h'.2.1.symm⟩
    ⟨g.1, g'.1, g.2.2.trans g'.2.1.symm⟩ hx hx' (hψ.trans hφ'.symm) (hφ.trans hα.symm)
    (hψ'.trans hβ.symm)⟩

/-- An identity is a tensor product of identities. -/
theorem isTensorTwo_id (D : HomBicategory C a a') (E : HomBicategory C b b') :
    IsTensorTwo (𝟙 D) (𝟙 E) (𝟙 (tensorOne D E)) := by
  obtain ⟨φ, hφ⟩ := exists_isEqUpTo_tensorOneIso D E (𝟙 D : D ⟶ D).2.1.symm
    (𝟙 E : E ⟶ E).2.1.symm
  obtain ⟨ψ, hψ⟩ := exists_isEqUpTo_tensorOneIso D E (𝟙 D : D ⟶ D).2.2.symm
    (𝟙 E : E ⟶ E).2.2.symm
  refine isTensorTwo_iff.2 ⟨φ, ψ, hφ, hψ,
    IsomorphicOver.trans (y := C.id₂.toFunctor.obj (D.1 ⊗ E.1)) ?_
      (isomorphicOver_id_tensor C.id₂_source C.id₂_target D.1 E.1)⟩
  exact ⟨C.id₂.toFunctor.mapIso (tensorOneIso D E),
    (isEqUpTo_map (congrArg Hom.toFunctor C.id₂_source) (tensorOneIso D E).hom).trans hφ.symm,
    (isEqUpTo_map (congrArg Hom.toFunctor C.id₂_target) (tensorOneIso D E).hom).trans hψ.symm⟩

/-- A tensor product of 2-morphisms is one of isomorphic 2-morphisms. -/
theorem IsTensorTwo.congr {h h' : D ⟶ D'} {g g' : E ⟶ E'} {x : tensorOne D E ⟶ tensorOne D' E'}
    (hx : IsTensorTwo h g x) (i : Nonempty (h ≅ h')) (j : Nonempty (g ≅ g')) :
    IsTensorTwo h' g' x := by
  obtain ⟨i, is, it⟩ := nonempty_iso_iff.1 i
  obtain ⟨j, js, jt⟩ := nonempty_iso_iff.1 j
  obtain ⟨φ, ψ, hφ, hψ, e, es, et⟩ := isTensorTwo_iff.1 hx
  refine isTensorTwo_iff.2 ⟨φ ≫ (C.s₁.toFunctor.map i.hom ⊗ₘ C.s₁.toFunctor.map j.hom),
    ψ ≫ (C.t₁.toFunctor.map i.hom ⊗ₘ C.t₁.toFunctor.map j.hom),
    (isEqUpTo_comp_isEqToHom φ (isEqToHom_tensorHom is js)).trans hφ,
    (isEqUpTo_comp_isEqToHom ψ (isEqToHom_tensorHom it jt)).trans hψ, e ≪≫ (i ⊗ᵢ j), ?_, ?_⟩
  · rw [Category.assoc, tensorator_naturality, ← Category.assoc, Iso.trans_hom, Functor.map_comp]
    exact isEqUpTo_comp es (isEqUpTo_refl _)
  · rw [Category.assoc, tensorator_naturality, ← Category.assoc, Iso.trans_hom, Functor.map_comp]
    exact isEqUpTo_comp et (isEqUpTo_refl _)

/-- Tensor products of 2-morphisms are unique up to isomorphism. -/
theorem IsTensorTwo.unique {h : D ⟶ D'} {g : E ⟶ E'} {x y : tensorOne D E ⟶ tensorOne D' E'}
    (hx : IsTensorTwo h g x) (hy : IsTensorTwo h g y) : Nonempty (x ≅ y) := by
  obtain ⟨φ, ψ, hφ, hψ, e, es, et⟩ := isTensorTwo_iff.1 hx
  obtain ⟨φ', ψ', hφ', hψ', e', es', et'⟩ := isTensorTwo_iff.1 hy
  obtain rfl := eq_of_isEqUpTo (hφ.trans hφ'.symm)
  obtain rfl := eq_of_isEqUpTo (hψ.trans hψ'.symm)
  refine nonempty_iso_iff.2 ⟨e ≪≫ e'.symm, ?_, ?_⟩
  · rw [Iso.trans_hom, Functor.map_comp]
    exact isEqToHom_comp_inv (f := C.s₁.toFunctor.mapIso e) (g := C.s₁.toFunctor.mapIso e')
      (es.trans es'.symm)
  · rw [Iso.trans_hom, Functor.map_comp]
    exact isEqToHom_comp_inv (f := C.t₁.toFunctor.mapIso e) (g := C.t₁.toFunctor.mapIso e')
      (et.trans et'.symm)

/-- Equivalent 1-morphisms have equivalent tensor products. -/
theorem equivalent_tensorOne (h : Bicategory.Equivalent _ D D') (g : Bicategory.Equivalent _ E E') :
    Bicategory.Equivalent _ (tensorOne D E) (tensorOne D' E') := by
  obtain ⟨h, h', ⟨hh⟩, hh'⟩ := h
  obtain ⟨g, g', ⟨hg⟩, hg'⟩ := g
  obtain ⟨x, hx⟩ := exists_isTensorTwo h g
  obtain ⟨y, hy⟩ := exists_isTensorTwo h' g'
  exact ⟨x, y, (isTensorTwo_id D E).unique ((hx.comp hy).congr ⟨hh.symm⟩ ⟨hg.symm⟩),
    ((hy.comp hx).congr hh' hg').unique (isTensorTwo_id D' E')⟩

/-- A tensor product with equivalent 1-morphisms on the right. -/
theorem equivalent_tensorOne_left (D : HomBicategory C a a') (E E' : HomBicategory C b b')
    (h : Bicategory.Equivalent _ E E') : Bicategory.Equivalent _ (tensorOne D E) (tensorOne D E') :=
  equivalent_tensorOne (equivalent_refl D) h

/-- A tensor product with equivalent 1-morphisms on the left. -/
theorem equivalent_tensorOne_right (D D' : HomBicategory C a a') (E : HomBicategory C b b')
    (h : Bicategory.Equivalent _ D D') : Bicategory.Equivalent _ (tensorOne D E) (tensorOne D' E) :=
  equivalent_tensorOne h (equivalent_refl E)

end StatementNotions.HomBicategory
