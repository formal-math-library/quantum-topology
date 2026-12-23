import Canon.Lemmas.CategoryTheory.Monoidal.BaseChange

/-!
# Functors of exterior products, on an open

Let `j` be the inclusion of an open in a space `T`, and `J` its base change to a product with `T`.
A functor of sheaves on the product that takes exterior products to products gives one on the
product with the open: the direct image along `J` of an exterior product is one of a direct image,
and it satisfies the projection formula.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_openExtension_iso`: exterior products.
* `SatakeTheory.MainEquivalence.nonempty_openExtension_tensor_iso`: their products with a sheaf.
* `SatakeTheory.MainEquivalence.isIso_map_unit`: the value at the sheaf.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {T U Z Z' P : Type*} [Category* T] [Category* U] [Category* Z] [Category* Z']
  [Category* P] {j : T ⥤ U} {jr : U ⥤ T} (adj : j ⊣ jr) {J : Z ⥤ Z'} {Jr : Z' ⥤ Z} (adj' : J ⊣ Jr)
  {q : T ⥤ Z} {q' : U ⥤ Z'} (e : q ⋙ J ≅ j ⋙ q')

/-- The unit of the direct image at a tensor product. -/
theorem unit_app_whiskerRight [MonoidalCategory Z] [MonoidalCategory Z'] [J.Monoidal] (X E : Z) :
    adj'.unit.app X ▷ E ≫ adj'.projectionMapRight (J.obj X) E =
      adj'.unit.app (X ⊗ E) ≫ Jr.map (δ J X E) := by
  refine (adj'.homEquiv_naturality_left _ _).symm.trans (((adj'.homEquiv _ _).congr_arg ?_).trans
    (adj'.homEquiv_unit _ _ _))
  have h := δ_natural_left J (adj'.unit.app X) E
  have h' := congrArg (· ▷ J.obj E) (adj'.left_triangle_components X)
  simp only [comp_whiskerRight, id_whiskerRight] at h'
  exact ((reassoc_of% h) _).symm.trans ((congrArg (δ J X E ≫ ·) h').trans (Category.comp_id _))

/-- The unit of the direct image at an object from the other factor. -/
theorem map_unit_exchangeMap (X : T) :
    q.map (adj.unit.app X) ≫ adj.exchangeMap adj' e.hom (j.obj X) =
      adj'.unit.app (q.obj X) ≫ Jr.map (e.hom.app X) := by
  have h := e.hom.naturality (adj.unit.app X)
  dsimp only [Functor.comp_map] at h
  refine (adj'.homEquiv_naturality_left _ _).symm.trans (((adj'.homEquiv _ _).congr_arg ?_).trans
    (adj'.homEquiv_unit _ _ _))
  have h' := congrArg q'.map (adj.left_triangle_components X)
  rw [q'.map_comp, q'.map_id] at h'
  exact ((reassoc_of% h) _).trans ((congrArg (e.hom.app X ≫ ·) h').trans (Category.comp_id _))

variable [∀ M, IsIso (adj.exchangeMap adj' e.hom M)]

/-- Base change as an isomorphism of functors. -/
noncomputable def exchangeIso : jr ⋙ q ≅ q' ⋙ Jr :=
  NatIso.ofComponents (fun M => asIso (adj.exchangeMap adj' e.hom M))
    fun f => adj.exchangeMap_naturality adj' e.hom f

variable [jr.Full] [jr.Faithful] {Θ : T ⥤ P} {Θ' : U ⥤ P} (t : j ⋙ Θ' ≅ Θ)

/-- Functors on an open, read through the direct image. -/
noncomputable def openReadIso : jr ⋙ Θ ≅ Θ' :=
  Functor.isoWhiskerLeft jr t.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (asIso adj.counit) Θ' ≪≫ Functor.leftUnitor _

variable [MonoidalCategory P] {G : Z ⥤ P} {A K : P}

include adj adj' e t in
/-- **Exterior products on an open.** -/
theorem nonempty_openExtension_iso (α : q ⋙ G ≅ Θ ⋙ tensorLeft A) :
    Nonempty (q' ⋙ Jr ⋙ G ≅ Θ' ⋙ tensorLeft A) :=
  ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (exchangeIso adj adj' e).symm G ≪≫
    Functor.isoWhiskerLeft jr α ≪≫ Functor.isoWhiskerRight (openReadIso adj t) (tensorLeft A)⟩

variable [MonoidalCategory Z] [MonoidalCategory Z'] [SymmetricCategory Z] [SymmetricCategory Z']
  [J.Braided] [∀ X Y, IsIso (adj'.projectionMap X Y)] {E : Z}

/-- The projection formula as an isomorphism of functors. -/
noncomputable def projectionIso (E : Z) : tensorRight (J.obj E) ⋙ Jr ≅ Jr ⋙ tensorRight E :=
  NatIso.ofComponents (fun Y => Jr.mapIso (β_ _ _) ≪≫ (asIso (adj'.projectionMap E Y)).symm ≪≫
    β_ _ _) fun {Y Y'} f => by
      have h := adj'.projectionMap_naturality_right E f
      have h' : Jr.map (J.obj E ◁ f) ≫ inv (adj'.projectionMap E Y') =
          inv (adj'.projectionMap E Y) ≫ E ◁ Jr.map f := by
        rw [IsIso.comp_inv_eq, Category.assoc, h, IsIso.inv_hom_id_assoc]
      simp [← Jr.map_comp_assoc, reassoc_of% h']

include adj adj' e t in
/-- **Exterior products on an open**, multiplied with a sheaf. -/
theorem nonempty_openExtension_tensor_iso (β : q ⋙ tensorRight E ⋙ G ≅ Θ ⋙ tensorLeft K) :
    Nonempty (q' ⋙ tensorRight (J.obj E) ⋙ Jr ⋙ G ≅ Θ' ⋙ tensorLeft K) :=
  ⟨Functor.isoWhiskerLeft q' (Functor.isoWhiskerRight (projectionIso adj' E) G) ≪≫
    Functor.isoWhiskerRight (exchangeIso adj adj' e).symm (tensorRight E ⋙ G) ≪≫
    Functor.isoWhiskerLeft jr β ≪≫ Functor.isoWhiskerRight (openReadIso adj t) (tensorLeft K)⟩

include adj e t in
/-- **The value at the sheaf**: a functor of exterior products with a sheaf `E` does not change from
`E` to the direct image of `E` from the open. -/
theorem isIso_map_unit [MonoidalCategory T] [q.Monoidal]
    (β : q ⋙ tensorRight E ⋙ G ≅ Θ ⋙ tensorLeft K) : IsIso (G.map (adj'.unit.app E)) := by
  have h₁ (X : T) : IsIso (j.map (adj.unit.app X)) :=
    IsIso.of_isIso_fac_right (hh := IsIso.id _) (adj.left_triangle_components X)
  have h₂ (X : T) : IsIso (G.map (q.map (adj.unit.app X) ▷ E)) := by
    have h₃ : IsIso (Θ.map (adj.unit.app X)) := (NatIso.isIso_map_iff t _).1
      (inferInstanceAs (IsIso (Θ'.map (j.map (adj.unit.app X)))))
    exact (NatIso.isIso_map_iff β _).2 (inferInstanceAs (IsIso (K ◁ Θ.map (adj.unit.app X))))
  have h₃ (X : T) : IsIso (G.map (adj'.unit.app (q.obj X) ▷ E)) := by
    have h := congrArg (fun f => G.map (f ▷ E)) (map_unit_exchangeMap adj adj' e X)
    simp only [comp_whiskerRight, G.map_comp] at h
    have := h₂ X
    have : IsIso (G.map (adj'.unit.app (q.obj X) ▷ E) ≫ G.map (Jr.map (e.hom.app X) ▷ E)) :=
      h ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (G.map (Jr.map (e.hom.app X) ▷ E))
  have h₄ (X : T) : IsIso (G.map (adj'.unit.app (q.obj X ⊗ E))) := by
    have h := congrArg G.map (unit_app_whiskerRight adj' (q.obj X) E)
    have : IsIso (adj'.projectionMapRight (J.obj (q.obj X)) E) :=
      adj'.projectionMapRight_eq _ _ ▸ inferInstance
    rw [G.map_comp, G.map_comp] at h
    have := h₃ X
    have : IsIso (G.map (adj'.unit.app (q.obj X ⊗ E)) ≫ G.map (Jr.map (δ J (q.obj X) E))) :=
      h ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (G.map (Jr.map (δ J (q.obj X) E)))
  let i : q.obj (𝟙_ T) ⊗ E ≅ E := whiskerRightIso (Functor.Monoidal.εIso q).symm E ≪≫ λ_ E
  exact (NatTrans.isIso_app_iff_of_iso (Functor.whiskerRight adj'.unit G) i).1 (h₄ _)

end SatakeTheory.MainEquivalence
