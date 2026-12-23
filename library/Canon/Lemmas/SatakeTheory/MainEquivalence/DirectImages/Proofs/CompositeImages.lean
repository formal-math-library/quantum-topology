import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.DirectImage

/-!
# Direct images along composites

Direct images of the structure sheaf along the same map are isomorphic.  The direct image along a
composite is the direct image of the direct image.

## Main definitions

* `SatakeTheory.MainEquivalence.DirectImage.iso`
* `SatakeTheory.MainEquivalence.DirectImage.push`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry InfinityCat SatakeTheory.CoarseFunctor DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence.DirectImage

variable {k : Type u} [Field k] [CharZero k] {S S' Z : Prestack k} {p : S ⟶ Z}

/-- Functions act on direct images of adjoints as on the structure sheaf. -/
theorem scalar_ofAdjunction {T : StableHomotopy (isStableCategory_qcoh S) ⥤ _} (adj : hoPull p ⊣ T)
    (a : End (unitObject S)) : ((ofAdjunction adj).scalar a).asHom = T.map a :=
  (ofAdjunction adj).hom_ext (((ofAdjunction adj).map_scalar a).trans
    (adj.counit_naturality a).symm)

section Iso

variable (D E : DirectImage p)

/-- Direct images of the same map are isomorphic. -/
def iso : D.sheaf ≅ E.sheaf where
  hom := D.restrict E (𝟙 S) (Category.id_comp p)
  inv := E.restrict D (𝟙 S) (Category.id_comp p)
  hom_inv_id := by simp [restrict_comp]
  inv_hom_id := by simp [restrict_comp]

/-- The isomorphism keeps the couniversal maps. -/
theorem map_iso_hom : (hoPull p).map (D.iso E).hom ≫ E.counit = D.counit :=
  (D.map_restrict E _ _).trans (restrictFunctional_id _)

/-- The isomorphism is linear over the functions. -/
theorem scalar_comp_iso_hom (a : End (unitObject S)) :
    (D.scalar a).asHom ≫ (D.iso E).hom = (D.iso E).hom ≫ (E.scalar a).asHom :=
  E.hom_ext (by
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, map_iso_hom, map_scalar,
      map_scalar, ← Category.assoc, map_iso_hom])

end Iso

variable {t : S' ⟶ S} (E : DirectImage t) {p' : S' ⟶ Z} (w : t ≫ p = p')
  {T : StableHomotopy (isStableCategory_qcoh S) ⥤ _} (adj : hoPull p ⊣ T)

/-- The direct image along a composite. -/
def push : DirectImage p' where
  sheaf := T.obj E.sheaf
  counit := eqToHom (hoPull_obj_of_comp w _) ≫ (hoPull t).map (adj.counit.app _) ≫ E.counit
  bijective M := by
    have h₁ (f : M ⟶ T.obj E.sheaf) : (hoPull p').map f ≫ eqToHom (hoPull_obj_of_comp w _) ≫
        (hoPull t).map (adj.counit.app _) ≫ E.counit = eqToHom (hoPull_obj_of_comp w M) ≫
          (hoPull t).map ((adj.homEquiv M E.sheaf).symm f) ≫ E.counit := by
      rw [hoPull_map_of_comp w, adj.homEquiv_counit, Functor.map_comp]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    refine ⟨fun f g h => ?_, fun a => ?_⟩
    · exact (adj.homEquiv _ _).symm.injective
        (E.hom_ext ((cancel_epi _).1 (((h₁ f).symm.trans h).trans (h₁ g))))
    · refine ⟨adj.homEquiv _ _ (E.lift (eqToHom (hoPull_obj_of_comp w M).symm ≫ a)),
        (h₁ _).trans ?_⟩
      rw [Equiv.symm_apply_apply, map_lift, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The couniversal map of a composite is natural. -/
theorem map_comp_counit_push {M : StableHomotopy (isStableCategory_qcoh S)} (u : M ⟶ E.sheaf) :
    (hoPull p').map (T.map u) ≫ (E.push w adj).counit = eqToHom (hoPull_obj_of_comp w _) ≫
      (hoPull t).map (adj.counit.app _) ≫ (hoPull t).map u ≫ E.counit := by
  refine (congrArg (· ≫ _) (hoPull_map_of_comp w (T.map u))).trans ?_
  simp only [push, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  exact congrArg (fun z => eqToHom _ ≫ (hoPull t).map z ≫ E.counit) (adj.counit_naturality u)

/-- Functions act on the direct image along a composite as on the first direct image. -/
theorem scalar_push (a : End (unitObject S')) :
    ((E.push w adj).scalar a).asHom = T.map (E.scalar a).asHom :=
  (E.push w adj).hom_ext (by
    rw [map_scalar]
    refine Eq.trans ?_ (E.map_comp_counit_push w adj _).symm
    rw [map_scalar]
    simp [push])

end SatakeTheory.MainEquivalence.DirectImage

end
