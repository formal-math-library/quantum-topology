import Canon.Lemmas.Supergeometry.Germs

/-!
# Germs of morphisms that are defined everywhere

## Main results

* `Supermanifold.agreeNear_ofHom_comp`: the composite of two such germs is the germ of the
  composite.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

/-- Near any subset the composite of two morphisms is what it is as a composite of morphisms that
are defined on open subsets. -/
theorem agreeNear_ofHom_comp {L M N : Supermanifold.{u}} {g : Hom M N} {f : Hom L M} {k : Hom L N}
    (e : g.comp f = k) (A : Set L.space) :
    ((LocalHom.ofHom g).comp (.ofHom f)).AgreeNear A (.ofHom k) := by
  subst e
  refine ⟨⊤, fun x _ => LocalHom.mem_domain_comp.2 ⟨trivial, trivial⟩, le_rfl, fun _ _ => trivial,
    (LocalHom.comp_map_comp_lift (.ofHom g) (.ofHom f) (L.incl ⊤) (fun x =>
      LocalHom.mem_domain_comp.2 ⟨trivial, trivial⟩) (fun _ => trivial) fun _ => trivial).trans ?_⟩
  exact congrArg g.comp (incl_comp_lift ((LocalHom.ofHom f).map.comp ((L.incl ⊤).lift _))
    (U := ⊤) _)

/-- The map of points that belongs to the germ of a morphism. -/
theorem toFun_mk_ofHom {M N : Supermanifold.{u}} (f : Hom M N) {A : Set M.space} {B : Set N.space}
    (h : A ⊆ (LocalHom.ofHom f).domain ∧ (LocalHom.ofHom f).image A ⊆ B) (x : A) :
    (Germ.toFun (Quot.mk _ ⟨LocalHom.ofHom f, h⟩) x).1 = f x.1 :=
  rfl

theorem Germ.continuous_toFun {M N : Supermanifold.{u}} {A : Set M.space} {B : Set N.space}
    (φ : Germ A B) : Continuous φ.toFun := by
  obtain ⟨φ, rfl⟩ := Quot.exists_rep φ
  exact (φ.1.map.toContinuousMap.continuous.comp
    (continuous_subtype_val.subtype_mk fun x => φ.2.1 x.2)).subtype_mk _

theorem LocalHom.AgreeNear.image_subset {M N : Supermanifold.{u}} {κ κ' : LocalHom M N}
    {A : Set M.space} (h : κ.AgreeNear A κ') : κ.image A ⊆ κ'.image A := by
  obtain ⟨U, hU, hU', hA, e⟩ := h
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨⟨x.1, hU' (hA hx)⟩, hx, congrArg (fun k : Hom (M.sub U) N => k ⟨x.1, hA hx⟩) e.symm⟩

end Supermanifold

end
