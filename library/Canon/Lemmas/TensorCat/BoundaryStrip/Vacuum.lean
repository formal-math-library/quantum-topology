import Canon.Lemmas.Checks.BulkFusion

/-!
# The vacuum is the unit of the fusion of boundary excitations

Joining a state of an excitation with a state of the vacuum, a morphism of boundary labels, changes
one of the two labels of the state.  So fusion with the vacuum leaves an excitation as it is, and up
to isomorphism the vacuum is the only excitation with this property.

## Main result

* `TensorCat.BoundaryExcitation.nonempty_iso_vacuum_iff`: the vacuum is the only unit.
-/

universe w v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace TensorCat.BoundaryExcitation

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [Fact (∀ (x : C) (a b : M), IsLinearMap k fun e : a ⟶ b => x ⊴ₗ e)] [IsLocallyFinite k M]

/-- An excitation is its own fusion with the vacuum met first: the two states are joined by a change
of the label before the excitation. -/
def fuseVacuumBefore (E : BoundaryExcitation k C M) : Fusion E (vacuum k C M) E where
  pairing _ _ c := (E.mapLeft c).flip
  pairing_mapLeft _ c f x g := E.mapLeft_comp c f g x
  pairing_mapRight _ _ _ _ f x g := (E.mapRight_mapLeft g f x).symm
  balanced _ _ _ c f x g := E.mapLeft_comp c g f x
  pairing_strip z _ _ c x g := (E.strip_mapLeft z c g x).symm
  universal a c N ν hν := by
    have key (b : M) (x : E.obj b c) (g : a ⟶ b) :
        ν a (E.mapLeft c g x) (𝟙 a : a ⟶ a) = ν b x g := by
      rw [← hν g x (𝟙 a : a ⟶ a)]
      exact congrArg (ν b x) (Category.id_comp g)
    refine ⟨(ν a).flip (𝟙 a : a ⟶ a), key, fun h hh => LinearMap.ext fun x => ?_⟩
    rw [← E.mapLeft_id a c x]
    exact (hh a x (𝟙 a : a ⟶ a)).trans (key a x (𝟙 a)).symm

/-- An excitation is its own fusion with the vacuum met last, or with any excitation isomorphic to
the vacuum. -/
def fuseVacuumAfter {U : BoundaryExcitation k C M} (i : U ≅ vacuum k C M)
    (E : BoundaryExcitation k C M) : Fusion U E E where
  pairing a b c := (E.mapRight a).comp (i.hom.app b c)
  pairing_mapLeft b c f u x := E.mapRight_mapLeft f _ x
  pairing_mapRight a b c c' f u x :=
    (congrArg (E.mapRight a · x) (i.hom.mapRight_app b f u)).trans
      (E.mapRight_comp a (i.hom.app b c u) f x)
  balanced a b b' c f u x :=
    (E.mapRight_comp a f (i.hom.app b' c u) x).symm.trans
      (congrArg (E.mapRight a · x) (i.hom.mapLeft_app c f u).symm)
  pairing_strip z a b c u x :=
    (congrArg (E.mapRight _ · _) (i.hom.strip_app z b c u)).trans
      (E.strip_mapRight z a (i.hom.app b c u) x).symm
  universal a c N ν hν := by
    have h1 : i.hom.app c c (i.inv.app c c (𝟙 c : c ⟶ c)) = (𝟙 c : c ⟶ c) :=
      Checks.BulkFusion.hom_app_inv_app i c c _
    refine ⟨ν c (i.inv.app c c (𝟙 c : c ⟶ c)), fun b u x => ?_, fun h hh =>
      LinearMap.ext fun x => ?_⟩
    · refine (hν (i.hom.app b c u) _ x).trans (congrArg (ν b · x) ?_)
      refine (i.inv.mapLeft_app c _ _).symm.trans ?_
      exact (congrArg (i.inv.app b c) (Category.comp_id (i.hom.app b c u))).trans
        (Checks.BulkFusion.inv_app_hom_app i b c u)
    · exact (congrArg h ((congrArg (E.mapRight a · x) h1).trans (E.mapRight_id a c x))).symm.trans
        (hh c (i.inv.app c c (𝟙 c : c ⟶ c)) x)

/-- **The vacuum is the only unit of fusion**: an excitation is isomorphic to the vacuum exactly if
every excitation is its own fusion with it. -/
theorem nonempty_iso_vacuum_iff (U : BoundaryExcitation k C M) :
    Nonempty (U ≅ vacuum k C M) ↔
      ∀ E : BoundaryExcitation k C M, Nonempty (Fusion U E E) := by
  refine ⟨fun ⟨i⟩ E => ⟨fuseVacuumAfter i E⟩, fun h => ?_⟩
  obtain ⟨P⟩ := h (vacuum k C M)
  obtain ⟨φ, -⟩ := Checks.BulkFusion.exists_iso (fuseVacuumBefore U) P (Iso.refl _) (Iso.refl _)
  exact ⟨φ⟩

end TensorCat.BoundaryExcitation
