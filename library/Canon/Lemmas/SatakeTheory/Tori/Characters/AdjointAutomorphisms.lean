import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Natural automorphisms of a right adjoint

Every automorphism of the unit of a monoidal category is the value of a natural automorphism of the
identity functor, and equivalences keep this property of an object.  If the value of a left adjoint
at `i` has it, then a natural automorphism of the right adjoint `Γ` is given at `m` by an
automorphism of `m`, as soon as endomorphisms of `Γ m` are detected by arrows from `i`.

## Main definitions and results

* `SatakeTheory.HasCentralAutomorphisms`: the property, with
  `SatakeTheory.hasCentralAutomorphisms_unit`.
* `SatakeTheory.HasCentralAutomorphisms.exists_iso_map_eq`: natural automorphisms of right adjoints.
-/

open CategoryTheory MonoidalCategory

namespace SatakeTheory

variable {M V : Type*} [Category* M] [Category* V]

/-- Every automorphism of the object is the value of a natural automorphism of the identity. -/
def HasCentralAutomorphisms (m : M) : Prop :=
  ∀ u : m ≅ m, ∃ s : 𝟭 M ≅ 𝟭 M, s.hom.app m = u.hom

/-- The unit of a monoidal category. -/
theorem hasCentralAutomorphisms_unit [MonoidalCategory M] : HasCentralAutomorphisms (𝟙_ M) :=
  fun u => ⟨NatIso.ofComponents (fun m => (λ_ m).symm ≪≫ whiskerRightIso u m ≪≫ λ_ m)
    fun {m m'} f => by
      change f ≫ (λ_ m').inv ≫ u.hom ▷ m' ≫ (λ_ m').hom =
        ((λ_ m).inv ≫ u.hom ▷ m ≫ (λ_ m).hom) ≫ f
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality]
      simp only [Category.assoc], by simp [unitors_equal, unitors_inv_equal]⟩

/-- Equivalences keep the property. -/
theorem HasCentralAutomorphisms.of_equivalence {m : M} (h : HasCentralAutomorphisms m) (K : M ⥤ V)
    [K.IsEquivalence] {v : V} (e : K.obj m ≅ v) : HasCentralAutomorphisms v := fun u => by
  obtain ⟨s, hs⟩ := h (K.preimageIso (e ≪≫ u ≪≫ e.symm))
  have key {v v' : V} {a b : M} (i : K.obj a ≅ v) (i' : K.obj b ≅ v') (f : v ⟶ v') :
      f ≫ i'.inv ≫ K.map (s.hom.app b) ≫ i'.hom = (i.inv ≫ K.map (s.hom.app a) ≫ i.hom) ≫ f := by
    obtain ⟨g, hg⟩ := K.map_surjective (i.hom ≫ f ≫ i'.inv)
    have h := K.congr_map (s.hom.naturality g)
    simp only [Functor.id_map, Functor.map_comp, hg] at h
    rw [← cancel_epi i.hom, ← cancel_mono i'.inv]
    simpa using h
  refine ⟨NatIso.ofComponents (fun v => (K.objObjPreimageIso v).symm ≪≫ K.mapIso (s.app _) ≪≫
    K.objObjPreimageIso v) fun f => key _ _ f, ?_⟩
  have h := key (K.objObjPreimageIso v) e (𝟙 v)
  rw [Category.id_comp, Category.comp_id] at h
  exact h.symm.trans (by simp [hs])

variable {L : V ⥤ M} {Γ : M ⥤ V} (adj : L ⊣ Γ)

/-- The endomorphism of a value of the left adjoint given by a natural endomorphism of the right
adjoint. -/
def adjointEnd (α : Γ ⟶ Γ) (i : V) : L.obj i ⟶ L.obj i :=
  (adj.homEquiv i _).symm (adj.unit.app i ≫ α.app (L.obj i))

/-- Its composites with arrows. -/
theorem homEquiv_adjointEnd_comp (α : Γ ⟶ Γ) {i : V} {m : M} (f : L.obj i ⟶ m) :
    adj.homEquiv i m (adjointEnd adj α i ≫ f) = adj.homEquiv i m f ≫ α.app m := by
  rw [adj.homEquiv_naturality_right, adjointEnd, Equiv.apply_symm_apply, Category.assoc,
    ← α.naturality, adj.homEquiv_unit, Category.assoc]

include adj in
/-- **Natural automorphisms of a right adjoint** come from automorphisms of the objects. -/
theorem HasCentralAutomorphisms.exists_iso_map_eq (α : Γ ≅ Γ) {i : V}
    (hi : HasCentralAutomorphisms (L.obj i)) {m : M}
    (hm : ∀ f g : Γ.obj m ⟶ Γ.obj m, (∀ e : i ⟶ Γ.obj m, e ≫ f = e ≫ g) → f = g) :
    ∃ w : m ≅ m, Γ.map w.hom = α.hom.app m := by
  obtain ⟨s, hs⟩ := hi
    { hom := adjointEnd adj α.hom i
      inv := adjointEnd adj α.inv i
      hom_inv_id := (adj.homEquiv i _).injective (by
        rw [homEquiv_adjointEnd_comp, adjointEnd, Equiv.apply_symm_apply, Category.assoc,
          Iso.inv_hom_id_app]
        exact (Category.comp_id _).trans (adj.homEquiv_id _).symm)
      inv_hom_id := (adj.homEquiv i _).injective (by
        rw [homEquiv_adjointEnd_comp, adjointEnd, Equiv.apply_symm_apply, Category.assoc,
          Iso.hom_inv_id_app]
        exact (Category.comp_id _).trans (adj.homEquiv_id _).symm) }
  refine ⟨s.app m, hm _ _ fun e => ?_⟩
  obtain ⟨f, rfl⟩ := (adj.homEquiv i m).surjective e
  rw [← adj.homEquiv_naturality_right, ← homEquiv_adjointEnd_comp]
  exact congrArg _ ((s.hom.naturality f).trans (congrArg (· ≫ f) hs))

end SatakeTheory
