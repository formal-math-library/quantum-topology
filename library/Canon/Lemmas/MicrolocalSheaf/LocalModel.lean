/-
Locally bounded objects are bounded over compact sets and then given by bounded below complexes of
injective sheaves.
-/
import Canon.Lemmas.MicrolocalSheaf.Assembly.Classes
import Canon.Lemmas.MicrolocalSheaf.Estimates.ModelSpace
import Canon.Lemmas.MicrolocalSheaf.Manifold.LocallyBounded

/-!
# Local models of locally bounded objects

Over a compact set the cohomology stalks of a locally bounded object live in a finite range of
degrees, so its inverse images along maps into the compact set have bounded stalks. An object with
bounded stalks is in the bounded below derived category, hence is a bounded below complex of
injective sheaves, to whose sections the estimates on cohomological systems apply.

## Main results

* `MicrolocalSheaf.hasBoundedStalks_derivedInverseImage`.
* `MicrolocalSheaf.exists_injective_model`.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace
open TopCat.Sheaf.Microlocal

noncomputable section

namespace MicrolocalSheaf

variable {k : Type u} [Ring k] {X Y : TopCat.{u}}
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) Y)]

/-- Near a compact set the cohomology stalks of a locally bounded object live in a finite range of
degrees. -/
theorem IsLocallyBounded.exists_bounds_of_isCompact
    {F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)} (h : IsLocallyBounded F) {K : Set X}
    (hK : IsCompact K) :
    ∃ U : Opens X, K ⊆ U ∧ ∃ a b : ℤ, ∀ y ∈ U, ∀ i, (i < a ∨ b < i) →
      IsZero (((DerivedCategory.homologyFunctor _ i).obj F).presheaf.stalk y) := by
  refine hK.induction_on
    (p := fun s => ∃ U : Opens X, s ⊆ U ∧ ∃ a b : ℤ, ∀ y ∈ U, ∀ i, (i < a ∨ b < i) →
      IsZero (((DerivedCategory.homologyFunctor _ i).obj F).presheaf.stalk y))
    ⟨⊥, Set.empty_subset _, 0, 0, fun y hy => absurd hy (Set.notMem_empty y)⟩
    (fun _ _ hst ⟨U, hU, hab⟩ => ⟨U, hst.trans hU, hab⟩) ?_ fun x _ => ?_
  · rintro s t ⟨U, hU, a, b, hab⟩ ⟨V, hV, a', b', hab'⟩
    exact ⟨U ⊔ V, Set.union_subset_union hU hV, min a a', max b b', fun y hy i hi =>
      hy.elim (fun hy => hab y hy i (by omega)) fun hy => hab' y hy i (by omega)⟩
  · obtain ⟨U, hU, a, b, hab⟩ := h x
    exact ⟨interior U, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hU),
      ⟨interior U, isOpen_interior⟩, subset_rfl, a, b, fun y hy => hab y (interior_subset hy)⟩

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

/-- The inverse image of a locally bounded object along a map into a compact set has bounded
stalks. -/
theorem hasBoundedStalks_derivedInverseImage (f : X ⟶ Y)
    {F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) Y)} (h : IsLocallyBounded F) {K : Set Y}
    (hK : IsCompact K) (hf : Set.range f ⊆ K) :
    HasBoundedStalks ((derivedInverseImage k f).obj F) := by
  obtain ⟨U, hKU, a, b, hab⟩ := h.exists_bounds_of_isCompact hK
  exact ⟨a, b, fun x i hi => (hab (f x) (hKU (hf ⟨x, rfl⟩)) i hi).of_iso
    ((moduleStalk k x).mapIso
      (((TopCat.Sheaf.pullback (ModuleCat.{u} k) f).mapDerivedHomologyIso i).app F) ≪≫
        (pullbackStalkIso f x).app _)⟩

/-- An object with stalks of cohomology bounded below is in the bounded below derived category. -/
theorem isGE_of_forall_isZero_stalk (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X))
    {a : ℤ} (h : ∀ (x : X), ∀ i < a,
      IsZero (((DerivedCategory.homologyFunctor _ i).obj F).presheaf.stalk x)) : F.IsGE a := by
  rw [DerivedCategory.isGE_iff]
  intro i hi
  rw [IsZero.iff_id_eq_zero]
  have : IsIso (0 : (DerivedCategory.homologyFunctor _ i).obj F ⟶
      (DerivedCategory.homologyFunctor _ i).obj F) := by
    rw [TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]
    exact fun x => ⟨0, (h x i hi).eq_of_src _ _, (h x i hi).eq_of_src _ _⟩
  rw [← IsIso.hom_inv_id (0 : (DerivedCategory.homologyFunctor _ i).obj F ⟶
    (DerivedCategory.homologyFunctor _ i).obj F), zero_comp]

/-- An object with bounded stalks is a bounded below complex of injective sheaves. -/
theorem exists_injective_model {F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)}
    (h : HasBoundedStalks F) :
    ∃ (J : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) X) ℤ) (m : ℤ),
      (∀ i < m, IsZero (J.X i)) ∧ (∀ i, Injective (J.X i)) ∧ J.IsKInjective ∧
        Nonempty (DerivedCategory.Q.obj J ≅ F) := by
  obtain ⟨a, b, hab⟩ := h
  exact exists_injective_complex
    ⟨F, a, isGE_of_forall_isZero_stalk F fun x i hi => hab x i (Or.inl hi)⟩

end MicrolocalSheaf
