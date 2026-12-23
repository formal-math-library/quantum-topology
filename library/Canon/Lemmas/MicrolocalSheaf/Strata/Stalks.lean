import Canon.Lemmas.MicrolocalSheaf.Assembly.Classes
import Canon.Lemmas.MicrolocalSheaf.Strata.Sheaves
import Canon.Lemmas.Topology.Sheaves.Frame

/-!
# Stalks of the sheaves on a stratum

The sheaves on a connected stratum have isomorphic stalks at its points. So such a sheaf is zero
when one of these stalks is.

## Main results

* `MicrolocalSheaf.isZero_of_isZero_moduleStalk`: a sheaf on a connected stratum with one zero stalk
  is zero.
* `MicrolocalSheaf.hasBoundedStalks_iff`: bounded stalks are bounded cohomology.
-/

universe w u

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

/-- The stalks of a locally constant sheaf on a connected space are isomorphic. -/
theorem TopCat.Sheaf.IsLocallyConstant.nonempty_stalk_equiv {k : Type u} [Field k] {X : TopCat.{u}}
    [PreconnectedSpace X] {F : X.Sheaf (ModuleCat.{u} k)} (hF : F.IsLocallyConstant) (x y : X) :
    Nonempty (F.presheaf.stalk x ≃ₗ[k] F.presheaf.stalk y) :=
  have : Std.Symm fun x y : X ↦ Nonempty (F.presheaf.stalk x ≃ₗ[k] F.presheaf.stalk y) :=
    ⟨fun _ _ ⟨e⟩ ↦ ⟨e.symm⟩⟩
  PreconnectedSpace.induction₂
    (fun x y : X ↦ Nonempty (F.presheaf.stalk x ≃ₗ[k] F.presheaf.stalk y)) (fun x ↦ by
      obtain ⟨U, hx, hU⟩ := hF x
      obtain ⟨φ⟩ := nonempty_frame_of_isConstant F U hU
      filter_upwards [U.isOpen.mem_nhds hx] with y hy
      exact ⟨(φ.equiv x hx).symm.trans (φ.equiv y hy)⟩)
    ⟨fun _ _ _ ⟨e⟩ ⟨e'⟩ ↦ ⟨e.trans e'⟩⟩ x y

/-- A zero sheaf is locally constant. -/
theorem TopCat.Sheaf.isLocallyConstant_of_isZero {k : Type u} [Field k] {X : TopCat.{u}}
    {F : X.Sheaf (ModuleCat.{u} k)} (hF : IsZero F) : F.IsLocallyConstant := fun x ↦
  ⟨⊤, Set.mem_univ x, have := isConstant_sheafRestrict_constantSheaf (⊤ : Opens X) (.of k PUnit)
    Sheaf.isConstant_congr _ ((⊤ : Opens X).sheafRestrict.mapIso
      (((constantSheaf _ (ModuleCat.{u} k)).map_isZero
        (ModuleCat.isZero_of_subsingleton (.of k PUnit))).iso hF))⟩

namespace MicrolocalSheaf

variable {k : Type u} [Field k] {X : TopCat.{u}}

instance (S : Set X) : (stratumSheaves k S).IsClosedUnderIsomorphisms where
  of_iso e h := ⟨fun x hx ↦ (h.1 x hx).of_iso ((moduleStalk k x).mapIso e.symm),
    (locallyConstant _ k).prop_of_iso
      ((TopCat.Sheaf.pullback _ (subspaceInclusion S)).mapIso e) h.2⟩

instance (S : Set X) : (stratumSheaves k S).ContainsZero where
  exists_zero :=
    have h := (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).map_isZero
      (ModuleCat.isZero_of_subsingleton (.of k PUnit))
    ⟨_, h, fun x _ ↦ (moduleStalk k x).map_isZero h,
      isLocallyConstant_of_isZero ((TopCat.Sheaf.pullback _ (subspaceInclusion S)).map_isZero h)⟩

/-- A sheaf on a connected stratum with one zero stalk is zero. -/
theorem isZero_of_isZero_moduleStalk {S : Set X} (hS : IsPreconnected S)
    {G : TopCat.Sheaf (ModuleCat.{u} k) X} (hG : stratumSheaves k S G) {m : X} (hm : m ∈ S)
    (h : IsZero ((moduleStalk k m).obj G)) : IsZero G := by
  have := isPreconnected_iff_preconnectedSpace.1 hS
  refine isZero_of_isSupportedIn_empty fun x _ ↦ ?_
  by_cases hx : x ∈ S
  · obtain ⟨e⟩ := hG.2.nonempty_stalk_equiv ⟨x, hx⟩ ⟨m, hm⟩
    exact h.of_iso ((pullbackStalkIso (subspaceInclusion S) ⟨x, hx⟩).symm.app G ≪≫ e.toModuleIso ≪≫
      (pullbackStalkIso (subspaceInclusion S) ⟨m, hm⟩).app G)
  · exact hG.1 x hx

/-- An object has bounded stalks if and only if its cohomology is bounded. -/
theorem hasBoundedStalks_iff [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
    (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)) :
    HasBoundedStalks F ↔
      ∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → IsZero ((DerivedCategory.homologyFunctor _ i).obj F) :=
  exists₂_congr fun _ _ ↦ ⟨fun h i hi ↦ isZero_of_isSupportedIn_empty fun x _ ↦ h x i hi,
    fun h x i hi ↦ (moduleStalk k x).map_isZero (h i hi)⟩

end MicrolocalSheaf
