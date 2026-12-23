/-
Covering spaces of the complement of a closed subset and their sheaves.
-/
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Topology.SectionSheaf.Covering
import Canon.Lemmas.Topology.SectionSheaf.LocallyConstantHom

/-!
# Covering spaces of the complement of a closed subset

A covering space of the complement of a closed subset `K` is a local homeomorphism to the whole
space, so it generates a sheaf of modules, which is zero on `K`.  If the covering space is simply
connected, then the fundamental group of the complement acts on this sheaf, and maps to a sheaf that
is locally constant off `K` are given by the image of one point.

## Main definitions

* `TopCat.Sheaf.Microlocal.coverMap hp`: the covering space over the whole space.
* `TopCat.Sheaf.Microlocal.coverFibre hp`: the points of its fibres.

## Main results

* `TopCat.Sheaf.Microlocal.bijective_coverMap_hom`
* `TopCat.Sheaf.Microlocal.exists_deck_hom`
-/

universe u

open CategoryTheory Limits TopologicalSpace Topology

noncomputable section

namespace TopCat.Sheaf.Microlocal

variable {M : TopCat.{u}} {K : Set M} {Z : Type u} [TopologicalSpace Z] {p : Z → ↥Kᶜ}

/-- A covering space of the complement of a subset, as a space over the whole space. -/
def coverMap (hp : IsCoveringMap p) : C(Z, M) :=
  ⟨fun z => p z, continuous_subtype_val.comp hp.continuous⟩

/-- It is a local homeomorphism if the subset is closed. -/
theorem isLocalHomeomorph_coverMap (hK : IsClosed K) (hp : IsCoveringMap p) :
    IsLocalHomeomorph (coverMap hp) :=
  hK.isOpen_compl.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp hp.isLocalHomeomorph

/-- The points of a fibre. -/
def coverFibre (hp : IsCoveringMap p) {m : ↥Kᶜ} (z : p ⁻¹' {m}) : coverMap hp ⁻¹' {m.1} :=
  ⟨z, congrArg Subtype.val z.2⟩

/-- They are all the points over the base point. -/
theorem bijective_coverFibre (hp : IsCoveringMap p) (m : ↥Kᶜ) :
    Function.Bijective (coverFibre hp (m := m)) :=
  ⟨fun _ _ h => Subtype.ext (congrArg (fun z => z.1) h), fun z => ⟨⟨z, Subtype.ext z.2⟩, rfl⟩⟩

variable {k : Type u} [Ring k]

/-- The sheaf of a covering space of the complement has zero stalks on the subset. -/
theorem isZero_stalk_coverMap (hK : IsClosed K) (hp : IsCoveringMap p) {x : M} (hx : x ∈ K) :
    IsZero ((moduleStalk k x).obj (sectionSheaf k (coverMap hp))) := by
  have : IsEmpty (coverMap hp ⁻¹' {x}) := ⟨fun z => (p z).2 (by
    rwa [show (p z : M) = x from z.2])⟩
  have := (bijective_sectionGerm (k := k) (isLocalHomeomorph_coverMap hK hp) x).2.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- It is locally constant on the complement. -/
theorem isLocallyConstantOn_coverMap [LocallyConnectedSpace M] (hK : IsClosed K)
    (hp : IsCoveringMap p) : IsLocallyConstantOn (sectionSheaf k (coverMap hp)) Kᶜ :=
  isLocallyConstantOn_sectionSheaf (isLocalHomeomorph_coverMap hK hp)
    (.of_isCoveringMap_subtype hK.isOpen_compl (fun z => (p z).2) hp)

variable [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]

/-- Maps from the sheaf of a simply connected covering space to a locally constant sheaf are given
by the image of one point. -/
theorem bijective_coverMap_hom (hK : IsClosed K) (hp : IsCoveringMap p)
    {A : TopCat.Sheaf (ModuleCat.{u} k) M} (hA : IsLocallyConstantOn A Kᶜ) {m : ↥Kᶜ}
    (z₀ : p ⁻¹' {m}) : Function.Bijective fun φ : sectionSheaf k (coverMap hp) ⟶ A =>
      (moduleStalk k m.1).map φ
        (sectionGerm (isLocalHomeomorph_coverMap hK hp) m.1 (coverFibre hp z₀)) := by
  obtain ⟨z₀, h⟩ := z₀
  obtain rfl : p z₀ = m := h
  exact bijective_sectionSheaf_hom _ hA (fun z => (p z).2) z₀

/-- Monodromy acts on the sheaf of a simply connected covering space. -/
theorem exists_deck_hom (hK : IsClosed K) (hp : IsCoveringMap p) {m : ↥Kᶜ} (z₀ : p ⁻¹' {m})
    (g : FundamentalGroup ↥Kᶜ m) :
    ∃ δ : sectionSheaf k (coverMap hp) ⟶ sectionSheaf k (coverMap hp),
      ∀ h : FundamentalGroup ↥Kᶜ m, (moduleStalk k m.1).map δ
        (sectionGerm (isLocalHomeomorph_coverMap hK hp) m.1 (coverFibre hp (hp.monodromy h z₀))) =
        sectionGerm (isLocalHomeomorph_coverMap hK hp) m.1
          (coverFibre hp (hp.monodromy (h * g) z₀)) := by
  obtain ⟨D, hD, hD₀⟩ := hp.exists_homeomorph_of_simplyConnected hp z₀.1 (hp.monodromy g z₀).1
    (z₀.2.trans (hp.monodromy g z₀).2.symm)
  have hDp (z : Z) : p (D z) = p z := congrFun hD z
  obtain ⟨δ, hδ⟩ := exists_sectionSheaf_hom (k := k) (isLocalHomeomorph_coverMap hK hp)
    (isLocalHomeomorph_coverMap hK hp) D fun z => congrArg Subtype.val (hDp z)
  refine ⟨δ, fun h => (hδ _ _).trans (congrArg _ (Subtype.ext ?_))⟩
  change D (hp.monodromy h z₀) = (hp.monodromy (g.trans h) z₀ : Z)
  rw [hp.map_monodromy hp D.continuous hDp, hp.monodromy_trans_apply]
  exact congrArg (fun z => (hp.monodromy h z).1) (Subtype.ext hD₀)

end TopCat.Sheaf.Microlocal

end
