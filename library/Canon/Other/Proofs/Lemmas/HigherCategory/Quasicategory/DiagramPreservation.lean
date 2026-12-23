import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitLifting
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitPreservation
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalExtension

/-!
# Maps preserving the colimits of one diagram

A map preserves the colimits of a diagram when it sends every colimit cylinder under it to one.
This depends on the diagram and on the map only up to invertible homotopy, and holds as soon as
one colimit of the diagram is preserved.

## Main results

* `SSet.PreservesColimitOf.congr_map`
* `SSet.PreservesColimitOf.congr_diagram`
* `SSet.PreservesColimitOf.isColimitCocone_map`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {K X Y W : SSet.{u}} {g : X ⟶ Y} {d : K ⟶ X}

/-- A map preserves the colimits of a diagram if it sends colimit cylinders under it to colimit
cylinders. -/
def PreservesColimitOf (g : X ⟶ Y) (d : K ⟶ X) : Prop :=
  ∀ (k : K ⊗ Δ[1] ⟶ X) (z : X _⦋0⦌), ι₀ ≫ k = d → IsColimitCylinder k z →
    IsColimitCylinder (k ≫ g) (g.app _ z)

/-- A cocone is that of a homotopy to the constant diagram at its cone point. -/
theorem coconeSpace_o.exists_ofHomotopy_eq (η : CoconeSimplex d (op ⦋0⦌)) :
    ∃ H : Homotopy d (const η.apex), coconeSpace_o.ofHomotopy H = η := by
  let t : K ⟶ K ⊗ Δ[0] := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  have ht : fst K Δ[0] ≫ t = 𝟙 _ := CartesianMonoidalCategory.hom_ext _ _
    (by simp [t]) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨Homotopy.ofCylinder (t ▷ Δ[1] ≫ η.hom) ?_ ?_, CoconeSimplex.ext rfl ?_⟩
  · rw [ι₀_comp_assoc, η.hom_zero, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  · rw [ι₁_comp_assoc, η.hom_one, CartesianMonoidalCategory.lift_snd_assoc, yonedaEquiv_symm_zero,
      comp_const]
  · show fst _ _ ▷ Δ[1] ≫ t ▷ Δ[1] ≫ η.hom = η.hom
    rw [← comp_whiskerRight_assoc, ht, id_whiskerRight, Category.id_comp]

/-- Equivalent maps send a cylinder to colimit cylinders at the same time. -/
theorem IsColimitCylinder.comp_iff_of_equivalent [Quasicategory Y] {g' : X ⟶ Y}
    {k : K ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌} (hk : ι₁ ≫ k = const z) (h : AreEquivalentMaps g g') :
    IsColimitCylinder (k ≫ g) (g.app _ z) ↔ IsColimitCylinder (k ≫ g') (g'.app _ z) :=
  IsColimitCylinder.comp_iff_of_areEquivalentMaps
    (fun H hH _ η ↦ isColimitCocone_map_iff_of_homotopy H hH η)
    ⟨_, Homotopy.ofCylinder k rfl hk, rfl⟩ h

namespace PreservesColimitOf

/-- A map preserving the colimits of a diagram sends its colimit cocones to colimit cocones. -/
theorem isColimitCocone_map (h : PreservesColimitOf g d) {η : (coconeSpace_o d) _⦋0⦌}
    (hη : IsColimitCocone_o η) : IsColimitCocone_o ((coconeSpace_o.map d g).app _ η) := by
  obtain ⟨H, hH⟩ := coconeSpace_o.exists_ofHomotopy_eq η
  rw [← hH] at hη ⊢
  exact (isColimitCylinder_comp_iff H g).1
    (h H.h _ H.h₀ ((isColimitCylinder_iff H).2 hη))

/-- A composite preserves colimits which its parts do. -/
theorem comp {h : Y ⟶ W} (hg : PreservesColimitOf g d) (hh : PreservesColimitOf h (d ≫ g)) :
    PreservesColimitOf (g ≫ h) d := fun k z hk hc ↦ by
  have := hh (k ≫ g) _ (by rw [← Category.assoc, hk]) (hg k z hk hc)
  rwa [Category.assoc] at this

variable [Quasicategory X] [Quasicategory Y]

omit [Quasicategory X] in
/-- Equivalent maps preserve the same colimits. -/
theorem congr_map {g' : X ⟶ Y} (h : PreservesColimitOf g d) (hg : AreEquivalentMaps g g') :
    PreservesColimitOf g' d := fun k z hk hc ↦ by
  obtain ⟨H, e, -⟩ := hc.exists_homotopy
  exact (IsColimitCylinder.comp_iff_of_equivalent (by rw [← e]; exact H.h₁) hg).1 (h k z hk hc)

/-- Equivalent diagrams have their colimits preserved by the same maps. -/
theorem congr_diagram {d' : K ⟶ X} (h : PreservesColimitOf g d) (hd : AreEquivalentMaps d d') :
    PreservesColimitOf g d' := fun k z hk hc ↦ by
  obtain ⟨μ, hμ⟩ := hd.exists_homotopy
  obtain ⟨H, hH, -⟩ := hc.exists_homotopy
  obtain ⟨k', z', hk₀, -, L, e, hL, he, hLe⟩ := exists_cylinder_of_homotopy
    (isCategoricalEquivalence_of_isIso (𝟙 X)).hasHomotopyLifts d (by rw [← hH]; exact H.h₁)
    (Homotopy.ofCylinder μ.h (μ.h₀.trans (Category.comp_id _).symm) (μ.h₁.trans hk.symm))
    fun x ↦ isEquivalenceEdge_of_edge_eq (e := μ.track x) rfl (hμ x)
  let L' : Homotopy k' k := Homotopy.ofCylinder L.h (L.h₀.trans (Category.comp_id _)) L.h₁
  have hL' : L'.IsInvertible := fun x ↦ isEquivalenceEdge_of_edge_eq rfl (hL x)
  let e' : Edge z' z := Edge.ofEq e rfl rfl
  have he' : IsEquivalenceEdge_o e' := isEquivalenceEdge_of_edge_eq rfl he
  have hc' := (IsColimitCylinder.iff_of_homotopy L' hL' e' he' hLe).2 hc
  refine (IsColimitCylinder.iff_of_homotopy (Homotopy.ofCylinder (L'.h ≫ g) (L'.h₀_assoc g)
    (L'.h₁_assoc g)) (fun x ↦ isEquivalenceEdge_of_edge_eq rfl ((hL'.postcomp g) x)) (e'.map g)
    (he'.map fun I ↦ I.map g) ?_).1 (h k' z' hk₀ hc')
  show ι₁ ▷ Δ[1] ≫ L.h ≫ g = _
  rw [reassoc_of% hLe, yonedaEquiv_symm_comp]
  rfl

omit [Quasicategory X] in
/-- A map preserves the colimits of a diagram if it preserves one of them. -/
theorem of_isColimitCylinder {k : K ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌} (hk : ι₀ ≫ k = d)
    (hc : IsColimitCylinder k z) (hg : IsColimitCylinder (k ≫ g) (g.app _ z)) :
    PreservesColimitOf g d := fun _ _ hk' hc' ↦
  hc.comp_of_ι₀_eq hc' (hk.trans hk'.symm) g hg

/-- Preservation of colimits is unchanged by an isomorphism of indices. -/
theorem precomp_iso {K' : SSet.{u}} (h : PreservesColimitOf g d) (e : K' ⟶ K) [IsIso e] :
    PreservesColimitOf g (e ≫ d) := fun k z hk hc ↦ by
  obtain ⟨H, hH, -⟩ := hc.exists_homotopy
  let k' := inv e ▷ Δ[1] ≫ k
  have hk₁ : ι₁ ≫ k' = const z := by rw [ι₁_comp_assoc, ← hH, H.h₁, comp_const]
  have hk' : e ▷ Δ[1] ≫ k' = k := by
    rw [← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight, Category.id_comp]
  rw [← hk'] at hc ⊢
  have hr := rightAnodyne.of_isIso e
  rw [IsColimitCylinder.precomp_iff_rightAnodyne hk₁ e hr] at hc
  rw [Category.assoc, IsColimitCylinder.precomp_iff_rightAnodyne
    (by rw [← Category.assoc, hk₁, const_comp]) e hr]
  exact h k' z (by rw [ι₀_comp_assoc, hk, IsIso.inv_hom_id_assoc]) hc

end PreservesColimitOf

end SSet
