import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingCylinder
import Canon.Published3.SimplicialSet.MappingCylinder

/-!
# Mapping cylinders of simplicial sets

The official mapping cylinder of `φ : A ⟶ B` is the cylinder on `A` glued to `B` along `φ`.  The
proofs' is a simplicial subset of the product of `B` with the cone on `A`.  It is glued in the same
way, so the two are isomorphic, and the isomorphism respects the maps that belong to a mapping
cylinder and its deformation to the end.

## Main results

* `Published3.Links.MappingCylinder.iso`: the isomorphism.
* `Published3.Links.MappingCylinder.body_iso`, `Published3.Links.MappingCylinder.top_iso`,
  `Published3.Links.MappingCylinder.start_iso`, `Published3.Links.MappingCylinder.push_iso`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace Published3.Links.MappingCylinder

open SSet

variable {A B : SSet.{u}} (φ : A ⟶ B)

/-- At the end `1` the cylinder of the mapping cylinder is glued to the target. -/
private theorem ι₁_body : ι₁ ≫ mappingCylinder_o.body φ = φ ≫ mappingCylinder_o.top φ := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_
  exact Subtype.ext (Prod.ext (cone.eq_tip_of_mem fun i ↦ rfl) rfl)

/-- The mapping cylinder is the union of the cylinder and of the target. -/
private theorem hom_ext {X : SSet.{u}} {a b : (mappingCylinder_o φ : SSet.{u}) ⟶ X}
    (h₁ : mappingCylinder_o.body φ ≫ a = mappingCylinder_o.body φ ≫ b)
    (h₂ : mappingCylinder_o.top φ ≫ a = mappingCylinder_o.top φ ≫ b) : a = b := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨c, y⟩, hc⟩ ↦ ?_
  by_cases h : stdSimplex.asOrderHom (ConeSimplex.height c) 0 = 0
  · have e : (mappingCylinder_o.body φ).app m (ConeSimplex.below c h, ConeSimplex.height c) =
        ⟨⟨c, y⟩, hc⟩ := Subtype.ext (Prod.ext rfl (hc h))
    rw [← e]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m) _
  · have e : (mappingCylinder_o.top φ).app m y = ⟨⟨c, y⟩, hc⟩ :=
      Subtype.ext (Prod.ext (cone.eq_tip_of_mem fun i ↦ le_antisymm (Fin.le_last _)
        ((Fin.one_le_of_ne_zero h).trans
          ((stdSimplex.asOrderHom _).monotone (Fin.zero_le i)))).symm rfl)
    rw [← e]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂ m) _

/-- The mapping cylinder of the proofs is glued from the cylinder and the target. -/
theorem isPushout : IsPushout ι₁ φ (mappingCylinder_o.body φ) (mappingCylinder_o.top φ) := by
  refine ⟨⟨ι₁_body φ⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s ↦ (ρ_ _).inv ≫
    mappingCylinder_o.desc ((ρ_ _).hom ≫ s.inl) ((ρ_ _).hom ≫ s.inr) (by simp [s.condition]))
    (fun s ↦ ?_) (fun s ↦ ?_) fun s m h₁ h₂ ↦ hom_ext φ (h₁.trans (Eq.symm ?_))
      (h₂.trans (Eq.symm ?_))⟩⟩
  all_goals
    rw [rightUnitor_inv_naturality_assoc]
    first
    | rw [mappingCylinder_o.body_desc, Iso.inv_hom_id_assoc]
    | rw [mappingCylinder_o.top_desc, Iso.inv_hom_id_assoc]

/-- **The mapping cylinders agree**: the isomorphism that respects the cylinder on the source and
the target. -/
noncomputable def iso : SimplicialMappingCylinder φ ≅ (mappingCylinder_o φ : SSet.{u}) :=
  (IsPushout.of_hasPushout (ι₁ : A ⟶ A ⊗ Δ[1]) φ).isoIsPushout _ _ (isPushout φ)

/-- The cylinders in the mapping cylinders agree. -/
theorem body_iso : SimplicialMappingCylinder.body φ ≫ (iso φ).hom = mappingCylinder_o.body φ :=
  IsPushout.inl_isoIsPushout_hom ..

/-- The ends of the mapping cylinders agree. -/
theorem top_iso : SimplicialMappingCylinder.top φ ≫ (iso φ).hom = mappingCylinder_o.top φ :=
  IsPushout.inr_isoIsPushout_hom ..

/-- The starts of the mapping cylinders agree. -/
theorem start_iso : SimplicialMappingCylinder.start φ ≫ (iso φ).hom = mappingCylinder_o.start φ :=
  (Category.assoc _ _ _).trans (congrArg (ι₀ ≫ ·) (body_iso φ))

/-- The deformations of the mapping cylinders to their ends agree. -/
theorem push_iso : (SimplicialMappingCylinder.push φ).h ≫ (iso φ).hom =
    (iso φ).hom ▷ Δ[1] ≫ mappingCylinder_o.push φ := by
  have h₁ : mappingCylinder_o.body φ ▷ Δ[1] ≫ mappingCylinder_o.push φ =
      (α_ A Δ[1] Δ[1]).hom ≫ A ◁ HigherCat.intervalMax ≫ mappingCylinder_o.body φ := rfl
  have h₂ : mappingCylinder_o.top φ ▷ Δ[1] ≫ mappingCylinder_o.push φ =
      fst _ _ ≫ mappingCylinder_o.top φ := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact Subtype.ext (Prod.ext (cone.eq_tip_of_mem fun i ↦ sup_eq_left.2 (Fin.le_last _)) rfl)
  refine (SimplicialMappingCylinder.isPushout_whiskerRight φ).hom_ext ?_ ?_
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (iso φ).hom)
      ((SimplicialMappingCylinder.isPushout_whiskerRight φ).inl_desc _ _ _))).trans ?_
    rw [← comp_whiskerRight_assoc, body_iso, h₁, Category.assoc, Category.assoc, body_iso]
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (iso φ).hom)
      ((SimplicialMappingCylinder.isPushout_whiskerRight φ).inr_desc _ _ _))).trans ?_
    rw [← comp_whiskerRight_assoc, top_iso, h₂, Category.assoc, top_iso]

end Published3.Links.MappingCylinder
