import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance

/-!
# Colimits on coreflective parts

Let `i : A ⟶ K` have a retraction `r` and a homotopy from `r ≫ i` to the identity which a diagram
on `K` carries to an invertible one. Then the diagram and its restriction to `A` have the same
colimits: colimit cylinders restrict along `i` to colimit cylinders.

## Main results

* `SSet.IsColimitCylinder.precomp_coreflection`

See more: Lurie, *Higher topos theory*, Sections 4.1.1 and 4.3.1.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {A K X : SSet.{u}}

open coconeSpace_o in
/-- A cocone whose restriction along a map with a section is a colimit is one. -/
theorem coconeSpace_o.isColimitCocone_of_reindex_section {i : A ⟶ K} {r : K ⟶ A}
    (hir : i ≫ r = 𝟙 A) {F : A ⟶ X} {η : (coconeSpace_o F) _⦋0⦌}
    (hη : IsColimitCocone_o ((reindex r F).app _ η)) : IsColimitCocone_o η := by
  intro m φ hφ
  obtain ⟨τ, hτ⟩ := hη m (φ ≫ reindex r F) (congrArg ((reindex r F).app _) hφ)
  refine ⟨ofCylinder (τ ≫ apex _) ((i ▷ _) ▷ Δ[1] ≫ cylinderOf τ)
    (by rw [ι₀_comp_assoc, ι₀_cylinderOf, CartesianMonoidalCategory.whiskerRight_fst_assoc,
      reassoc_of% hir])
    (by rw [ι₁_comp_assoc, ι₁_cylinderOf, CartesianMonoidalCategory.whiskerRight_snd_assoc]),
    hom_ext_cylinderOf ?_ ?_⟩
  · rw [Category.assoc, ofCylinder_apex, ← Category.assoc, hτ]
    rfl
  · rw [cylinderOf_comp, cylinderOf_ofCylinder, ← comp_whiskerRight_assoc, whisker_exchange,
      comp_whiskerRight_assoc, ← cylinderOf_comp, hτ, cylinderOf_reindex,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight, hir, id_whiskerRight, id_whiskerRight,
      Category.id_comp]

variable [Quasicategory X] {k : K ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}

/-- A colimit cylinder restricts to one on a part with a retraction whose homotopy to the
identity the diagram inverts. -/
theorem IsColimitCylinder.precomp_coreflection (hk : IsColimitCylinder k z) {i : A ⟶ K}
    {r : K ⟶ A} (hir : i ≫ r = 𝟙 A) (H : Homotopy (r ≫ i) (𝟙 K))
    (hH : ∀ x, IsEquivalenceEdge_o (Edge.mk' ((ι₀ ≫ k).app (op ⦋1⦌) (H.track x).edge))) :
    IsColimitCylinder (i ▷ Δ[1] ≫ k) z := by
  obtain ⟨G, hG, -⟩ := hk.exists_homotopy
  have k₁ : ι₁ ≫ k = const z := by rw [← hG]; exact G.h₁
  let D : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ K ⊗ Δ[1] :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ H.h) (fst _ _ ≫ snd _ _)
  let L : Homotopy ((r ≫ i) ▷ Δ[1] ≫ k) k := Homotopy.ofCylinder (D ≫ k)
    (by
      rw [← Category.assoc]
      refine congrArg (· ≫ k) (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ ↦
        Prod.ext ?_ rfl)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ m) x)
    (by
      rw [← Category.assoc]
      refine (congrArg (· ≫ k) (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ ↦
        Prod.ext ?_ rfl)).trans (Category.id_comp k)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ m) x)
  have hconst : ∀ e : K _⦋1⦌, (const z : K ⟶ X).app (op ⦋1⦌) e = X.σ 0 z := fun _ ↦
    congrArg (fun θ ↦ X.map θ z) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  have hend : ι₁ ▷ Δ[1] ≫ L.h = snd _ _ ≫ yonedaEquiv.symm (Edge.id z).edge := by
    have e : ι₁ ▷ Δ[1] ≫ D = H.h ≫ ι₁ :=
      SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
    show ι₁ ▷ Δ[1] ≫ D ≫ k = _
    rw [reassoc_of% e, k₁, comp_const]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    show X.map _ z = X.map (stdSimplex.objEquiv p.2).op (X.map _ z)
    rw [← Functor.map_comp_apply]
    exact congrArg (fun θ ↦ X.map θ z) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  have hL : L.IsInvertible := fun ⟨x, s⟩ ↦ by
    have track : ∀ j : Fin 2, s = stdSimplex.obj₀Equiv.symm j →
        (L.track (x, s)).edge = k.app (op ⦋1⦌) ((H.track x).edge, stdSimplex.objEquiv.symm
          (SimplexCategory.const ⦋1⦌ ⦋1⦌ j)) := by
      rintro j rfl
      exact congrArg (k.app (op ⦋1⦌)) (Prod.ext rfl (stdSimplex.ext _ _ fun _ ↦ rfl))
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · refine isEquivalenceEdge_of_edge_eq ((track 0 rfl).trans ?_).symm (hH x)
      exact congrArg (k.app _) (Prod.ext rfl (stdSimplex.ext _ _ fun _ ↦ rfl))
    · refine isEquivalenceEdge_of_edge_eq ((track 1 rfl).trans ?_).symm (isEquivalenceEdge_σ z)
      refine Eq.trans (congrArg (k.app _) (Prod.ext rfl (stdSimplex.ext _ _ fun _ ↦ rfl))) ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app k₁ (op ⦋1⦌)) (H.track x).edge).trans
        (hconst _)
  have h := (iff_of_homotopy L hL (Edge.id z)
    (isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (Edge.id_edge z).symm (isEquivalenceEdge_σ z))
    hend).2 hk
  obtain ⟨G', hG', hη⟩ := h.exists_homotopy
  let F := i ≫ ι₀ ≫ k
  let G₀ : Homotopy F (const z) := Homotopy.ofCylinder (i ▷ Δ[1] ≫ k) (ι₀_comp_assoc _ _)
    (by rw [ι₁_comp_assoc, k₁, comp_const])
  refine ⟨F, G₀, rfl, coconeSpace_o.isColimitCocone_of_reindex_section hir
    ((isColimitCocone_congr (η := coconeSpace_o.ofHomotopy G')
      (η' := (coconeSpace_o.reindex r F).app _ (coconeSpace_o.ofHomotopy G₀)) ?_ rfl ?_).1 hη)⟩
  · show ι₀ ≫ (r ≫ i) ▷ Δ[1] ≫ k = r ≫ i ≫ ι₀ ≫ k
    rw [ι₀_comp_assoc, Category.assoc]
  · show fst _ _ ▷ Δ[1] ≫ G'.h = (r ▷ _) ▷ Δ[1] ≫ fst _ _ ▷ Δ[1] ≫ i ▷ Δ[1] ≫ k
    rw [hG']
    exact SSet.hom_ext fun _ ↦ rfl

end SSet
