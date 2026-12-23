import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyLifts

/-!
# Categorical equivalences on cores of maps

An equivalence of quasicategories is a homotopy equivalence of cores, as invertible homotopies
restrict to homotopies of cores, and so is composition with it on simplicial sets of maps.

See more: Lurie, *Higher topos theory*, Proposition 1.2.7.3.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {K X Y : SSet.{u}}

/-- An invertible homotopy takes an edge which is an equivalence and an edge of the interval to an
equivalence. -/
theorem Homotopy.IsInvertible.isEquivalenceEdge_app [Quasicategory X] {f g : Y ⟶ X}
    {H : Homotopy f g} (hH : H.IsInvertible) {e : Y _⦋1⦌} (he : IsEquivalenceEdge_o (Edge.mk' e))
    (t : (Δ[1] : SSet.{u}) _⦋1⦌) : IsEquivalenceEdge_o (Edge.mk' (H.h.app _ (e, t))) := by
  let Z := Y ⊗ (Δ[1] : SSet.{u})
  have hh : IsPointwiseInvertible (lift (snd (Δ[1] : SSet.{u}) Y) (fst _ _) ≫ H.h) := fun y ↦ by
    refine isEquivalenceEdge_of_edge_eq (e := H.track y) ?_ (hH y)
    show H.h.app _ ((Edge.id y).edge, stdSimplex.objMk₁ 1) = H.h.app _ (Y.σ 0 y, _)
    rw [Edge.id_edge]
    refine congrArg (H.h.app _) (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
    ext j
    fin_cases j <;> rfl
  let x : Z _⦋2⦌ := (Y.σ 1 e, (Δ[1] : SSet.{u}).σ 0 t)
  have face : ∀ i : Fin 3, X.δ i (H.h.app _ x) =
      H.h.app _ (Y.δ i x.1, (Δ[1] : SSet.{u}).δ i x.2) := fun i ↦
    (NatTrans.naturality_apply H.h _ _).symm
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
    ((Canon.isEquivalenceEdge_triangle (H.h.app _ x) ?_).1 ?_)
  · exact (face 1).trans (congrArg (H.h.app _)
      (Prod.ext (Y.δ_comp_σ_self_apply (i := 1) e)
        ((Δ[1] : SSet.{u}).δ_comp_σ_succ_apply (i := 0) t)))
  · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
      (hh.isEquivalenceEdge_app t (Y.δ 0 e))
    exact ((face 0).trans (congrArg (H.h.app _)
      (Prod.ext (y := ((Y.σ 0 (Y.δ 0 e), t) : Z _⦋1⦌)) (Y.δ_comp_σ_of_le_apply (i := 0)
          (j := 0) le_rfl e)
        ((Δ[1] : SSet.{u}).δ_comp_σ_self_apply (i := 0) t)))).symm
  · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ((face 2).trans (congrArg (H.h.app _)
      (Prod.ext (y := ((e, (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 1 t)) : Z _⦋1⦌))
        (Y.δ_comp_σ_succ_apply (i := 1) e)
        ((Δ[1] : SSet.{u}).δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) t)))).symm ?_
    obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective ((Δ[1] : SSet.{u}).δ 1 t)
    rw [← hj]
    fin_cases j
    · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (isEquivalenceEdge_mk'_app he f)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀.symm _) e).trans
        (congrArg (H.h.app _) (Prod.ext rfl (stdSimplex.objEquiv.injective ?_)))
      ext j
      fin_cases j <;> rfl
    · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (isEquivalenceEdge_mk'_app he g)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁.symm _) e).trans
        (congrArg (H.h.app _) (Prod.ext rfl (stdSimplex.objEquiv.injective ?_)))
      ext j
      fin_cases j <;> rfl

/-- An invertible homotopy restricts to a homotopy of cores. -/
theorem Homotopy.IsInvertible.isHomotopic_coreMap [Quasicategory X] {f g : Y ⟶ X}
    {H : Homotopy f g} (hH : H.IsInvertible) :
    Canon.IsHomotopic (coreMap f) (coreMap g) := by
  have hG : Subcomplex.range ((core Y).ι ▷ Δ[1] ≫ H.h) ≤ X.core := by
    rintro m _ ⟨⟨c, t⟩, rfl⟩ φ
    exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
      (NatTrans.naturality_apply ((core Y).ι ▷ Δ[1] ≫ H.h) φ.op
          ((c, t) : ((core Y : SSet.{u}) ⊗ Δ[1]).obj m))
      (hH.isEquivalenceEdge_app (c.2 φ) _)
  refine Canon.IsHomotopic.of_homotopy (Subcomplex.lift _ hG) ?_ ?_ <;>
  · rw [← cancel_mono (core _).ι, Category.assoc, Subcomplex.lift_ι]
    first | rw [ι₀_comp_assoc, H.h₀] | rw [ι₁_comp_assoc, H.h₁]
    rfl

/-- An equivalence of quasicategories is a weak equivalence of cores. -/
theorem IsCategoricalEquivalence_o.isWeakEquivalence_coreMap [Quasicategory X] [Quasicategory Y]
    {f : X ⟶ Y} (hf : IsCategoricalEquivalence_o f) : Canon.IsWeakEquivalence (coreMap f) := by
  obtain ⟨g, ⟨η, hη⟩, ε, hε⟩ := hf
  refine Canon.IsWeakEquivalence.of_isHomotopic (g := coreMap g) ?_ ?_
  · rw [← coreMap_comp, ← coreMap_id]
    exact hη.isHomotopic_coreMap.symm
  · rw [← coreMap_comp, ← coreMap_id]
    exact hε.isHomotopic_coreMap

/-- Composition with an equivalence of quasicategories is a weak equivalence of the cores of
simplicial sets of maps. -/
theorem isWeakEquivalence_coreMap [Quasicategory X] [Quasicategory Y] {f : X ⟶ Y}
    (hf : IsCategoricalEquivalence_o f) :
    Canon.IsWeakEquivalence (coreMap ((ihom K).map f)) :=
  (hf.ihom K).isWeakEquivalence_coreMap

end SSet
