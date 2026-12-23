import Canon.Lemmas.CategoryTheory.Bicategory.UniversalCounit
import Canon.Lemmas.InfinityCat.FreeLinear.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.UniversalArrowsOfOpposite
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilyAdjoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.TrianglesBefore

/-!
# Right adjoints by universal arrows to the opposite

An arrow `f` of a simplicial infinity-category with the Segal condition has a right adjoint if the
identity of its end has a universal morphism from a composite with `f` that stays universal under
composition with `f`.

## Main results

* `Supplements.hasRightAdjointArrow_of_isUniversalArrow_before`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat Bicategory SSet
open SSet.Truncated (HomotopyCategory)

namespace Supplements

open FamilyBicat

variable {Φ : SimplicialObject SSet.{u}} {f : Φ _⦋1⦌ _⦋0⦌} (hΦ : IsSegalFamily Φ)

include hΦ in
/-- **A universal arrow at the identity** of the end of `f` that stays universal under composition
with `f` gives a right adjoint of `f`. -/
theorem hasRightAdjointArrow_of_isUniversalArrow_before
    {x : (arrowsBetween Φ ((Φ.δ 0).app _ f) ((Φ.δ 0).app _ f) : SSet.{u}) _⦋0⦌}
    {y : (arrowsBetween Φ ((Φ.δ 1).app _ f) ((Φ.δ 0).app _ f) : SSet.{u}) _⦋0⦌}
    {t : (trianglesBefore Φ ((Φ.δ 0).app _ f) f : SSet.{u}) _⦋0⦌}
    {t' : (trianglesBefore Φ ((Φ.δ 1).app _ f) f : SSet.{u}) _⦋0⦌}
    (hx : x.1 = (Φ.σ 0).app _ ((Φ.δ 0).app _ f))
    {e : Edge ((composeBefore Φ _ f).app _ t) x} {e' : Edge ((composeBefore Φ _ f).app _ t') y}
    (he : IsUniversalArrow (d := opObjEquiv.symm t) (opFunctor.map (composeBefore Φ _ f))
      (opEdge e))
    (he' : IsUniversalArrow (d := opObjEquiv.symm t') (opFunctor.map (composeBefore Φ _ f))
      (opEdge e'))
    (h : IsWhiskeringBefore f e.edge.1 t.1 e'.edge.1 t'.1) : HasRightAdjointArrow f := by
  obtain ⟨E, w, hE₂, hE₀, hE₁, hEw, hw₀, hw₁⟩ := h
  have h₀ : HasSides ((Φ.δ 0).app _ w) ((firstEdgeBefore _ f).app _ t) (selfArrow f)
      ((composeBefore Φ _ f).app _ t) := hw₀ ▸ hasSides_trianglesBefore t
  have h₁ : HasSides ((Φ.δ 1).app _ w) ((firstEdgeBefore _ f).app _ t') (selfArrow f)
      ((composeBefore Φ _ f).app _ t') := hw₁ ▸ hasSides_trianglesBefore t'
  have face (i i' : Fin 4) (j j' : Fin 3) (h : SimplexCategory.δ j ≫ SimplexCategory.δ i =
      SimplexCategory.δ j' ≫ SimplexCategory.δ i') :
      (Φ.δ j).app _ ((Φ.δ i).app _ w) = (Φ.δ j').app _ ((Φ.δ i').app _ w) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Φ.map_comp _ _) _) w).symm.trans
      ((congrArg (fun θ => (Φ.map (Quiver.Hom.op θ)).app _ w) h).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (Φ.map_comp _ _) _) w))
  have end' (i : Fin 3) (j : Fin 2) : (Φ.δ i).app _ ((Φ _⦋2⦌).δ j E) =
      (Φ _⦋1⦌).δ j ((Φ.δ i).app _ E) := SSet.δ_naturality_apply _ _ _
  have hf : (Φ.δ 2).app _ ((Φ.δ 2).app _ w) = f :=
    (congrArg ((Φ.δ 2).app _) hEw.symm).trans ((end' 2 1).trans ((congrArg _ hE₂).trans
      (SSet.Edge.id f).src_eq))
  have h₂ : HasSides ((Φ.δ 2).app _ w) (selfArrow f) ((composeBefore Φ _ f).app _ t)
      ((composeBefore Φ _ f).app _ t') :=
    ⟨hf, (face 2 0 0 1 (by decide)).trans h₀.long, (face 2 1 1 1 (by decide)).trans h₁.long⟩
  have h₃ : HasSides ((Φ.δ 3).app _ w) (selfArrow f) ((firstEdgeBefore _ f).app _ t)
      ((firstEdgeBefore _ f).app _ t') :=
    ⟨(face 3 2 2 2 (by decide)).trans hf, (face 3 0 0 2 (by decide)).trans h₀.first,
      (face 3 1 1 2 (by decide)).trans h₁.first⟩
  have hS : HasSides ((Φ _⦋2⦌).δ 0 E) (selfArrow f) x y :=
    ⟨(end' 2 0).trans ((congrArg _ hE₂).trans (SSet.Edge.id f).tgt_eq),
      (end' 0 0).trans ((congrArg _ hE₀).trans (congrArg Subtype.val e.tgt_eq)),
      (end' 1 0).trans ((congrArg _ hE₁).trans (congrArg Subtype.val e'.tgt_eq))⟩
  have hE := sideIso_naturality (hΦ := hΦ) h₂ hS (SSet.Edge.mk E hEw rfl)
    (SSet.Edge.id (selfArrow f)) e e' hE₂ hE₀ hE₁
  have := hΦ.isIsofibration_ends.2.2.1
  have hq (a b : Φ _⦋0⦌ _⦋0⦌) : SSet.Quasicategory (arrowsBetween Φ a b : SSet.{u}) :=
    quasicategory_fibre (segalFamilyEnds Φ) _
  have hq' (a : Φ _⦋0⦌ _⦋0⦌) : SSet.Quasicategory (trianglesBefore Φ a f : SSet.{u}) :=
    InfinityCat.quasicategory_of_rlp (hΦ.rlp_firstEdgeBefore a f)
  have deg {m : ℕ} {θ : ⦋m⦌ ⟶ ⦋2⦌} {θ' : ⦋m⦌ ⟶ ⦋1⦌} (h : θ ≫ SimplexCategory.σ 0 = θ') :
      (Φ.map θ.op).app _ ((Φ.σ 0).app _ f) = (Φ.map θ'.op).app _ f :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Φ.map_comp _ _) _) f).symm.trans
      (congrArg (fun θ => (Φ.map (Quiver.Hom.op θ)).app _ f) h)
  let R : (trianglesBefore Φ ((Φ.δ 1).app _ f) f : SSet.{u}) _⦋0⦌ :=
    ⟨(Φ.σ 0).app _ f, (vertex_mem_fibre_iff _ _ _).2 (Prod.ext
      (deg (θ := SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (by decide))
      ((deg (θ' := 𝟙 _) (by decide)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (Φ.map_id _) _) f)))⟩
  have hR : ((firstEdgeBefore _ f).app _ R).1 = (Φ.σ 0).app _ ((Φ.δ 1).app _ f) :=
    (deg (θ := SimplexCategory.δ 2) (θ' := SimplexCategory.σ 0 ≫ SimplexCategory.δ 1)
      (by decide)).trans (ConcreteCategory.congr_hom (NatTrans.congr_app (Φ.map_comp _ _) _) f)
  refine (hasRightAdjointArrow_iff hΦ (selfArrow f)).2 ⟨arrow hΦ ((firstEdgeBefore _ f).app _ t),
    nonempty_adjunction_of_couniversal (eqToIso (arrow_eq_id hx)) (eqToIso (arrow_eq_id hR))
      (sideIso hΦ h₃) (sideIso hΦ h₁) (sideIso hΦ h₀) (sideIso hΦ h₂) (sideIso hΦ hS)
      (sideIso hΦ (hasSides_trianglesBefore R)) (sideIso_associator h₃ h₁ h₀ h₂)
      (e := cell hΦ e) (e' := cell hΦ e') ?_ (fun β hβ => ?_) fun U => ?_⟩
  · rw [← hE, cell_id, Bicategory.id_whiskerRight, Category.id_comp]
  · have hL := HigherFusion.Pants.isEquivalence_hoFunctor_map
      (hΦ.rlp_firstEdgeBefore ((Φ.δ 0).app _ f) f)
    let L := (SSet.hoFunctor.map (firstEdgeBefore ((Φ.δ 0).app _ f) f)).toFunctor
    have : L.Full := hL.full
    obtain ⟨φ, hφ⟩ := L.map_surjective (X := SSet.hoObj t) (Y := SSet.hoObj t) β
    obtain ⟨v, rfl⟩ := TwoCells.exists_homMk_eq φ
    have hv : cell hΦ (v.map (firstEdgeBefore _ f)) = β := hφ
    rw [← hv, sideIso_trianglesBefore hΦ h₀ h₀ hw₀ hw₀ v, Iso.inv_hom_id_assoc] at hβ
    have := he.homMk_eq_of_comp (g₁ := v) (g₂ := SSet.Edge.id t) (hβ.trans
      ((Category.id_comp _).symm.trans (congrArg (· ≫ cell hΦ e) (by
        rw [SSet.Edge.map_id]
        exact (HomotopyCategory.homMk_id _).symm))))
    rw [← hφ, this]
    exact (congrArg L.map (HomotopyCategory.homMk_id _)).trans (L.map_id _)
  · obtain ⟨u, rfl⟩ : ∃ u, cell hΦ u = U := TwoCells.exists_homMk_eq
      (E := (arrowsBetween Φ ((Φ.δ 1).app _ f) ((Φ.δ 0).app _ f) : SSet.{u})) U
    obtain ⟨v, hv⟩ := he'.exists_homMk_comp (y := R) u
    refine ⟨cell hΦ (v.map (firstEdgeBefore _ f)), ?_⟩
    rw [sideIso_trianglesBefore hΦ (hasSides_trianglesBefore R) h₁ rfl hw₁ v,
      Iso.inv_hom_id_assoc]
    exact hv

end Supplements
