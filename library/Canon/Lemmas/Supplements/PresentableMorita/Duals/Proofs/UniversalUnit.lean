import Canon.Lemmas.CategoryTheory.Bicategory.UniversalUnit
import Canon.Lemmas.InfinityCat.FreeLinear.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilyAdjoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.TrianglesAfter

/-!
# Right adjoints by universal arrows

An arrow `f` of a simplicial infinity-category with the Segal condition has a right adjoint if the
identity has a universal arrow to composition with `f` that stays universal under composition with
`f`.

## Main results

* `Supplements.hasRightAdjointArrow_of_isUniversalArrow`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat Bicategory
open SSet.Truncated (HomotopyCategory)

namespace Supplements

open FamilyBicat

variable {Φ : SimplicialObject SSet.{u}} {f : Φ _⦋1⦌ _⦋0⦌} (hΦ : IsSegalFamily Φ)

include hΦ in
/-- **A universal arrow at the identity** that stays universal under composition with `f` gives a
right adjoint of `f`. -/
theorem hasRightAdjointArrow_of_isUniversalArrow
    {x : (arrowsBetween Φ ((Φ.δ 1).app _ f) ((Φ.δ 1).app _ f) : SSet.{u}) _⦋0⦌}
    {y : (arrowsBetween Φ ((Φ.δ 1).app _ f) ((Φ.δ 0).app _ f) : SSet.{u}) _⦋0⦌}
    {t : (trianglesAfter Φ f ((Φ.δ 1).app _ f) : SSet.{u}) _⦋0⦌}
    {t' : (trianglesAfter Φ f ((Φ.δ 0).app _ f) : SSet.{u}) _⦋0⦌}
    (hx : x.1 = (Φ.σ 0).app _ ((Φ.δ 1).app _ f))
    {e : SSet.Edge x ((composeAfter Φ f _).app _ t)}
    {e' : SSet.Edge y ((composeAfter Φ f _).app _ t')}
    (he : IsUniversalArrow (composeAfter Φ f _) e) (he' : IsUniversalArrow (composeAfter Φ f _) e')
    (h : IsWhiskering f e.edge.1 t.1 e'.edge.1 t'.1) : HasRightAdjointArrow f := by
  obtain ⟨E, w, hE₂, hE₀, hE₁, hEw, hw₃, hw₂⟩ := h
  have h₃ : HasSides ((Φ.δ 3).app _ w) (selfArrow f) ((lastEdge f _).app _ t)
      ((composeAfter Φ f _).app _ t) := hw₃ ▸ hasSides_trianglesAfter t
  have h₂ : HasSides ((Φ.δ 2).app _ w) (selfArrow f) ((lastEdge f _).app _ t')
      ((composeAfter Φ f _).app _ t') := hw₂ ▸ hasSides_trianglesAfter t'
  have face (i i' : Fin 4) (j j' : Fin 3) (h : SimplexCategory.δ j ≫ SimplexCategory.δ i =
      SimplexCategory.δ j' ≫ SimplexCategory.δ i') :
      (Φ.δ j).app _ ((Φ.δ i).app _ w) = (Φ.δ j').app _ ((Φ.δ i').app _ w) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Φ.map_comp _ _) _) w).symm.trans
      ((congrArg (fun θ => (Φ.map (Quiver.Hom.op θ)).app _ w) h).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (Φ.map_comp _ _) _) w))
  have end' (i : Fin 3) (j : Fin 2) : (Φ.δ i).app _ ((Φ _⦋2⦌).δ j E) =
      (Φ _⦋1⦌).δ j ((Φ.δ i).app _ E) := SSet.δ_naturality_apply _ _ _
  have hf : (Φ.δ 0).app _ ((Φ.δ 1).app _ w) = f :=
    (congrArg ((Φ.δ 0).app _) hEw.symm).trans ((end' 0 0).trans ((congrArg _ hE₀).trans
      (SSet.Edge.id f).tgt_eq))
  have h₁ : HasSides ((Φ.δ 1).app _ w) ((composeAfter Φ f _).app _ t) (selfArrow f)
      ((composeAfter Φ f _).app _ t') :=
    ⟨(face 1 3 2 1 (by decide)).trans h₃.long, hf, (face 1 2 1 1 (by decide)).trans h₂.long⟩
  have h₀ : HasSides ((Φ.δ 0).app _ w) ((lastEdge f _).app _ t) (selfArrow f)
      ((lastEdge f _).app _ t') :=
    ⟨(face 0 3 2 0 (by decide)).trans h₃.second, (face 0 1 0 0 (by decide)).trans hf,
      (face 0 2 1 0 (by decide)).trans h₂.second⟩
  have hS : HasSides ((Φ _⦋2⦌).δ 1 E) x (selfArrow f) y :=
    ⟨(end' 2 1).trans ((congrArg _ hE₂).trans (congrArg Subtype.val e.src_eq)),
      (end' 0 1).trans ((congrArg _ hE₀).trans (SSet.Edge.id f).src_eq),
      (end' 1 1).trans ((congrArg _ hE₁).trans (congrArg Subtype.val e'.src_eq))⟩
  have hE := sideIso_naturality (hΦ := hΦ) hS h₁ (SSet.Edge.mk E rfl hEw) e
    (SSet.Edge.id (selfArrow f)) e' hE₂ hE₀ hE₁
  have := hΦ.isIsofibration_ends.2.2.1
  have hq (a b : Φ _⦋0⦌ _⦋0⦌) : SSet.Quasicategory (arrowsBetween Φ a b : SSet.{u}) :=
    quasicategory_fibre (segalFamilyEnds Φ) _
  have hq' (c : Φ _⦋0⦌ _⦋0⦌) : SSet.Quasicategory (trianglesAfter Φ f c : SSet.{u}) :=
    quasicategory_of_rlp (hΦ.rlp_lastEdge f c)
  have deg {m : ℕ} {θ : ⦋m⦌ ⟶ ⦋2⦌} {θ' : ⦋m⦌ ⟶ ⦋1⦌} (h : θ ≫ SimplexCategory.σ 1 = θ') :
      (Φ.map θ.op).app _ ((Φ.σ 1).app _ f) = (Φ.map θ'.op).app _ f :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Φ.map_comp _ _) _) f).symm.trans
      (congrArg (fun θ => (Φ.map (Quiver.Hom.op θ)).app _ f) h)
  let R : (trianglesAfter Φ f ((Φ.δ 0).app _ f) : SSet.{u}) _⦋0⦌ :=
    ⟨(Φ.σ 1).app _ f, (vertex_mem_fibre_iff _ _ _).2 (Prod.ext
      ((deg (θ' := 𝟙 _) (by decide)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (Φ.map_id _) _) f))
      (deg (θ := SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (by decide)))⟩
  have hR : ((lastEdge f _).app _ R).1 = (Φ.σ 0).app _ ((Φ.δ 0).app _ f) :=
    (deg (θ := SimplexCategory.δ 0) (θ' := SimplexCategory.σ 0 ≫ SimplexCategory.δ 0)
      (by decide)).trans (ConcreteCategory.congr_hom (NatTrans.congr_app (Φ.map_comp _ _) _) f)
  refine (hasRightAdjointArrow_iff hΦ (selfArrow f)).2 ⟨arrow hΦ ((lastEdge f _).app _ t),
    nonempty_adjunction_of_universal (eqToIso (arrow_eq_id hx)) (eqToIso (arrow_eq_id hR))
      (sideIso hΦ h₃) (sideIso hΦ h₁) (sideIso hΦ h₀) (sideIso hΦ h₂) (sideIso hΦ hS)
      (sideIso hΦ (hasSides_trianglesAfter R)) (sideIso_associator h₃ h₁ h₀ h₂)
      (e := cell hΦ e) (e' := cell hΦ e') ?_ (fun β hβ => ?_) fun U => ?_⟩
  · rw [← hE, cell_id, Bicategory.whiskerLeft_id, Category.id_comp]
  · have hL := HigherFusion.Pants.isEquivalence_hoFunctor_map
      (hΦ.rlp_lastEdge f ((Φ.δ 1).app _ f))
    let L := (SSet.hoFunctor.map (lastEdge f ((Φ.δ 1).app _ f))).toFunctor
    have : L.Full := hL.full
    obtain ⟨φ, hφ⟩ := L.map_surjective (X := SSet.hoObj t) (Y := SSet.hoObj t) β
    obtain ⟨v, rfl⟩ := TwoCells.exists_homMk_eq φ
    have hv : cell hΦ (v.map (lastEdge f _)) = β := hφ
    rw [← hv, sideIso_trianglesAfter hΦ h₃ h₃ hw₃ hw₃ v, Iso.inv_hom_id_assoc] at hβ
    have := (he.bijective_homMk t).1 (a₁ := HomotopyCategory.homMk v.toTruncated) (a₂ := 𝟙 _)
      (hβ.trans ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
        (Category.comp_id _)).symm)
    rw [← hφ, this]
    exact L.map_id _
  · obtain ⟨φ, hφ⟩ := (he'.bijective_homMk R).2 U
    obtain ⟨v, rfl⟩ := TwoCells.exists_homMk_eq φ
    refine ⟨cell hΦ (v.map (lastEdge f _)), ?_⟩
    rw [sideIso_trianglesAfter hΦ h₂ (hasSides_trianglesAfter R) hw₂ rfl v, Iso.inv_hom_id_assoc]
    exact hφ

end Supplements
