import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilyAdjoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.UniversalMates
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses

/-!
# Universal arrows of left adjoints

Composition with a left adjoint `f` of a simplicial infinity-category with the Segal condition has
universal arrows that stay universal under composition with the arrows that follow.

## Main results

* `Supplements.HasRightAdjointArrow.exists_isUniversalArrow`
* `Supplements.HasRightAdjointArrow.isUniversalArrow_of_isWhiskering`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat Bicategory
open SSet.Truncated (HomotopyCategory)

namespace Supplements

open FamilyBicat

/-- A map that lifts against monomorphisms is surjective on vertices. -/
theorem exists_app_eq_of_rlp {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) (y : Y _⦋0⦌) : ∃ x, p.app _ x = y := by
  have := hp (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to X) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι p
    (SSet.yonedaEquiv.symm y) := ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  exact ⟨SSet.yonedaEquiv sq.lift, by
    rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]⟩

variable {Φ : SimplicialObject SSet.{u}} (hΦ : IsSegalFamily Φ) {f : Φ _⦋1⦌ _⦋0⦌}

/-- The comparison of a triangle does not depend on how the triangle is written. -/
theorem sideIso_congr {a b c : Φ _⦋0⦌ _⦋0⦌} {p : (arrowsBetween Φ a b : SSet.{u}) _⦋0⦌}
    {q : (arrowsBetween Φ b c : SSet.{u}) _⦋0⦌} {r : (arrowsBetween Φ a c : SSet.{u}) _⦋0⦌}
    {t t' : Φ _⦋2⦌ _⦋0⦌} (ht : t = t') (h : HasSides t p q r) (h' : HasSides t' p q r) :
    sideIso hΦ h = sideIso hΦ h' := by
  subst ht
  rfl

include hΦ

/-- Morphisms of the homotopy bicategory come from 2-morphisms. -/
theorem exists_cell_eq {a b : Φ _⦋0⦌ _⦋0⦌} {p q : (arrowsBetween Φ a b : SSet.{u}) _⦋0⦌}
    (u : arrow hΦ p ⟶ arrow hΦ q) : ∃ e : SSet.Edge p q, cell hΦ e = u :=
  have := hΦ.quasicategory_arrowsBetween a b
  TwoCells.exists_homMk_eq (E := (arrowsBetween Φ a b : SSet.{u})) u

/-- An arrow of the homotopy bicategory is the last edge of a triangle after `f`. -/
theorem exists_arrow_lastEdge_eq {c : Φ _⦋0⦌ _⦋0⦌}
    (h : (show FamilyBicat hΦ from (Φ.δ 0).app _ f) ⟶ (show FamilyBicat hΦ from c)) :
    ∃ t : (trianglesAfter Φ f c : SSet.{u}) _⦋0⦌, arrow hΦ ((lastEdge f c).app _ t) = h := by
  obtain ⟨y, hy⟩ : ∃ y : (arrowsBetween Φ ((Φ.δ 0).app _ f) c : SSet.{u}) _⦋0⦌, arrow hΦ y = h :=
    HomotopyCategory.mk_surjective h
  obtain ⟨t, rfl⟩ := exists_app_eq_of_rlp (hΦ.rlp_lastEdge f c) y
  exact ⟨t, hy⟩

/-- Composition with a left adjoint has universal arrows. -/
theorem HasRightAdjointArrow.exists_isUniversalArrow (hf : HasRightAdjointArrow f)
    {c : Φ _⦋0⦌ _⦋0⦌} (x : (arrowsBetween Φ ((Φ.δ 1).app _ f) c : SSet.{u}) _⦋0⦌) :
    ∃ (t : (trianglesAfter Φ f c : SSet.{u}) _⦋0⦌)
      (e : SSet.Edge x ((composeAfter Φ f c).app _ t)), IsUniversalArrow
      (composeAfter Φ f c) e := by
  obtain ⟨g, ⟨adj⟩⟩ := (hasRightAdjointArrow_iff hΦ (selfArrow f)).1 hf
  obtain ⟨t, ht⟩ := exists_arrow_lastEdge_eq hΦ (f := f) (g ≫ arrow hΦ x)
  obtain ⟨e, he⟩ := exists_cell_eq hΦ (adj.homEquiv₁.symm (eqToHom ht.symm) ≫
    (sideIso hΦ (hasSides_trianglesAfter t)).hom)
  refine ⟨t, e, isUniversalArrow_of_isIso_mate hΦ adj ?_⟩
  rw [he, Category.assoc, Iso.hom_inv_id, Category.comp_id, Equiv.apply_symm_apply]
  infer_instance

/-- The mate of a universal arrow is invertible. -/
theorem isIso_mate_of_isUniversalArrow
    {g : (show FamilyBicat hΦ from (Φ.δ 0).app _ f) ⟶ (show FamilyBicat hΦ from (Φ.δ 1).app _ f)}
    (adj : arrow hΦ (selfArrow f) ⊣ g) {c : Φ _⦋0⦌ _⦋0⦌}
    {x : (arrowsBetween Φ ((Φ.δ 1).app _ f) c : SSet.{u}) _⦋0⦌}
    {t : (trianglesAfter Φ f c : SSet.{u}) _⦋0⦌} {e : SSet.Edge x ((composeAfter Φ f c).app _ t)}
    (he : IsUniversalArrow (composeAfter Φ f c) e) :
    IsIso (adj.homEquiv₁ (cell hΦ e ≫ (sideIso hΦ (hasSides_trianglesAfter t)).inv)) := by
  have := hΦ.quasicategory_arrowsBetween
  have : SSet.Quasicategory (trianglesAfter Φ f c : SSet.{u}) :=
    quasicategory_of_rlp (hΦ.rlp_lastEdge f c)
  refine adj.isIso_homEquiv₁ fun h' => ?_
  obtain ⟨t', rfl⟩ := exists_arrow_lastEdge_eq hΦ (f := f) h'
  have hL := HigherFusion.Pants.isEquivalence_hoFunctor_map (hΦ.rlp_lastEdge f c)
  let L := (SSet.hoFunctor.map (lastEdge f c)).toFunctor
  have hL' : Function.Bijective fun α : SSet.hoObj t ⟶ SSet.hoObj t' => L.map α :=
    ⟨fun _ _ k => hL.faithful.map_injective k, fun β => hL.full.map_surjective β⟩
  refine (Function.Bijective.of_comp_iff _ hL').1 ?_
  let s' := sideIso hΦ (hasSides_trianglesAfter t')
  have hs' : Function.Bijective fun γ : arrow hΦ x ⟶ _ => γ ≫ s'.inv :=
    ⟨fun _ _ h => (cancel_mono _).1 h, fun γ => ⟨γ ≫ s'.hom, by simp⟩⟩
  have key := Function.Bijective.comp hs' (he.bijective_homMk t')
  refine (congrArg Function.Bijective (funext fun α => ?_)).mp key
  obtain ⟨v, rfl⟩ := TwoCells.exists_homMk_eq α
  have := sideIso_trianglesAfter hΦ (hasSides_trianglesAfter t) (hasSides_trianglesAfter t') rfl rfl
    v
  have h₁ : arrow hΦ (selfArrow f) ◁ cell hΦ (v.map (lastEdge f c)) =
      (sideIso hΦ (hasSides_trianglesAfter t)).hom ≫ cell hΦ (v.map (composeAfter Φ f c)) ≫
        s'.inv := by
    rw [← Category.assoc, ← this, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine Eq.trans ?_ (congrArg ((cell hΦ e ≫ (sideIso hΦ (hasSides_trianglesAfter t)).inv) ≫ ·)
    h₁.symm)
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact Category.assoc _ _ _

/-- They stay universal under composition with the arrows that follow. -/
theorem HasRightAdjointArrow.isUniversalArrow_of_isWhiskering (hf : HasRightAdjointArrow f)
    {c d : Φ _⦋0⦌ _⦋0⦌} {x : (arrowsBetween Φ ((Φ.δ 1).app _ f) c : SSet.{u}) _⦋0⦌}
    {y : (arrowsBetween Φ ((Φ.δ 1).app _ f) d : SSet.{u}) _⦋0⦌}
    {t : (trianglesAfter Φ f c : SSet.{u}) _⦋0⦌} {t' : (trianglesAfter Φ f d : SSet.{u}) _⦋0⦌}
    {e : SSet.Edge x ((composeAfter Φ f c).app _ t)}
    {e' : SSet.Edge y ((composeAfter Φ f d).app _ t')} (h : Φ _⦋1⦌ _⦋0⦌)
    (he : IsUniversalArrow (composeAfter Φ f c) e)
    (hw : IsWhiskering h e.edge.1 t.1 e'.edge.1 t'.1) : IsUniversalArrow (composeAfter Φ f d)
      e' := by
  obtain ⟨g, ⟨adj⟩⟩ := (hasRightAdjointArrow_iff hΦ (selfArrow f)).1 hf
  have := isIso_mate_of_isUniversalArrow hΦ adj he
  obtain ⟨E, w, hE₂, hE₀, hE₁, hEw, hw₃, hw₂⟩ := hw
  have face (i i' : Fin 4) (j j' : Fin 3) (h : SimplexCategory.δ j ≫ SimplexCategory.δ i =
      SimplexCategory.δ j' ≫ SimplexCategory.δ i') :
      (Φ.δ j).app _ ((Φ.δ i).app _ w) = (Φ.δ j').app _ ((Φ.δ i').app _ w) :=
    app_map_map_eq h w
  have end' (i : Fin 3) (j : Fin 2) : (Φ.δ i).app _ ((Φ _⦋2⦌).δ j E) =
      (Φ _⦋1⦌).δ j ((Φ.δ i).app _ E) := SSet.δ_naturality_apply _ _ _
  have h₃ : HasSides ((Φ.δ 3).app _ w) (selfArrow f) ((lastEdge f _).app _ t)
      ((composeAfter Φ f _).app _ t) := hw₃ ▸ hasSides_trianglesAfter t
  have h₂ : HasSides ((Φ.δ 2).app _ w) (selfArrow f) ((lastEdge f _).app _ t')
      ((composeAfter Φ f _).app _ t') := hw₂ ▸ hasSides_trianglesAfter t'
  have hh : (Φ.δ 0).app _ ((Φ.δ 1).app _ w) = h :=
    (congrArg ((Φ.δ 0).app _) hEw.symm).trans ((end' 0 0).trans ((congrArg _ hE₀).trans
      (SSet.Edge.id h).tgt_eq))
  have ends' {c : Φ _⦋0⦌ _⦋0⦌} (t : (trianglesAfter Φ f c : SSet.{u}) _⦋0⦌) :
      (Φ.δ 0).app _ ((lastEdge f c).app _ t).1 = c :=
    congrArg Prod.snd ((vertex_mem_fibre_iff _ _ _).1 ((lastEdge f c).app _ t).2)
  have hh₀ : (Φ.δ 0).app _ ((Φ.δ 0).app _ w) = h := (face 0 1 0 0 (by decide)).trans hh
  let k : (arrowsBetween Φ c d : SSet.{u}) _⦋0⦌ := ⟨h, (vertex_mem_fibre_iff _ _ _).2 (Prod.ext
    (Eq.trans (congrArg ((Φ.δ 1).app _) hh₀.symm) ((app_map_map_eq (by decide) _).trans
      ((congrArg ((Φ.δ 0).app _) ((face 0 3 2 0 (by decide)).trans h₃.second)).trans (ends' t))))
    (Eq.trans (congrArg ((Φ.δ 0).app _) hh₀.symm) ((app_map_map_eq (by decide) _).trans
      ((congrArg ((Φ.δ 0).app _) ((face 0 2 1 0 (by decide)).trans h₂.second)).trans
        (ends' t')))))⟩
  have h₁ : HasSides ((Φ.δ 1).app _ w) ((composeAfter Φ f _).app _ t) k
      ((composeAfter Φ f _).app _ t') :=
    ⟨(face 1 3 2 1 (by decide)).trans h₃.long, hh, (face 1 2 1 1 (by decide)).trans h₂.long⟩
  have h₀ : HasSides ((Φ.δ 0).app _ w) ((lastEdge f _).app _ t) k ((lastEdge f _).app _ t') :=
    ⟨(face 0 3 2 0 (by decide)).trans h₃.second, (face 0 1 0 0 (by decide)).trans hh,
      (face 0 2 1 0 (by decide)).trans h₂.second⟩
  have hS : HasSides ((Φ _⦋2⦌).δ 1 E) x k y :=
    ⟨(end' 2 1).trans ((congrArg _ hE₂).trans (congrArg Subtype.val e.src_eq)),
      (end' 0 1).trans ((congrArg _ hE₀).trans (SSet.Edge.id h).src_eq),
      (end' 1 1).trans ((congrArg _ hE₁).trans (congrArg Subtype.val e'.src_eq))⟩
  have hE := sideIso_naturality (hΦ := hΦ) hS h₁ (SSet.Edge.mk E rfl hEw) e (SSet.Edge.id k) e'
    hE₂ hE₀ hE₁
  rw [cell_id, Bicategory.whiskerLeft_id, Category.id_comp] at hE
  have hA := sideIso_associator (hΦ := hΦ) h₃ h₁ h₀ h₂
  refine isUniversalArrow_of_isIso_mate hΦ adj ?_
  have key := adj.isIso_homEquiv₁_whiskerRight (arrow hΦ k)
    (cell hΦ e ≫ (sideIso hΦ (hasSides_trianglesAfter t)).inv) (sideIso hΦ hS).symm (sideIso hΦ h₀)
  have e₃ : sideIso hΦ (hasSides_trianglesAfter t) = sideIso hΦ h₃ := sideIso_congr hΦ hw₃.symm _ _
  have e₂ : sideIso hΦ (hasSides_trianglesAfter t') = sideIso hΦ h₂ := sideIso_congr hΦ hw₂.symm _ _
  rw [e₃] at key
  rw [e₂]
  refine (congrArg (fun r => IsIso (adj.homEquiv₁ r)) ?_).mp key
  rw [← cancel_mono (sideIso hΦ h₂).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.symm_hom, ← hA]
  refine (Iso.inv_comp_eq (sideIso hΦ hS)).2 (Eq.trans ?_ hE)
  exact comp_inv_whiskerRight (cell hΦ e) (sideIso hΦ h₃) (sideIso hΦ h₁).hom

end Supplements
