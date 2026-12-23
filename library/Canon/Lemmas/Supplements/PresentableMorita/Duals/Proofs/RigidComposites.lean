import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.CarrierColimits
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RigidCells

/-!
# Composites of rigid cells

The composite of two bimodules is the relative tensor product over the middle algebra, the colimit
of a bar construction.  Over a fibration with generated lifts every object over this colimit comes
from an object over the tensor product of the two bimodules.  So the monoidal infinity-category of
the composite is an image of a product, and it is rigid if the two bimodules are.

## Main results

* `Supplements.isOnto_rowRestrict`
* `Supplements.IsRigidCell.face_one`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat
open Canon (NerveSection relativeNerve SegalGamma MultiSimplex bindingShape bindingPair barMap)
open Canon.MultiSimplex (BarIndex barHom one endsMap)
open Canon.Planar (levelIndex)
open Published3.Links.UnderlyingTensors (gammaBase)
open SSet hiding core coreMap

noncomputable section

namespace Supplements

section Bar

/-- The legs of the bar construction are values of the section. -/
theorem barMap_leg {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {K : MultiSimplex n}
    (s : NerveSection (nerveMap (Over.forget K).op) F) (φ : one n ⟶ K)
    (k : (SSet.uliftFunctor.{u, 0}.obj (nerve (BarIndex φ)ᵒᵖ)) _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ barMap s φ) =
      s.arrowValue (barHom (k.down.obj 0).unop).1.op := by
  let f := (barHom (k.down.obj 0).unop).1.op
  have key : ∀ (y : ComposableArrows (Over K)ᵒᵖ 1) (_ : ComposableArrows.mk₁ f = y)
      (α : (NerveSection.chain (nerveMap (Over.forget K).op) (m := op ⦋1⦌) y).right ⟶ op (one n)),
      HEq α (𝟙 (op (one n))) → (F.map α).app (op ⦋1⦌) (s.app (m := op ⦋1⦌) y) =
        s.arrowValue f := by
    rintro _ rfl α hα
    obtain rfl := eq_of_heq hα
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id _) _) _
  let y : ComposableArrows (Over K)ᵒᵖ 1 :=
    Functor.prod' (SimplexCategory.toCat.map (𝟙 ⦋1⦌)).toFunctor
      ((SSet.uliftFunctor.{u, 0}.obj (nerve (BarIndex φ)ᵒᵖ)).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op k).down ⋙
      MultiSimplex.barCylinder φ ⋙ (wideSubcategoryInclusion (MultiSimplex.activeOver K)).op
  exact Eq.trans rfl (key y (ComposableArrows.ext₁ rfl rfl rfl) (endsMap (one n)).op
    (heq_of_eq (congrArg Quiver.Hom.op MultiSimplex.endsMap_one)))

/-- Chains that pass through every vertex have sections. -/
theorem exists_comp_eq_id {L : SimplexCategory} {ψ : L ⟶ ⦋2⦌}
    (h₁ : ∀ j : Fin L.len, (ψ.toOrderHom j.succ : ℕ) ≤ ψ.toOrderHom j.castSucc + 1)
    (h₀ : ψ.toOrderHom 0 = 0) (h₂ : ψ.toOrderHom (Fin.last _) = 2) :
    ∃ ρ : ⦋2⦌ ⟶ L, ρ ≫ ψ = 𝟙 _ ∧ ρ.toOrderHom 0 = 0 ∧ ρ.toOrderHom 2 = Fin.last _ := by
  obtain ⟨j, hj⟩ : ∃ j, ψ.toOrderHom j = 1 := by
    by_contra! h
    have key : ∀ j, ψ.toOrderHom j = 0 := by
      refine Fin.induction h₀ fun j hj => ?_
      have h₃ := h₁ j
      rw [hj] at h₃
      exact (by decide : ∀ v : Fin 3, (v : ℕ) ≤ 0 + 1 → v ≠ 1 → v = 0) _ h₃ (h j.succ)
    exact absurd ((key _).symm.trans h₂) (by decide)
  let ρ : ⦋2⦌ ⟶ L := SimplexCategory.Hom.mk ⟨fun a : Fin 3 => ![0, j, Fin.last _] a, by
    intro a b hab
    match a, b with
    | 0, _ => exact Fin.zero_le _
    | 1, 1 => exact le_rfl
    | 1, 2 => exact Fin.le_last _
    | 2, 2 => exact le_rfl⟩
  refine ⟨ρ, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_)), rfl, rfl⟩
  match a with
  | 0 => exact h₀
  | 1 => exact hj
  | 2 => exact h₂

/-- The pair of two edges is the unit cell. -/
def unitCellIso : one 2 ≅ bindingPair 1 1 := pairIso (Iso.refl _) (Iso.refl _)

/-- The long edge of a chain of two. -/
def longPairEdge : one 2 ⟶ bindingPair 2 0 :=
  unitCellIso.hom ≫ ((rowOver (SimplexCategory.δ 1 ≫ 𝟙 ⦋2⦌)).obj ⦋1⦌).hom

/-- The legs of the bar construction at the long edge factor through the chain of two. -/
theorem exists_barHom_eq (ψ : BarIndex longPairEdge) :
    ∃ a : op ψ.obj.obj ⟶ (pairRow (𝟙 ⦋2⦌)).obj (op ⦋1⦌), (barHom ψ).1.op =
      a ≫ (rowRestrict (SimplexCategory.δ 1) (𝟙 ⦋2⦌)).app (op ⦋1⦌) ≫
        (Over.homMk unitCellIso.hom rfl : Over.mk longPairEdge ⟶
          (rowOver (SimplexCategory.δ 1 ≫ 𝟙 ⦋2⦌)).obj ⦋1⦌).op := by
  have hψ := ψ.property.2
  obtain ⟨ρ, hρ, h₀, h₂⟩ := exists_comp_eq_id (ψ := ψ.obj.obj.hom 0) (ψ.property.1 0)
    (congrArg (fun f : one 2 ⟶ bindingPair 2 0 => (f 0).toOrderHom 0) hψ)
    (congrArg (fun f : one 2 ⟶ bindingPair 2 0 => (f 0).toOrderHom 1) hψ)
  let a : (rowOver (𝟙 ⦋2⦌)).obj ⦋1⦌ ⟶ ψ.obj.obj :=
    Over.homMk (pairHom ρ (endsMap ψ.obj.obj.left 1))
      (pair_hom_ext hρ (SimplexCategory.isTerminalZero.hom_ext _ _))
  refine ⟨a.op, Quiver.Hom.unop_inj (Over.OverMorphism.ext (pair_hom_ext ?_ ?_))⟩
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
    match x with
    | 0 => exact h₀.symm
    | 1 => exact h₂.symm
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
    match x with
    | 0 => rfl
    | 1 => rfl

end Bar

variable {S : Canon.SymmetricMonoidalQuasicategory.{u}}

/-- The algebra that a cell is over its vertex is composite. -/
theorem isCompositeAlgebra_atVertex {p a : ℕ} (t : moritaLevel S p a 0 _⦋0⦌) :
    Canon.IsCompositeAlgebra (t.1.atVertex 0 0) := by
  have h₁ := t.2.2.2 (𝟙 _) (𝟙 _) 0 0
  rwa [CategoryTheory.Functor.map_id, NerveSection.transport_id] at h₁

variable {V W : SSet.{u}} {h : relativeNerve S.diagram ⟶ V} {w : W ⟶ V}
  (H : HasGeneratedLifts (gammaBase S.diagram) h w)

include H

/-- **The objects over a composite come from the two factors.** -/
theorem isOnto_rowRestrict (t : moritaLevel S 1 2 0 _⦋0⦌) :
    IsOnto ((carrier h w (allMoves (cellSection t))).map ((toMoves (𝟭 _) (𝟙 _)).map
      ((rowRestrict (SimplexCategory.δ 1) (𝟙 ⦋2⦌)).app (op ⦋1⦌)))) := by
  intro y
  obtain ⟨x, g, hg, hx⟩ := isCompositeAlgebra_atVertex t longPairEdge
  let C := toMoves (𝟭 _) (𝟙 (𝟭 _ ⋙ (Over.forget (bindingPair 2 0)).op ⋙
    levelIndex (SegalGamma.mk 1) 2)) ⋙ carrier h w (allMoves (cellSection t))
  let j : (pairRow (SimplexCategory.δ 1 ≫ 𝟙 ⦋2⦌)).obj (op ⦋1⦌) ≅ op (Over.mk longPairEdge) :=
    (Over.isoMk unitCellIso rfl :
      Over.mk longPairEdge ≅ (rowOver (SimplexCategory.δ 1 ≫ 𝟙 ⦋2⦌)).obj ⦋1⦌).op
  obtain ⟨k, hk⟩ := exists_isValue_of_isColimitCocone H (cellSection t)
    (d₀ := op (Over.mk longPairEdge)) rfl
    (K := SSet.uliftFunctor.{u, 0}.obj (nerve (BarIndex longPairEdge)ᵒᵖ))
    ⟨ComposableArrows.mk₀ (op (MultiSimplex.thickIndex longPairEdge))⟩
    (isColimitCocone_iff_isColimitCylinder.2 ⟨_, g, hg, hx⟩)
    (fun k => op (k.down.obj 0).unop.obj.obj) (fun k => (barHom (k.down.obj 0).unop).1.op)
    (fun k => barMap_leg (t.1.atVertex 0 0) longPairEdge k) ((C.map j.hom).app _ y)
  obtain ⟨a, ha⟩ := exists_barHom_eq (k.down.obj 0).unop
  have e₁ : C.map (barHom (k.down.obj 0).unop).1.op ≫ C.map j.inv =
      C.map a ≫ C.map ((rowRestrict (SimplexCategory.δ 1) (𝟙 ⦋2⦌)).app (op ⦋1⦌)) := by
    rw [← C.map_comp, ← C.map_comp, ha]
    exact congrArg C.map ((Category.assoc _ _ _).trans (congrArg (a ≫ ·)
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) j.hom_inv_id).trans (Category.comp_id _)))))
  have e₂ : (C.map j.inv).app _ ((C.map j.hom).app _ y) = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (C.mapIso j).hom_inv_id _) y
  exact IsValue.of_comp (e₁ ▸ e₂ ▸ hk.map (C.map j.inv))

variable {t : moritaLevel S 1 2 0 _⦋0⦌}

/-- The row of the composite is rigid if that of the chain is. -/
theorem hasRigidRow_of_chain (ht : HasRigidRow h w (cellSection t) (pairRow (𝟙 ⦋2⦌))) :
    HasRigidRow h w (cellSection t) (pairRow (SimplexCategory.δ 1 ≫ 𝟙 ⦋2⦌)) :=
  (hasRigidRow_allMoves_iff H.isCoCartesianFibration (cellSection t) (𝟭 _)
    (pairRow (SimplexCategory.δ 1 ≫ 𝟙 ⦋2⦌))).1
    (((hasRigidRow_allMoves_iff H.isCoCartesianFibration (cellSection t) (𝟭 _)
      (pairRow (𝟙 ⦋2⦌))).2 ht).image
        (Functor.whiskerRight (rowRestrict (SimplexCategory.δ 1) (𝟙 ⦋2⦌)) (toMoves (𝟭 _) (𝟙 _)))
        (isOnto_rowRestrict H t))

variable [Quasicategory V]

/-- The row of a chain of two rigid cells is rigid. -/
theorem hasRigidRow_chain (h₂ : IsRigidCell h w (moritaFace 2 t))
    (h₀ : IsRigidCell h w (moritaFace 0 t)) :
    HasRigidRow h w (cellSection t) (pairRow (𝟙 ⦋2⦌)) := by
  have e₂ : (SimplexCategory.mkOfSucc (n := 2) 0 ≫ 𝟙 _ : ⦋1⦌ ⟶ ⦋2⦌) =
      𝟙 _ ≫ SimplexCategory.δ 2 := by decide
  have e₀ : (SimplexCategory.mkOfSucc (n := 2) 1 ≫ 𝟙 _ : ⦋1⦌ ⟶ ⦋2⦌) =
      𝟙 _ ≫ SimplexCategory.δ 0 := by decide
  refine hasRigidRow_of_mkOfSucc H fun j => ?_
  match j with
  | 0 =>
    rw [e₂]
    exact h₂.hasRigidRow_of_restrict H _ (𝟙 _)
  | 1 =>
    rw [e₀]
    exact h₀.hasRigidRow_of_restrict H _ (𝟙 _)

/-- **Composites of rigid cells are rigid.** -/
theorem IsRigidCell.face_one (h₂ : IsRigidCell h w (moritaFace 2 t))
    (h₀ : IsRigidCell h w (moritaFace 0 t)) : IsRigidCell h w (moritaFace 1 t) := by
  refine IsRigidCell.map H (x := t) (fun φ => ?_) (𝟙 _) _
  by_cases hφ₂ : ∀ x, φ.toOrderHom x ≠ 2
  · obtain ⟨θ, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' φ 2 hφ₂
    exact h₂.hasRigidRow_of_restrict H _ θ
  by_cases hφ₀ : ∀ x, φ.toOrderHom x ≠ 0
  · obtain ⟨θ, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' φ 0 hφ₀
    exact h₀.hasRigidRow_of_restrict H _ θ
  obtain ⟨x, hx⟩ := not_forall_not.1 hφ₂
  obtain ⟨y, hy⟩ := not_forall_not.1 hφ₀
  have e : φ = SimplexCategory.δ 1 ≫ 𝟙 ⦋2⦌ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun z => match z with
      | 0 => Fin.le_zero_iff.1 ((φ.toOrderHom.monotone (Fin.zero_le y)).trans hy.le)
      | 1 => Fin.last_le_iff.1 (hx.ge.trans (φ.toOrderHom.monotone (Fin.le_last x)))))
  rw [e]
  exact hasRigidRow_of_chain H (hasRigidRow_chain H h₂ h₀)

end Supplements

end
