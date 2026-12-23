/-
Negatives of isomorphisms of sectors, and identity sectors along a collapse and its mirror image.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.FunctorSpecs
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentitySectors
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TrivialOperations
import Canon.FieldTheoryResults.Dicategory.Data

/-!
# Negatives of isomorphisms of sectors

The negative of an isomorphism of sectors is another one, if the sectors are not zero. We use it to
see which conditions fix an isomorphism of sectors and which fix it only up to a phase.

## Main definitions

* `Supplements.ConformalNets.smulIso`, `Supplements.ConformalNets.negIso`: a multiple and the
  negative of an isomorphism of sectors.

## Main results

* `Supplements.ConformalNets.eq_zero_of_negIso`: if both are equal, the target is zero.
* `Supplements.ConformalNets.neg_unitary_ne`: the same for unitaries.
* `Supplements.ConformalNets.isTwoIso_neg`: the negatives of natural isomorphisms are natural.
* `Supplements.ConformalNets.exists_unitFunctors`: there are left and right identity sectors along
  a collapse and its mirror image.
-/

open CategoryTheory ConformalNet FieldTheoryResults FieldTheoryResults.ConformalNets
open FieldTheoryResults.ConcreteTwoCategory
open TrivialOperations (smulHom)

noncomputable section

namespace Supplements.ConformalNets

/-- Multiples of two morphisms compose to the multiple of the composite. -/
theorem smulHom_comp_smulHom {X Y Z : SectorObj} {z w : ℂ} (h : z * w = 1) (f : X ⟶ Y)
    (g : Y ⟶ Z) : smulHom z f ≫ smulHom w g = f ≫ g :=
  SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) <| ContinuousLinearMap.ext fun x => by
    show w • SectorHom.toCLM g (z • SectorHom.toCLM f x) = _
    rw [map_smul, smul_smul, mul_comm, h, one_smul]
    rfl

/-- A multiple of an isomorphism of sectors. -/
def smulIso {X Y : SectorObj} {z w : ℂ} (h : z * w = 1) (f : X ≅ Y) : X ≅ Y :=
  ⟨smulHom z f.hom, smulHom w f.inv, (smulHom_comp_smulHom h _ _).trans f.hom_inv_id,
    (smulHom_comp_smulHom ((mul_comm w z).trans h) _ _).trans f.inv_hom_id⟩

/-- The negative of an isomorphism of sectors. -/
def negIso {X Y : SectorObj} (f : X ≅ Y) : X ≅ Y :=
  smulIso (show (-1 : ℂ) * -1 = 1 by norm_num) f

/-- If an isomorphism of sectors is its negative, the target is zero. -/
theorem eq_zero_of_negIso {X Y : SectorObj} {f : X ≅ Y}
    (h : SectorHom.toCLM (negIso f).hom = SectorHom.toCLM f.hom) (y : Y.sector.sector.space) :
    y = 0 := by
  have e : SectorHom.toCLM f.hom (SectorHom.toCLM f.inv y) = y := Operations.toCLM_hom_inv f y
  have h₁ : (-1 : ℂ) • y = y := by
    conv_lhs => rw [← e]
    exact (DFunLike.congr_fun h _).trans e
  have h₂ : (2 : ℂ) • y = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h₁]
    rw [neg_one_smul, neg_add_cancel]
  exact (smul_eq_zero.1 h₂).resolve_left two_ne_zero

/-- A unitary onto a space with a unit vector is not its negative. -/
theorem neg_unitary_ne {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (q : X ≃ₗᵢ[ℂ] Y) {y : Y} (hy : ‖y‖ = 1) :
    q.trans (LinearIsometryEquiv.neg ℂ) ≠ q := fun h => by
  have e : -q (q.symm y) = q (q.symm y) := DFunLike.congr_fun h _
  rw [q.apply_symm_apply] at e
  have h₂ : (2 : ℂ) • y = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← e]
    rw [neg_add_cancel]
  rw [(smul_eq_zero.1 h₂).resolve_left two_ne_zero, norm_zero] at hy
  exact zero_ne_one hy

/-- The negatives of the components of a natural isomorphism between functors to sectors are those
of another one. -/
theorem isTwoIso_neg {X : cat.{1, 0}.Obj} {f g : X ⟶ (⟨SectorObj, PUnit.unit⟩ : cat.{1, 0}.Obj)}
    {φ : ∀ x, Hom.obj f x ≅ Hom.obj g x} (h : IsTwoIso f g φ) :
    IsTwoIso f g fun x => negIso (φ x) := by
  obtain ⟨a, -, h⟩ := h
  refine ⟨NatIso.ofComponents (fun x => negIso (a.app x)) fun {x y} k => ?_, trivial,
    fun x => congrArg negIso (h x)⟩
  have e : smulHom (-1) (f.toFunctor.map k ≫ a.hom.app y) =
      smulHom (-1) (a.hom.app x ≫ g.toFunctor.map k) := congrArg _ (a.hom.naturality k)
  refine Eq.trans ?_ (e.trans ?_)
  · exact SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl
  · exact SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) <| ContinuousLinearMap.ext
      fun v => (map_smul (SectorHom.toCLM (g.toFunctor.map k)) _ _).symm

/-- **There are identity sectors along a collapse and its mirror image.** -/
theorem exists_unitFunctors (O : Operations) :
    ∃ (Φ : ℝ → ℝ) (u : _) (v : _) (S T : DefectObj ⥤ SectorObj),
      IsLeftUnitFunctor O Φ u S ∧ IsRightUnitFunctor O (fun s => -Φ (-s)) v T := by
  obtain ⟨Φ, hΦ⟩ := Sector.exists_isLeftCollapse
  obtain ⟨u, hu⟩ := O.exists_isLeftTwist (isGapCollapse_of_isLeftCollapse hΦ)
  have hΦ' : Sector.IsRightCollapse fun s => -Φ (-s) := by simpa [Sector.IsRightCollapse] using hΦ
  obtain ⟨v, hv⟩ := O.exists_isRightTwist (isGapCollapse_of_isLeftCollapse hΦ')
  exact ⟨Φ, _, _, _, _, O.isLeftUnitFunctor hΦ hu, O.isRightUnitFunctor hΦ' hv⟩

end Supplements.ConformalNets

end
