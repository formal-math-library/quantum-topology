import Canon.Lemmas.StringNet.StateReorient
import Canon.Lemmas.StringNet.TurnUnitary

/-!
# The change of orientation is unitary

In a unitary fusion category with the spherical structure of its dagger, the re-reading of the
states of a cell decomposition for another orientation of the edges keeps the inner product: the
scalar by which an identification of simple objects fails to be unitary enters at one end of an
edge and its inverse at the other.

## Main results

* `StringNet.stateInner_stateReorient`: the change of orientation keeps the inner product.
-/

universe v u t

open CategoryTheory MonoidalCategory Autonomous TensorCat DaggerCategory
open scoped ComplexConjugate

namespace StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]
  (hU : ∀ X : C, dagger (η_ X (Xᘁ : C)) = pivotalEvaluation X)

omit [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [DaggerCategory C] [IsFusion ℂ C]
  [IsCStarFusion C] in
/-- A tensor product of scalars is their product. -/
theorem listMap_smul_id {L : Type*} {A : L → C} (κ : L → ℂ) (l : List L) :
    listMap (fun x => κ x • 𝟙 (A x)) l = (l.map κ).prod • 𝟙 (listObj A l) := by
  induction l with
  | nil => simp [listMap]
  | cons x l ih =>
    rw [listMap_cons, ih, List.map_cons, List.prod_cons]
    simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, smul_smul, mul_comm]

omit [IsSpherical C] in
include hU in
/-- The leg of a re-read strand followed by its dagger. -/
theorem signedIso_hom_comp_dagger {X Y : C} (b : Bool) (u : X ≅ Y) {c : ℂ} (hc : c ≠ 0)
    (hreal : conj c = c) (hu : u.hom ≫ dagger u.hom = c • 𝟙 X) :
    (signedIso b u).hom ≫ dagger (signedIso b u).hom =
      (if b then c else c⁻¹) • 𝟙 (signed b X) := by
  cases b
  · have hd : dagger u.hom = c • u.inv := by
      rw [← cancel_epi u.hom, hu, Linear.comp_smul, Iso.hom_inv_id]
    have hi : dagger u.inv = c⁻¹ • u.hom := by
      have : u.inv = c⁻¹ • dagger u.hom := by rw [hd, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [this, dagger_smul, dagger_dagger, map_inv₀, hreal]
    have hmate : ∀ (s : ℂ), rightAdjointMate (s • 𝟙 X) = s • 𝟙 (Xᘁ : C) := fun s => by
      apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := X)
      rw [rightAdjointMate_comp_evaluation, MonoidalLinear.whiskerLeft_smul,
        MonoidalLinear.smul_whiskerRight, MonoidalCategory.whiskerLeft_id, id_whiskerRight]
    change rightAdjointMate u.inv ≫ dagger (rightAdjointMate u.inv) = _
    rw [dagger_rightAdjointMate hU, ← comp_rightAdjointMate, hi, Linear.smul_comp,
      Iso.hom_inv_id, hmate]
    rfl
  · exact hu

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsSpherical C] in
include hU in
/-- Reading a strand for another sign is unitary. -/
theorem dagger_reverseLeg_hom (b b' t : Bool) (h : (b == b') = t) (Z : C) :
    dagger (reverseLeg b b' t h Z).hom = (reverseLeg b b' t h Z).inv := by
  cases b <;> cases b' <;> cases t
  all_goals first
    | exact absurd h (by decide)
    | exact dagger_id _
    | exact dagger_pivotalIso_hom hU Z

variable {D V E F : Type t} [Finite D] [Fintype F] {M : CombinatorialMapB D V E F}
  {o o' : Orientation M} {base : F → D} (hbase : ∀ f, M.face (base f) = f)

omit [IsSpherical C] in
include hU hbase in
/-- The change of orientation keeps the inner product of the state space. -/
theorem stateInner_stateReorient (x z : labelSumSpace ℂ C M o base) :
    stateInner (stateReorient ℂ M o o' base x) (stateReorient ℂ M o o' base z) =
      stateInner x z := by
  classical
  have := IsFusion.simple_unit ℂ C
  refine stateInner_map_of_pure (L := (stateReorient ℂ M o o' base).toLinearMap)
    (fun l ψ l₁ χ => ?_) x z
  simp only [LinearEquiv.coe_coe, stateReorient_labelIncl_labelTprod,
    stateInner_labelIncl_labelTprod]
  by_cases hl : l = l₁
  swap
  · exact (stateBra_labelIncl_of_ne (fun e => hl ((reverseLabelEquiv ℂ M o o').injective e))
      _ _).trans (stateBra_labelIncl_of_ne hl _ _).symm
  subst hl
  rw [stateBra_labelIncl_self, stateBra_labelIncl_self]
  -- every identification of simple objects is a multiple of a unitary
  let c : E → ℂ := fun e => daggerInner (reverseOutIso ℂ M o o' l e).hom
    (reverseOutIso ℂ M o o' l e).hom
  have hsimple : ∀ e, Simple (reverseColour M o o' (fun e => (l e).out) e) := fun e =>
    Simple.of_iso (reverseOutIso ℂ M o o' l e)
  have hc : ∀ e, c e ≠ 0 := fun e h => by
    have := hsimple e
    have h0 := (daggerInner_self_eq_zero_iff _).1 h
    exact id_nonzero (reverseColour M o o' (fun e => (l e).out) e)
      (by rw [← (reverseOutIso ℂ M o o' l e).hom_inv_id, h0, Limits.zero_comp])
  have hreal : ∀ e, conj (c e) = c e := fun e => by
    have := hsimple e
    exact conj_daggerInner _ _
  let κ : D → ℂ := fun d => if o'.1 d then c (M.edge d) else (c (M.edge d))⁻¹
  have hleg : ∀ d, (reverseLabelLegIso ℂ M o o' l d).hom ≫
      dagger (reverseLabelLegIso ℂ M o o' l d).hom = κ d • 𝟙 _ := fun d => by
    have hs := signedIso_hom_comp_dagger hU (o'.1 d) (reverseOutIso ℂ M o o' l (M.edge d)) (hc _)
      (hreal _) (by have := hsimple (M.edge d); exact comp_dagger_eq_daggerInner_smul _ _)
    have hr : dagger (reverseLegIso M o o' (fun e => (l e).out) d).hom =
        (reverseLegIso M o o' (fun e => (l e).out) d).inv := dagger_reverseLeg_hom hU _ _ _ _ _
    simp only [reverseLabelLegIso, Iso.trans_hom, dagger_comp, hr, Category.assoc]
    rw [← Category.assoc (signedIso _ _).hom, hs, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, Iso.hom_inv_id]
  have hf : ∀ f, daggerInner (ψ f ≫ listMap (fun d => (reverseLabelLegIso ℂ M o o' l d).hom)
        (walk M (base f))) (χ f ≫ listMap (fun d => (reverseLabelLegIso ℂ M o o' l d).hom)
        (walk M (base f))) =
      ((walk M (base f)).map κ).prod * daggerInner (ψ f) (χ f) := fun f => by
    rw [daggerInner_comp_left, Category.assoc, dagger_listMap, ← listMap_comp]
    simp only [hleg]
    rw [listMap_smul_id, Linear.comp_smul, Category.comp_id, daggerInner_smul_right]
    congr 1
    rw [map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun d _ => ?_)
    simp only [Function.comp_apply, κ]
    split_ifs <;> simp [hreal]
  simp only [hf, Finset.prod_mul_distrib]
  convert one_mul _
  have : Fintype D := Fintype.ofFinite D
  calc ∏ f, ((walk M (base f)).map κ).prod
      = ∏ f, ∏ d ∈ Finset.univ.filter (fun d => M.face d = f), κ d := by
        refine Finset.prod_congr rfl fun f _ => ?_
        rw [← List.prod_toFinset κ (nodup_walk M _)]
        refine Finset.prod_congr ?_ fun _ _ => rfl
        ext d
        simp [mem_walk_base_iff M hbase]
    _ = ∏ d, κ d := Finset.prod_fiberwise _ _ _
    _ = 1 := by
      refine Finset.prod_involution (fun d _ => M.flip d) (fun d _ => ?_)
        (fun d _ _ => M.flip_ne d) (fun d _ => Finset.mem_univ _) (fun d _ => M.flip_flip d)
      simp only [κ, o'.2, M.edge_flip_eq]
      cases o'.1 d <;> simp [hc]

end StringNet
