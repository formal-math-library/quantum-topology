/-
The evaluation of tree spheres along an isomorphism of cell decompositions.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorEvaluation
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandRelabel
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.StateNets

/-!
# Tree spheres along an isomorphism

An isomorphism of cell decompositions that keeps orientations and first sides carries a tree
sphere to one of the same shape; the states have the same evaluations.

## Main results

* `evalTree_state`: the evaluation along the isomorphism.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (CellRelabel leftDualColours)
open scoped TensorProduct

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [RigidCategory C] [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} (R : CellRelabel M M')
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Z : F → Option (Center C)} {Z' : F' → Option (Center C)} {f₀ : F} {f₀' : F'} {T : TreeShape}

omit [Preadditive C] [PivotalCategoryB C] in
/-- The blocks of corresponding tree spheres. -/
theorem treeBlock_relabel (hb : ∀ f, R.dart (base f) = base' (R.face f))
    (hZ : ∀ f, Z f = Z' (R.face f)) (hf : R.face f₀ = f₀') :
    treeBlock M' base' Z' f₀' T = treeBlock M base Z f₀ T := by
  subst hf
  have hz : ((fun i => treeColour (Z' (M'.face (M'.flip i)))) ∘ ⇑R.dart) =
      fun i => treeColour (Z (M.face (M.flip i))) := funext fun i => congrArg treeColour
    ((congrArg Z' (by rw [← R.map_flip, R.map_face])).trans (hZ _).symm)
  rw [treeBlock, treeBlock, ← hb, ← hz]
  exact (TreeShape.block_map _ _ R.dart (fun i => treeColour (Z' (M'.face (M'.flip i)))) T 0
    fun m _ => Function.Semiconj.iterate_right
      (fun y => equiv_next R.map_rot R.map_flip y) m _).symm

/-- The evaluations of corresponding graphs on corresponding tree spheres. -/
theorem evalGraph_relabel (h : IsTreeSphere M base Z f₀ T)
    (h' : IsTreeSphere M' base' Z' f₀' T) (hb : ∀ f, R.dart (base f) = base' (R.face f))
    (hZ : ∀ f, Z f = Z' (R.face f)) (hf : R.face f₀ = f₀') (ho : ∀ d, o.1 d = o'.1 (R.dart d))
    {X : E → C} {X' : E' → C} (hX : ∀ e, X e = X' (R.edge e))
    (ψ : ∀ f, discSource (Z f) ⟶ boundaryWord M o base X f)
    (ψ' : ∀ f, discSource (Z' f) ⟶ boundaryWord M' o' base' X' f)
    (hψ : ∀ f p q, ψ f = eqToHom p ≫ ψ' (R.face f) ≫ eqToHom q) :
    evalGraph o h X ψ =
      evalGraph o' h' X' ψ' ≫ eqToHom (congrArg (·.1) (treeBlock_relabel R hb hZ hf)) := by
  have hXd : ∀ x, X (M.edge x) = X' (M'.edge (R.dart x)) := fun x =>
    (hX _).trans (congrArg X' (R.map_edge x))
  have hY : ∀ x, Z (M.face (M.flip x)) = Z' (M'.face (M'.flip (R.dart x))) := fun x =>
    (hZ _).trans (congrArg Z' (by rw [R.map_face, R.map_flip]))
  have hword : ∀ f, listObj (leg M' o' X') (walk M' (base' (R.face f))) =
      boundaryWord M o base X f := fun f =>
    (listObj_eq_of_map (P' := leg M o X) (leg_map ho hXd)
      ((map_walk_equiv R.map_rot R.map_flip _).trans (congrArg (walk M') (hb f)))).symm
  obtain ⟨hl, hbl, heq⟩ := evalGraph_map (M := M') (o := o') (base := base') (Y := Z') (X := X')
    (ψ := ψ') (ψ' := ψ) (o' := o) h (σ := ⇑(M'.rot⁻¹ * M'.flip))
    (fun x => (equiv_next R.map_rot R.map_flip x).symm) R.dart.injective R.map_flip ho hXd hY
    fun i hi => by
      have hw : (walk M (base (M.face (M.flip i)))).map R.dart =
          walk M' (base' (M'.face (M'.flip (R.dart i)))) := by
        rw [map_walk_equiv R.map_rot R.map_flip, hb, R.map_face, R.map_flip]
      refine leafMate_map R.dart.injective R.map_flip ho hXd i (hY i) (h.disc i hi) hw ?_
      have key : ∀ (f' : F') (e : R.face (M.face (M.flip i)) = f') (p q),
          ψ (M.face (M.flip i)) = eqToHom p ≫ ψ' f' ≫ eqToHom q := by
        rintro _ rfl p q
        exact hψ _ p q
      exact key _ (by rw [R.map_face, R.map_flip]) _ _
  rw [heq, hψ f₀ (congrArg discSource (hZ f₀)) (hword f₀)]
  subst hf
  have key : ∀ (i : D') (hi : i = base' (R.face f₀))
      (hl : discSource (Z' (R.face f₀)) = 𝟙_ C)
      (p : 𝟙_ C = discSource (Z' (R.face f₀)))
      (q : boundaryWord M' o' base' X' (R.face f₀) = listObj (leg M' o' X')
        (List.iterate (⇑(M'.rot⁻¹ * M'.flip)) i (T.len 0)))
      {P : C} (r : (T.block (⇑(M'.rot⁻¹ * M'.flip))
        (fun i => treeColour (Z' (M'.face (M'.flip i)))) i).1 = P)
      (s : (treeBlock M' base' Z' (R.face f₀) T).1 = P),
      eqToHom p ≫ ψ' (R.face f₀) ≫ eqToHom q ≫
        (T.value (⇑(M'.rot⁻¹ * M'.flip)) (fun i => treeColour (Z' (M'.face (M'.flip i))))
          (leafMate M' o' base' Z' X' ψ') (pairTo o' X') 0 i (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ≫
          eqToHom r = evalGraph o' h' X' ψ' ≫ eqToHom s := by
    rintro _ rfl hl p q P r s
    subst r
    simp only [evalGraph, wordValue, eqToHom_refl, Category.comp_id]
  refine Eq.trans ?_ (key _ (hb f₀) (congrArg discSource h'.ordinary)
    (congrArg discSource h'.ordinary).symm ((hword f₀).trans hl) (congrArg (·.1) hbl) _)
  simp only [Category.assoc, eqToHom_trans_assoc]
  rfl

section States

variable {k : Type w} [Field k] [IsAlgClosed k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsSpherical C] [IsFusion k C]
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)}
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [IsSpherical C] in
/-- **The evaluation along an isomorphism.** -/
theorem evalTree_state (hY : ∀ f, Y f = Y' (R.face f)) (ho : ∀ d, o.1 d = o'.1 (R.dart d))
    (hb : ∀ f, R.dart (base.1 f) = base'.1 (R.face f))
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (h : IsTreeSphere M base.1 (leftDualColours Y) f₀ T)
    (h' : IsTreeSphere M' base'.1 (leftDualColours Y') f₀' T) (hf : R.face f₀ = f₀')
    (x : extendedStateSpace k C M o base Y) :
    evalTree k o h (stateNetEquiv k M o base Y r x) =
      evalTree k o' h' (stateNetEquiv k M' o' base' Y' r (R.state k hY (fun f _ => hb f) r x)) ≫
        eqToHom (congrArg (·.1) (treeBlock_relabel R hb (Z := leftDualColours Y)
          (Z' := leftDualColours Y') (fun f => congrArg (fun y : Option (Center C) => (show Option (DrinfeldCenter C) from y).map
            fun Z => (ᘁZ : DrinfeldCenter C)) (hY f)) hf)) := by
  have hZ : ∀ f, leftDualColours Y f = leftDualColours Y' (R.face f) := fun f =>
    congrArg (fun y : Option (Center C) => (show Option (DrinfeldCenter C) from y).map
      fun Z => (ᘁZ : DrinfeldCenter C)) (hY f)
  suffices key : evalTree k o h ∘ₗ (stateNetEquiv k M o base Y r).toLinearMap ∘ₗ
      (R.state k hY (fun f _ => hb f) r).symm.toLinearMap =
        Linear.rightComp k _ (eqToHom (congrArg (·.1) (treeBlock_relabel R hb hZ hf))) ∘ₗ
          evalTree k o' h' ∘ₗ (stateNetEquiv k M' o' base' Y' r).toLinearMap from
    Eq.trans (congrArg (fun z => evalTree k o h (stateNetEquiv k M o base Y r z))
      ((R.state k hY (fun f _ => hb f) r).symm_apply_apply x).symm)
      (LinearMap.congr_fun key (R.state k hY (fun f _ => hb f) r x))
  refine discLabelIncl_hom_ext k M' o' base' Y' fun L y => ?_
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul]
    refine congrArg (c • ·) ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      ← state_tprod_of_agree R hY ho hb r hr L x, LinearEquiv.symm_apply_apply,
      state_tprod_of_agree R hY ho hb r hr L x, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Linear.rightComp_apply]
    simp only [stateNetEquiv, LinearEquiv.trans_apply, TuraevViro.Excision.dualColourEquiv_tprod,
      TuraevViro.Excision.graphMapEquiv_apply, extendedWeightedDualGraphMap_discLabelIncl,
      discGraphClass_tprod, map_smul, Linear.smul_comp]
    have hprod : (∏ᶠ e, r.1 (L (R.edge e))) = ∏ᶠ e, r.1 (L e) :=
      finprod_eq_of_bijective R.edge R.edge.bijective fun _ => rfl
    rw [hprod]
    refine congrArg (_ • ·) ((evalTree_mk k o h _ _).trans ((evalGraph_relabel R h h' hb hZ hf ho
      (X' := fun e => (L e).out) (fun _ => rfl) _ _ fun f p q => ?_).trans
        (congrArg (· ≫ _) (evalTree_mk k o' h' _ _).symm)))
    have key : ∀ (y y' : Option (Center C)) (hy : y' = y) {W W' : C} (hW : W' = W)
        (φ : 𝟙_ C ⟶ discWord y' W')
        (p : discSource ((show Option (DrinfeldCenter C) from y).map fun Z => (ᘁZ : DrinfeldCenter C))
          = discSource ((show Option (DrinfeldCenter C) from y').map
              fun Z => (ᘁZ : DrinfeldCenter C))),
        discAdjunct ((show Option (DrinfeldCenter C) from y).map fun Z => (ᘁZ : DrinfeldCenter C))
            ((φ ≫ eqToHom (congrArg₂ discWord hy hW)) ≫ discWordMap
              (TuraevViro.Excision.exists_discHom_rightDual_leftDual
                (show Option (DrinfeldCenter C) from y)).choose W) =
          eqToHom p ≫ discAdjunct ((show Option (DrinfeldCenter C) from y').map
              fun Z => (ᘁZ : DrinfeldCenter C))
            (φ ≫ discWordMap (TuraevViro.Excision.exists_discHom_rightDual_leftDual
                (show Option (DrinfeldCenter C) from y')).choose W') ≫ eqToHom hW := by
      rintro y _ rfl W _ rfl φ p
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
      exact (Category.comp_id _).symm
    exact key _ _ (hY f).symm q (x (R.face f)) p
  | add x y hx hy => simp only [map_add, hx, hy]

end States

end ShortProofs.TuraevViroExtended
