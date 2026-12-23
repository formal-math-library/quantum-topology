/-
Coloured graphs along an isomorphism of cell decompositions.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandNets
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeRelabel

/-!
# Coloured graphs along an isomorphism

An isomorphism of cell decompositions that keeps orientations and first sides renames the
coloured graphs.  The identification of states with graphs and the evaluations of tree spheres
commute with the renaming.

## Main definitions

* `relabelNet`: the renamed graphs.

## Main results

* `stateNetEquiv_state`: states are renamed like their graphs.
* `evalTree_relabelNet`: the evaluations.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (CellRelabel leftDualColours eqToHom_congr_family)
open scoped TensorProduct

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Products of morphisms along a list and along its image, when corresponding morphisms
agree. -/
theorem listMap_eqToHom_map {L L' : Type t} (p : L → L') {A B : L → C} {A' B' : L' → C}
    (u : ∀ x, A x ⟶ B x) (u' : ∀ y, A' y ⟶ B' y)
    (hu : ∀ x, ∃ (a : A x = A' (p x)) (b : B x = B' (p x)),
      u x ≫ eqToHom b = eqToHom a ≫ u' (p x)) :
    ∀ {W : List L} {W' : List L'}, W.map p = W' → ∀ (hA : listObj A W = listObj A' W')
      (hB : listObj B W = listObj B' W'),
      listMap u W ≫ eqToHom hB = eqToHom hA ≫ listMap u' W' := by
  intro W
  induction W with
  | nil =>
    rintro _ rfl hA hB
    change 𝟙 _ ≫ eqToHom hB = eqToHom hA ≫ 𝟙 _
    simp
  | cons x W ih =>
    rintro _ rfl hA hB
    obtain ⟨a, b, h⟩ := hu x
    have hA' : listObj A W = listObj A' (W.map p) :=
      (listObj_eq_of_map (fun y => (hu y).1) rfl)
    have hB' : listObj B W = listObj B' (W.map p) :=
      (listObj_eq_of_map (fun y => (hu y).2.1) rfl)
    change (u x ⊗ₘ listMap u W) ≫ eqToHom hB =
      eqToHom hA ≫ (u' (p x) ⊗ₘ listMap u' (W.map p))
    rw [eqToHom_tensorObj a hA', eqToHom_tensorObj b hB', tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, h, ih rfl hA' hB']

variable [RightRigidCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} (R : CellRelabel M M')
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Z : F → Option (Center C)} {Z' : F' → Option (Center C)}
  (hZ : ∀ f, Z f = Z' (R.face f)) (ho : ∀ d, o.1 d = o'.1 (R.dart d))
  (hb : ∀ f, R.dart (base f) = base' (R.face f))

include hb in
/-- The sides of a renamed cell. -/
theorem map_walk_relabel (f' : F') :
    (walk M (base (R.face.symm f'))).map R.dart = walk M' (base' f') := by
  rw [map_walk_equiv R.map_rot R.map_flip, hb, Equiv.apply_symm_apply]

include ho hb in
/-- The words of corresponding cells. -/
theorem boundaryWord_relabel (X : E → C) (f' : F') :
    boundaryWord M o base X (R.face.symm f') =
      boundaryWord M' o' base' (fun e => X (R.edge.symm e)) f' :=
  listObj_eq_of_map (P' := leg M o X) (fun d => by
    simp only [leg]
    rw [ho, ← R.map_edge, Equiv.symm_apply_apply]) (map_walk_relabel R hb f')

/-- The vertices of the renamed graph. -/
def relabelVertices (X : E → C) (ψ : ∀ f, discSource (Z f) ⟶ boundaryWord M o base X f)
    (f' : F') : discSource (Z' f') ⟶ boundaryWord M' o' base' (fun e => X (R.edge.symm e)) f' :=
  eqToHom (by rw [hZ, Equiv.apply_symm_apply]) ≫ ψ (R.face.symm f') ≫
    eqToHom (boundaryWord_relabel R ho hb X f')

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- **The renamed coloured graphs.** -/
def relabelNet : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z' :=
  extendedLift
    (fun X ψ => extendedMk k M' o' base' Z' (fun e => X (R.edge.symm e))
      (relabelVertices R hZ ho hb X ψ))
    (fun X ψ ψ₁ ψ₂ f h hf => extendedMk_add (R.face f)
      (fun f' hf' => by
        have hne : R.face.symm f' ≠ f := fun e => hf' (e ▸ (R.face.apply_symm_apply f').symm)
        simp only [relabelVertices, (h _ hne).1, (h _ hne).2]
        exact ⟨trivial, trivial⟩)
      (by
        have key : ∀ g (e : g = f), ψ g = ψ₁ g + ψ₂ g := fun g e => e ▸ hf
        simp only [relabelVertices, key _ (R.face.symm_apply_apply f), Preadditive.add_comp,
          Preadditive.comp_add]))
    (fun X ψ ψ₁ f c h hf => extendedMk_smul (R.face f) c
      (fun f' hf' => by
        have hne : R.face.symm f' ≠ f := fun e => hf' (e ▸ (R.face.apply_symm_apply f').symm)
        simp only [relabelVertices, h _ hne])
      (by
        have key : ∀ g (e : g = f), ψ g = c • ψ₁ g := fun g e => e ▸ hf
        simp only [relabelVertices, key _ (R.face.symm_apply_apply f), Linear.smul_comp,
          Linear.comp_smul]))
    (fun X X₂ g ψ => by
      have hedge : ∀ d, R.edge.symm (M'.edge (R.dart d)) = M.edge d := fun d =>
        R.edge.symm_apply_eq.2 (R.map_edge d).symm
      have hm : ∀ f', listObj (fun d => mixed (o.1 d) (X (M.edge d)) (X₂ (M.edge d)))
          (walk M (base (R.face.symm f'))) = listObj (fun y => mixed (o'.1 y)
            (X (R.edge.symm (M'.edge y))) (X₂ (R.edge.symm (M'.edge y)))) (walk M' (base' f')) :=
        fun f' => listObj_eq_of_map (fun d => by rw [ho, hedge]) (map_walk_relabel R hb f')
      have key := extendedMk_slide (k := k) (M := M') (o := o') (base := base') (Y := Z')
        (fun e => g (R.edge.symm e)) fun f' =>
          eqToHom (show discSource (Z' f') = discSource (Z (R.face.symm f')) by
            rw [hZ, Equiv.apply_symm_apply]) ≫ ψ (R.face.symm f') ≫ eqToHom (hm f')
      refine Eq.trans (congrArg _ (funext fun f' => ?_)) (key.trans
        (congrArg _ (funext fun f' => ?_)))
      · simp only [relabelVertices, Category.assoc]
        refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
        refine (listMap_eqToHom_map R.dart (fun d => toSource (o.1 d) (g (M.edge d)))
          (fun y => toSource (o'.1 y) (g (R.edge.symm (M'.edge y))))
          (fun d => ?_) (map_walk_relabel R hb f') _ _)
        have k2 : ∀ (b b' : Bool) (e e' : E) (_ : b' = b) (_ : e' = e) (p) (q),
            toSource b (g e) ≫ eqToHom q = eqToHom p ≫ toSource b' (g e') := by
          rintro b _ e _ rfl rfl p q
          simp
        exact ⟨_, _, k2 _ _ _ _ (ho d).symm (hedge d) (by rw [ho, hedge]) (by rw [ho, hedge])⟩
      · simp only [relabelVertices, Category.assoc]
        refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
        refine (listMap_eqToHom_map R.dart (fun d => toTarget (o.1 d) (g (M.edge d)))
          (fun y => toTarget (o'.1 y) (g (R.edge.symm (M'.edge y))))
          (fun d => ?_) (map_walk_relabel R hb f') _ _).symm
        have k2 : ∀ (b b' : Bool) (e e' : E) (_ : b' = b) (_ : e' = e) (p) (q),
            toTarget b (g e) ≫ eqToHom q = eqToHom p ≫ toTarget b' (g e') := by
          rintro b _ e _ rfl rfl p q
          simp
        exact ⟨_, _, k2 _ _ _ _ (ho d).symm (hedge d) (by rw [ho, hedge]) (by rw [ho, hedge])⟩)

/-- The class of a coloured graph, renamed. -/
theorem relabelNet_mk (X : E → C) (ψ : ∀ f, discSource (Z f) ⟶ boundaryWord M o base X f) :
    relabelNet R hZ ho hb k (extendedMk k M o base Z X ψ) =
      extendedMk k M' o' base' Z' (fun e => X (R.edge.symm e))
        (relabelVertices R hZ ho hb X ψ) :=
  extendedLift_mk _ _ _ _ X ψ

section Values

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]

/-- **Evaluations of renamed graphs.** -/
theorem evalTree_relabelNet {Z : F → Option (Center C)} {Z' : F' → Option (Center C)}
    (hZ : ∀ f, Z f = Z' (R.face f)) (ho : ∀ d, o.1 d = o'.1 (R.dart d))
    (hb : ∀ f, R.dart (base f) = base' (R.face f)) {f₀ : F} {f₀' : F'} {T : TreeShape}
    (h : IsTreeSphere M base Z f₀ T) (h' : IsTreeSphere M' base' Z' f₀' T) (hf : R.face f₀ = f₀')
    (x : extendedSpace k C M o base Z) :
    evalTree k o h x = evalTree k o' h' (relabelNet R hZ ho hb k x) ≫
      eqToHom (congrArg (·.1) (treeBlock_relabel R hb hZ hf)) := by
  suffices key : evalTree k o h = Linear.rightComp k _ (eqToHom (congrArg (·.1)
      (treeBlock_relabel R hb hZ hf))) ∘ₗ evalTree k o' h' ∘ₗ relabelNet R hZ ho hb k from
    LinearMap.congr_fun key x
  refine extendedHom_ext fun X ψ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, relabelNet_mk, Linear.rightComp_apply,
    evalTree_mk, evalTree_mk]
  refine evalGraph_relabel R h h' hb hZ hf ho
    (fun e => congrArg X (R.edge.symm_apply_apply e).symm) _ _ fun f p q => ?_
  simp only [relabelVertices, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have key : ∀ g (e : g = f) (a : discSource (Z f) = discSource (Z g))
      (b : boundaryWord M o base X g = boundaryWord M o base X f),
      ψ f = eqToHom a ≫ ψ g ≫ eqToHom b := by
    rintro _ rfl a b
    simp
  exact key _ (R.face.symm_apply_apply f) _ _

variable [IsAlgClosed k] [IsSpherical C] [IsFusion k C]
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)}
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [IsSpherical C] in
/-- **States are renamed like their graphs.** -/
theorem stateNetEquiv_state (hY : ∀ f, Y f = Y' (R.face f)) (ho : ∀ d, o.1 d = o'.1 (R.dart d))
    (hb : ∀ f, R.dart (base.1 f) = base'.1 (R.face f))
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) (x : extendedStateSpace k C M o base Y) :
    stateNetEquiv k M' o' base' Y' r (R.state k hY (fun f _ => hb f) r x) =
      relabelNet R (Z := leftDualColours Y) (Z' := leftDualColours Y')
        (fun f => congrArg (fun y : Option (Center C) => (show Option (DrinfeldCenter C) from y).map
          fun Z => (ᘁZ : DrinfeldCenter C)) (hY f)) ho hb k (stateNetEquiv k M o base Y r x) := by
  suffices key : (stateNetEquiv k M' o' base' Y' r).toLinearMap =
      relabelNet R (Z := leftDualColours Y) (Z' := leftDualColours Y')
        (fun f => congrArg (fun y : Option (Center C) => (show Option (DrinfeldCenter C) from y).map
          fun Z => (ᘁZ : DrinfeldCenter C)) (hY f)) ho hb k ∘ₗ
        (stateNetEquiv k M o base Y r).toLinearMap ∘ₗ
          (R.state k hY (fun f _ => hb f) r).symm.toLinearMap from
    (LinearMap.congr_fun key _).trans (by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply])
  refine discLabelIncl_hom_ext k M' o' base' Y' fun L y => ?_
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul]
    refine congrArg (c • ·) ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.coe_coe, ← state_tprod_of_agree R hY ho hb r hr L x,
      LinearEquiv.symm_apply_apply, state_tprod_of_agree R hY ho hb r hr L x]
    simp only [stateNetEquiv, LinearEquiv.trans_apply, TuraevViro.Excision.dualColourEquiv_tprod,
      TuraevViro.Excision.graphMapEquiv_apply, extendedWeightedDualGraphMap_discLabelIncl,
      discGraphClass_tprod, map_smul]
    have hprod : (∏ᶠ e, r.1 (L (R.edge e))) = ∏ᶠ e, r.1 (L e) :=
      finprod_eq_of_bijective R.edge R.edge.bijective fun _ => rfl
    rw [hprod]
    refine congrArg (_ • ·) ((relabelNet_mk R _ ho hb k _ _).trans
      (extendedMk_eq_extendedMk_of_eqToHom k _ (funext fun e => ?_) _ _ fun f' q => ?_)).symm
    · show (L (R.edge (R.edge.symm e))).out = _
      rw [Equiv.apply_symm_apply]
    have hf : R.face (R.face.symm f') = f' := R.face.apply_symm_apply f'
    have key : ∀ (y y' : Option (Center C)) (hy : y' = y) {W W' : C} (hW : W' = W)
        (φ : 𝟙_ C ⟶ discWord y' W')
        (p : discSource ((show Option (DrinfeldCenter C) from y').map
            fun Z => (ᘁZ : DrinfeldCenter C)) =
          discSource ((show Option (DrinfeldCenter C) from y).map
            fun Z => (ᘁZ : DrinfeldCenter C))),
        eqToHom p ≫ discAdjunct ((show Option (DrinfeldCenter C) from y).map
            fun Z => (ᘁZ : DrinfeldCenter C))
            ((φ ≫ eqToHom (congrArg₂ discWord hy hW)) ≫ discWordMap
              (TuraevViro.Excision.exists_discHom_rightDual_leftDual
                (show Option (DrinfeldCenter C) from y)).choose W) ≫ eqToHom hW.symm =
          discAdjunct ((show Option (DrinfeldCenter C) from y').map
              fun Z => (ᘁZ : DrinfeldCenter C))
            (φ ≫ discWordMap (TuraevViro.Excision.exists_discHom_rightDual_leftDual
                (show Option (DrinfeldCenter C) from y')).choose W') := by
      rintro y _ rfl W _ rfl φ p
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
      exact Category.comp_id _
    simp only [relabelVertices, Category.assoc]
    have hx : ∀ g (e : g = f') (a : discWord (Y' f') (boundaryWord M' o' base'.1
          (fun e => (L e).out) f') = discWord (Y' g) (boundaryWord M' o' base'.1
          (fun e => (L e).out) g)), x g = x f' ≫ eqToHom a := by
      rintro _ rfl a
      simp
    rw [hx _ hf (by rw [hf])]
    simp only [Category.assoc, eqToHom_trans]
    refine Eq.trans ?_ (key (Y (R.face.symm f')) (Y' f')
      (by rw [hY, hf]) ((boundaryWord_relabel R ho hb (fun e => (L (R.edge e)).out) f').trans q).symm (x f')
      (by simp only [hY, hf]))
    simp only [Category.assoc, eqToHom_trans_assoc]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end Values

end ShortProofs.TuraevViroExtended
