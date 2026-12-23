/-
Another first side of an ordinary 2-cell, on the state spaces of extended surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.EdgeErasure

/-!
# The states of an extended surface read from other first sides

In the ordinary 2-cells the vertices of a state may be read from other first sides, by turning
them; in the discs the first side is that of the marked point and stays.  This is an isomorphism
of the state spaces that intertwines the cylinder operators.

* `TuraevViro.Excision.discWordTurn`: the vertex of a 2-cell read from another first side.
* `TuraevViro.Excision.rebaseState`, `TuraevViro.Excision.rebaseState_tprod`: the isomorphism and
  its value on the vertices of a labelling.
* `TuraevViro.Excision.rebaseState_comp_cylinder`: it intertwines the cylinder operators.
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

universe w v u t

noncomputable section

namespace TuraevViro.Excision

open ShortProofs.TuraevViroExtended

section Turn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- The vertex of a 2-cell read from the side `d'` in the place of `d`: turned in an ordinary
2-cell, and the same in a disc. -/
def discWordTurn (A : D → C) {d d' : D} (h : M.face d = M.face d') :
    ∀ y : Option (Center C), (y ≠ none → d = d') →
      (𝟙_ C ⟶ discWord y (listObj A (walk M d))) → (𝟙_ C ⟶ discWord y (listObj A (walk M d')))
  | none, _ => turnWalk M A h
  | some y, hy => fun ψ => ψ ≫ eqToHom (congrArg (fun x => discWord (some y) (listObj A (walk M x)))
      (hy (Option.some_ne_none y)))

/-- A disc keeps its vertex. -/
theorem discWordTurn_of_eq (A : D → C) {d : D} :
    ∀ (y : Option (Center C)) (hy : y ≠ none → d = d)
      (ψ : 𝟙_ C ⟶ discWord y (listObj A (walk M d))),
      discWordTurn A rfl y hy ψ = ψ
  | none, _, ψ => turnWalk_self A rfl ψ
  | some _, _, ψ => by
    show ψ ≫ eqToHom _ = ψ
    rw [eqToHom_refl, Category.comp_id]

/-- Reading from another side is natural in the colours of the discs. -/
theorem discWordTurn_comp_discWordMap (A : D → C) {d d' : D} (h : M.face d = M.face d') :
    ∀ {y y' : Option (Center C)} (g : DiscHom y y') (hy : y ≠ none → d = d')
      (hy' : y' ≠ none → d = d') (ψ : 𝟙_ C ⟶ discWord y (listObj A (walk M d))),
      discWordTurn A h y' hy' (ψ ≫ discWordMap g _) =
        discWordTurn A h y hy ψ ≫ discWordMap g _ := by
  intro y y' g hy hy' ψ
  rcases y with _ | y <;> rcases y' with _ | y'
  · exact (congrArg (discWordTurn A h none hy') (Category.comp_id ψ)).trans
      (Category.comp_id _).symm
  · exact g.elim
  · exact g.elim
  · obtain rfl := hy (Option.some_ne_none y)
    show (ψ ≫ _) ≫ eqToHom _ = (ψ ≫ eqToHom _) ≫ _
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id]

end Turn

section Adjunct

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- The string-net vertex of a vertex read from another side. -/
theorem discAdjunct_discWordTurn (A : D → C) {d d' : D} (h : M.face d = M.face d')
    (y : Option (DrinfeldCenter C)) (hy : y ≠ none → d = d')
    (hy' : (y.map fun Z => (Zᘁ : DrinfeldCenter C)) ≠ none → d = d')
    (ψ : 𝟙_ C ⟶ discWord (y.map fun Z => (Zᘁ : DrinfeldCenter C)) (listObj A (walk M d))) :
    discAdjunct y (discWordTurn A h (y.map fun Z => (Zᘁ : DrinfeldCenter C)) hy' ψ) =
      discTurn M A h y hy (discAdjunct y ψ) := by
  rcases y with _ | y
  · rfl
  · obtain rfl := hy (Option.some_ne_none y)
    show discAdjunct (some y) (ψ ≫ eqToHom _) = discAdjunct (some y) ψ ≫ eqToHom _
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id]

end Adjunct

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  {base base' : {b : F → D // ∀ f, M.face (b f) = f}} (Y : F → Option (Center C))
  (hY : ∀ f, Y f ≠ none → base.1 f = base'.1 f)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C] in
include hY in
/-- The discs keep their first sides when the colours are replaced by left duals. -/
theorem base_eq_of_leftDualColours_ne_none (f : F) (hf : leftDualColours Y f ≠ none) :
    base.1 f = base'.1 f :=
  hY f fun h => hf (by simp only [leftDualColours, h]; rfl)

/-- The states read from other first sides. -/
def rebaseState :
    extendedStateSpace k C M o base Y ≃ₗ[k] extendedStateSpace k C M o base' Y :=
  (dualColourEquiv k M o base Y).trans <|
    (netTransfer k r (extendedRebase k o (fun f => (base.2 f).trans (base'.2 f).symm)
      (base_eq_of_leftDualColours_ne_none Y hY))).trans
      (dualColourEquiv k M o base' Y).symm

/-- **Other first sides intertwine the cylinder operators.** -/
theorem rebaseState_comp_cylinder :
    (rebaseState k o Y hY r).toLinearMap ∘ₗ cylinderOperator k M o base Y r =
      cylinderOperator k M o base' Y r ∘ₗ (rebaseState k o Y hY r).toLinearMap := by
  have h1 := dualColourEquiv_comp_cylinder k M o base Y r
  have h2 := netTransfer_comp_cylinder k r
    (extendedRebase k o (fun f => (base.2 f).trans (base'.2 f).symm)
      (base_eq_of_leftDualColours_ne_none Y hY)) (Equiv.refl V)
    (extendedRebase_comp_loops k o _ _)
  have h3 := dualColourEquiv_comp_cylinder k M o base' Y r
  refine LinearMap.ext fun x => (dualColourEquiv k M o base' Y).injective ?_
  have e3 := LinearMap.congr_fun h3 (rebaseState k o Y hY r x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e3 ⊢
  rw [e3]
  unfold rebaseState
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact (congrArg _ (LinearMap.congr_fun h1 x)).trans (LinearMap.congr_fun h2 _)

omit [IsSpherical C] in
/-- The turned states with discs coloured by duals, on the vertices of a labelling. -/
theorem netTransfer_extendedRebase_tprod {W : F → Option (DrinfeldCenter C)}
    (hW : ∀ f, W f ≠ none → base.1 f = base'.1 f)
    (hWd : ∀ f, ((W f).map fun Z => (Zᘁ : DrinfeldCenter C)) ≠ none → base.1 f = base'.1 f)
    (l : E → SimpleClass C)
    (φ : ∀ f, 𝟙_ C ⟶ discWord ((W f).map fun Z => (Zᘁ : DrinfeldCenter C))
      (boundaryWord M o base.1 (fun e => (l e).out) f)) :
    netTransfer k r (extendedRebase k o (fun f => (base.2 f).trans (base'.2 f).symm) hW)
        (discLabelIncl k M o base (fun f => (W f).map fun Z => (Zᘁ : DrinfeldCenter C)) l
          (PiTensorProduct.tprod k φ)) =
      discLabelIncl k M o base' (fun f => (W f).map fun Z => (Zᘁ : DrinfeldCenter C)) l
        (PiTensorProduct.tprod k fun f => discWordTurn (leg M o fun e => (l e).out)
          ((base.2 f).trans (base'.2 f).symm) _ (hWd f) (φ f)) := by
  apply (graphMapEquiv k M o base' W r).injective
  rw [graphMapEquiv_apply, weightedMap_netTransfer, graphMapEquiv_apply,
    extendedWeightedDualGraphMap_discLabelIncl, extendedWeightedDualGraphMap_discLabelIncl,
    map_smul, discGraphClass_tprod, discGraphClass_tprod]
  refine congrArg (_ • ·) ((extendedRebase_mk k o _ hW _ _).trans ?_)
  congr 1
  funext f
  exact (discAdjunct_discWordTurn _ _ (W f) (hW f) (hWd f) (φ f)).symm

omit [IsSpherical C] in
/-- **The value on the vertices of a labelling**: every vertex is read from its new side. -/
theorem rebaseState_tprod (l : E → SimpleClass C)
    (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)) :
    rebaseState k o Y hY r (discLabelIncl k M o base Y l (PiTensorProduct.tprod k ψ)) =
      discLabelIncl k M o base' Y l (PiTensorProduct.tprod k fun f =>
        discWordTurn (leg M o fun e => (l e).out) ((base.2 f).trans (base'.2 f).symm) (Y f) (hY f)
          (ψ f)) := by
  have hW := base_eq_of_leftDualColours_ne_none Y hY
  have hWd : ∀ f, ((leftDualColours Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) ≠ none →
      base.1 f = base'.1 f := fun f hf => hW f fun h => hf (by rw [h]; rfl)
  apply (dualColourEquiv k M o base' Y).injective
  rw [rebaseState, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, dualColourEquiv_tprod, dualColourEquiv_tprod]
  refine (netTransfer_extendedRebase_tprod k o r hW hWd l _).trans ?_
  congr 2
  funext f
  exact discWordTurn_comp_discWordMap _ _ _ (hY f) (hWd f) (ψ f)

end TuraevViro.Excision
