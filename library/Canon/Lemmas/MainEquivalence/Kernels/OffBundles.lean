import Canon.Lemmas.MainEquivalence.Kernels.GluedMaps
import Canon.Lemmas.MainEquivalence.Uniformisation.PointCover
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.PositionDegree

/-!
# The bundles of a chain off a rational point

Let the only modification of a chain on a curve be at a rational point.  Off the point all its
bundles are one.  So a bundle off the point in one on the curve to which the first bundle maps is in
the last bundle, too, naturally in the chain.

## Main definitions and results

* `SatakeTheory.MainEquivalence.cutMapOver`: the bundle off the point in the last one.
* `SatakeTheory.MainEquivalence.cutMapOver_naturality`: it is natural.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
  LanglandsStatement
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.HeckeKernel SatakeTheory.Tori
open SatakeTheory.PointFibre (constantPoint)

namespace SatakeTheory.MainEquivalence

section Curve

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)

/-- The part of the curve off a rational point lies in that of a node punctured there. -/
theorem exists_offToNode {ρ : ModuleOperation.{u + 1}} {R : CommAlgCat.{u} k}
    {y : Fin ρ.tgt.size → (testScheme R ⟶ X)} {N : GlobalNode ρ}
    (h : N.puncturedPoints y = {constantPoint x R}) :
    ∃ ν : (pointCover ht).off.obj (op R) ⟶ N.domain y,
      ν ≫ nodeι y N = offInclusion (pointCover ht) R := by
  have hr : Set.range ((pointCover ht).offMap.app (op R)).left.base ⊆
      Set.range (nodeι y N).left.base := by
    rw [range_nodeι h]
    rintro _ ⟨z, rfl⟩ hz
    exact z.2 ((IsUniformizerAt.fst_eq_iff_mem_range x R _).2 hz)
  refine ⟨Over.homMk (IsOpenImmersion.lift (nodeι y N).left
    ((pointCover ht).offMap.app (op R)).left hr) ?_, ?_⟩
  · rw [← Over.w (nodeι y N), IsOpenImmersion.lift_fac_assoc]
    exact Over.w ((pointCover ht).offMap.app (op R))
  · exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

end Curve

section Off

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {R : CommAlgCat.{u} k}
  {T : SchemeTorsor G ((pointCover ht).off.obj (op R))} {E : SchemeTorsor G (X ⊗ testScheme R)}
  (q : MapOver (offInclusion (pointCover ht) R) T E)

section Node

variable {A : GlobalChain.{u, u + 1} X G} {N : GlobalNode A.operation}
  (hN : N.puncturedPoints A.points = {constantPoint x A.algebra}) {c₀ c₁ : GlobalCut A.operation}
  (h₀ : c₀.1 ≤ N) (h₁ : c₁.1 ≤ N) {φ : R ⟶ A.algebra}
  (j : MapOver (X ◁ testHom φ) (cutWhole A c₀) E)

/-- The bundle off the point in that of a node, for a bundle that maps to the first one. -/
def nodeMapOver : MapOver (exists_offToNode ht hN).choose
    (T.pullback ((pointCover ht).off.map φ.op)) (A.torsor N) :=
  ((nodeToCut h₀).comp j).lift ((MapOver.ofPullback T ((pointCover ht).off.map φ.op)).comp q) _
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X ◁ testHom φ)
      (exists_offToNode ht hN).choose_spec).trans (offInclusion_naturality (pointCover ht) φ).symm))

theorem nodeMapOver_hom : (nodeMapOver q hN h₀ j).hom ≫ (nodeToCut h₀).hom ≫ j.hom =
    T.pullbackFst ((pointCover ht).off.map φ.op) ≫ q.hom :=
  MapOver.lift_hom_fst _ _ _ _

/-- The bundle off the point in the last one. -/
def cutMapOver : MapOver (offInclusion (pointCover ht) A.algebra)
    (T.pullback ((pointCover ht).off.map φ.op)) (cutWhole A c₁) :=
  (nodeMapOver q hN h₀ j).compOver (nodeToCut h₁) (exists_offToNode ht hN).choose_spec

theorem cutMapOver_hom : (cutMapOver q hN h₀ h₁ j).hom =
    (nodeMapOver q hN h₀ j).hom ≫ (nodeToCut h₁).hom :=
  rfl

end Node

section Map

variable {A A' : GlobalChain.{u, u + 1} X G} (f : GlobalChain.Hom A A')
  {N : GlobalNode A.operation} {N' : GlobalNode A'.operation}
  (hN : N.puncturedPoints A.points = {constantPoint x A.algebra})
  (hN' : N'.puncturedPoints A'.points = {constantPoint x A'.algebra})
  {c₀ c₁ : GlobalCut A.operation} {c₀' c₁' : GlobalCut A'.operation}
  (h₀ : c₀.1 ≤ N) (h₁ : c₁.1 ≤ N) (h₀' : c₀'.1 ≤ N') (h₁' : c₁'.1 ≤ N')
  (e₀ : c₀.1 ≤ c₀'.1.lift f.operation) (e₁ : c₁.1 ≤ c₁'.1.lift f.operation)
  (eN : N ≤ N'.lift f.operation) {φ : R ⟶ A.algebra} {φ' : R ⟶ A'.algebra}
  {j : MapOver (X ◁ testHom φ) (cutWhole A c₀) E}
  {j' : MapOver (X ◁ testHom φ') (cutWhole A' c₀') E}
  (hj : (cutTorsor f e₀).hom ≫ j.hom = j'.hom)
  (r : MapOver ((pointCover ht).off.map f.map.op) (T.pullback ((pointCover ht).off.map φ'.op))
    (T.pullback ((pointCover ht).off.map φ.op)))
  (hr : r.hom ≫ T.pullbackFst ((pointCover ht).off.map φ.op) =
    T.pullbackFst ((pointCover ht).off.map φ'.op))

theorem offMap_nodeTorsor :
    (exists_offToNode ht hN').choose ≫ GlobalChain.liftDomain f.operation f.map f.points_eq N' ≫
      GlobalNode.restrictDomain A.points eN =
        (pointCover ht).off.map f.map.op ≫ (exists_offToNode ht hN).choose := by
  have hν := (exists_offToNode ht hN).choose_spec
  have hν' := (exists_offToNode ht hN').choose_spec
  refine graphsComplement.hom_ext ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (liftDomain_nodeι f eN)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X ◁ testHom f.map) hν').trans ?_)))
  exact (offInclusion_naturality (pointCover ht) f.map).symm.trans
    ((congrArg (_ ≫ ·) hν.symm).trans (Category.assoc _ _ _).symm)

include hj hr in
theorem nodeMapOver_naturality : (nodeMapOver q hN' h₀' j').hom ≫ (nodeTorsor f eN).hom =
    r.hom ≫ (nodeMapOver q hN h₀ j).hom := by
  refine ((nodeToCut h₀).comp j).isPullback.hom_ext ?_ ?_
  · have h₁ : ((nodeTorsor f eN).hom ≫ (nodeToCut h₀).hom) ≫ j.hom =
        (nodeToCut h₀').hom ≫ j'.hom := by
      rw [← nodeToCut_cutTorsor f h₀ h₀' e₀ eN, Category.assoc, hj]
    have h₃ := nodeMapOver_hom q hN' h₀' j'
    have h₄ := nodeMapOver_hom q hN h₀ j
    show ((nodeMapOver q hN' h₀' j').hom ≫ (nodeTorsor f eN).hom) ≫ (nodeToCut h₀).hom ≫ j.hom =
      (r.hom ≫ (nodeMapOver q hN h₀ j).hom) ≫ (nodeToCut h₀).hom ≫ j.hom
    rw [Category.assoc, Category.assoc, h₄, ← Category.assoc r.hom, hr, ← h₃, ← h₁, Category.assoc]
  · have h₁ := (nodeTorsor f eN).isPullback.w
    have h₂ := (nodeMapOver q hN' h₀' j').isPullback.w
    have h₃ := (nodeMapOver q hN h₀ j).isPullback.w
    have h₄ := r.isPullback.w
    have h₅ := offMap_nodeTorsor (ht := ht) f hN hN' eN
    show ((nodeMapOver q hN' h₀' j').hom ≫ (nodeTorsor f eN).hom) ≫ (A.torsor N).proj =
      (r.hom ≫ (nodeMapOver q hN h₀ j).hom) ≫ (A.torsor N).proj
    rw [Category.assoc, h₁, ← Category.assoc, h₂, Category.assoc, h₅, Category.assoc, h₃,
      ← Category.assoc r.hom, h₄, Category.assoc]

include eN hj hr in
/-- **The maps off the point are natural.** -/
theorem cutMapOver_naturality : (cutMapOver q hN' h₀' h₁' j').hom ≫ (cutTorsor f e₁).hom =
    r.hom ≫ (cutMapOver q hN h₀ h₁ j).hom := by
  have h₂ := nodeToCut_cutTorsor f h₁ h₁' e₁ eN
  have h₃ := nodeMapOver_naturality q f hN hN' h₀ h₀' e₀ eN hj r hr
  rw [cutMapOver_hom, cutMapOver_hom, Category.assoc, h₂, ← Category.assoc, h₃, Category.assoc]

end Map

end Off

end SatakeTheory.MainEquivalence
