import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.FibrewiseComplete
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.InvertibleVertices
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.LevelwiseTrivial

/-!
# Trivial fibrations of cores and contractible Segal spaces

A trivial fibration of quasicategories restricts to one of cores, and the core of a fibre product
consists of the pairs of points of cores. A discretely fibrant Segal space with contractible levels
has contractible vertices, and over it every vertex starts equivalences over all edges.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace SSet

/-- A trivial fibration of quasicategories restricts to a trivial fibration of cores. -/
theorem rlp_coreMap {S S' : SSet.{u}} [Quasicategory S] [Quasicategory S']
    (hS' : HasEquivalenceHornFillers S') (F : S ⟶ S')
    (hF : (MorphismProperty.monomorphisms SSet.{u}).rlp F) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (coreMap F) := by
  let T := S'.core
  have : KanComplex (T : SSet.{u}) := kanComplex_core hS'
  have hq := MorphismProperty.of_isPullback (isPullback_fromPreimage F T) hF
  have : Fibration (T.fromPreimage F) := by
    rw [fibration_iff]
    exact fun _ _ i hi ↦ hq i (J_le_monomorphisms _ hi)
  have : KanComplex (T.preimage F : SSet.{u}) := isFibrant_of_fibration (T.fromPreimage F)
  have le : T.preimage F ≤ S.core := le_core_of_isKan _
  have h : S.core ≤ T.preimage F := core_le_preimage F
  have : IsIso (Subcomplex.homOfLE h) := ⟨Subcomplex.homOfLE le, rfl, rfl⟩
  rw [show coreMap F = Subcomplex.homOfLE h ≫ T.fromPreimage F from rfl]
  exact (MorphismProperty.cancel_left_of_respectsIso _ (Subcomplex.homOfLE h) _).2 hq

/-- The core of a fibre product along a Kan fibration of cores is the pairs of points of cores. -/
theorem core_eq_preimage_inf {S S₁ S₂ S₀ : SSet.{u}} {f₁ : S ⟶ S₁} {f₂ : S ⟶ S₂} {g₁ : S₁ ⟶ S₀}
    {g₂ : S₂ ⟶ S₀} (sq : IsPullback f₁ f₂ g₁ g₂) [KanComplex (S₁.core : SSet.{u})]
    [Fibration (coreMap g₂)] : S.core = S₁.core.preimage f₁ ⊓ S₂.core.preimage f₂ := by
  refine le_antisymm (le_inf (core_le_preimage f₁) (core_le_preimage f₂)) fun m x hx ↦ ?_
  let T := S₁.core.preimage (pullback.fst g₁ g₂) ⊓ S₂.core.preimage (pullback.snd g₁ g₂)
  have : Fibration (restrictMap (pullback.fst g₁ g₂) (T := T) inf_le_left) := by
    rw [fibration_iff]
    exact MorphismProperty.of_isPullback
      (isPullback_coreMap (g₁ := g₁) (g₂ := g₂) inf_le_left inf_le_right).flip
      ((fibration_iff _).1 inferInstance)
  have : KanComplex (T : SSet.{u}) :=
    isFibrant_of_fibration (restrictMap (pullback.fst g₁ g₂) (T := T) inf_le_left)
  let e := sq.isoPullback
  have he : e.hom.app m x ∈ T.obj m := by
    refine ⟨?_, ?_⟩
    · show (pullback.fst g₁ g₂).app m (e.hom.app m x) ∈ S₁.core.obj m
      exact Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom
        (NatTrans.congr_app sq.isoPullback_hom_fst m) x) hx.1
    · show (pullback.snd g₁ g₂).app m (e.hom.app m x) ∈ S₂.core.obj m
      exact Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom
        (NatTrans.congr_app sq.isoPullback_hom_snd m) x) hx.2
  refine Set.mem_of_eq_of_mem (y := e.inv.app m (e.hom.app m x)) ?_
    (core_le_preimage e.inv m (le_core_of_isKan T m he))
  have h := congrArg (fun φ : S ⟶ S ↦ φ.app m x) e.hom_inv_id
  simpa using h.symm

end SSet

namespace Canon.SimplicialSpace

/-- The vertices of a discretely fibrant Segal space with contractible levels map to a point by a
trivial fibration. -/
theorem rlp_levelVertices_of_contractible {Z : SimplicialSpace.{u}} (hZ : Z.IsDiscretelyFibrant)
    (sZ : Z.IsSegalSpace) (hw : ∀ b, IsWeakEquivalence (terminal.from (Z.obj b))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (levelVerticesMap (isTerminalPoint.from Z)) := by
  let F := isTerminalPoint.from Z
  have hF : IsDiscreteFibration F := fun K L c hc ↦ by
    have := hZ c hc
    have := isIso_of_isTerminal (isTerminalMapSpace (discreteSpace L) isTerminalPoint)
      (isTerminalMapSpace (discreteSpace K) isTerminalPoint)
      (mapSpace.precomp (discreteSpaceMap c) point)
    have e : relativeRestriction F c = mapSpace.precomp (discreteSpaceMap c) Z ≫
        inv (pullback.snd (mapSpace.precomp (discreteSpaceMap c) point) (discretePostcomp F K)) :=
      (IsIso.eq_comp_inv _).2 (pullback.lift_snd _ _ _)
    rw [e]
    infer_instance
  refine rlp_levelVerticesMap_of_levelwise hF hZ isDiscretelyFibrant_point sZ
    (isCompleteSegalSpace_const _ (kanComplex_discreteSSet _)).toIsSegalSpace fun b ↦ ?_
  have h₁ : IsTerminal (discreteSSet PUnit.{u + 1}) := IsTerminal.ofUniqueHom
    (fun X ↦ ({ app := fun _ ↦ ↾fun _ ↦ PUnit.unit, naturality := fun _ _ _ ↦ rfl } :
      X ⟶ discreteSSet PUnit.{u + 1}))
    fun _ _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  have : IsIso (terminal.from (point.obj b)) := isIso_of_isTerminal h₁ terminalIsTerminal _
  refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso
    (terminal.from (point.obj b)))).1 ?_
  rw [Subsingleton.elim (F.app b ≫ terminal.from (point.obj b)) (terminal.from _)]
  exact hw b

/-- Over a discretely fibrant simplicial space whose edges are equivalent to their sources every
vertex of a discrete fibration starts an equivalence over each edge starting at its image. -/
theorem hasLiftingProperty_invertibleArrowsOver_of_source {Z Z' : SimplicialSpace.{u}}
    {F : Z ⟶ Z'} (hF : IsDiscreteFibration F) (hd : Z.IsDiscretelyFibrant)
    (hd' : Z'.IsDiscretelyFibrant) (hZ : Z.IsSegalSpace) (hZ' : Z'.IsSegalSpace)
    (hdw : IsWeakEquivalence (Z'.map (SimplexCategory.δ (1 : Fin 2)).op)) :
    HasLiftingProperty (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι
      (SSet.invertibleArrowsOver (levelVerticesMap F)) := by
  have := hZ'.isKan (op ⦋0⦌)
  refine hasLiftingProperty_invertibleArrowsOver_of_π₀ hF hd hd' hZ fun y ↦ ?_
  let d := Z'.map (SimplexCategory.δ (1 : Fin 2)).op
  let q := F.app (op ⦋0⦌)
  have : Fibration d := hd'.fibration_map _
  have := hZ'.isKan (op ⦋1⦌)
  let κ := homotopyFiberProduct.lift (pullback.fst d q) (pullback.snd d q) pullback.condition
  have hκ : IsWeakEquivalence κ :=
    isWeakEquivalence_pullback_lift _ _ (IsPullback.of_hasPullback d q)
  have hs : IsWeakEquivalence (pullback.snd d q) :=
    .of_rlp (MorphismProperty.of_isPullback (IsPullback.of_hasPullback d q) hdw.rlp_of_fibration)
  obtain ⟨r, rfl⟩ := hκ.bijective_mapπ₀.2 y
  induction r with
  | mk p =>
    refine ⟨_, Z.isInvertibleEdge_σ ((pullback.snd d q).app _ p), ?_⟩
    let Φ : Z.obj (op ⦋1⦌) ⟶ pullback d q := pullback.lift (F.app (op ⦋1⦌))
      (Z.map (SimplexCategory.δ (1 : Fin 2)).op) (F.naturality _).symm
    have eΦ : Φ ≫ κ = homotopyFiberProduct.lift (F.app (op ⦋1⦌))
        (Z.map (SimplexCategory.δ (1 : Fin 2)).op) (F.naturality _).symm :=
      (homotopyFiberProduct.comp_lift Φ pullback.condition).trans
        (homotopyFiberProduct.lift_congr (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))
    rw [← eΦ, SSet.mapπ₀_mk]
    refine Eq.trans ?_ (congrArg (SSet.mapπ₀ κ) (hs.bijective_mapπ₀.1
      (a₁ := SSet.π₀.mk (Φ.app _ ((Z.σ 0).app _ ((pullback.snd d q).app _ p)))) ?_))
    · rw [SSet.mapπ₀_mk]
      rfl
    · rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
      refine congrArg SSet.π₀.mk ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.lift_snd (F.app (op ⦋1⦌)) (Z.map (SimplexCategory.δ (1 : Fin 2)).op)
          (F.naturality _).symm) _) _).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (Z.δ_comp_σ_succ (i := (0 : Fin 1))) _) _

/-- Over a discretely fibrant simplicial space with contractible levels every vertex of a discrete
fibration starts an equivalence over each edge starting at its image. -/
theorem hasLiftingProperty_invertibleArrowsOver_of_contractible {Z Z' : SimplicialSpace.{u}}
    {F : Z ⟶ Z'} (hF : IsDiscreteFibration F) (hd : Z.IsDiscretelyFibrant)
    (hd' : Z'.IsDiscretelyFibrant) (hZ : Z.IsSegalSpace) (hZ' : Z'.IsSegalSpace)
    (hw : ∀ b, IsWeakEquivalence (terminal.from (Z'.obj b))) :
    HasLiftingProperty (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι
      (SSet.invertibleArrowsOver (levelVerticesMap F)) :=
  hasLiftingProperty_invertibleArrowsOver_of_source hF hd hd' hZ hZ'
    ((IsWeakEquivalence.comp_iff_left (hw (op ⦋0⦌))).1 (by
      rw [Subsingleton.elim (Z'.map (SimplexCategory.δ (1 : Fin 2)).op ≫
        terminal.from (Z'.obj (op ⦋0⦌))) (terminal.from _)]
      exact hw _))

end Canon.SimplicialSpace
