import Canon.Lemmas.StatementNotions.AmpleGenerator.AmplePullback
import Canon.Lemmas.StatementNotions.AmpleGenerator.ProjectiveLine
import Canon.Lemmas.StatementNotions.AmpleGenerator.Represented
import Canon.Lemmas.StatementNotions.AmpleGenerator.Sections
import Canon.Lemmas.StatementNotions.AmpleLineBundle.Basic

/-!
# Positive line bundles on the stack of points of a scheme

A power of a line bundle on the stack of points of `X` comes from an ample line bundle on the moduli
space `U` of the points in `U` exactly if the line bundle is ample on `U`. On the projective line
`𝒪(1)` is such a line bundle, and its dual is not.

## Main results

* `StatementNotions.exists_isModuliSpace_iff`: ampleness on the moduli space.
* `StatementNotions.twistOne`, `StatementNotions.dualTwistOne`: the two line bundles.
-/

universe u v w

open CategoryTheory Limits AlgebraicGeometry StackModule

namespace StatementNotions

open Scheme.Modules hiding pullback

/-- The values of a tensor power. -/
theorem nonempty_tensorPow_obj_iso {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}
    (L : StackModule π) (y : Y) : ∀ m, Nonempty ((L.tensorPow m).obj y ≅ tensorPower (L.obj y) m)
  | 0 => ⟨pullbackUnitIso _⟩
  | m + 1 => (nonempty_tensorPow_obj_iso L y m).map fun e => tensorMapIso e (Iso.refl _)

/-- **A power of a line bundle comes from an ample one on the moduli space `U` exactly if it is
ample on `U`.** -/
theorem exists_isModuliSpace_iff {k : Type u} [Field k] {U X : Over (Spec (CommRingCat.of k))}
    (j : U ⟶ X) [Mono j] {L : StackModule (Over.forget X)} (hL : L.IsLineBundle) :
    (∃ (M : Cocone ((pointsIn j).ι ⋙ Over.forget X)) (m : ℕ) (N : M.pt.left.Modules),
      IsModuliSpace M ∧ 0 < m ∧ (L.tensorPow m).sections ≠ ⊥ ∧ IsAmple N ∧
        Nonempty (ofScheme M.ι.app M.w N ≅ (L.tensorPow m).pullback (pointsIn j).ι)) ↔
      IsAmple (L.obj (Over.mk j)) ∧ ∃ m > 0, (L.tensorPow m).sections ≠ ⊥ := by
  refine ⟨fun ⟨M, m, N, hM, hm, hs, hN, ⟨e⟩⟩ => ⟨?_, m, hm, hs⟩, fun ⟨h, m, hm, hs⟩ =>
    ⟨pointsInCocone j, m, _, isModuliSpace_pointsInCocone j, hm, hs,
      (isAmple_tensorPower_iff h.1 hm).2 h, ?_⟩⟩
  · have := hN.1.isQuasicoherent
    rw [ofScheme_eq] at e
    obtain ⟨c⟩ := hM.nonempty_isColimit
    have h1 := c.isIso_ι_app_of_isTerminal _ (isTerminalInclusionPoint j)
    have h2 : IsIso (M.ι.app (inclusionPoint j)).left :=
      ((Over.forget _).mapIso (asIso _)).isIso_hom
    obtain ⟨e'⟩ := nonempty_tensorPow_obj_iso L (Over.mk j) m
    exact (isAmple_tensorPower_iff (isInvertible_of_rank_one (hL.isLocallyFree _)) hm).1
      (isAmple_of_iso (hN.pullback (M.ι.app (inclusionPoint j)).left)
        (isoApp e (inclusionPoint j) ≪≫ e'))
  · obtain ⟨e'⟩ := nonempty_tensorPow_obj_iso L (Over.mk j) m
    exact (@nonempty_ofScheme_iso_iff _ _ _ _ j _ _ _
      (isInvertible_tensorPower h.1 m).isQuasicoherent).2 ⟨e'.symm⟩

/-- A power of a module on the stack of points of `X` has a non-zero section exactly if the power of
its value at the universal point has one. -/
theorem sections_tensorPow_ne_bot_iff {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    (L : StackModule (Over.forget X)) (m : ℕ) : (L.tensorPow m).sections ≠ ⊥ ↔
      ∃ s : Γ(tensorPower (L.obj (Over.mk (𝟙 X))) m, ⊤), s ≠ 0 := by
  obtain ⟨e⟩ := nonempty_tensorPow_obj_iso L (Over.mk (𝟙 X)) m
  exact (sections_ne_bot_iff Over.mkIdTerminal).trans
    ⟨exists_ne_zero_of_iso e, exists_ne_zero_of_iso e.symm⟩

/-- A positive power of an ample line bundle has a non-zero section. -/
theorem exists_sections_ne_bot {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [h : Nonempty X.left] {L : StackModule (Over.forget X)}
    (hL : IsAmple (L.obj (Over.mk (𝟙 X)))) : ∃ m > 0, (L.tensorPow m).sections ≠ ⊥ := by
  obtain ⟨m, hm, hs⟩ := @IsAmple.exists_ne_zero _ _ h hL
  exact ⟨m, hm, (sections_tensorPow_ne_bot_iff L m).2 hs⟩

section ProjectiveLine

variable (k : Type) [Field k]

/-- The projective line has a point. -/
instance nonempty_projectiveLine : Nonempty (projectiveLine k).left :=
  have := projectiveLine.isSmoothProjectiveCurve_hom k
  have := ClassicalLanglands.CurveBridge.isIntegral (projectiveLine k).hom
  inferInstance

/-- The sheaf `𝒪(1)` on the projective line, as a line bundle on the stack of its points. -/
noncomputable def twistOne : StackModule (Over.forget (projectiveLine k)) :=
  schemeModule _ ((SatakeTheory.projectiveLineCharts k).twist 1)

/-- The dual of `𝒪(1)`, as a line bundle on the stack. -/
noncomputable def dualTwistOne : StackModule (Over.forget (projectiveLine k)) :=
  schemeModule _ (dual ((SatakeTheory.projectiveLineCharts k).twist 1))

/-- The sheaf `𝒪(1)` is a line bundle. -/
theorem isLineBundle_twistOne : (twistOne k).IsLineBundle :=
  isLineBundle_schemeModule (isInvertible_twist _ 1)

/-- Its dual is a line bundle. -/
theorem isLineBundle_dualTwistOne : (dualTwistOne k).IsLineBundle :=
  isLineBundle_schemeModule (isInvertible_twist _ 1).dual

/-- The class of the dual is the inverse. -/
theorem universalClass_dualTwistOne : universalClass (isLineBundle_dualTwistOne k) =
    (universalClass (isLineBundle_twistOne k))⁻¹ :=
  (universalClass_schemeModule _).trans <| (Scheme.LineClass.inv_mk _).symm.trans <|
    congrArg _ (universalClass_schemeModule (isInvertible_twist _ 1)).symm

/-- The sheaf `𝒪(1)` generates the Picard group. -/
theorem zpowers_twistOne : Subgroup.zpowers (universalClass (isLineBundle_twistOne k)) = ⊤ :=
  (congrArg _ (universalClass_schemeModule (isInvertible_twist _ 1))).trans (zpowers_twist_one k)

/-- Its dual generates the Picard group. -/
theorem zpowers_dualTwistOne :
    Subgroup.zpowers (universalClass (isLineBundle_dualTwistOne k)) = ⊤ := by
  rw [universalClass_dualTwistOne, Subgroup.zpowers_inv, zpowers_twistOne]

/-- The sheaf `𝒪(1)` is ample. -/
theorem isAmple_twistOne : IsAmple ((twistOne k).obj (Over.mk (𝟙 _))) :=
  isAmple_of_iso (isAmple_twist (SatakeTheory.projectiveLineCharts k) one_pos)
    (schemeModuleObjIso (isInvertible_twist _ 1)).symm

/-- Its dual is not. -/
theorem not_isAmple_dualTwistOne : ¬ IsAmple ((dualTwistOne k).obj (Over.mk (𝟙 _))) := fun h =>
  not_isAmple_dual_twist k one_pos
    (isAmple_of_iso h (schemeModuleObjIso (isInvertible_twist _ 1).dual))

/-- The positive powers of the dual have no sections but zero. -/
theorem sections_dualTwistOne_eq_bot {m : ℕ} (hm : 0 < m) :
    ((dualTwistOne k).tensorPow m).sections = ⊥ := by
  by_contra h
  have := projectiveLine.isSmoothProjectiveCurve_hom k
  have := ClassicalLanglands.CurveBridge.isIntegral (projectiveLine k).hom
  have hO := isInvertible_twist (SatakeTheory.projectiveLineCharts k) 1
  obtain ⟨φ⟩ := nonempty_tensorPower_iso (hO.dual.of_iso (schemeModuleObjIso hO.dual).symm)
    (schemeModuleObjIso hO.dual) m
  obtain ⟨s, hs⟩ := exists_ne_zero_of_iso φ
    ((sections_tensorPow_ne_bot_iff (dualTwistOne k) m).1 h)
  obtain ⟨x, hx⟩ := exists_mem_nonvanishingLocus (isInvertible_tensorPower hO.dual m) hs
  exact projectiveLine.not_isAffine k (isAffine_of_mem_nonvanishingLocus (isField_projectiveLine k)
    (isAmple_twist (SatakeTheory.projectiveLineCharts k) one_pos) hm hx)

/-- The inclusion of a chart of the projective line. -/
noncomputable def chartInclusion : Over.mk (((SatakeTheory.projectiveLineCharts k).chart
    (0 : Fin 2)).ι ≫ (projectiveLine k).hom) ⟶ projectiveLine k :=
  Over.homMk ((SatakeTheory.projectiveLineCharts k).chart (0 : Fin 2)).ι

/-- The chart is an open subscheme. -/
instance : IsOpenImmersion (chartInclusion k).left :=
  inferInstanceAs (IsOpenImmersion ((SatakeTheory.projectiveLineCharts k).chart (0 : Fin 2)).ι)

/-- The inclusion is a monomorphism. -/
instance : Mono (chartInclusion k) :=
  Over.mono_of_mono_left _

/-- The chart is not empty, since the other one is not the whole line. -/
theorem nonempty_chart : Nonempty ((SatakeTheory.projectiveLineCharts k).chart (0 : Fin 2)) := by
  by_contra h
  have h1 : (SatakeTheory.projectiveLineCharts k).chart (1 : Fin 2) = ⊤ := top_unique fun x _ => by
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1
      ((SatakeTheory.projectiveLineCharts k).iSup_chart.ge (TopologicalSpace.Opens.mem_top x))
    have key : ∀ j : Fin 2, x ∈ (SatakeTheory.projectiveLineCharts k).chart j →
        x ∈ (SatakeTheory.projectiveLineCharts k).chart (1 : Fin 2) := fun
      | 0, hj => (h ⟨x, hj⟩).elim
      | 1, hj => hj
    exact key j hj
  have h2 := h1 ▸ (SatakeTheory.projectiveLineCharts k).isAffineOpen_chart _
  exact projectiveLine.not_isAffine k
    (@IsAffine.of_isIso _ _ (projectiveLine k).left.topIso.inv _ h2)

/-- On the chart the dual is ample. -/
theorem isAmple_dualTwistOne_chart : IsAmple ((dualTwistOne k).obj (Over.mk (chartInclusion k))) :=
  @isAmple_of_isAffine _ _ ((SatakeTheory.projectiveLineCharts k).isAffineOpen_chart _)
    (isInvertible_of_rank_one ((isLineBundle_dualTwistOne k).isLocallyFree _))

/-- No positive power of `𝒪(1)` is trivial. -/
theorem injective_zpow_twistOne :
    Function.Injective fun n : ℤ => universalClass (isLineBundle_twistOne k) ^ n := by
  rw [injective_zpow_iff_not_isOfFinOrder, isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  obtain ⟨hinv, e⟩ := exists_mk_tensorPower_eq (isAmple_twistOne k).1 n
  obtain ⟨e⟩ := Scheme.LineClass.mk_eq_one_iff.1 (e.trans h)
  exact not_isAmple_structureModule k
    (isAmple_of_iso ((isAmple_tensorPower_iff (isAmple_twistOne k).1 hn).2 (isAmple_twistOne k)) e)

end ProjectiveLine

end StatementNotions
