import Canon.CobordismProgram.Collapse.Proofs.CollapseLadder
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.ClosedLoops
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.CollapseMember
import Canon.Published5.CollapseLadder

/-!
# The two collapse maps on loops

The collapse map of `Published5` and that of the proof are homotopic on loops, by homotopies that
commute with the maps of the sequences.

## Main definitions

* `Links5.SubmanifoldSpace.collapseHomotopy`: the homotopies.

## Main results

* `Links5.SubmanifoldSpace.isIso_closedLadderHom`: the two sequences of loops are isomorphic.
* `Links5.SubmanifoldSpace.ι₀_collapseHomotopy`, `Links5.SubmanifoldSpace.ι₁_collapseHomotopy`: the
  ends of the homotopies are the two collapse maps.
-/

open Set CategoryTheory MonoidalCategory Simplicial HigherBord Published5
open CobordismProgram CobordismProgram.MadsenTillmann CobordismProgram.Submanifolds
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace Links5.SubmanifoldSpace

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The comparison of the two sequences of loops of closed manifolds of `ℝ^(d+q)`. -/
def closedLadderHom : loopSystem (spectrumShift (manifoldSpectrum (EuclideanSpace ℝ (Fin d))
    (TangentialFibre θ) d) d) ⟶ Collapse.closedLadder θ :=
  NatTrans.ofSequence (fun q => closedLoopsHom θ rfl q) fun q => by
    refine (congrArg (· ≫ closedLoopsHom θ rfl (q + 1))
      (Functor.ofSequence_map_homOfLE_succ _ q)).trans (Eq.trans ?_
        (congrArg (closedLoopsHom θ rfl q ≫ ·) (Collapse.closedLadder_map_succ θ q).symm))
    ext L x
    exact Subtype.ext (funext fun s => funext fun y =>
      castMember_suspendManifold (m := d + q) rfl rfl (y 0) _)

/-- The comparison of the two sequences of spaces of loops is an isomorphism. -/
instance isIso_closedLadderHom : IsIso (closedLadderHom θ) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun q => (classifies_closedLoops rfl q).isIso_singularHom

/-- The collapse map between the two, on a loop. -/
def mixLoop {n q : ℕ} (u : I) (γ : Ω^ (Fin q) (ThomSpace θ n) (ThomSpace.base θ n))
    (y : Fin q → I) : Member (Stages.kind θ n) :=
  toMember (mixCollapse θ n (u, γ fun i => unmixTime (u, y i)))

variable {θ} in
/-- At parameter `0` the loop of collapsed manifolds is that of `thomManifold`. -/
theorem mixLoop_zero {n q : ℕ} (γ : Ω^ (Fin q) (ThomSpace θ n) (ThomSpace.base θ n))
    (y : Fin q → I) : mixLoop θ 0 γ y = toMember (thomManifold θ n (γ (loopTimes q y))) := by
  rw [mixLoop, mixCollapse_zero]
  congr 3
  exact funext fun i => unmixTime_eq ((mixTime_zero_left _).trans (loopTime.symm_apply_apply _))

variable {θ} in
/-- At parameter `1` the loop of collapsed manifolds is that of `Collapse.collapseAt`. -/
theorem mixLoop_one {n q : ℕ} (γ : Ω^ (Fin q) (ThomSpace θ n) (ThomSpace.base θ n))
    (y : Fin q → I) : mixLoop θ 1 γ y = Collapse.collapseAt θ 1 (stageThom θ n (γ y)) := by
  rw [mixLoop, toMember_mixCollapse_one]
  congr 3
  exact funext fun i => unmixTime_eq (mixTime_one_left _)

/-- Continuous families of loops give families of loops of members. -/
theorem isMember_mixLoop {n q : ℕ} {P : Type} [TopologicalSpace P] (u : C(P, I))
    (γ : C(P, Ω^ (Fin q) (ThomSpace θ n) (ThomSpace.base θ n))) :
    ((familyClass (Stages.kind θ n) d univ).loops q (emptyMember _)).IsMember
      fun p => mixLoop θ (u p) (γ p) := by
  refine ⟨isFamily_toMember.comp ⟨fun p : P × (Fin q → I) =>
    mixCollapse θ n (u p.1, γ p.1 fun i => unmixTime (u p.1, p.2 i)), ?_⟩, fun p y hy => ?_⟩
  · refine (mixCollapse θ n).continuous.comp ((u.continuous.comp continuous_fst).prodMk ?_)
    exact (γ.continuous.comp continuous_fst).eval (continuous_pi fun i => unmixTime.continuous.comp
      ((u.continuous.comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)))
  · refine (congrArg (fun z => toMember (mixCollapse θ n (u p, z))) ((γ p).2 _ ?_)).trans
      toMember_empty
    obtain ⟨i, hi | hi⟩ := hy
    · exact ⟨i, .inl ((congrArg (fun t => unmixTime (u p, t)) hi).trans
        (unmixTime_eq (mixTime_zero_right _)))⟩
    · exact ⟨i, .inr ((congrArg (fun t => unmixTime (u p, t)) hi).trans
        (unmixTime_eq (mixTime_one_right _)))⟩

/-- The homotopy of collapse maps on loops. -/
def collapseHomotopyStage (q : ℕ) :
    (loopSystem (spectrumShift (madsenTillmann θ) d)).obj q ⊗ Δ[1] ⟶ Collapse.closedStage θ q where
  app L := ↾fun z => ⟨_, isMember_mixLoop θ
    (FamilyClass.intervalPoint.comp (FamilyClass.simplexMap z.2))
    ((TopCat.of (Ω^ (Fin q) (ThomSpace θ (d + q)) (ThomSpace.base θ _))).toSSetObjEquiv L z.1)⟩
  naturality _ _ α := ConcreteCategory.hom_ext _ _ fun z => Subtype.ext <| funext fun s =>
    congrArg (fun t => mixLoop θ (FamilyClass.intervalPoint t) _)
      (FamilyClass.simplexMap_map α z.2 s)

/-- The homotopy from the collapse map of `Published5` to the one of the proof. -/
def collapseHomotopy :
    loopSystem (spectrumShift (madsenTillmann θ) d) ⋙ tensorRight Δ[1] ⟶ Collapse.closedLadder θ :=
  NatTrans.ofSequence (collapseHomotopyStage θ) fun q => by
    refine (congrArg (fun f => f ▷ Δ[1] ≫ collapseHomotopyStage θ (q + 1))
      (Functor.ofSequence_map_homOfLE_succ _ q)).trans (Eq.trans ?_
        (congrArg (collapseHomotopyStage θ q ≫ ·) (Collapse.closedLadder_map_succ θ q)).symm)
    ext L x
    exact Subtype.ext (funext fun s => funext fun y => toMember_mixCollapse_structFun _ (y 0) _)

/-- The homotopy begins at the collapse map of `Published5`. -/
theorem ι₀_collapseHomotopy (q : ℕ) : SSet.ι₀ ≫ (collapseHomotopy θ).app q =
    (Published5.collapseLadder θ d ≫ closedLadderHom θ).app q := by
  ext L x
  refine Subtype.ext (funext fun s => funext fun y => ?_)
  exact (congrArg (fun u => mixLoop θ u _ y)
    ((FamilyClass.intervalPoint_simplexMap_const 0 L s).trans (if_pos rfl))).trans
      (mixLoop_zero _ y)

/-- The homotopy ends at the collapse map of the proof. -/
theorem ι₁_collapseHomotopy (q : ℕ) :
    SSet.ι₁ ≫ (collapseHomotopy θ).app q = (Collapse.collapseLadder θ).app q := by
  ext L x
  refine Subtype.ext (funext fun s => funext fun y => ?_)
  exact (congrArg (fun u => mixLoop θ u _ y)
    ((FamilyClass.intervalPoint_simplexMap_const 1 L s).trans (if_neg one_ne_zero))).trans
      (mixLoop_one _ y)

end Links5.SubmanifoldSpace
