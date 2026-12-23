import Canon.Lemmas.HigherCat.FullSubcomplexComparison
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.Scanning
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.TupleLadder
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.Windows

/-!
# The two maps from bordisms to loops of closed manifolds

The map of Γ-spaces of `Published5` from the realised bordisms to the loops of closed manifolds and
the one of the proof are naturally homotopic. They differ by a stretch of the box of the bordisms.

## Main definitions

* `Links5.SubmanifoldSpace.bordismHom`: the map of the proof.
* `Links5.SubmanifoldSpace.bordismHomotopy`: the homotopy.

## Main results

* `Links5.SubmanifoldSpace.ι₀_bordismHomotopy`, `Links5.SubmanifoldSpace.ι₁_bordismHomotopy`
* `Links5.SubmanifoldSpace.isWeakEquivalence_bordismToLoops_iff`
-/

open CategoryTheory Limits Opposite HigherBord HigherCat Published5 Canon.Bordism
open CobordismProgram CobordismProgram.Submanifolds CobordismProgram.Collapse CobordismLow
open scoped unitInterval

noncomputable section

namespace Links5.SubmanifoldSpace

variable {d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-- Stretching commutes with scanning the heights. -/
theorem stretchMember_scanFrom {q : ℕ} (u : ℝ) (μ : Member (Stages.kind θ (d + q))) :
    ∀ (k : ℕ) (h : d + k ≤ d + q) (y : Fin k → I),
      stretchMember u (scanFrom θ d k h μ y) = scanFrom θ d k h (stretchMember u μ) y
  | 0, _, _ => rfl
  | k + 1, h, y => (stretchMember_scan u ⟨k, Nat.add_lt_add_iff_left.1 h⟩ (y 0) _).trans
    (congrArg (Stages.scan _ _) (stretchMember_scanFrom u μ k _ _))

variable {m N : ℕ}

/-- The points of a scanned member. -/
theorem partMember_scanFrom (S : Set (Fin m)) (k : ℕ) (μ : Member (Stages.kind (colours θ m) N)) :
    ∀ (q : ℕ) (h : k + q ≤ N) (y : Fin q → I),
      partMember S (scanFrom (colours θ m) k q h μ y) = scanFrom θ k q h (partMember S μ) y
  | 0, _, _ => rfl
  | q + 1, _, _ => (bindValue_scan _ _ _ _).trans
    (congrArg (Stages.scan _ _) (partMember_scanFrom S k μ q _ _))

/-- The views of a tuple at the points of the cube are the scanned members. -/
theorem tupleMember_scanTuple {r : ℕ} (M : ThetaTuple (d + r) θ m) (t : Fin r → I) :
    tupleMember (scanTuple M (loopTimes r t)) =
      scanFrom (colours θ m) d r le_rfl (tupleMember M) t := by
  refine partMember_injective fun j => ?_
  rw [partMember_scanFrom, partMember_tupleMember, partMember_tupleMember]
  exact castMember_scanView rfl (M.part {j}) t

variable (θ)

/-- The map of the proof from the realised bordisms to the loops of closed manifolds. -/
def bordismHom : PBordStrGamma (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d d ⋙ realisation d ⟶
    loopGamma θ :=
  Functor.whiskerRight (strComparison (TangentialFibre θ) ≫ (Functor.currying.unitIso.app
    (Bridge.ofGammaSpace (StructuredFamily.gammaSpace (fieldStructure
      (structureClassType d (Frames θ)))))).hom) (realisation d) ≫
  { app := fun m => (Collapse.bordismToLoops θ).app (m, op fun i => i.elim0)
    naturality := fun m m' f => (Collapse.bordismToLoops θ).naturality
      ((f, 𝟙 _) : ((m, op fun i => i.elim0) : CobordismLow.Local.Index 0) ⟶ (m', _)) }

/-- The two maps from bordisms to loops of closed manifolds agree after a stretch. -/
theorem bordismToLoops_gammaHom (m : SegalGamma) :
    (Published5.bordismToLoops (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d d ≫
      gammaHom θ).app m = (bordismHom θ).app m ≫ SSet.ι₀ ≫ (stretchGamma θ).app m := by
  ext L p
  let p' : StableStrTuple (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d d m
    (fun _ => L.unop.len) L.unop.len := p
  let τ := strToFields (a := L.unop) p'
  let r := max p'.2.1.choose (heightBound τ)
  have hr : FitsIn p' r := FitsIn.mono p'.2.1.choose_spec (le_max_left _ _)
  have hq : heightBound τ ≤ r := le_max_right _ _
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (ι_colimMap (tupleLadderHom θ m) r) L)
    ((TopCat.toSSetObjEquiv _ L).symm (windowLoop hr))
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (SSet.ι₀ ≫ ·)
    (ι_colimHomotopy (stretchLadder (colours θ m)) r)) L)
      (bordismLoop τ r (hasHeights_of_le τ hq))
  refine (congrArg (((gammaHom θ).app m).app L) (loopClass_eq _ hr)).trans (h1.trans (Eq.trans ?_
    (h2.symm.trans (congrArg ((SSet.ι₀ ≫ (stretchGamma θ).app m).app L)
      (stageIncl_bordismLoop τ hq)))))
  refine congrArg ((colimit.ι (closedLadder (colours θ m)) r).app L)
    (Subtype.ext (funext fun s => funext fun y => ?_))
  refine (tupleMember_scanTuple (windowTuple hr s) y).trans (Eq.trans ?_
    (congrArg (fun u : I => stretchMember u _)
      ((FamilyClass.intervalPoint_simplexMap_const 0 L s).trans (if_pos rfl))).symm)
  rw [tupleMember_windowTuple hr (hasHeights_of_le τ hq)]
  exact (stretchMember_scanFrom 0 _ _ _ _).symm

open scoped Simplicial in
/-- The homotopy from the map of `Published5` to that of the proof. -/
def bordismHomotopy : (PBordStrGamma (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d d ⋙
    realisation d) ⋙ MonoidalCategory.tensorRight Δ[1] ⟶ loopGamma θ :=
  Functor.whiskerRight (bordismHom θ) _ ≫ stretchGamma θ

/-- The homotopy begins at the map of `Published5`. -/
theorem ι₀_bordismHomotopy (m : SegalGamma) : SSet.ι₀ ≫ (bordismHomotopy θ).app m =
    (Published5.bordismToLoops (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d d ≫
      gammaHom θ).app m :=
  (bordismToLoops_gammaHom θ m).symm

/-- The homotopy ends at the map of the proof. -/
theorem ι₁_bordismHomotopy (m : SegalGamma) :
    SSet.ι₁ ≫ (bordismHomotopy θ).app m = (bordismHom θ).app m :=
  congrArg ((bordismHom θ).app m ≫ ·) (ι₁_stretchGamma θ m)

/-- The map of `Published5` is a weak equivalence at the pointed sets at which that of the proof is
one. -/
theorem isWeakEquivalence_bordismToLoops_iff (m : SegalGamma) :
    HigherCat.IsWeakEquivalence ((Published5.bordismToLoops (EuclideanSpace ℝ (Fin d))
      (TangentialFibre θ) d d).app m) ↔ HigherCat.IsWeakEquivalence ((bordismHom θ).app m) := by
  rw [← isWeakEquivalence_iff_of_homotopy _ (ι₀_bordismHomotopy θ m) (ι₁_bordismHomotopy θ m)]
  exact ⟨fun h => h.comp (isWeakEquivalence_of_isIso ((gammaHom θ).app m)),
    (isWeakEquivalence_of_isIso ((gammaHom θ).app m)).of_comp_right⟩

end Links5.SubmanifoldSpace
