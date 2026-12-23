import Canon.CobordismProgram.CobordismCategory.Proofs.Stages.Colimits
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.LoopCoordinate
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.Stabilise
import Canon.Published5.ManifoldSequences

/-!
# The two sequences of loops of closed manifolds

The loops in the spaces of closed manifolds with a `θ`-structure are the families of loops of
members, up to a change of the times. This identifies the two sequences of loops of closed
manifolds.

## Main definitions

* `Links5.SubmanifoldSpace.closedSeqHom`: the comparison of the sequences.

## Main results

* `Links5.SubmanifoldSpace.isIso_closedSeqHom`: it is an isomorphism.
-/

open Set CategoryTheory Published5
open CobordismProgram CobordismProgram.Submanifolds
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace Links5.SubmanifoldSpace

variable {d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-- A closed manifold as a member of a space of the same dimension. -/
def castMember {m n : ℕ} (h : m = n) (M : ThetaSpace m θ) : Member (Stages.kind θ n) :=
  h ▸ toMember M

/-- The transport along an equality of dimensions keeps the members of the manifolds. -/
theorem classifies_castMember {m n : ℕ} (h : m = n) :
    Classifies (familyClass (Stages.kind θ n) d univ) (castMember h : ThetaSpace m θ → _) := by
  subst h
  exact classifies_toMember

/-- The transport along an equality of dimensions keeps the empty manifold. -/
theorem castMember_empty {m n : ℕ} (h : m = n) :
    castMember h (ManifoldSpace.empty : ThetaSpace m θ) = emptyMember _ := by
  subst h
  exact toMember_empty

/-- The structure map of the spectrum of closed manifolds scans along the last axis. -/
theorem castMember_suspendManifold {m n : ℕ} (h : m = n) (h' : m + 1 = n + 1) (u : I)
    (M : ThetaSpace m θ) :
    castMember h' (suspendManifold _ _ d m (loopTimeFun u, M)) =
      Stages.scan (Stages.axis (Fin.last n)) u (Stages.stabilise θ n (castMember h M)) := by
  subst h
  change toMember ((Published5.stabilise _ _ d m M).translate
    (lastAxis m (loopCoordinate (loopTimeFun u)))) =
      Stages.scan _ u (Stages.stabilise θ m (toMember M))
  rw [Stages.scan]
  split_ifs with hu
  · rw [loopCoordinate_loopTimeFun hu]
    refine (toMember_translate _ _).trans ?_
    rw [toMember_stabilise]
    congr 1
    ext i
    simp
  · rw [loopCoordinate_loopTimeFun_of_notMem hu]
    exact toMember_empty

/-- The loops of closed manifolds are the loops of their members. -/
theorem classifies_closedLoops {m n : ℕ} (h : m = n) (q : ℕ) :
    Classifies ((familyClass (Stages.kind θ n) d univ).loops q (emptyMember _))
      fun (γ : Ω^ (Fin q) (ThetaSpace m θ) .empty) t => castMember h (γ (loopTimes q t)) :=
  (classifies_castMember h).loops (castMember_empty h) _ loopTimes_mem_boundary

variable (θ)

/-- The loops of closed manifolds as families of loops of members. -/
def closedLoopsHom {m n : ℕ} (h : m = n) (q : ℕ) :
    TopCat.toSSet.obj (TopCat.of (Ω^ (Fin q) (ThetaSpace m θ) .empty)) ⟶
      ((familyClass (Stages.kind θ n) d univ).loops q (emptyMember _)).space :=
  FamilyClass.singularHom _ _ (classifies_closedLoops h q).isMember

/-- The two ways to stabilise loops of closed manifolds agree. -/
theorem loopStageSucc_closedLoopsHom (q : ℕ) :
    TopCat.toSSet.map (loopStageSucc (spectrumShift (manifoldSpectrum (EuclideanSpace ℝ (Fin d))
      (TangentialFibre θ) d) 1) q) ≫ closedLoopsHom θ (Nat.add_comm 1 (q + 1)) (q + 1) =
        closedLoopsHom θ (Nat.add_comm 1 q) q ≫ Stages.closedStep θ q := by
  ext L x
  exact Subtype.ext (funext fun s => funext fun y =>
    castMember_suspendManifold (Nat.add_comm 1 q) _ (y 0) _)

/-- The comparison of the two sequences of loops of closed manifolds. -/
def closedSeqHom : Published5.closedSeq (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d ⟶
    Stages.closedSeq θ :=
  NatTrans.ofSequence (fun q => closedLoopsHom θ (Nat.add_comm 1 q) q) fun q =>
    (congrArg (· ≫ closedLoopsHom θ _ (q + 1)) (Functor.ofSequence_map_homOfLE_succ _ q)).trans
      ((loopStageSucc_closedLoopsHom θ q).trans (congrArg (closedLoopsHom θ _ q ≫ ·)
        (Functor.ofSequence_map_homOfLE_succ (Stages.closedStep θ) q).symm))

/-- The two sequences of loops of closed manifolds are isomorphic. -/
instance isIso_closedSeqHom : IsIso (closedSeqHom θ) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun q => (classifies_closedLoops _ q).isIso_singularHom

end Links5.SubmanifoldSpace
