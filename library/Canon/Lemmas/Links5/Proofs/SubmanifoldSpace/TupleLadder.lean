import Canon.CobordismProgram.Collapse.Proofs.Ladder
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.ClosedLoops
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.Tuples
import Canon.Published5.CollapseMap

/-!
# The two Γ-spaces of loops of closed manifolds

The loops of tuples of disjoint manifolds are the loops of coloured members, compatibly with the
steps and with maps of pointed sets.

## Main definitions

* `Links5.SubmanifoldSpace.gammaHom`: the comparison of the Γ-spaces.

## Main results

* `Links5.SubmanifoldSpace.isIso_gammaHom`: it is an isomorphism.
-/

open Set CategoryTheory Limits HigherBord HigherCat Published5
open CobordismProgram CobordismProgram.Submanifolds CobordismProgram.Collapse
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace Links5.SubmanifoldSpace

variable {d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

section Members

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- The points of a recoloured member. -/
theorem partMember_recolour {m' : ℕ} (α : @Quiver.Hom SegalGamma _ m m') (S : Set (Fin m'))
    (μ : Member (thetaKind (colours θ m) E)) : partMember S (recolour θ α μ) =
      partMember (DisjointManifolds.pointedPreimage α.hom.toFun S) μ := by
  refine funext fun e => Option.ext fun y =>
    partMember_eq_some.trans (Iff.trans ?_ partMember_eq_some.symm)
  have h : ∀ j, recolour θ α μ e = some ((y.1, j), y.2) ↔
      ∃ i, j.succ = α.hom.toFun i.succ ∧ μ e = some ((y.1, i), y.2) := fun j => by
    refine Option.bind_eq_some_iff.trans ⟨?_, ?_⟩
    · rintro ⟨⟨⟨x, i⟩, b⟩, hy, h⟩
      obtain ⟨p, hp, hb⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hp
      cases hb
      exact ⟨i, (colourImage_eq_some.1 hk).symm, hy⟩
    · rintro ⟨i, hi, hy⟩
      refine ⟨_, hy, ?_⟩
      simp only [changeBase, colourMap, colourImage_eq_some.2 hi.symm]
      rfl
  constructor
  · rintro ⟨j, hj, hy⟩
    obtain ⟨i, hi, hy⟩ := (h j).1 hy
    exact ⟨i, ⟨j, hj, hi⟩, hy⟩
  · rintro ⟨i, ⟨j, hj, hi⟩, hy⟩
    exact ⟨j, hj, (h j).2 ⟨i, hi, hy⟩⟩

/-- The points of a member moved along the step. -/
theorem partMember_stepMember (S : Set (Fin m)) (N : ℕ) (u : I)
    (μ : Member (Stages.kind (colours θ m) N)) :
    partMember S (stepMember (colours θ m) N u μ) = stepMember θ N u (partMember S μ) :=
  (bindValue_scan _ _ _ _).trans (congrArg (Stages.scan _ _) (bindValue_stabilise _ N μ))

end Members

variable {m n : ℕ}

variable (θ m n) in
/-- The tuple of empty manifolds. -/
def emptyTuple : ThetaTuple n θ m :=
  (tupleSpectrum (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d m).base n

/-- The tuple of empty manifolds has the empty member. -/
theorem tupleMember_emptyTuple : tupleMember (emptyTuple θ m n) = emptyMember _ :=
  partMember_injective fun _ => (partMember_tupleMember _ _).trans toMember_empty

/-- The structure maps of the spectrum of tuples are the steps of coloured members. -/
theorem tupleMember_structMap (u : I) (M : ThetaTuple n θ m) :
    tupleMember ((tupleSpectrum (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d m).structMap n
      (loopTimeFun u, M)) = stepMember (colours θ m) n u (tupleMember M) := by
  refine partMember_injective fun j => ?_
  rw [partMember_stepMember, partMember_tupleMember]
  exact (partMember_tupleMember _ _).trans (castMember_suspendManifold rfl rfl u _)

/-- Pointed maps act on tuples by recolouring. -/
theorem tupleMember_map {m' : ℕ} (α : @Quiver.Hom SegalGamma _ m m') (M : ThetaTuple n θ m) :
    tupleMember (DisjointManifolds.map α.hom.toFun M) = recolour θ α (tupleMember M) := by
  refine partMember_injective fun j => ?_
  rw [partMember_recolour, partMember_tupleMember, partMember_tupleMember]
  rfl

/-- The loops of tuples of manifolds are the loops of their members. -/
theorem classifies_tupleLoops (q : ℕ) :
    Classifies ((familyClass (Stages.kind (colours θ m) n) d univ).loops q (emptyMember _))
      fun (γ : Ω^ (Fin q) (ThetaTuple n θ m) (emptyTuple θ m n)) t =>
        tupleMember (γ (loopTimes q t)) :=
  classifies_tupleMember.loops tupleMember_emptyTuple _ loopTimes_mem_boundary

variable (θ)

/-- The loops of tuples as families of loops of coloured members. -/
def tupleLoopsHom (m q : ℕ) : (loopSystem (spectrumShift (tupleSpectrum (EuclideanSpace ℝ (Fin d))
    (TangentialFibre θ) d m) d)).obj q ⟶ closedStage (colours θ m) q :=
  FamilyClass.singularHom _ _ (classifies_tupleLoops (θ := θ) (m := m) (n := d + q) q).isMember

/-- The comparison of the two sequences of loops of tuples. -/
def tupleLadderHom (m : ℕ) : loopSystem (spectrumShift (tupleSpectrum (EuclideanSpace ℝ (Fin d))
    (TangentialFibre θ) d m) d) ⟶ closedLadder (colours θ m) :=
  NatTrans.ofSequence (tupleLoopsHom θ m) fun q => by
    refine (congrArg (· ≫ tupleLoopsHom θ m (q + 1))
      (Functor.ofSequence_map_homOfLE_succ _ q)).trans (Eq.trans ?_
        (congrArg (tupleLoopsHom θ m q ≫ ·) (closedLadder_map_succ (colours θ m) q).symm))
    ext L x
    exact Subtype.ext (funext fun s => funext fun y => tupleMember_structMap (y 0) _)

/-- The comparison of the two sequences of spaces of loops of tuples is an isomorphism. -/
instance isIso_tupleLadderHom (m : ℕ) : IsIso (tupleLadderHom θ m) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun q => (classifies_tupleLoops q).isIso_singularHom

/-- The comparison of the two Γ-spaces of loops of closed manifolds. -/
def gammaHom : manifoldGamma (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d d ⟶ loopGamma θ where
  app m := colimMap (tupleLadderHom θ m)
  naturality {m m'} α := by
    refine colimit.hom_ext fun q => ?_
    change colimit.ι _ q ≫ colimMap (loopSystemMap _) ≫ colimMap (tupleLadderHom θ _) =
      colimit.ι _ q ≫ colimMap (tupleLadderHom θ _) ≫ colimMap (recolourLadder θ α)
    rw [ι_colimMap_assoc, ι_colimMap, ι_colimMap_assoc, ι_colimMap, ← Category.assoc,
      ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    ext L x
    exact Subtype.ext (funext fun s => funext fun y => tupleMember_map α _)

/-- The two Γ-spaces of loops of closed manifolds are isomorphic. -/
instance isIso_gammaHom : IsIso (gammaHom θ) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun m => (HasColimit.isoOfNatIso (asIso (tupleLadderHom θ m))).isIso_hom

end Links5.SubmanifoldSpace
