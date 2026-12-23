import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.DownwardKLR
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Surjectivity.CircleRing
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Surjectivity
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.PathRingTensor
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.ProjectiveClass

/-!
# Projective modules as sorted 1-arrows

The tensor product of `R(ν)`, `R(ν')` and the closed diagrams acts on the sorted sequences of `ν`
upward and `ν'` downward strands, side by side. This sends its graded projective modules to
1-arrows. All its indecomposable projective modules are absolutely local.

## Main definitions

* `Canon.CategorifiedQuantumGroup.sortedMap`: the action.
* `Canon.CategorifiedQuantumGroup.sortedFunctor`: the functor to 1-arrows.
-/

noncomputable section

open CategoryTheory TensorProduct

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [Field k] {D : CartanDatum I}
  (R : RootDatum D X) (P : KLRParameters D k)

namespace CategorifiedQuantumGroup

open TwoPresentation KLR SignedIndex

open scoped Classical

/-- The weight to the left of `ν` upward and `ν'` downward strands with `lam` to their right. -/
def sortedWeight (lam : X) (ν ν' : I →₀ ℕ) : X :=
  downwardWeight R lam ν' + R.seqWeight ((Finsupp.toMultiset ν).toList.map pos)

/-- The sorted sequences of `ν` upward and `ν'` downward strands. -/
abbrev sortedPaths (ν ν' : I →₀ ℕ) : Seq ν × (Seq ν' × Unit) → SignedSequence I :=
  juxtaposedPaths (upwardSequence (I := I) (ν := ν))
    (juxtaposedPaths (downwardSequence (I := I) (ν := ν')) (emptyPaths (I := I)))

variable {R} in
lemma seqWeight_emptyPaths (lam : X) (u : Unit) :
    lam + (presentation R P).quiver.pathWeight (emptyPaths (I := I) u) = lam := by
  simp

variable {R} in
lemma seqWeight_downward_empty (lam : X) (ν' : I →₀ ℕ) (p : Seq ν' × Unit) :
    lam + (presentation R P).quiver.pathWeight
      (juxtaposedPaths (downwardSequence (I := I) (ν := ν')) (emptyPaths (I := I)) p) =
      downwardWeight R lam ν' := by
  simpa [quiver_pathWeight, juxtaposedPaths, downwardSequence] using
    (downwardWeight_eq (R := R) lam p.1).symm

variable {R} in
lemma seqWeight_sortedPaths (lam : X) (ν ν' : I →₀ ℕ) (p : Seq ν × (Seq ν' × Unit)) :
    lam + (presentation R P).quiver.pathWeight (sortedPaths ν ν' p) = sortedWeight R lam ν ν' := by
  have h := seqWeight_downward_empty (R := R) P lam ν' p.2
  have hp : R.seqWeight (upwardSequence p.1) =
      R.seqWeight ((Finsupp.toMultiset ν).toList.map pos) :=
    seqWeight_perm (R := R)
      ((Multiset.coe_eq_coe.1 (p.1.2.trans (Multiset.coe_toList _).symm)).map pos)
  rw [sortedWeight, ← hp, ← h]
  simp [quiver_pathWeight, juxtaposedPaths]
  abel

/-- The tensor product of `R(ν)`, `R(ν')` and the closed diagrams. -/
abbrev SortedAlgebra (lam : X) (ν ν' : I →₀ ℕ) :=
  KLRAlgebra P ν ⊗[k] (KLRAlgebra P ν' ⊗[k] CircleRing R P lam)

/-- Its grading. -/
abbrev sortedPiece (lam : X) (ν ν' : I →₀ ℕ) : ℤ → Submodule k (SortedAlgebra R P lam ν ν') :=
  tensorPiece (degreePiece P ν) (tensorPiece (degreePiece P ν') (circlePiece R P lam))

/-- The action on the sorted sequences. -/
def sortedMap (lam : X) (ν ν' : I →₀ ℕ) : SortedAlgebra R P lam ν ν' →ₐ[k]
    (presentation R P).PathRing lam (sortedPaths (I := I) ν ν') :=
  PathRing.juxtaposeHom (seqWeight_downward_empty (R := R) P lam ν')
    (upwardKLR R P (downwardWeight R lam ν') ν)
    (PathRing.juxtaposeHom (π₂ := emptyPaths (I := I)) (seqWeight_emptyPaths (R := R) P lam)
      (downwardKLR R P lam ν') (AlgHom.id k (CircleRing R P lam)))

lemma sortedMap_mem_homogeneous (lam : X) (ν ν' : I →₀ ℕ) {n : ℤ}
    {a : SortedAlgebra R P lam ν ν'} (ha : a ∈ sortedPiece R P lam ν ν' n) :
    sortedMap R P lam ν ν' a ∈ PathRing.homogeneous n :=
  PathRing.juxtaposeHom_mem_homogeneous _ _ _ (fun h => upwardKLR_mem_homogeneous R P _ h)
    (fun h => PathRing.juxtaposeHom_mem_homogeneous _ _ _ (fun h => downwardKLR_mem_homogeneous h)
      (fun h => h) h) ha

/-- Graded projective modules as 1-arrows on sorted sequences. -/
def sortedFunctor (lam : X) (ν ν' : I →₀ ℕ) :
    GradedProjective (sortedPiece R P lam ν ν') ⥤
      (presentation R P).Completion lam (sortedWeight R lam ν ν') :=
  projectiveFunctor (seqWeight_sortedPaths (R := R) P lam ν ν') (sortedMap R P lam ν ν')
    fun h => sortedMap_mem_homogeneous R P lam ν ν' h

instance (lam : X) (ν ν' : I →₀ ℕ) : (sortedFunctor R P lam ν ν').Additive := by
  unfold sortedFunctor
  infer_instance

/-- The idempotent of one sorted sequence acts as its unit. -/
lemma sortedMap_e (lam : X) {ν ν' : I →₀ ℕ} (s : Seq ν) (t : Seq ν') :
    sortedMap R P lam ν ν' (e P s ⊗ₜ (e P t ⊗ₜ 1)) = PathRing.unit (s, (t, ())) := by
  have h1 : (1 : CircleRing R P lam) = PathRing.unit () := by
    rw [← PathRing.sum_unit]
    exact Fintype.sum_unique _
  show PathRing.juxtapose _ (upwardKLR R P _ ν (e P s) ⊗ₜ
    PathRing.juxtapose (π₂ := emptyPaths (I := I)) (seqWeight_emptyPaths (R := R) P lam)
      (downwardKLR R P lam ν' (e P t) ⊗ₜ
      (1 : CircleRing R P lam))) = _
  rw [h1, downwardKLR_e, upwardKLR_e, PathRing.juxtapose_unit]
  exact PathRing.juxtapose_unit _ s (t, ())

variable [Finite I] [P.IsCyclic]

/-- The grading of the algebra has finite dimensional parts. -/
lemma sortedPiece_fg (lam : X) (ν ν' : I →₀ ℕ) (n : ℤ) : (sortedPiece R P lam ν ν' n).FG :=
  tensorPiece_fg (degreePiece_fg P) (degreePiece_bddBelow P)
    (tensorPiece_fg (degreePiece_fg P) (degreePiece_bddBelow P) (circlePiece_fg R P lam)
      (circlePiece_bddBelow R P lam))
    (tensorPiece_bddBelow (degreePiece_bddBelow P) (circlePiece_bddBelow R P lam)) n

/-- All indecomposable projective modules of the algebra are absolutely local. -/
theorem isAbsolutelyLocal_sorted (lam : X) (ν ν' : I →₀ ℕ)
    (Z : GradedProjective (sortedPiece R P lam ν ν')) (hZ : IsLocalRing (End Z)) :
    GradedProjective.IsAbsolutelyLocal Z :=
  GradedProjective.isAbsolutelyLocal_tensor (degreePiece_fg P) (degreePiece_bddBelow P)
    (tensorPiece_fg (degreePiece_fg P) (degreePiece_bddBelow P) (circlePiece_fg R P lam)
      (circlePiece_bddBelow R P lam))
    (tensorPiece_bddBelow (degreePiece_bddBelow P) (circlePiece_bddBelow R P lam))
    (isAbsolutelyLocal_of_isLocalRing P)
    (GradedProjective.isAbsolutelyLocal_tensor (degreePiece_fg P) (degreePiece_bddBelow P)
      (circlePiece_fg R P lam) (circlePiece_bddBelow R P lam) (isAbsolutelyLocal_of_isLocalRing P)
      (isAbsolutelyLocal_circle R P lam)) Z hZ

end CategorifiedQuantumGroup

end Canon

end
