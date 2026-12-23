import Canon.Other.Proofs.Lemmas.Category.GradedProjective.Connected
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.TorsionFree
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.PathRing

/-!
# The ring of closed diagrams

The 2-arrows of all degrees from the identity 1-arrow of an object to itself form a graded algebra
with finite dimensional parts, none of negative degree below a bound, and scalars in degree zero.
So its indecomposable graded projective modules are absolutely local.

## Main definitions

* `Canon.CategorifiedQuantumGroup.CircleRing`: the algebra.
-/

noncomputable section

open CategoryTheory

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [Field k] {D : CartanDatum I}

namespace CategorifiedQuantumGroup

open TwoPresentation GradedTwoQuiver

variable (R : RootDatum D X) (P : KLRParameters D k)

/-- The one path of length zero, as a family of paths. -/
abbrev emptyPaths : Unit → SignedSequence I := fun _ => []

/-- The 2-arrows of all degrees from the identity 1-arrow of `lam` to itself. -/
abbrev CircleRing (lam : X) := (presentation R P).PathRing lam (emptyPaths (I := I))

/-- The grading of the closed diagrams. -/
abbrev circlePiece (lam : X) : ℤ → Submodule k (CircleRing R P lam) :=
  PathRing.homogeneous (S := presentation R P) (lam := lam) (π := emptyPaths (I := I))

/-- Closed diagrams of one degree, as elements of the ring. -/
def circleClass (lam : X) (n : ℤ) :
    (quiver R).homogeneousDiagrams k lam [] [] n →ₗ[k] CircleRing R P lam where
  toFun a := PathRing.mk (PathRing.single () () a.1 (homogeneousDiagrams_le _ _ _ _ a.2))
  map_add' a b := by
    rw [← map_add]
    exact congrArg _ (Subtype.ext (Matrix.single_add () () _ _))
  map_smul' c a := by
    rw [RingHom.id_apply, ← map_smul]
    exact congrArg _ (Subtype.ext (Matrix.smul_single c () () _).symm)

lemma range_circleClass (lam : X) (n : ℤ) :
    LinearMap.range (circleClass R P lam n) = circlePiece R P lam n := by
  refine le_antisymm (LinearMap.range_le_iff_comap.2 <| eq_top_iff.2 fun a _ =>
    PathRing.mk_single_mem_homogeneous a.2) ?_
  rintro _ ⟨M, hM, rfl⟩
  exact ⟨⟨_, hM () ()⟩, congrArg _ (Subtype.ext (Matrix.ext fun _ _ => rfl))⟩

lemma circleClass_eq_zero {lam : X} {n : ℤ}
    {a : (quiver R).homogeneousDiagrams k lam [] [] n}
    (ha : a.1 ∈ (presentation R P).relations lam [] []) : circleClass R P lam n a = 0 := by
  refine (PathRing.mk_eq_iff (N := 0)).2 (fun _ _ => ?_) |>.trans (map_zero _)
  show a.1 - 0 ∈ _
  rwa [sub_zero]

variable [Finite I] [P.IsCyclic]

/-- The parts of the ring of closed diagrams are finite dimensional. -/
lemma circlePiece_fg (lam : X) (n : ℤ) : (circlePiece R P lam n).FG := by
  have := finiteDimensional_twoHom R P lam [] [] n
  let f : (presentation R P).TwoHom lam [] [] n →ₗ[k] CircleRing R P lam :=
    Submodule.liftQ _ (circleClass R P lam n) fun a ha =>
      LinearMap.mem_ker.2 (circleClass_eq_zero R P ha)
  rw [← range_circleClass, show LinearMap.range (circleClass R P lam n) = LinearMap.range f from
    (Submodule.range_liftQ _ _ _).symm]
  exact LinearMap.range_eq_map f ▸ Module.Finite.fg_top.map f

/-- There are no closed diagrams of sufficiently negative degree. -/
lemma circlePiece_bddBelow (lam : X) : ∃ b, ∀ n < b, circlePiece R P lam n = ⊥ := by
  obtain ⟨N, hN⟩ := (finitelySpanned_nil R P lam).1
  refine ⟨N, fun n hn => eq_bot_iff.2 ?_⟩
  rw [← range_circleClass]
  rintro _ ⟨a, rfl⟩
  exact (Submodule.mem_bot k).2 (circleClass_eq_zero R P (hN n hn a.2))

omit [Finite I] in
/-- In degree zero there are only the scalars. -/
lemma exists_smul_one_of_mem_circlePiece (lam : X) {q : CircleRing R P lam}
    (hq : q ∈ circlePiece R P lam 0) : ∃ c : k, c • (1 : CircleRing R P lam) = q := by
  rw [← range_circleClass] at hq
  obtain ⟨a, rfl⟩ := hq
  obtain ⟨b, hb, r, hr, e⟩ := Submodule.mem_sup.1 (homogeneousDiagrams_nil_zero_le R P lam a.2)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
  refine ⟨c, ?_⟩
  rw [← map_one (PathRing.mk (S := presentation R P) (lam := lam)), ← map_smul]
  refine PathRing.mk_eq_iff.2 fun _ _ => ?_
  show c • ((1 : Matrix Unit Unit ((quiver R).DiagramAlgebra k)) () ()) - a.1 ∈ _
  rw [Matrix.one_apply_eq, ← e, sub_add_cancel_left]
  exact neg_mem hr

omit [Finite I] in
/-- All indecomposable projective modules over the closed diagrams are absolutely local. -/
theorem isAbsolutelyLocal_circle (lam : X) (Z : GradedProjective (circlePiece R P lam))
    (hZ : IsLocalRing (End Z)) : GradedProjective.IsAbsolutelyLocal Z := by
  rcases subsingleton_or_nontrivial (CircleRing R P lam) with h | h
  · have : Subsingleton (End Z) := ⟨fun f g => GradedProjective.hom_ext (Subsingleton.elim _ _)⟩
    exact absurd (Subsingleton.elim (1 : End Z) 0) one_ne_zero
  · exact GradedProjective.isAbsolutelyLocal_of_scalars
      (fun _ => exists_smul_one_of_mem_circlePiece R P lam) Z hZ

end CategorifiedQuantumGroup

end Canon

end
