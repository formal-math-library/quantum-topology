import Canon.CobordismLurie.AnyUniverse
import Canon.Lemmas.Bordism.Higher.NonemptyEndomorphism
import Canon.Lemmas.CobordismProgram.HalfDualizable.ClassificationComplete

/-!
# Invertible arrows of small simplicial spaces in a larger universe

If the lift of an arrow of a small simplicial space to a larger universe is invertible, then the
arrow is, up to paths, the first side of a triangle whose middle side is degenerate. So a lifted
1-morphism of bordisms that has points and an empty source is not invertible.

## Main results

* `StandardForms.AnySize.exists_triangle_of_isInvertible_up`: the triangle.
* `StandardForms.AnySize.not_isInvertible_up_of_nonempty`: bordisms with points.
-/

universe w

open CategoryTheory Opposite Simplicial Bundle HigherCat HigherBord CobordismLurie

namespace StandardForms.AnySize

/-- Points of a small simplicial set are in one component if their lifts are. -/
theorem mk_eq_mk_of_up {K : SSet.{0}} {x y : K _⦋0⦌}
    (h : SSet.π₀.mk (X := liftSSet.{w} K) (ULift.up x) =
      SSet.π₀.mk (X := liftSSet.{w} K) (ULift.up y)) : SSet.π₀.mk x = SSet.π₀.mk y :=
  congrArg (SSet.π₀.lift (X := liftSSet.{w} K) (fun z => SSet.π₀.mk (ULift.down z : K _⦋0⦌))
    fun _ _ e => SSet.π₀.sound (SSet.Edge.mk (ULift.down e.edge : K _⦋1⦌)
      (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq))) h

/-- If the lift of an arrow is invertible, the arrow is, up to paths, the first side of a triangle
whose middle side is degenerate. -/
theorem exists_triangle_of_isInvertible_up {L : SimplicialObject SSet.{0}} {e : (L _⦋1⦌) _⦋0⦌}
    (h : IsInvertible (L ⋙ SSet.uliftFunctor.{w}) (ULift.up e)) :
    ∃ t : (L _⦋2⦌) _⦋0⦌, SSet.π₀.mk ((L.δ 2).app (op ⦋0⦌) t) = SSet.π₀.mk e ∧
      SSet.π₀.mk ((L.δ 1).app (op ⦋0⦌) t) =
        SSet.π₀.mk ((L.σ 0).app (op ⦋0⦌) (edgeSource L e)) := by
  obtain ⟨⟨⟨t⟩, h₂, h₁⟩, -⟩ :=
    CobordismProgram.HalfDualizableTarget.exists_triangles_of_isInvertible h
  exact ⟨t, mk_eq_mk_of_up.{w} h₂, mk_eq_mk_of_up.{w} h₁⟩

section Bordisms

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n : ℕ}

/-- The lift of a 1-morphism of bordisms that has points and whose source is empty is not
invertible. -/
theorem not_isInvertible_up_of_nonempty
    (e : ((NUpleSimplicialSpace.cellLine 1 ((PBordStrGamma F E n (1 + 1)).obj (1 : ℕ))) _⦋1⦌) _⦋0⦌)
    (he : (e.1.2 0).Nonempty)
    (hs : (edgeSource (NUpleSimplicialSpace.cellLine 1
      ((PBordStrGamma F E n (1 + 1)).obj (1 : ℕ))) e).1.2 0 = ∅) :
    ¬ IsInvertible (NUpleSimplicialSpace.cellLine 1
      ((liftGamma.{w} (PBordStrGamma F E n (1 + 1))).obj (1 : ℕ))) (ULift.up e) := by
  intro h
  let L := NUpleSimplicialSpace.cellLine 1 ((PBordStrGamma F E n (1 + 1)).obj (1 : ℕ))
  obtain ⟨t, h₂, h₁⟩ := exists_triangle_of_isInvertible_up.{w} (L := L) h
  have hσ : ((L.σ 0).app (op ⦋0⦌) (edgeSource L e)).1.2 0 = ∅ :=
    Set.eq_empty_of_forall_notMem fun z hz => (hs ▸ hz.1 : z ∈ (∅ : Set _))
  have ht : t.1.2 0 = ∅ :=
    inter_box_δ_one t ((eq_empty_iff_of_eqvGen ((SSet.π₀.mk_eq_mk_iff _ _).1 h₁)).2 hσ)
  refine he.ne_empty ((eq_empty_iff_of_eqvGen ((SSet.π₀.mk_eq_mk_iff _ _).1 h₂)).1 ?_)
  exact Set.eq_empty_of_forall_notMem fun z hz => (ht ▸ hz.1 : z ∈ (∅ : Set _))

end Bordisms

end StandardForms.AnySize
