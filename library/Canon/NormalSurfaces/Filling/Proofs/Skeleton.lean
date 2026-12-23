/-
Fillings over the division of a tetrahedron by a state.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.BoundaryParts
import Canon.Lemmas.NormalSurface.PieceCuts
import Canon.NormalSurfaces.BallJoins.Proofs.TwoSided

/-!
# Fillings over a state

The division of the boundary of a tetrahedron by a state has a filling, and its parts are the
parts of the components of the state and of its other side.

* `NormalSurfaces.State.exists_ballFilling_faceSides`: the filling.

This file contains lemmas and auxiliary definitions only.
-/

open Set NormalSurface BallCut

namespace NormalSurfaces

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- **The division by a state has a filling, with the parts of the components.** -/
theorem exists_ballFilling_faceSides (Q : State g N) (t : τ) :
    ∃ F : BallFilling simplexBoundary (Q.faceSides t),
      (∀ i, ∃ p ∈ (bif F.colour i then Q else Q.dual).pts t,
        F.part i = (bif F.colour i then Q else Q.dual).boundaryPart t p) ∧
      ∀ b, ∀ p ∈ (bif b then Q else Q.dual).pts t,
        ∃ i, F.colour i = b ∧ F.part i = (bif b then Q else Q.dual).boundaryPart t p := by
  classical
  let st : Bool → State g N := fun b => bif b then Q else Q.dual
  set P : Bool × Point N → Bool × Set (stdSimplex ℝ (Fin 4)) :=
    fun x => (x.1, (st x.1).boundaryPart t x.2)
  let ι := P '' {x | x.2 ∈ (st x.1).pts t}
  have hside : ∀ b, (st b).faceSides t true = Q.faceSides t b := fun b => by
    cases b
    · exact Q.faceSides_dual t true
    · rfl
  have hsides : ∀ b, ⋃ i : {i : ι // i.1.1 = b}, i.1.1.2 = Q.faceSides t b := by
    intro b
    rw [← hside, ← iUnion_boundaryPart]
    refine Subset.antisymm (iUnion_subset ?_) (iUnion_subset fun p => ?_)
    · rintro ⟨⟨_, x, hx, rfl⟩, rfl⟩
      exact subset_iUnion ((st x.1).boundaryPart t) x.2
    · intro x hx
      obtain ⟨q, hq, -⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion.2 ⟨⟨⟨P (b, p), mem_image_of_mem P (show (b, p) ∈ {x | x.2 ∈ (st x.1).pts t}
        from hq.1)⟩, rfl⟩, hx⟩
  obtain ⟨m, Γ, hcircle, hdisj, hU⟩ := Q.exists_circles_faceSides t
  have : Finite ι := (toFinite _).image P
  have hclosed : ∀ i : ι, _root_.IsClosed i.1.2 := by
    rintro ⟨_, x, hx, rfl⟩
    exact isClosed_boundaryPart _ _ _
  have hconn : ∀ i : ι, IsConnected i.1.2 := by
    rintro ⟨_, x, hx, rfl⟩
    exact isConnected_boundaryPart hx
  have hsame : ∀ i j : ι, i ≠ j → i.1.1 = j.1.1 → Disjoint i.1.2 j.1.2 := by
    rintro ⟨_, ⟨b, p⟩, hp, rfl⟩ ⟨_, ⟨b', q⟩, hq, rfl⟩ hne (rfl : b = b')
    exact disjoint_boundaryPart fun h =>
      hne (Subtype.ext (Prod.ext rfl (boundaryPart_congr h)))
  have hdense : ∀ i : ι, i.1.2 ⊆ closure (i.1.2 \ ⋃ k, Γ k) := by
    rintro ⟨_, ⟨b, p⟩, hp, rfl⟩
    refine ((st b).boundaryPart_subset_closure t p).trans (closure_mono ?_)
    rintro x ⟨hx, hno⟩
    refine ⟨hx, fun hΓ => hno ?_⟩
    rw [hU] at hΓ
    cases b
    · exact (Q.faceSides_dual t false).superset hΓ.1
    · exact hΓ.2
  obtain ⟨F, e, he⟩ := exists_ballFilling_of_parts (ι := ι) (κ := Fin m) (side := Q.faceSides t)
    isBallPair_tetrahedron (fun i => i.1.1) (fun i => i.1.2) Γ hclosed hconn hsame hsides
    (Q.faceSides_union t) hcircle hdisj hU hdense
  refine ⟨F, fun i => ?_, fun b p hp => ?_⟩
  · obtain ⟨⟨_, ⟨b, p⟩, hp, rfl⟩, rfl⟩ := e.surjective i
    rw [(he _).1, (he _).2]
    exact ⟨p, hp, rfl⟩
  · exact ⟨e ⟨P (b, p), mem_image_of_mem P (show (b, p) ∈ {x | x.2 ∈ (st x.1).pts t} from hp)⟩,
      (he _).2, (he _).1⟩

end State

end NormalSurfaces
