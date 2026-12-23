import Canon.Lemmas.Topology.CubeComplex.Line
import Canon.Lemmas.Topology.CubeComplex.StandardCube
import Canon.Lemmas.Topology.CubeComplex.Subcomplex
import Mathlib.Algebra.Group.Action.TypeTags
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# Examples for CAT(0) cube complexes

Three squares around a corner of the 3-cube, and the group of integer translations of the line.
-/

noncomputable section

namespace CubeComplex.CATZeroSanity

/-- The faces of the cube are finitely many. -/
theorem finite_faces (N : ℕ) : Finite (Σ n, (StandardCube.complex N).cell n) := by
  refine Finite.of_injective
    (β := Set (Fin N) × (Fin N → Bool))
    (fun p => (Set.range p.2.free, p.2.value)) fun ⟨n, e⟩ ⟨m, f⟩ h => ?_
  simp only [Prod.mk.injEq] at h
  have hn : n = m := by
    have h1 : ∀ {k : ℕ} (g : Fin k ↪o Fin N), (Set.range g).ncard = k := fun g => by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ g.injective, Set.ncard_univ,
        Nat.card_fin]
    rw [← h1 e.free, h.1, h1]
  subst hn
  rw [StandardCube.Face.ext (OrderEmbedding.range_inj.1 h.1) h.2]

/-- The union of the three squares of the cube at the corner `0`. -/
def cornerSet : Set (Cube 3) :=
  {x | ∃ i, x i = 0}

/-- A closed face lies in the three squares as soon as an interior point does. -/
theorem cornerSet_faces (n : ℕ) (e : (StandardCube.complex 3).cell n) (x : Cube n)
    (hx : IsInterior x) (h : (StandardCube.complex 3).map e x ∈ cornerSet) (y : Cube n) :
    (StandardCube.complex 3).map e y ∈ cornerSet := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_⟩
  change e.point x i = 0 at hi
  change e.point y i = 0
  by_cases hf : ∃ k, e.free k = i
  · obtain ⟨k, rfl⟩ := hf
    rw [e.point_free] at hi
    have := (hx k).1
    simp [hi] at this
  · push Not at hf
    rwa [e.point_fixed _ hf] at hi ⊢

/-- The complex of three squares at a corner. -/
def threeSquares : CubeComplex cornerSet :=
  haveI := finite_faces 3
  (StandardCube.complex 3).restrict cornerSet cornerSet_faces

/-- The translations of the line by integers. -/
abbrev Translation : Type := Multiplicative (AddSubgroup.zmultiples (1 : ℝ))

end CubeComplex.CATZeroSanity

end
